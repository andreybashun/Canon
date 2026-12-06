#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""N-GATE-CI v2.3: аксиомный гейт канона (G1-8, контроль идентичности профиля).

v2.3: инвентаризация окружения Lean по модулям, аксиомы всех деклараций.
      --env-test: реальные контроли Lean на временном файле (G1-8/02b).
v2.2: живой прогон, отдельный запрос Lean, SHA-256 входов до/после.
      --log теперь выход, не вход; старый лог не является свидетельством.
      Доверенная среда Lake/Lean и кеш зависимостей — граница проверки.
v2.1.1: UTF-16 BOM, относительные составные имена Canon (Reach.trans), дополнительные контроли.
v2.1: полное регистрозависимое имя Canon.*, конфликт профилей — отказ;
      --self-test запускает синтетические положительные и отрицательные контроли.
      Связь лога с текущей сборкой — G1-8/02.

Изменения против v1:
  * лог: любая строка `error` валит гейт (Lean печатает #print axioms и после ошибок);
  * профиль: каждая теорема ядра, найденная сканом, обязана иметь #print axioms
    плюс теоремы из конфига; полнота проверяется отдельно по окружению Lean;
  * аксиомы профиля: whitelist -> ок; debt_axioms -> долг (валит в режиме core);
    прочие -> падение;
  * скан идёт по коду без комментариев и строк: слово sorry в комментарии не валит;
  * тег `@[assumption:ID]` (в комментарии) действует только на следующую строку
    кода; тег без sorry на этой строке — ORPHAN, падение (утечка тега закрыта);
  * в коде ищутся `axiom`, `admit`, `native_decide`; `axiom` разрешён только
    для имён из debt_axioms (именованные долги, B-8) и только в режиме work.

Режимы: --mode core (по умолчанию): ноль долга; --mode work: долги разрешены,
но перечисляются в отчёте как Taint.
Вердикт: ПРОЙДЕН (exit 0) / УПАЛ (exit 1). Отчёт — gate_report.md.
"""
import argparse
import json
import re
import sys
import os
import subprocess
import tempfile
import hashlib
import io
from contextlib import redirect_stdout
from datetime import datetime
from collections import Counter
from pathlib import Path

AXIOM_LINE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.IGNORECASE)
AXIOM_NONE = re.compile(r"'([^']+)'\s+does not depend on any axioms", re.IGNORECASE)
ERROR_LINE = re.compile(r"(^|\s|:)error(\s|:|\b)", re.IGNORECASE)
TAG_RE = re.compile(r"@\[assumption:([A-Za-z0-9_\-]+)\]")
SORRY_RE = re.compile(r"(?<![\w.'])sorry(?![\w'])")
ADMIT_RE = re.compile(r"(?<![\w.'])admit(?![\w'])")
NATIVE_RE = re.compile(r"(?<![\w.'])native_decide(?![\w'])")
AXIOM_DECL_RE = re.compile(r"(?<![\w.'])axiom\s+([^\s:({\[]+)")
THEOREM_RE = re.compile(r"(?<![\w.'])(?:theorem|lemma)\s+([^\s:({\[]+)")


def read_text_robust(path):
    data = Path(path).read_bytes()
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")
    for enc in ("utf-8-sig", "utf-8", "cp1251"):
        try:
            return data.decode(enc)
        except UnicodeDecodeError:
            continue
    return data.decode("utf-8", errors="replace")


def split_code_comments(text):
    """Делит текст Lean на код и комментарии построчно.

    Возвращает список (code, comment) по строкам. Учитывает вложенные блочные
    комментарии /- ... -/, строчные -- и строковые литералы "...".
    """
    code, comm = [], []
    cur_code, cur_comm = [], []
    depth = 0          # глубина блочного комментария
    in_str = False
    in_line = False
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if c == "\n":
            code.append("".join(cur_code))
            comm.append("".join(cur_comm))
            cur_code, cur_comm = [], []
            in_line = False
            i += 1
            continue
        if in_line:
            cur_comm.append(c)
            i += 1
            continue
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                cur_comm.append("/-")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                cur_comm.append("-/")
                i += 2
            else:
                cur_comm.append(c)
                i += 1
            continue
        if in_str:
            if c == "\\" and nxt:
                i += 2
                continue
            if c == '"':
                in_str = False
                cur_code.append('"')
            i += 1
            continue
        if c == "-" and nxt == "-":
            in_line = True
            cur_comm.append("--")
            i += 2
            continue
        if c == "/" and nxt == "-":
            depth = 1
            cur_comm.append("/-")
            i += 2
            continue
        if c == '"':
            in_str = True
            cur_code.append('"')
            i += 1
            continue
        if c == "'" and i + 2 < n and text[i + 2] == "'" and nxt != "\\":
            # символьный литерал 'x'
            cur_code.append("' '")
            i += 3
            continue
        cur_code.append(c)
        i += 1
    code.append("".join(cur_code))
    comm.append("".join(cur_comm))
    return list(zip(code, comm))


def parse_profile(log_text):
    profile = {}

    def add(name, axioms):
        name = name.strip()
        axioms = sorted(set(axioms))
        if name in profile and profile[name] != axioms:
            raise ValueError(f"конфликт аксиомных профилей '{name}': {profile[name]} / {axioms}")
        profile[name] = axioms

    for m in AXIOM_LINE.finditer(log_text):
        add(m.group(1), [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()])
    for m in AXIOM_NONE.finditer(log_text):
        add(m.group(1), [])
    return profile


def log_errors(log_text):
    errs = []
    for idx, line in enumerate(log_text.splitlines(), start=1):
        if ERROR_LINE.search(line) and "depends on axioms" not in line \
                and "does not depend on any axioms" not in line:
            errs.append(f"{idx}: {line.strip()[:200]}")
    return errs


def qualified(name):
    """Для текущей библиотеки короткое имя — декларация в namespace Canon.
    Относительные имена, включая Reach.trans, дополняются Canon.;
    абсолютные имена Canon.* сохраняются. Контракт текущей библиотеки.
    """
    n = name.strip()
    return n if n.startswith("Canon.") else "Canon." + n


def find_in_profile(name, profile):
    full = qualified(name)
    return full if full in profile else None


def load_config(path):
    raw = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    theorems = raw.get("theorems", [])
    if isinstance(theorems, dict):
        theorems = list(theorems.keys())
    assumptions = raw.get("assumptions", [])
    if isinstance(assumptions, dict):
        assumptions = list(assumptions.keys())
    ids = [a["id"] if isinstance(a, dict) else a for a in assumptions]
    debt = raw.get("debt_axioms", [])
    if isinstance(debt, dict):
        debt = list(debt.keys())
    return {
        "whitelist": {w.strip() for w in raw.get("axiom_whitelist", [])},
        "theorems": list(theorems),
        "assumption_ids": set(ids),
        "debt_axioms": {qualified(d) for d in debt},
        "debt_raw": list(debt),
    }


def scan_sources(scan_dir, cfg, mode, root_file=None):
    """Скан кода. Возвращает (просмотрено, failures, tagged, declared_theorems, debt_decls)."""
    failures, tagged, theorems, debt_decls = [], [], [], []
    files = sorted(Path(scan_dir).rglob("*.lean"))
    if root_file is not None:
        files.append(Path(root_file))
    for f in files:
        try:
            lines = split_code_comments(read_text_robust(f))
        except (OSError, UnicodeError) as e:
            failures.append(f"SCAN: не читается {f}: {e}")
            continue
        pending_tag = None  # (tag, line): тег из строки-комментария, ждёт строку кода
        for idx, (code, comment) in enumerate(lines, start=1):
            t = TAG_RE.search(comment)
            has_code = bool(code.strip())
            if not has_code:
                if t:
                    if pending_tag:
                        failures.append(f"ORPHAN: тег '{pending_tag[0]}' ({f}:{pending_tag[1]}) не стоит над sorry")
                    pending_tag = (t.group(1), idx)
                continue
            # строка с кодом: тег на ней самой важнее тега сверху
            tag = t.group(1) if t else (pending_tag[0] if pending_tag else None)
            if t and pending_tag:
                failures.append(f"ORPHAN: тег '{pending_tag[0]}' ({f}:{pending_tag[1]}) перекрыт тегом строки {idx}")
            pending_tag = None
            sorries = SORRY_RE.findall(code)
            if tag and not sorries:
                failures.append(f"ORPHAN: тег '{tag}' на строке {f}:{idx} без sorry")
            for _ in sorries:
                if not tag:
                    failures.append(f"SORRY: незатегированный sorry — {f}:{idx}")
                    continue
                tagged.append((str(f), idx, tag))
                if tag not in cfg["assumption_ids"]:
                    failures.append(f"TAG: тег '{tag}' отсутствует в реестре — {f}:{idx}")
                if mode == "core":
                    failures.append(f"DEBT: sorry в режиме core — {f}:{idx} [{tag}]")
            for m in THEOREM_RE.finditer(code):
                theorems.append((m.group(1), str(f), idx))
            for m in AXIOM_DECL_RE.finditer(code):
                name = m.group(1)
                if qualified(name) in cfg["debt_axioms"]:
                    debt_decls.append((name, str(f), idx))
                    if mode == "core":
                        failures.append(f"DEBT: именованный долг '{name}' в режиме core — {f}:{idx}")
                else:
                    failures.append(f"AXIOM-DECL: незарегистрированная аксиома '{name}' — {f}:{idx}")
            if ADMIT_RE.search(code):
                failures.append(f"ADMIT: {f}:{idx}")
            if NATIVE_RE.search(code):
                failures.append(f"NATIVE: native_decide запрещён — {f}:{idx}")
        if pending_tag:
            failures.append(f"ORPHAN: тег '{pending_tag[0]}' ({f}:{pending_tag[1]}) в конце файла")
    return len(files), failures, tagged, theorems, debt_decls


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def evaluate(args, log_text, failures=None, evidence=None, root_file=None,
             profile_text=None, final_check=None, environment=None):
    ts = datetime.now().strftime("%Y-%m-%dT%H:%M:%S")
    failures = list(failures or [])
    debts = []
    try:
        cfg = load_config(args.config)
    except Exception as e:
        failures.append(f"CONFIG: не читается конфиг: {e}")
        cfg = {"whitelist": set(), "theorems": [], "assumption_ids": set(),
               "debt_axioms": set(), "debt_raw": []}
    if args.mode == "core" and cfg["whitelist"] - STANDARD_AXIOMS:
        failures.append("CONFIG: core whitelist содержит нестандартные аксиомы")
    for e in log_errors(log_text):
        failures.append(f"BUILD: ошибка в логе — строка {e}")
    try:
        profile = parse_profile(log_text if profile_text is None else profile_text)
    except ValueError as e:
        failures.append(f"PROFILE: {e}")
        profile = {}
    if not profile:
        failures.append("PROFILE: в логе нет ни одного вывода #print axioms")

    # --- скан кода ---
    scan_dir = Path(args.scan)
    viewed, tagged, discovered, debt_decls = 0, [], [], []
    if not scan_dir.is_dir():
        failures.append(f"SCAN: каталог не существует: {scan_dir}")
    else:
        viewed, scan_fail, tagged, discovered, debt_decls = scan_sources(scan_dir, cfg, args.mode, root_file)
        failures.extend(scan_fail)
        if viewed == 0:
            failures.append("SCAN: в каталоге нет ни одного .lean файла")

    # --- профиль: все теоремы (конфиг + найденные сканом) ---
    required = list(dict.fromkeys(list(cfg["theorems"]) + [n for n, _, _ in discovered]))
    full_discovered = [qualified(n) for n, _, _ in discovered]
    if len(full_discovered) != len(set(full_discovered)):
        failures.append("SCAN: повторное имя декларации (контракт namespace Canon)")
    unexpected = set(profile) - {qualified(n) for n in required}
    if unexpected:
        failures.append("PROFILE: лишние профили: " + ", ".join(sorted(unexpected)))
    profile_lines = []
    for name in required:
        full = find_in_profile(name, profile)
        if not full:
            failures.append(f"PROFILE: у теоремы '{name}' нет #print axioms в логе")
            continue
        axioms = profile[full]
        text = "аксиом не использует" if not axioms else ", ".join(axioms)
        profile_lines.append(f"- **{name}** ({full}): {text}")
        for ax in axioms:
            a = ax
            if a in cfg["whitelist"]:
                continue
            if a in cfg["debt_axioms"]:
                debts.append(f"{name} ← {ax}")
                if args.mode == "core":
                    failures.append(f"DEBT: {name} зависит от долга '{ax}' (режим core)")
            else:
                failures.append(f"AXIOM: {name} зависит от '{ax}' вне whitelist и реестра долга")

    if environment is not None:
        env_fail, env_debts = check_inventory(environment, profile, cfg, args.mode)
        failures.extend(env_fail)
        debts.extend(env_debts)

    if final_check is not None:
        try:
            final_check()
        except Exception as e:
            failures.append(f"EVIDENCE: {e}")
    ok = not failures
    rep = [f"# N-GATE-CI v2.3 отчёт — {ts}", "", f"Режим: **{args.mode}**", "",
           "## Аксиомный профиль", ""]
    if evidence is not None:
        rep[4:4] = ["## Свидетельство живого прогона", "", "```json",
                    json.dumps(evidence, ensure_ascii=False, indent=2, sort_keys=True), "```", ""]
    rep += profile_lines or ["_профиль пуст_"]
    if environment is not None:
        counts = Counter(r["kind"] for r in environment.values())
        rep += ["", "## Инвентаризация окружения Lean", "",
                f"- деклараций: {len(environment)}",
                f"- теорем в окружении: {counts['theorem']}",
                f"- теорем вне текстового профиля: {sum(r['kind'] == 'theorem' and n not in profile for n, r in environment.items())}",
                "- виды: " + ", ".join(f"{k}={v}" for k, v in sorted(counts.items())),
                "- модулей с декларациями: " + ", ".join(sorted({r["module"] for r in environment.values()}))]
    rep += ["", "## Скан", "",
            f"- файлов просмотрено: **{viewed}**",
            f"- теорем найдено: {len(discovered)}",
            f"- типизированных sorry: {len(tagged)}; именованных долгов-аксиом: {len(debt_decls)}",
            "", "## Taint (долг)", ""]
    rep += [f"- {d}" for d in debts] or ["- пусто"]
    rep += ["", "## ГЕЙТ ПРОЙДЕН" if ok else "## ГЕЙТ УПАЛ", ""]
    rep += [f"- {f}" for f in failures]
    Path(args.report).write_text("\n".join(rep) + "\n", encoding="utf-8")

    print("# ГЕЙТ ПРОЙДЕН" if ok else "# ГЕЙТ УПАЛ")
    print(f"отчёт: {Path(args.report).resolve()}")
    for line in profile_lines:
        print(line)
    for f in failures:
        print(f"- {f}")
    return 0 if ok else 1


# Lean 4.36.0: Environment.constants, getModuleIdxFor?, collectAxioms.
# The inventory is keyed by defining module, not by namespace or text regex.
ENV_PROBE = r'''
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let wanted : Array String := __WANTED__
  let includeLocal : Bool := __LOCAL__
  let mut count := 0
  IO.println "CANON_ENV_BEGIN"
  for m in modules do
    if wanted.contains m.toString || (!includeLocal && (m.toString == "Canon" || m.toString.startsWith "Canon.")) then
      IO.println ("CANON_ENV_MODULE " ++ (toJson m.toString).compress)
  if includeLocal then
    IO.println ("CANON_ENV_MODULE " ++ (toJson ("__local__" : String)).compress)
  for (n, ci) in env.constants do
    let owner := match env.getModuleIdxFor? n with
      | some idx => modules[idx.toNat]!.toString
      | none => "__local__"
    if wanted.contains owner || (includeLocal && owner == "__local__") then
      let kind := match ci with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
      let axs ← collectAxioms n
      let obj := Json.mkObj [
        ("name", toJson n.toString), ("module", toJson owner),
        ("kind", toJson kind), ("axioms", toJson (axs.map Name.toString))]
      IO.println ("CANON_ENV_DECL " ++ obj.compress)
      count := count + 1
  IO.println s!"CANON_ENV_END {count}"
'''


def inventory_query(modules, local=False):
    # Module names are ASCII identifiers in the current repository.
    if any(not NAME_RE.fullmatch(n) for n in modules):
        raise ValueError("ENV: unsupported module name")
    wanted = "#[" + ", ".join(json.dumps(n) for n in modules) + "]"
    return ENV_PROBE.replace("__WANTED__", wanted).replace("__LOCAL__", "true" if local else "false")


def parse_inventory(output, expected_modules):
    modules, records = set(), {}
    phase = 0
    kinds = {"axiom", "def", "theorem", "opaque", "quot", "inductive", "constructor", "recursor"}
    for line in output.splitlines():
        if not line.startswith("CANON_ENV_"):
            continue
        if line == "CANON_ENV_BEGIN" and phase == 0:
            phase = 1
        elif line.startswith("CANON_ENV_MODULE ") and phase == 1:
            mod = json.loads(line[len("CANON_ENV_MODULE "):])
            if not isinstance(mod, str) or mod in modules:
                raise ValueError("ENV: invalid or duplicate module")
            modules.add(mod)
        elif line.startswith("CANON_ENV_DECL ") and phase == 1:
            rec = json.loads(line[len("CANON_ENV_DECL "):])
            if not isinstance(rec, dict) or set(rec) != {"name", "module", "kind", "axioms"}:
                raise ValueError("ENV: invalid declaration record")
            n = rec["name"]
            if (not isinstance(n, str) or not n or n in records or
                    rec["module"] not in modules or rec["kind"] not in kinds or
                    not isinstance(rec["axioms"], list) or
                    any(not isinstance(a, str) or not a for a in rec["axioms"]) or
                    len(rec["axioms"]) != len(set(rec["axioms"]))):
                raise ValueError("ENV: invalid or duplicate declaration")
            records[n] = rec
        elif line.startswith("CANON_ENV_END ") and phase == 1:
            if int(line[len("CANON_ENV_END "):]) != len(records):
                raise ValueError("ENV: declaration count mismatch")
            phase = 2
        else:
            raise ValueError("ENV: malformed inventory framing")
    if phase != 2 or not records or modules != set(expected_modules):
        raise ValueError("ENV: incomplete inventory or missing modules: " +
                         ", ".join(sorted(set(expected_modules) - modules)))
    return records


def check_inventory(records, profile, cfg, mode):
    failures, debts = [], []
    for name, axs in profile.items():
        rec = records.get(name)
        if rec is None or rec["kind"] != "theorem" or set(rec["axioms"]) != set(axs):
            failures.append(f"ENV: theorem/profile mismatch: {name}")
    for name, rec in records.items():
        if rec["kind"] == "axiom" and (mode == "core" or name not in cfg["debt_axioms"]):
            failures.append(f"ENV: forbidden local axiom: {name}")
        for ax in rec["axioms"]:
            if ax in cfg["whitelist"] and (mode != "core" or ax in STANDARD_AXIOMS):
                continue
            if mode == "work" and ax in cfg["debt_axioms"]:
                debts.append(f"{name} ← {ax}")
            else:
                failures.append(f"ENV: {name} depends on forbidden axiom {ax}")
    return failures, debts


def expected_modules(snapshot_dict):
    return sorted(p[:-5].replace("/", ".") for p in snapshot_dict if p.endswith(".lean"))


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def snapshot(root):
    paths = [root / n for n in ("Canon.lean", "lakefile.toml", "lake-manifest.json",
                                "lean-toolchain", "gate_config.json", "gate_axioms.py")]
    paths += sorted((root / "Canon").rglob("*.lean"))
    if len(paths) == 6:
        raise ValueError("нет исходников Canon")
    if any(p.is_symlink() for p in paths):
        raise ValueError("символьная ссылка во входных файлах")
    return {p.relative_to(root).as_posix(): digest(p) for p in paths}


def run_command(argv, cwd):
    p = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="strict")
    return p.returncode, p.stdout


def run_live(args, root, command=run_command):
    """Лог всегда новый; аксиомы берутся только из отдельного процесса Lean."""
    root = Path(root).resolve()
    expected = {"config": root / "gate_config.json", "scan": root / "Canon",
                "log": root / "build.log", "report": root / "gate_report.md"}
    for key, path in expected.items():
        if Path(getattr(args, key)).resolve() != path:
            print(f"EVIDENCE: {key} должен указывать на {path}")
            return 1
        setattr(args, key, path)
    failures, chunks, fresh = [], [], ""
    environment = None
    ev = {"protocol": "G1-8/02-live-v2", "mode": args.mode, "head": None,
          "lean_version": None, "lake_version": None, "build_exit": None,
          "profile_exit": None, "sha256_before": None, "sha256_after": None,
          "profile_sha256": None, "build_log_sha256": None}
    # Старый PASS недействителен с момента начала нового прогона.
    Path(args.report).write_text("# N-GATE-CI v2.3\n\n## ГЕЙТ НЕ ЗАВЕРШЁН\n", encoding="utf-8")
    Path(args.log).write_bytes(b"")

    def call(argv):
        print(">>> " + " ".join(argv), flush=True)
        rc, out = command(argv, root)
        chunks.append(">>> " + " ".join(argv) + "\n" + out + "\n[exit=" + str(rc) + "]\n")
        return rc, out

    try:
        ev["sha256_before"] = snapshot(root)
        for key, argv in (("head", ["git", "rev-parse", "HEAD"]),
                          ("lean_version", ["lake", "env", "lean", "--version"]),
                          ("lake_version", ["lake", "--version"])):
            rc, out = call(argv)
            if rc != 0 or not out.strip():
                raise ValueError(f"не получено {key}, exit={rc}")
            ev[key] = out.strip()
        if not re.fullmatch(r"[0-9a-f]{40,64}", ev["head"]):
            raise ValueError("некорректный git HEAD")
        cfg = load_config(args.config)
        _, scan_fail, _, found, _ = scan_sources(args.scan, cfg, args.mode, root / "Canon.lean")
        failures.extend(scan_fail)
        names = sorted({qualified(n) for n in cfg["theorems"] + [n for n, _, _ in found]})
        if not names or any(not NAME_RE.fullmatch(n) for n in names):
            raise ValueError("пустой или неподдерживаемый набор имён Lean")
        ev["requested_profiles"] = len(names)
        if not failures:
            ev["build_exit"], _ = call(["lake", "build", "Canon"])
            if ev["build_exit"] != 0:
                failures.append(f"BUILD: lake build exit={ev['build_exit']}")
            else:
                with tempfile.TemporaryDirectory(prefix="canon-gate-") as tmp:
                    query = Path(tmp) / "GateProbe.lean"
                    query.write_text("import Canon\n" + "\n".join("#print axioms " + n for n in names) + "\n",
                                     encoding="utf-8")
                    ev["profile_exit"], fresh = call(["lake", "env", "lean", str(query)])
                if ev["profile_exit"] != 0:
                    failures.append(f"BUILD: свежий запрос Lean exit={ev['profile_exit']}")
                ev["profile_sha256"] = hashlib.sha256(fresh.encode("utf-8")).hexdigest()
                if ev["profile_exit"] == 0:
                    modules = expected_modules(ev["sha256_before"])
                    with tempfile.TemporaryDirectory(prefix="canon-env-") as tmp:
                        probe = Path(tmp) / "GateInventory.lean"
                        probe.write_text("import Lean\nimport Canon\n" + inventory_query(modules),
                                         encoding="utf-8")
                        ev["inventory_exit"], env_out = call(["lake", "env", "lean", str(probe)])
                    ev["inventory_sha256"] = hashlib.sha256(env_out.encode("utf-8")).hexdigest()
                    if ev["inventory_exit"] != 0:
                        raise ValueError(f"ENV: Lean inventory exit={ev['inventory_exit']}")
                    environment = parse_inventory(env_out, modules)
                    ev["inventory_modules"] = modules
                    ev["inventory_count"] = len(environment)
                    ev["inventory_kinds"] = dict(Counter(r["kind"] for r in environment.values()))
    except Exception as e:
        failures.append(f"EVIDENCE: {e}")

    log_text = "\n".join(chunks)
    try:
        Path(args.log).write_bytes(log_text.encode("utf-8"))
        ev["build_log_sha256"] = digest(args.log)
    except Exception as e:
        failures.append(f"LOG: {e}")

    def final_check():
        ev["sha256_after"] = snapshot(root)
        if ev["sha256_before"] != ev["sha256_after"]:
            raise ValueError("исходники или конфигурация изменились во время прогона")
        rc, out = command(["git", "rev-parse", "HEAD"], root)
        if rc != 0 or out.strip() != ev["head"]:
            raise ValueError("git HEAD изменился во время прогона")
        if ev["build_log_sha256"] != digest(args.log):
            raise ValueError("лог изменился во время прогона")
        if ev["build_exit"] != 0 or ev["profile_exit"] != 0:
            raise ValueError("нет успешного завершения сборки и свежего запроса")
        if environment is None or ev.get("inventory_exit") != 0:
            raise ValueError("ENV: no successful inventory")

    return evaluate(args, log_text, failures, ev, root / "Canon.lean",
                    profile_text=fresh, final_check=final_check, environment=environment)


def main():
    ap = argparse.ArgumentParser(description="N-GATE-CI v2.3: живой прогон")
    ap.add_argument("--config", default="gate_config.json")
    ap.add_argument("--log", default="build.log", help="выход: новый лог, не вход")
    ap.add_argument("--scan", default="Canon")
    ap.add_argument("--mode", choices=["core", "work"], default="core")
    ap.add_argument("--report", default="gate_report.md")
    args = ap.parse_args()
    return run_live(args, Path(__file__).resolve().parent)


def self_test():
    """G1-8: проверяет валидатор на синтетических входах и живой оркестратор с mock."""
    cases = [
        ("positive", "'Canon.Probe' depends on axioms: [propext]", 0, "ГЕЙТ ПРОЙДЕН"),
        ("no-axioms", "'Canon.Probe' does not depend on any axioms", 0, "ГЕЙТ ПРОЙДЕН"),
        ("same-repeat", "'Canon.Probe' depends on axioms: [propext]\n'Canon.Probe' depends on axioms: [propext]", 0, "ГЕЙТ ПРОЙДЕН"),
        ("wrong-namespace", "'Other.Probe' does not depend on any axioms", 1, "PROFILE:"),
        ("wrong-case", "'Canon.probe' does not depend on any axioms", 1, "PROFILE:"),
        ("conflict-clean-last", "'Canon.Probe' depends on axioms: [sorryAx]\n'Canon.Probe' does not depend on any axioms", 1, "конфликт аксиомных профилей"),
        ("conflict-taint-last", "'Canon.Probe' does not depend on any axioms\n'Canon.Probe' depends on axioms: [sorryAx]", 1, "конфликт аксиомных профилей"),
        ("conflict-two-lists", "'Canon.Probe' depends on axioms: [sorryAx]\n'Canon.Probe' depends on axioms: [propext]", 1, "конфликт аксиомных профилей"),
        ("wrong-axiom-case", "'Canon.Probe' depends on axioms: [Propext]", 1, "AXIOM:"),
        ("forbidden-axiom", "'Canon.Probe' depends on axioms: [sorryAx]", 1, "AXIOM:"),
        ("utf16-le", "'Canon.Probe' depends on axioms: [propext]", 0, "ГЕЙТ ПРОЙДЕН"),
        ("utf16-be", "'Canon.Probe' depends on axioms: [propext]", 0, "ГЕЙТ ПРОЙДЕН"),
        ("dotted-relative", "'Canon.Reach.Probe' does not depend on any axioms", 0, "ГЕЙТ ПРОЙДЕН"),
        ("dotted-wrong-namespace", "'Other.Reach.Probe' does not depend on any axioms", 1, "PROFILE:"),
    ]
    failed = []
    with tempfile.TemporaryDirectory(prefix="canon-gate-") as tmp:
        root = Path(tmp)
        src = root / "Canon"
        src.mkdir()
        (src / "Probe.lean").write_text(
            "namespace Canon\ntheorem Probe : True := True.intro\nend Canon\n", encoding="utf-8")
        cfg = root / "gate_config.json"
        cfg.write_text(json.dumps({"axiom_whitelist": ["propext", "Classical.choice", "Quot.sound"],
                                   "theorems": ["Probe"], "assumptions": [], "debt_axioms": []}),
                       encoding="utf-8")
        for name, log, expected, marker in cases:
            lp, rp = root / "build.log", root / "gate_report.md"
            dotted = name.startswith("dotted-")
            decl = "Reach.Probe" if dotted else "Probe"
            (src / "Probe.lean").write_text(
                f"namespace Canon\ntheorem {decl} : True := True.intro\nend Canon\n",
                encoding="utf-8")
            cfg.write_text(json.dumps({"axiom_whitelist": ["propext", "Classical.choice", "Quot.sound"],
                                       "theorems": [decl], "assumptions": [], "debt_axioms": []}),
                           encoding="utf-8")
            if name == "utf16-le":
                lp.write_bytes(b"\xff\xfe" + (log + "\n").encode("utf-16-le"))
            elif name == "utf16-be":
                lp.write_bytes(b"\xfe\xff" + (log + "\n").encode("utf-16-be"))
            else:
                lp.write_text(log + "\n", encoding="utf-8")
            if rp.exists():
                rp.unlink()
            args = argparse.Namespace(config=cfg, log=lp, scan=src, mode="core", report=rp)
            with redirect_stdout(io.StringIO()):
                rc = evaluate(args, read_text_robust(lp))
            report = rp.read_text(encoding="utf-8") if rp.exists() else ""
            ok = rc == expected and marker in report
            print(f"{'PASS' if ok else 'FAIL'} {name}: expected={expected}, actual={rc}")
            if not ok:
                failed.append(name)
                print(report)
    print(f"G1-8 gate controls: {len(cases) - len(failed)}/{len(cases)}")
    live_rc = live_self_test()
    env_rc = inventory_self_test()
    return 1 if live_rc or env_rc or failed else 0


def live_self_test():
    cases = [
        ("live-ok", 0, "ГЕЙТ ПРОЙДЕН"),
        ("stale-log-build-failed", 1, "BUILD: lake build exit="),
        ("stale-log-query-failed", 1, "BUILD: свежий запрос Lean exit="),
        ("stale-log-empty-query", 1, "PROFILE:"),
        ("stale-build-profile", 1, "PROFILE:"),
        ("tainted-fresh-profile", 1, "AXIOM:"),
        ("source-changed", 1, "изменились во время прогона"),
        ("config-changed", 1, "изменились во время прогона"),
        ("head-changed", 1, "git HEAD изменился"),
        ("extra-profile", 1, "лишние профили"),
        ("unscanned-root-theorem", 1, "PROFILE:"),
        ("unsafe-whitelist", 1, "CONFIG: core whitelist"),
        ("inventory-process-failed", 1, "ENV: Lean inventory exit="),
        ("inventory-missing", 1, "ENV: incomplete inventory"),
        ("inventory-tainted", 1, "depends on forbidden axiom sorryAx"),
    ]
    passed = 0
    for name, expected, marker in cases:
        with tempfile.TemporaryDirectory(prefix="canon-live-test-") as tmp:
            root = Path(tmp)
            src = root / "Canon"
            src.mkdir()
            probe = src / "Probe.lean"
            probe.write_text("namespace Canon\ntheorem Probe : True := True.intro\nend Canon\n",
                             encoding="utf-8")
            (root / "Canon.lean").write_text("import Canon.Probe\n" +
                ("theorem RootHidden : True := True.intro\n" if name == "unscanned-root-theorem" else ""),
                encoding="utf-8")
            for n in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "gate_axioms.py"):
                (root / n).write_text("fixture\n", encoding="utf-8")
            cfg = root / "gate_config.json"
            cfg.write_text(json.dumps({"axiom_whitelist": ["propext"] +
                (["sorryAx"] if name == "unsafe-whitelist" else []),
                "theorems": ["Probe"], "assumptions": [], "debt_axioms": []}), encoding="utf-8")
            log = root / "build.log"
            old = "'Canon.Probe' does not depend on any axioms\nOLD_LOG_SENTINEL\n"
            log.write_text(old, encoding="utf-8")
            args = argparse.Namespace(config=cfg, log=log, scan=src, mode="core",
                                      report=root / "gate_report.md")
            heads = []

            def fake_command(argv, cwd):
                if argv[:2] == ["git", "rev-parse"]:
                    heads.append(1)
                    return 0, ("b" if name == "head-changed" and len(heads) > 1 else "a") * 40
                if argv[-1] == "--version":
                    return 0, "fixture version"
                if argv[:2] == ["lake", "build"]:
                    if name == "stale-log-build-failed":
                        return 1, "build failed"
                    if name == "stale-build-profile":
                        return 0, "'Canon.Probe' does not depend on any axioms\n"
                    return 0, "build ok"
                if argv[:3] != ["lake", "env", "lean"]:
                    raise ValueError("unexpected command")
                query = Path(argv[-1]).read_text(encoding="utf-8")
                if "CANON_ENV_BEGIN" in query:
                    if name == "inventory-process-failed":
                        return 1, ""
                    if name == "inventory-missing":
                        return 0, ""
                    rows = [{"name": "Canon.Probe", "module": "Canon.Probe",
                             "kind": "theorem", "axioms": []}]
                    if name == "inventory-tainted":
                        rows.append({"name": "Other.hidden", "module": "Canon.Probe",
                                     "kind": "def", "axioms": ["sorryAx"]})
                    return 0, "\n".join(["CANON_ENV_BEGIN",
                        'CANON_ENV_MODULE "Canon"', 'CANON_ENV_MODULE "Canon.Probe"'] +
                        ["CANON_ENV_DECL " + json.dumps(row) for row in rows] +
                        ["CANON_ENV_END " + str(len(rows))]) + "\n"
                if "#print axioms Canon.Probe\n" not in query:
                    raise ValueError("missing fresh query")
                if name == "source-changed":
                    probe.write_text(probe.read_text(encoding="utf-8") + "\n-- changed", encoding="utf-8")
                if name == "config-changed":
                    cfg.write_text(cfg.read_text(encoding="utf-8") + "\n", encoding="utf-8")
                if name == "stale-log-query-failed":
                    return 1, ""
                if name in ("stale-log-empty-query", "stale-build-profile"):
                    return 0, ""
                if name == "tainted-fresh-profile":
                    return 0, "'Canon.Probe' depends on axioms: [sorryAx]\n"
                out = "'Canon.Probe' does not depend on any axioms\n"
                if name == "extra-profile":
                    out += "'Canon.Extra' does not depend on any axioms\n"
                return 0, out

            with redirect_stdout(io.StringIO()):
                rc = run_live(args, root, fake_command)
            report = args.report.read_text(encoding="utf-8")
            ok = rc == expected and marker in report and "OLD_LOG_SENTINEL" not in log.read_text(encoding="utf-8")
            print(f"{'PASS' if ok else 'FAIL'} {name}: expected={expected}, actual={rc}")
            if not ok:
                print(report)
            passed += int(ok)
    print(f"G1-8/02 live controls: {passed}/{len(cases)}")
    return 0 if passed == len(cases) else 1


def inventory_self_test():
    def record(n, kind="theorem", axioms=()):
        return {"name": n, "module": "Canon.Core", "kind": kind, "axioms": list(axioms)}

    def stream(rs, modules=("Canon.Core",), count=None):
        return "\n".join(["CANON_ENV_BEGIN"] +
                         ["CANON_ENV_MODULE " + json.dumps(m) for m in modules] +
                         ["CANON_ENV_DECL " + json.dumps(r) for r in rs] +
                         ["CANON_ENV_END " + str(len(rs) if count is None else count)])

    clean = record("Canon.Probe")
    profile = {"Canon.Probe": []}
    cfg = {"whitelist": STANDARD_AXIOMS, "debt_axioms": set()}
    cases = [
        ("inventory-clean", [clean], {}, True),
        ("generated-clean", [clean, record("Other.Generated")], {}, True),
        ("private-tainted", [clean, record("_private.Canon.Core.0.hidden", axioms=["sorryAx"])], {}, False),
        ("foreign-namespace-tainted", [clean, record("Other.hidden", axioms=["sorryAx"])], {}, False),
        ("definition-tainted", [clean, record("Canon.hidden", "def", ["sorryAx"])], {}, False),
        ("opaque-tainted", [clean, record("Canon.hidden", "opaque", ["sorryAx"])], {}, False),
        ("local-axiom", [clean, record("Other.extra", "axiom", ["Other.extra"])], {}, False),
        ("missing-profile-theorem", [record("Other.Probe")], {}, False),
        ("wrong-kind", [record("Canon.Probe", "def")], {}, False),
        ("profile-mismatch", [record("Canon.Probe", axioms=["propext"])], {}, False),
        ("duplicate", [clean, clean], {}, False),
        ("missing-module", [clean], {"modules": ()}, False),
        ("bad-count", [clean], {"count": 2}, False),
        ("empty", [], {}, False),
    ]
    passed = 0
    for name, rs, kw, expected in cases:
        try:
            records = parse_inventory(stream(rs, **kw), ["Canon.Core"])
            failures, _ = check_inventory(records, profile, cfg, "core")
            ok = not failures
        except (ValueError, TypeError, KeyError) as e:
            ok = False
        passed += int(ok == expected)
        print(f"{'PASS' if ok == expected else 'FAIL'} {name}: expected={expected}, actual={ok}")
    print(f"G1-8/02b inventory controls: {passed}/{len(cases)}")
    return 0 if passed == len(cases) else 1


def environment_test():
    """Real Lean negative controls; no edits to the project or to accepted logs."""
    root = Path(__file__).resolve().parent
    fixture = r'''
import Lean
namespace GateFixture
theorem clean : True := True.intro
private theorem hiddenPrivate : True := by sorry
def hiddenDef : True := by sorry
opaque hiddenOpaque : True := by sorry
axiom hiddenAxiom : True
theorem usesAxiom : True := hiddenAxiom
inductive Generated where
  | mk : Generated
macro "gate_make_hidden" : command => `(theorem macroHidden : True := by sorry)
gate_make_hidden
end GateFixture
namespace Other
theorem hiddenOther : True := by sorry
end Other
'''
    try:
        with tempfile.TemporaryDirectory(prefix="canon-env-test-") as tmp:
            tmp = Path(tmp)
            p = tmp / "GateFixtureModule.lean"
            p.write_text(fixture + inventory_query([], local=True), encoding="utf-8")
            rc, out = run_command(["lake", "env", "lean", str(p)], root)
            if rc != 0:
                raise ValueError(f"Lean local fixture exit={rc}\n{out}")
            local_recs = parse_inventory(out, ["__local__"])
            # Compile the same declarations to an olean and audit them as imports.
            # Lake supplies the toolchain environment; temp directory is the Lean root.
            p.write_text(fixture, encoding="utf-8")
            wrapper = (
                "import os, subprocess, sys\n"
                "root=sys.argv[1]\n"
                "os.environ['LEAN_PATH']=root+os.pathsep+os.environ.get('LEAN_PATH','')\n"
                "sys.exit(subprocess.call(['lean', *sys.argv[2:]], cwd=root))\n"
            )
            def temp_lean(*args):
                return run_command(["lake", "env", sys.executable, "-c", wrapper,
                                    str(tmp), *args], root)
            rc, out = temp_lean("-o", "GateFixtureModule.olean", p.name)
            if rc != 0:
                raise ValueError(f"Lean fixture compilation exit={rc}\n{out}")
            query = tmp / "GateImportProbe.lean"
            query.write_text("import Lean\nimport GateFixtureModule\n" +
                             inventory_query(["GateFixtureModule"]), encoding="utf-8")
            rc, out = temp_lean(query.name)
            if rc != 0:
                raise ValueError(f"Lean imported fixture exit={rc}\n{out}")
            recs = parse_inventory(out, ["GateFixtureModule"])

        def fixture_checks(records):
            return {
                "clean": "GateFixture.clean" in records and not records["GateFixture.clean"]["axioms"],
                "private": any(n.startswith("_private.") and n.endswith(".hiddenPrivate") and
                               "sorryAx" in r["axioms"] for n, r in records.items()),
                "def": "sorryAx" in records.get("GateFixture.hiddenDef", {}).get("axioms", []),
                "opaque": "sorryAx" in records.get("GateFixture.hiddenOpaque", {}).get("axioms", []),
                "other-namespace": "sorryAx" in records.get("Other.hiddenOther", {}).get("axioms", []),
                "axiom": records.get("GateFixture.hiddenAxiom", {}).get("kind") == "axiom",
                "axiom-dependency": "GateFixture.hiddenAxiom" in
                    records.get("GateFixture.usesAxiom", {}).get("axioms", []),
                "generated-recursor": records.get("GateFixture.Generated.rec", {}).get("kind") == "recursor",
                "macro-theorem": any("macroHidden" in n and "sorryAx" in r["axioms"]
                                     for n, r in records.items()),
            }
        checks = {"local-" + n: ok for n, ok in fixture_checks(local_recs).items()}
        checks.update({"imported-" + n: ok for n, ok in fixture_checks(recs).items()})
        fail, _ = check_inventory(recs, {"GateFixture.clean": []},
                                  {"whitelist": STANDARD_AXIOMS, "debt_axioms": set()}, "core")
        checks["real-rejected"] = bool(fail)
        for n, ok in checks.items():
            print(f"{'PASS' if ok else 'FAIL'} {n}")
        passed = sum(checks.values())
        print(f"G1-8/02b real Lean controls: {passed}/{len(checks)}")
        return 0 if passed == len(checks) else 1
    except Exception as e:
        print(f"FAIL ENV: {e}")
        return 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        sys.exit(self_test())
    if sys.argv[1:] == ["--env-test"]:
        sys.exit(environment_test())
    sys.exit(main())
