#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""N-GATE-CI v2.1.1: аксиомный гейт канона (G1-8, контроль идентичности профиля).

v2.1.1: UTF-16 BOM, относительные составные имена Canon (Reach.trans), дополнительные контроли.
v2.1: полное регистрозависимое имя Canon.*, конфликт профилей — отказ;
      --self-test запускает синтетические положительные и отрицательные контроли.
      Связь лога с текущей сборкой проверяется отдельной атакой.

Изменения против v1:
  * лог: любая строка `error` валит гейт (Lean печатает #print axioms и после ошибок);
  * профиль: каждая теорема ядра, найденная сканом, обязана иметь #print axioms
    (скрытых теорем нет), плюс теоремы из конфига;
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
from datetime import datetime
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


def scan_sources(scan_dir, cfg, mode):
    """Скан кода. Возвращает (просмотрено, failures, tagged, declared_theorems, debt_decls)."""
    failures, tagged, theorems, debt_decls = [], [], [], []
    files = sorted(Path(scan_dir).rglob("*.lean"))
    for f in files:
        try:
            lines = split_code_comments(read_text_robust(f))
        except OSError as e:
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


def main():
    ap = argparse.ArgumentParser(description="N-GATE-CI v2.1.1 аксиомный гейт")
    ap.add_argument("--config", required=True)
    ap.add_argument("--log", required=True, help="лог `lake build` всей библиотеки")
    ap.add_argument("--scan", required=True)
    ap.add_argument("--mode", choices=["core", "work"], default="core")
    ap.add_argument("--report", default="gate_report.md")
    args = ap.parse_args()

    ts = datetime.now().strftime("%Y-%m-%dT%H:%M:%S")
    failures, debts = [], []

    try:
        cfg = load_config(args.config)
    except Exception as e:
        print(f"# ГЕЙТ УПАЛ\n- CONFIG: не читается конфиг: {e}")
        sys.exit(1)

    log_text = ""
    try:
        log_text = read_text_robust(args.log)
    except OSError as e:
        failures.append(f"LOG: не читается лог: {e}")
    for e in log_errors(log_text):
        failures.append(f"BUILD: ошибка в логе — строка {e}")
    try:
        profile = parse_profile(log_text)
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
        viewed, scan_fail, tagged, discovered, debt_decls = scan_sources(scan_dir, cfg, args.mode)
        failures.extend(scan_fail)
        if viewed == 0:
            failures.append("SCAN: в каталоге нет ни одного .lean файла")

    # --- профиль: все теоремы (конфиг + найденные сканом) ---
    required = list(dict.fromkeys(list(cfg["theorems"]) + [n for n, _, _ in discovered]))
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

    ok = not failures
    rep = [f"# N-GATE-CI v2.1.1 отчёт — {ts}", "", f"Режим: **{args.mode}**", "",
           "## Аксиомный профиль", ""]
    rep += profile_lines or ["_профиль пуст_"]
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
    sys.exit(0 if ok else 1)


def self_test():
    """G1-8: проверяет реальный CLI gate на искусственных входах, не меняя репозиторий."""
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
            p = subprocess.run([sys.executable, str(Path(__file__).resolve()),
                                "--config", str(cfg), "--log", str(lp), "--scan", str(src),
                                "--mode", "core", "--report", str(rp)],
                               capture_output=True, encoding="utf-8", errors="replace",
                               env={**os.environ, "PYTHONIOENCODING": "utf-8"})
            report = rp.read_text(encoding="utf-8") if rp.exists() else ""
            ok = p.returncode == expected and marker in report
            print(f"{'PASS' if ok else 'FAIL'} {name}: expected={expected}, actual={p.returncode}")
            if not ok:
                failed.append(name)
                print(p.stdout, p.stderr, report)
    print(f"G1-8 gate controls: {len(cases) - len(failed)}/{len(cases)}")
    return 1 if failed else 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        sys.exit(self_test())
    main()
