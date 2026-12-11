"""Pinned local formal session for Canon/SS. Python >=3.10, Windows supported.
Never pushes or edits the user's existing repositories. Results are candidates only.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import traceback
import zipfile

TOOLCHAIN = "00f848359b1cdaf7c12cd6b7acc5b4364752e154"
CORE = "11866cac0ab3a1eb07ed7e95625176d9021f3848"
C0 = "c4a84a4c35c1f1d84aca34c9e9afffeb582b6b78"
SS_MANIFEST = "ce431af60bc006be5c09df752f9d9e8b83ed9a50"
SS_ROOT = "lean_formalization/"
SS_COMMON = {SS_ROOT+"lean-toolchain":TOOLCHAIN,
             SS_ROOT+"lake-manifest.json":SS_MANIFEST}
CORE_NAMES = ["error_recursion_aux","affine_loop_exact","certified_two_point",
              "certified_two_point_seg","certified_iterate_bound","upper_cap_sound"]
C0_NAMES = ["c0_ref_domain","c0_slice_domain","c0_certificate","c0_exact",
            "c0_bad_k_valid","c0_bad_denominator","c0_false_rejection"]
PHASES = {
    "ss04": {
        "url":"https://github.com/andreybashun/SoundSlices.git",
        "ref":"faa27db3f462bdb8ed7b00460893d096b8cd3c62",
        "package":"lean_formalization",
        "pins":{**SS_COMMON, "SoundSlices.lean":CORE,
                SS_ROOT+"SoundSlices.lean":CORE, SS_ROOT+"C0.lean":C0,
                SS_ROOT+"lakefile.lean":"a953f2125578a8e0a4efbc498cce920a9a47b760",
                "python_validation/check_axioms.py":"52970519fd61c01bb40225e7a71199816e7c1848",
                "python_validation/control_c0.py":"d050ab01cdbd8ea8746c854307b698ccda3f543c",
                "python_validation/evtol_bounds.py":"5b71100e1d6c37c807b24743cb8b01476ee82489"},
        "profiles":["SoundSlices."+n for n in CORE_NAMES+C0_NAMES]},
    "ss05": {
        "url":"https://github.com/andreybashun/SoundSlices.git",
        "ref":"a965e8238c87a25b5899bac6f86358c81c4d10b2",
        "package":"lean_formalization",
        "pins":{**SS_COMMON, SS_ROOT+"SSAbstractPilot.lean":"a9687e2342d3ee1c5bbedafe57f1e5ac89ceb6ff"},
        "profiles":["SSAbstractPilot."+n for n in
                    ["transfer_down","transfer_up","sequential","parallel",
                     "least_mono","feedback_bracket","c0_exact","c1_lower",
                     "c1_ref","c1_upper","c1_order"]]},
    "canon-meta": {
        "url":"https://github.com/andreybashun/Canon.git",
        "ref":"58e2f71d5caa020d93bfd1bc456193e567fbd9e0",
        "package":".",
        "pins":{"lean-toolchain":TOOLCHAIN,
                "lake-manifest.json":"ecf645e82c137e9dd8b14b647f5ea688b260286a",
                "lakefile.toml":"7f38987108626484833c9ec7a8694e1c25eb8679",
                "Canon/Meta/FixedPoint.lean":"dc22c349fc4f98d14625142c9b8bfca1c061119b"},
        "profiles":["Canon.Meta."+n for n in
                    ["T_META_FIXED","T_META_LEAST","T_META_PARAM_MONO","T_META_KLEENE",
                     "T_META_ORDER_ENCLOSURE","T_META_APPROX_LE","T_META_BRACKET",
                     "T_META_BEKIC","T_META_ID_LFP"]]}
}
ALLOWED={"propext","Classical.choice","Quot.sound"}


class Blocked(Exception):
    pass


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def file_blob(path):
    return blob(path.read_bytes())


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def write_json(path, obj):
    path.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")


def profile_gate(paths, expected):
    found={}
    for path in paths:
        raw=path.read_text(encoding="utf-8",errors="replace")
        if "sorryAx" in raw or "declaration uses 'sorry'" in raw:
            raise Blocked("sorry in "+str(path))
        pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw)
        pairs += [(n,"") for n in re.findall(r"'([^']+)' does not depend on any axioms",raw)]
        for name,deps in pairs:
            profile=sorted(x.strip() for x in deps.split(",") if x.strip())
            if name in found and found[name]!=profile:
                raise Blocked("inconsistent profile "+name)
            found[name]=profile
    missing=set(expected)-set(found)
    extra=set(found)-set(expected)
    if missing or extra:
        raise Blocked("profile mismatch missing="+str(sorted(missing))+" extra="+str(sorted(extra)))
    for name,deps in found.items():
        if set(deps)-ALLOWED:
            raise Blocked("unapproved axioms "+name+": "+str(deps))
    return found


def repair_c0(source):
    # Candidate, not a machine-checked repair. Exact preimage only.
    if blob(source)!=C0:
        raise Blocked("C0 patch preimage mismatch")
    old=b"  unfold c0_slice c0_ref\n  constructor <;> linarith"
    new=("  have hp : (0 : ℝ) < 1 - (1 : ℝ) / 8 := by norm_num\n"
         "  unfold c0_slice c0_ref\n"
         "  constructor\n"
         "  · exact div_nonneg (by linarith) (le_of_lt hp)\n"
         "  · apply (div_le_iff₀ hp).2\n"
         "    norm_num <;> linarith").encode("utf-8")
    if source.count(old)!=1 or source.count(b"def c0_ref ")!=1 or source.count(b"def c0_slice ")!=1:
        raise Blocked("C0 patch anchors mismatch")
    return source.replace(b"def c0_ref ",b"noncomputable def c0_ref ",1).replace(
        b"def c0_slice ",b"noncomputable def c0_slice ",1).replace(old,new,1)


def known_c0_failure(path):
    # Only previously observed diagnostics; any new error requires owner review.
    s=path.read_text(encoding="utf-8",errors="replace")
    errors=[line for line in s.splitlines() if re.search(r":\s*error(?:\(|:)",line)]
    p=r"C0\.lean:(?:5|6):\d+:\s*error\(lean\.dependsOnNoncomputable\)"
    q=r"C0\.lean:16:\d+:\s*error:\s*linarith failed"
    return (bool(errors) and all(re.search(p+"|"+q,line) for line in errors)
            and all(re.search(r"C0\.lean:"+str(n)+r":\d+:\s*error",s) for n in (5,6,16)))


def stop_process(proc):
    if proc.poll() is not None:
        return
    try:
        if os.name=="nt":
            subprocess.run(["taskkill","/PID",str(proc.pid),"/T","/F"],
                           stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=15)
        else:
            os.killpg(proc.pid,signal.SIGKILL)
    except (OSError,subprocess.SubprocessError):
        pass
    if proc.poll() is None:
        proc.kill()
    try:
        proc.wait(timeout=15)
    except subprocess.TimeoutExpired:
        pass


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--phase",choices=PHASES,default="ss04")
    ap.add_argument("--root",type=Path,required=True,help="new scratch runs under this folder")
    ap.add_argument("--source",help="optional local Git repository containing pinned SHA, or authenticated Git URL")
    ap.add_argument("--minutes",type=int,default=180,help="execution budget for this phase; reserve owner review time separately")
    ap.add_argument("--try-c0-repair",action="store_true",help="only ss04: exact known C0 failure and exact source preimage")
    ap.add_argument("--skip-cache",action="store_true",help="skip lake exe cache get (may make build slow)")
    args=ap.parse_args()
    if sys.version_info<(3,10) or args.minutes<=0 or (args.try_c0_repair and args.phase!="ss04"):
        ap.error("Python >=3.10, positive budget; repair allowed only for ss04")
    cfg=PHASES[args.phase]
    root=args.root.expanduser().resolve()
    root.mkdir(parents=True,exist_ok=True)
    stamp=dt.datetime.now().strftime("%Y%m%dT%H%M%S_%f")
    run=root/(stamp+"_"+args.phase)
    run.mkdir()
    logs=run/"evidence"
    logs.mkdir()
    checkout=run/"checkout"
    pkg=checkout/cfg["package"]
    report={"phase":args.phase,"expected_head":cfg["ref"],"started_utc":utc(),
            "python":sys.version,"platform":sys.platform,"budget_minutes":args.minutes,
            "source":"local/override" if args.source else cfg["url"],
            "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "status":"IN_PROGRESS","commands":[],"pins":{},"profiles":{},
            "candidate_changes":[],"authorization":False}
    deadline=time.monotonic()+60*args.minutes

    def save():
        write_json(logs/"receipt.json",report)

    def cmd(label,argv,cwd,required=True):
        path=logs/(label+".log")
        remaining=deadline-time.monotonic()
        if remaining<=0:
            raise Blocked("TIME_BUDGET_EXHAUSTED before "+label)
        argv=[str(x) for x in argv]
        print("\n["+label+"] "+" ".join(argv),flush=True)
        started=time.monotonic()
        item={"label":label,"argv":argv,"cwd":str(cwd),"started_utc":utc(),"log":path.name}
        report["commands"].append(item)
        save()
        code=None
        try:
            with path.open("wb") as out:
                opts={"creationflags":subprocess.CREATE_NEW_PROCESS_GROUP} if os.name=="nt" else {"start_new_session":True}
                proc=subprocess.Popen(argv,cwd=str(cwd),stdout=out,stderr=subprocess.STDOUT,**opts)
                try:
                    code=proc.wait(timeout=max(0.1,remaining))
                except (subprocess.TimeoutExpired,KeyboardInterrupt):
                    stop_process(proc)
                    raise
        except subprocess.TimeoutExpired:
            item["timeout"]=True
            raise Blocked("TIME_BUDGET_EXHAUSTED at "+label)
        finally:
            item["exit_code"]=code
            item["wall_seconds"]=round(time.monotonic()-started,3)
            if path.exists():
                item["sha256"]=hashlib.sha256(path.read_bytes()).hexdigest()
            save()
        print("exit",code,"log:",path,flush=True)
        if required and code!=0:
            raise Blocked(label+" failed, exit "+str(code))
        return code,path

    def read_cmd(label,argv,cwd):
        _,p=cmd(label,argv,cwd)
        return p.read_text(encoding="utf-8",errors="replace").strip()

    def verify_pins(allow_patch=False):
        pins={}
        for rel,expected in cfg["pins"].items():
            p=checkout/rel
            actual=file_blob(p)
            ok=(actual==expected)
            if allow_patch and rel==SS_ROOT+"C0.lean":
                ok=(actual==report.get("repair_blob"))
            pins[rel]={"expected":expected,"actual":actual,"match":ok}
            if not ok:
                raise Blocked("working bytes differ from pin: "+rel)
        report["pins"]=pins
        save()

    def verify_dependencies(prefix):
        manifest=json.loads((pkg/"lake-manifest.json").read_text(encoding="utf-8"))
        versions={}
        for entry in manifest["packages"]:
            dep=pkg/manifest["packagesDir"]/entry["name"]
            if not dep.is_dir():
                raise Blocked("missing dependency "+entry["name"])
            rev=read_cmd(prefix+"_dep_"+entry["name"],["git","rev-parse","HEAD"],dep)
            versions[entry["name"]]={"expected":entry["rev"],"actual":rev}
            if rev!=entry["rev"]:
                raise Blocked("dependency revision mismatch "+entry["name"])
            status=read_cmd(prefix+"_dep_status_"+entry["name"],["git","status","--porcelain","--untracked-files=no"],dep)
            if status:
                raise Blocked("modified tracked dependency "+entry["name"])
        report["dependencies"]=versions
        save()

    def check_ss(prefix):
        cmd(prefix+"_build",["lake","build"],pkg)
        _,core=cmd(prefix+"_core",["lake","env","lean","SoundSlices.lean"],pkg)
        c0_exit,c0log=cmd(prefix+"_c0",["lake","env","lean","C0.lean"],pkg,False)
        gate_exit,_=cmd(prefix+"_repo_axiom_gate",[sys.executable,str(checkout/"python_validation/check_axioms.py"),str(core),str(c0log)],pkg,False)
        if c0_exit==0 and gate_exit==0:
            report["profiles"]=profile_gate([core,c0log],cfg["profiles"])
            save()
            return True,c0log
        return False,c0log

    try:
        for tool in ["git","lean","lake"]:
            if shutil.which(tool) is None:
                raise Blocked(tool+" not found on PATH; restore pinned toolchain, do not change theorem source")
        cmd("git_version",["git","--version"],run)
        cmd("clone",["git","clone","--no-checkout","--config","core.autocrlf=false",
                     args.source or cfg["url"],str(checkout)],run)
        cmd("checkout",["git","checkout","--detach",cfg["ref"]],checkout)
        actual=read_cmd("head",["git","rev-parse","HEAD"],checkout)
        report["actual_head"]=actual
        if actual!=cfg["ref"]:
            raise Blocked("HEAD mismatch")
        status=read_cmd("initial_status",["git","status","--porcelain","--untracked-files=no"],checkout)
        if status:
            raise Blocked("initial tracked checkout dirty")
        verify_pins()
        for label,argv in [("lean_version",["lean","--version"]),("lake_version",["lake","--version"])]:
            txt=read_cmd(label,argv,pkg)
            if "4.36.0" not in txt:
                raise Blocked("expected Lean 4.36.0: "+txt)
            report[label]=txt
        if not args.skip_cache:
            cmd("mathlib_cache",["lake","exe","cache","get"],pkg)
            verify_pins()
            verify_dependencies("after_cache")
        if args.phase=="ss04":
            if (checkout/"SoundSlices.lean").read_bytes()!=(pkg/"SoundSlices.lean").read_bytes():
                raise Blocked("root/nested sources differ")
            ok,c0log=check_ss("baseline")
            if not ok:
                if not args.try_c0_repair or not known_c0_failure(c0log):
                    raise Blocked("baseline F0 failed; known C0-only repair not authorized or not exact")
                verify_pins()
                target=pkg/"C0.lean"
                candidate=repair_c0(target.read_bytes())
                report["repair_blob"]=blob(candidate)
                report["candidate_changes"]=[SS_ROOT+"C0.lean"]
                (logs/"C0.candidate.lean").write_bytes(candidate)
                target.write_bytes(candidate)
                cmd("candidate_diff",["git","diff","--no-ext-diff","--binary","--","lean_formalization/C0.lean"],checkout)
                ok,_=check_ss("candidate")
                if not ok:
                    raise Blocked("candidate F0 failed; no automatic additional edits")
            for script in ["control_c0.py","evtol_bounds.py"]:
                cmd("rational_"+script,[sys.executable,str(checkout/"python_validation"/script)],checkout)
        else:
            # Isolated diagnostics, not a proof of integration or a new base acceptance.
            target="SSAbstractPilot.lean" if args.phase=="ss05" else "Canon/Meta/FixedPoint.lean"
            _,profile_log=cmd("isolated_module",["lake","env","lean",target],pkg)
            report["profiles"]=profile_gate([profile_log],cfg["profiles"])
        verify_pins(bool(report["candidate_changes"]))
        verify_dependencies("final")
        actual=read_cmd("final_head",["git","rev-parse","HEAD"],checkout)
        changed=read_cmd("final_changed",["git","diff","--name-only","HEAD","--"],checkout)
        final_status=read_cmd("final_status",["git","status","--porcelain","--untracked-files=no"],checkout)
        report["final_status"]=final_status
        if actual!=cfg["ref"] or sorted(changed.splitlines())!=sorted(report["candidate_changes"]):
            raise Blocked("unexpected changed tracked sources or final HEAD")
        report["status"]="CANDIDATE_PASS_LOCAL"
    except (Blocked,OSError,ValueError,KeyError,subprocess.SubprocessError) as e:
        report["status"]="BLOCKED"
        report["blocker"]=str(e)
        print("\nBLOCKED:",e,flush=True)
    except KeyboardInterrupt:
        report["status"]="BLOCKED_INTERRUPTED"
        report["blocker"]="owner interrupted"
    except Exception:
        report["status"]="BLOCKED_RUNNER"
        report["blocker"]=traceback.format_exc()
        print(report["blocker"],flush=True)
    finally:
        report["finished_utc"]=utc()
        report["evidence_sha256"]={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                   for p in logs.iterdir() if p.is_file() and p.name!="receipt.json"}
        save()
        archive=run/(args.phase+"_evidence.zip")
        with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED) as z:
            for p in sorted(logs.iterdir()):
                if p.is_file():
                    z.write(p,p.name)
        print("\n"+report["status"]+"\nRETURN: "+str(archive),flush=True)
    return 0 if report["status"]=="CANDIDATE_PASS_LOCAL" else 1


if __name__=="__main__":
    raise SystemExit(main())
