"""Private entry from the restricted controller, never a general CAD importer."""
import sys
import time
from pathlib import Path

if sys.flags.optimize:
    raise RuntimeError('assertions required')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from geo_core.basis import (ROOT, ENV, CONF, runtime, pins, sources, loaded,
                            os, json, sha, save)

runtime()
tag, task, *refs = sys.argv[1:]
out = ROOT / 'G1-session5' / tag
assert out.resolve() == Path.cwd() and Path(sys.executable) == ENV / 'Scripts/python.exe'
assert Path(sys.prefix) == ENV
pre = json.loads((out / 'pre.json').read_bytes())
assert pre['confirmed_before_resume'] and str(os.getpid()) in pre['worker_processes']
assert pre['task'] == task and pre['inputs'] == refs and pre['sources'] == sources()
assert pre['policy'] == CONF


def audit(event, args):
    if event in ('subprocess.Popen', 'os.system', 'socket.connect'):
        raise PermissionError(event)
    if event == 'open' and isinstance(args[0], (str, bytes)) and args[2] & (
            os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND):
        if Path(os.fsdecode(args[0])).resolve().parent != out:
            raise PermissionError('outside run directory')


def previous(ref, expected_task):
    path = out.parent / ref
    receipt = json.loads((path / (ref + '.resources.json')).read_bytes())
    assert receipt['task'] == expected_task and receipt['status'] == 'PASS'
    assert receipt['worker_verdict'] == 'PASS' and receipt['policy'] == CONF
    for name, digest in receipt['outputs'].items():
        assert sha(path / name) == digest
    return path


sys.addaudithook(audit)
allowed = pins()
start = loaded(allowed)
print(task, tag, 'baseline pins matched', len(allowed))
if task == 'R':
    from geo_tests.reference import run
    loaded(allowed)
    result = run(out)
elif task == 'controls':
    from geo_tests.controls import run
    loaded(allowed)
    result = run(out, previous(refs[0], 'R'))
elif task == 'compare':
    from geo_tests.repeat import run
    loaded(allowed)
    result = run(out, previous(refs[0], 'import1'), previous(refs[1], 'import2'))
else:
    from geo_core.cad_adapter import export, read_step
    import OCP
    assert OCP.__version__ == '7.8.1.1'
    loaded(allowed)
    if task == 'export':
        result = export(out, previous(refs[0], 'R'))
    else:
        result = read_step(out, previous(refs[0], 'export'), task == 'import2')
result.update(sources=sources(), native_start=start, native_final=loaded(allowed),
              task=task, pid=os.getpid(), cpu_s=time.process_time())
print(result['status'], save(out / 'result.json', result))
