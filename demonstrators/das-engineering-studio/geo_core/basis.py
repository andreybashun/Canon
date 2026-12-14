"""Same-host acceptance pins. No writes to the qualified installation."""
import ctypes as c
import hashlib
import json
import os
import sys
from pathlib import Path

ROOT = Path('F:/Canon-GEO-BUILD')
STUDIO = Path(__file__).resolve().parents[1]
POLICY = STUDIO / 'manifests/g1-r0.json'
CONF = json.loads(POLICY.read_bytes())
ENV = ROOT / 'venv'
M = 1 << 20


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(512 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def sources():
    files = [POLICY]
    for name in ('geo_core', 'geo_tests'):
        files.extend((STUDIO / name).rglob('*.py'))
    return {p.relative_to(STUDIO).as_posix(): sha(p) for p in sorted(files)}


def pins():
    for name, expected in CONF['pins'].items():
        assert sha(ROOT / name) == expected, name
    before = json.loads((ROOT / 'evidence/venv-modules.json').read_bytes())
    modules = {(ENV / key).resolve(): row['sha256'] for key, row in before.items()}
    host = json.loads((ROOT / 'delta-01-cebc11f8/host-v1.json').read_bytes())
    assert len(modules) == 173 and len(host['components']) == 53
    for name, row in host['components'].items():
        assert row['signature'] == 'Valid' and sha(name) == row['hash'], Path(name).name
        if row['origin'] not in ('installer', 'redirector'):
            assert modules[Path(name)] == row['hash']
    for path, digest in modules.items():
        assert sha(path) == digest, path.name
    return modules


def loaded(allowed):
    dll = c.windll.kernel32
    arr = (c.c_void_p * 1024)()
    n = c.c_ulong()
    assert dll.K32EnumProcessModules(c.c_void_p(-1), arr, c.sizeof(arr), c.byref(n))
    assert 0 < n.value < c.sizeof(arr)
    found = []
    for addr in arr[:n.value // 8]:
        buf = c.create_unicode_buffer(32768)
        assert dll.GetModuleFileNameW(c.c_void_p(addr), buf, len(buf))
        p = Path(buf.value).resolve()
        if p not in allowed:
            raise RuntimeError('unqualified native dependency: ' + p.name)
        found.append(allowed[p])
    return sorted(found)


def runtime():
    assert sys.flags.isolated and not sys.flags.optimize and sys.dont_write_bytecode
    assert sys.version_info[:3] == (3, 10, 1) and c.sizeof(c.c_void_p) == 8
    assert Path(sys.base_prefix) == Path('C:/Python310')
    assert not c.windll.shell32.IsUserAnAdmin()


def save(path, obj):
    data = json.dumps(obj, sort_keys=True, ensure_ascii=True, allow_nan=False,
                      separators=(',', ':')).encode('ascii')
    if len(data) > 4 * M:
        raise ValueError('receipt bound')
    with path.open('xb') as out:
        out.write(data)
    return hashlib.sha256(data).hexdigest()
