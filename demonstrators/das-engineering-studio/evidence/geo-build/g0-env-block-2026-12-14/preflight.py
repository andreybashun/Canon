"""G0 read-only availability probe. No CAD imports, installs or G1 execution."""
import hashlib
import importlib.metadata as md
import importlib.util
import json
import os
import platform
import resource
import shutil
import sqlite3
import sys
import sysconfig
import time
from pathlib import Path

PINS = {'python': '3.10.1', 'cadquery-ocp': '7.8.1.1', 'numpy': '1.26.4'}

def digest(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest() if s is not None else None

def package(name):
    try:
        d = md.distribution(name)
    except md.PackageNotFoundError:
        return {'version': None, 'status': 'NOT_INSTALLED'}
    meta = d.metadata
    license_text = meta.get('License-Expression') or meta.get('License')
    return {'version': d.version, 'metadata_license_first_line': license_text.splitlines()[0] if license_text else None,
            'license_metadata_sha256': digest(license_text),
            'record_text_sha256': digest(d.read_text('RECORD')),
            'wheel_metadata_sha256': digest(d.read_text('WHEEL')),
            'requires_dist': d.requires if name.startswith('cadquery-ocp') or name == 'vtk' else None}

def read(path):
    p = Path(path)
    return p.read_text().strip() if p.is_file() else None

def main():
    start = time.monotonic()
    pkgs = {n: package(n) for n in ('cadquery-ocp', 'cadquery-ocp-proxy', 'numpy', 'vtk')}
    actual = {'python': platform.python_version(), **{k: pkgs[k]['version'] for k in ('cadquery-ocp', 'numpy')}}
    paths = ['/mnt/data/wheelhouse', '/opt/wheelhouse', '/wheelhouse', '/wheels']
    out = {'scope': 'availability metadata only; not a Codex worker; no G1',
           'expected': PINS, 'actual': actual,
           'mismatches': [k for k in PINS if PINS[k] != actual[k]],
           'platform': platform.system() + ' ' + platform.machine(),
           'abi': sysconfig.get_config_var('SOABI'), 'sqlite': sqlite3.sqlite_version,
           'python3.10_on_path': shutil.which('python3.10') is not None,
           'ocp_spec_present_not_imported': importlib.util.find_spec('OCP') is not None,
           'packages': pkgs, 'wheelhouse_paths_exist': {p: Path(p).is_dir() for p in paths},
           'wheel_artifact_hashes': None, 'occt_runtime_version': None,
           'full_transitive_lock': None,
           'resources': {'logical_cpus': os.cpu_count(), 'cgroup_cpu_max': read('/sys/fs/cgroup/cpu.max'),
                         'cgroup_memory_max_bytes': read('/sys/fs/cgroup/memory.max'),
                         'disk_free_bytes': shutil.disk_usage('/mnt/data').free,
                         'self_peak_rss_KiB': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                         'wall_seconds_before_emit': round(time.monotonic()-start, 6),
                         'child_processes_started': 0, 'structural_nodes_created': 0},
           'status': 'BLOCKED_ENVIRONMENT'}
    print(json.dumps(out, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()
