import json, os, pathlib, sys, sysconfig, platform, hashlib, base64, subprocess, re, urllib.request, shutil, importlib.metadata as md
from pathlib import Path

def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def dump(p,x):Path(p).write_text(json.dumps(x,ensure_ascii=True,sort_keys=True,indent=2)+'\n')
def call(args):
    p=subprocess.run(args,text=True,capture_output=True,timeout=30);return {'argv':args,'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr}
paths=Path('loaded_isolated_paths.txt').read_text().splitlines()
# Inspect actual ELF dynamic dependencies (no execution of CAD operations).
elf=call(['readelf','-h','-d',*paths]);Path('readelf.stdout').write_text(elf['stdout']);Path('readelf.stderr').write_text(elf['stderr'])
blocks=re.split(r'^File: (.*)\n',elf['stdout'],flags=re.M); elfmap={}
for k,s in zip(blocks[1::2],blocks[2::2]):
    elfmap[k.strip()]={'needed':re.findall(r'\(NEEDED\).*?\[(.*?)\]',s),'soname':next(iter(re.findall(r'\(SONAME\).*?\[(.*?)\]',s)),None),'machine':next(iter(re.findall(r'^\s*Machine:\s*(.+)$',s,re.M)),None),'class':next(iter(re.findall(r'^\s*Class:\s*(.+)$',s,re.M)),None)}
provided={os.path.basename(p) for p in paths}|{e['soname'] for e in elfmap.values() if e['soname']}; needed={n for e in elfmap.values() for n in e['needed']}; unresolved=sorted(needed-provided)
files=[{'path':p,'sha256':sha(p),'size':Path(p).stat().st_size,**elfmap.get(p,{})} for p in paths]
# Query the OS package database for observed system libraries and Python runtime.
system_paths=[p for p in paths if p.startswith('/usr/')]+['/usr/bin/python3.13','/usr/lib/python3.13/os.py']
own=call(['dpkg-query','-S',*system_paths]);Path('dpkg_owners.stdout').write_text(own['stdout']);Path('dpkg_owners.stderr').write_text(own['stderr'])
owners={}
for l in own['stdout'].splitlines():
    if ': ' in l:
        pkg,p=l.rsplit(': ',1);owners[p]=pkg.split(', ')
package_names=sorted({pkg for ps in owners.values() for pkg in ps}|{'python3.13','python3.13-minimal','libpython3.13-stdlib','libpython3.13-minimal'})
versions=call(['dpkg-query','-W','-f=${binary:Package}\t${Version}\n',*package_names]);Path('dpkg_versions.stdout').write_text(versions['stdout']);Path('dpkg_versions.stderr').write_text(versions['stderr'])
oslicenses=[]
for pkg in package_names:
    p=Path('/usr/share/doc')/pkg.split(':')[0]/'copyright';oslicenses.append({'package':pkg,'path':str(p),'sha256':sha(p) if p.is_file() else None})
# Specific installed RECORD mismatch, independently verify bytes and expected digest.
d=md.distribution('matplotlib'); f=next(f for f in d.files if str(f)=='matplotlib/__init__.py'); p=Path(d.locate_file(f)); mismatch={'path':str(f),'expected_record_sha256':base64.urlsafe_b64decode(f.hash.value+'='*(-len(f.hash.value)%4)).hex(),'actual_sha256':sha(p),'expected_size':f.size,'actual_size':p.stat().st_size}
# Native-wheel SBOM, if present. It is evidence about declarations, not a license grant.
ocp=md.distribution('cadquery-ocp'); sboms=[]
for f in ocp.files:
    if 'sboms/' in str(f):
        p=Path(ocp.locate_file(f)); o=json.loads(p.read_text()); cs=o.get('components',[]);sboms.append({'path':str(f),'sha256':sha(p),'components':[{'name':c.get('name'),'version':c.get('version'),'licenses':c.get('licenses')} for c in cs]})
# Offline artifact availability: bounded, named locations, no installation.
locations=['/mnt/data/wheelhouse','/opt/wheelhouse','/wheelhouse','/wheels','/opt/pyvenv/wheelhouse','/usr/share/python-wheels','/var/cache/apt/archives','/home/oai/.cache/pip','/root/.cache/pip']
cache={}
for s in locations:
    p=Path(s); cache[s]={'exists':p.is_dir(),'top_level_wheels':[{'name':f.name,'sha256':sha(f),'size':f.stat().st_size} for f in sorted(p.glob('*.whl'))] if p.is_dir() else []}
try:
    with urllib.request.urlopen('https://pypi.org/pypi/cadquery-ocp/7.9.3.1.1/json',timeout=5) as r: network={'status':r.status}
except Exception as e:network={'error_type':type(e).__name__,'message':str(e)}
manifest={'scope':'isolated import runtime, not general G1 dynamic dependency closure','files':files,'elf_readelf_exit':elf['exit'],'elf_files_parsed':len(elfmap),'needed_names':len(needed),'unresolved_needed':unresolved,'os_owners_exit':own['exit'],'os_owners':owners,'unresolved_system_owners':[p for p in system_paths if p not in owners],'os_versions_exit':versions['exit'],'os_versions':versions['stdout'],'os_license_files':oslicenses,'matplotlib_record_mismatch':mismatch,'ocp_sboms':sboms,'artifact_search':cache,'public_pypi_probe':network,'frozen_runtime_artifact':None,'full_wheelhouse':None,'independent_restore':'NOT_RUN_NO_ARTIFACT','os_release':Path('/etc/os-release').read_text(),'venv_cfg':Path('/opt/pyvenv/pyvenv.cfg').read_text(),'sqlite_runtime':__import__('sqlite3').sqlite_version,'disk_free_bytes':shutil.disk_usage('/mnt/data').free,'cgroup_memory_max':Path('/sys/fs/cgroup/memory.max').read_text().strip(),'cpu_max':Path('/sys/fs/cgroup/cpu.max').read_text().strip()}
dump('native_freeze_manifest.json',manifest)
print(json.dumps({k:manifest[k] for k in ['elf_readelf_exit','elf_files_parsed','needed_names','unresolved_needed','os_owners_exit','unresolved_system_owners','os_versions_exit','matplotlib_record_mismatch','artifact_search','public_pypi_probe','frozen_runtime_artifact','full_wheelhouse','independent_restore','disk_free_bytes','cgroup_memory_max','cpu_max']},sort_keys=True)); print('isolated native files',len(files),'SBOM components',sum(len(x['components']) for x in sboms),'SBOM components with licenses',sum(bool(c['licenses']) for x in sboms for c in x['components']),'OS license files',len(oslicenses),'missing OS license files',sum(x['sha256'] is None for x in oslicenses),'manifest sha256',sha('native_freeze_manifest.json'))
