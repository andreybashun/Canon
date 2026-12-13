import base64, hashlib, importlib.metadata as md, json, os, pathlib, sys, sysconfig, platform, stat
from packaging.requirements import Requirement
from packaging.utils import canonicalize_name
from pathlib import Path

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def dump(name,obj):Path(name).write_text(json.dumps(obj,ensure_ascii=True,sort_keys=True,indent=2)+'\n')
roots=['cadquery-ocp','numpy','vtk','packaging']; pending=roots.copy(); packages={}; all_files={}; problems=[]
while pending:
    n=canonicalize_name(pending.pop())
    if n in packages:continue
    d=md.distribution(n); reqs=[Requirement(x) for x in d.requires or []]; active=[r for r in reqs if r.marker is None or r.marker.evaluate({'extra':''})]; pending.extend(r.name for r in active)
    violated=[str(r) for r in active if not r.specifier.contains(md.version(r.name),prereleases=True)]
    meta=d.metadata; files=[]; missing=[]; mismatch=[]; no_record_hash=[]; license_files=[]
    for f in sorted(d.files or [],key=str):
        p=Path(d.locate_file(f)); entry={'path':str(f)}
        if not p.is_file():missing.append(str(f));entry['status']='MISSING';files.append(entry);continue
        h=sha(p); size=p.stat().st_size; entry.update(sha256=h,size=size)
        if f.hash is None: no_record_hash.append(str(f));entry['record_status']='NO_HASH'
        else:
            hh=h if f.hash.mode=='sha256' else hashlib.file_digest(p.open('rb'),f.hash.mode).hexdigest()
            expected=base64.urlsafe_b64decode(f.hash.value+'='*(-len(f.hash.value)%4)).hex()
            entry['record_status']='MATCH' if hh==expected and (f.size is None or f.size==size) else 'MISMATCH'
            if entry['record_status']=='MISMATCH':mismatch.append(str(f))
        files.append(entry); all_files[str(p.resolve())]=h
        if any(k in p.name.lower() for k in ('license','licence','copying','copyright','notice')) and ('.dist-info' in str(f) or 'licenses/' in str(f)):
            license_files.append({'path':str(f),'sha256':h,'size':size})
    raw=json.dumps(files,sort_keys=True,separators=(',',':')).encode(); key=hashlib.sha256(raw).hexdigest()
    packages[n]={'name':meta['Name'],'version':d.version,'requires_dist':[str(r) for r in reqs],'active_requirements':[str(r) for r in active],'violated_requirements':violated,'license_expression':meta.get('License-Expression'),'license':(meta.get('License') or '').splitlines()[:3],'license_classifiers':[x for x in meta.get_all('Classifier',[]) if x.startswith('License ::')],'license_file_metadata':meta.get_all('License-File',[]),'license_files':license_files,'wheel_metadata':d.read_text('WHEEL'),'files':files,'file_manifest_digest':key,'file_count':len(files),'bytes':sum(x.get('size',0) for x in files),'missing':missing,'record_mismatches':mismatch,'no_record_hash':no_record_hash}
    if missing or mismatch or violated:problems.append(n)
# Installed bytes used by the probe, including non-wheel shared libraries and CPython.
loaded=[]
for s in Path('loaded_paths.txt').read_text().splitlines():
    p=Path(s); h=sha(p); loaded.append({'path':s,'size':p.stat().st_size,'sha256':h,'in_declared_package_records':str(p.resolve()) in all_files})
# CPython standard library content incl. native extension modules; no copying binaries.
stdlib=Path(sysconfig.get_path('stdlib')); std=[]
for p in sorted(stdlib.rglob('*')):
    if p.is_file() and 'site-packages' not in p.parts and 'dist-packages' not in p.parts:
        std.append({'path':str(p.relative_to(stdlib)),'size':p.stat().st_size,'sha256':sha(p),'symlink':os.readlink(p) if p.is_symlink() else None})
dump('installed_files.json',{'scope':'installed RECORD-listed files; not a reinstall artifact','packages':packages,'loaded_native_files':loaded,'stdlib_path':str(stdlib),'stdlib_files':std,'python_executable':{'path':sys.executable,'sha256':sha(Path(sys.executable))},'problems':problems})
summary={'declared_roots':roots,'closure_size':len(packages),'packages':{n:{k:p[k] for k in ['version','file_count','bytes','file_manifest_digest','active_requirements','violated_requirements','license_expression','license','license_classifiers','license_files','missing','record_mismatches','no_record_hash']} for n,p in sorted(packages.items())},'files':sum(p['file_count'] for p in packages.values()),'installed_bytes':sum(p['bytes'] for p in packages.values()),'problems':problems,'loaded_native_files':len(loaded),'loaded_native_bytes':sum(x['size'] for x in loaded),'loaded_not_in_declared_record':[x for x in loaded if not x['in_declared_package_records']],'stdlib_files':len(std),'stdlib_bytes':sum(x['size'] for x in std),'full_manifest_sha256':sha(Path('installed_files.json')),'python_executable_sha256':sha(Path(sys.executable))}
dump('integrity_summary.json',summary)
print(json.dumps({k:v for k,v in summary.items() if k not in ('packages','loaded_not_in_declared_record')},sort_keys=True));print('Package counts:')
for n,p in sorted(packages.items()):print(n,p['version'],p['file_count'],p['bytes'],len(p['missing']),len(p['record_mismatches']),len(p['no_record_hash']),len(p['license_files']),p['file_manifest_digest'])
print('Loaded non-declared native files:',len(summary['loaded_not_in_declared_record']))
