"""G1 only. Windows x64 launch mechanics derived from local G0 guard13."""
import sys, time
stamp=time.monotonic()
if sys.flags.optimize: raise RuntimeError("assertions required")
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from geo_core.basis import (ROOT as R, STUDIO, ENV, CONF, runtime, pins, loaded,
                            sources, sha, save, os, c, json)
import shutil
import subprocess,traceback,struct
from ctypes import wintypes as wt
k=c.WinDLL('kernel32',use_last_error=True)
M=1<<20
H=c.c_void_p
def ok(x):
 if not x:raise c.WinError(c.get_last_error())
 return x
def ws(h,cap):
 ok(k.SetProcessWorkingSetSizeEx(h,c.c_size_t(256*1024),c.c_size_t(cap*M),4))
 lo,hi,flags=c.c_size_t(),c.c_size_t(),wt.DWORD()
 ok(k.GetProcessWorkingSetSizeEx(h,c.byref(lo),c.byref(hi),c.byref(flags)))
 assert hi.value<=cap*M and flags.value&4,(hi.value,flags.value)
 return [hi.value,flags.value]
def peak(h):
 a=c.create_string_buffer(80)
 ok(k.K32GetProcessMemoryInfo(h,a,80))
 return struct.unpack_from('<Q',a,8)[0]
runtime()
assert Path(sys.executable)==Path('C:/Python310/python.exe')
tag,task,*params=sys.argv[1:]
assert tag.isascii() and tag.replace('-','').isalnum()
assert task in ('R','export','import1','import2','compare','controls')
assert all(s.isascii() and s.replace('-','').isalnum() for s in params)
E=R/'G1-session5'/tag
E.mkdir(parents=True,exist_ok=False)
S=E/'temp'
S.mkdir()
def size(p):
 return sum(x.stat().st_size for x in p.rglob('*') if x.is_file())
def info():
 a=(c.c_ulonglong*8)()
 a[0]=64
 ok(k.GlobalMemoryStatusEx(c.byref(a)))
 return dict(available_ram=a[2],total_ram=a[1],free_F=shutil.disk_usage(R).free,
             windows=str(sys.getwindowsversion()),timestamp=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
def io(h):
 a=(c.c_ulonglong*6)();ok(k.GetProcessIoCounters(h,c.byref(a)));return list(a)
def acct(j):
 a=c.create_string_buffer(96)
 ok(k.QueryInformationJobObject(j,8,a,96,None))
 return dict(total=struct.unpack_from('<I',a,36)[0],active=struct.unpack_from('<I',a,40)[0],terminated_by_limit=struct.unpack_from('<I',a,44)[0],io=list(struct.unpack_from('<6Q',a,48)))

exe=ENV/'Scripts/python.exe'
args=[sys.executable,'-I','-B','-u',str(STUDIO/'geo_core/worker.py'),tag,task,*params]
environ={n:v for n,v in os.environ.items() if n.upper() in ('SYSTEMROOT','WINDIR','COMSPEC','SYSTEMDRIVE','PATHEXT','OS','PROCESSOR_ARCHITECTURE','NUMBER_OF_PROCESSORS','USERPROFILE','LOCALAPPDATA','APPDATA','PROGRAMDATA','PROGRAMFILES','PROGRAMFILES(X86)','ALLUSERSPROFILE','PUBLIC')}
environ.update(PATH=str(exe.parent)+r';C:\Python310;C:\Windows\System32;C:\Windows',TEMP=str(S),TMP=str(S),TMPDIR=str(S),PIP_CONFIG_FILE=os.devnull,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
environ['__PYVENV_LAUNCHER__']=str(exe)
rec=dict(stage=tag,guard_version='G1.1',task=task,inputs=params,host=info(),sources=sources(),policy=CONF,nodes=0,worker_processes={},status='BLOCKED',scratch_before=size(S),scratch_limit=2**31,wall_cutoff_s=570,job_commit_limit=864*M,active_limit=1)
log=E/(tag+'.log')
receipt=E/(tag+'.resources.json')
assert not log.exists() and not receipt.exists()
job=None
try:
 rec['supervisor_ws']=ws(H(-1),96)
 assert rec['host']['available_ram']>1024*M and rec['host']['free_F']>2048*M
 allowed=pins()
 rec['pinned_modules']=len(allowed)
 rec['controller_modules']=loaded(allowed)
 rec['scratch_basis']='G1/R0 fixed solids and queries, no mesh or BUILD, 256 MiB stop, 2 GiB ceiling'
 assert size(E.parent)<512*M
 assert rec['scratch_before']==0 and not list(S.iterdir())
 k.FindFirstChangeNotificationW.restype=H
 watch=H(k.FindFirstChangeNotificationW(str(S),True,0x1|0x2|0x8|0x10|0x40))
 assert watch.value not in (None,H(-1).value)
 rec['limits_actual']={}
 k.CreateJobObjectW.restype=H
 job=H(ok(k.CreateJobObjectW(None,None)))
 j=c.create_string_buffer(144)
 struct.pack_into('<I',j,16,0x2000|0x200|0x8)
 struct.pack_into('<I',j,40,rec['active_limit'])
 struct.pack_into('<Q',j,120,864*M)
 ok(k.SetInformationJobObject(job,9,j,144))
 ok(k.QueryInformationJobObject(job,9,j,144,None))
 assert struct.unpack_from('<I',j,16)[0]&0x2208==0x2208 and struct.unpack_from('<I',j,40)[0]==rec['active_limit'] and struct.unpack_from('<Q',j,120)[0]==864*M
 rec['limits_actual']=dict(flags=struct.unpack_from('<I',j,16)[0],active=struct.unpack_from('<I',j,40)[0],commit=struct.unpack_from('<Q',j,120)[0])
 assert not rec['limits_actual']['flags'] & (0x800|0x1000)
 # Use one suspended CPython worker. No descendant processes permitted.
 import _winapi,msvcrt
 rec['virtual_launcher']=environ.get('__PYVENV_LAUNCHER__')
 with log.open('xb') as out,open(os.devnull,'rb') as inp:
  si=subprocess.STARTUPINFO()
  si.dwFlags=0x100
  si.hStdOutput=si.hStdError=msvcrt.get_osfhandle(out.fileno())
  si.hStdInput=msvcrt.get_osfhandle(inp.fileno())
  si.lpAttributeList={'handle_list':[si.hStdOutput,si.hStdInput]}
  for h in si.lpAttributeList['handle_list']:os.set_handle_inheritable(h,True)
  # Windows STARTUPINFOEXW x64: allow exactly stdio handles and prevent children at creation.
  attrsize=c.c_size_t()
  k.InitializeProcThreadAttributeList(None,2,0,c.byref(attrsize))
  attr=c.create_string_buffer(attrsize.value)
  ok(k.InitializeProcThreadAttributeList(attr,2,0,c.byref(attrsize)))
  handles=(H*2)(si.hStdOutput,si.hStdInput)
  policy=wt.DWORD(1)
  ok(k.UpdateProcThreadAttribute(attr,0,0x20002,c.byref(handles),c.sizeof(handles),None,None))
  ok(k.UpdateProcThreadAttribute(attr,0,0x2000E,c.byref(policy),4,None,None))
  startup=c.create_string_buffer(112);pi=c.create_string_buffer(24)
  struct.pack_into('<I',startup,0,112);struct.pack_into('<I',startup,60,0x100)
  struct.pack_into('<QQQQ',startup,80,si.hStdInput,si.hStdOutput,si.hStdError,c.addressof(attr))
  command=c.create_unicode_buffer(subprocess.list2cmdline(args))
  envbuf=c.create_unicode_buffer('\0'.join(n+'='+v for n,v in sorted(environ.items(),key=lambda t:t[0].upper()))+'\0\0')
  ok(k.CreateProcessW(args[0],command,None,None,1,0x4|0x8|0x400|0x80000,envbuf,str(E),startup,pi))
  k.DeleteProcThreadAttributeList(attr)
  hp,ht,pid,tid=struct.unpack_from('<QQII',pi)
  rec['process_creation_child_policy']='PROCESS_CREATION_CHILD_PROCESS_RESTRICTED'
  ph=H(hp)
  try:
   ok(k.AssignProcessToJobObject(job,ph))
   assigned=wt.BOOL()
   ok(k.IsProcessInJob(ph,job,c.byref(assigned)))
   assert assigned.value
   rec['worker_processes'][pid]=dict(ws=ws(ph,768),in_job=True)
   rec['job_before_resume']=acct(job)
   assert rec['job_before_resume']['active']==1 and rec['job_before_resume']['total']==1
   assert time.monotonic()-stamp < 540
   rec['confirmed_before_resume']=True
   save(E/'pre.json',rec)
   print(tag,'R0 confirmed before resume',task,flush=True)
   assert k.ResumeThread(H(ht))==1
   while k.WaitForSingleObject(ph,50)==258:
    if time.monotonic()-stamp>570:raise TimeoutError(tag)
    if size(E)>256*M or io(ph)[4]>256*M:raise RuntimeError('scratch stop')
   assert k.WaitForSingleObject(ph,0)==0
   rc=_winapi.GetExitCodeProcess(hp)
   rec['worker_processes'][pid].update(peak_rss=peak(ph),exit=rc)
   rec['exit']=rc
   rec['worker_io']=io(ph)
   rec['job_final']=acct(job)
   assert rec['job_final']['total']==1 and rec['job_final']['active']==0 and rec['job_final']['terminated_by_limit']==0
   rec['scratch_events']=k.WaitForSingleObject(watch,0)
   assert rec['scratch_events'] in (0,258)
   ok(k.FindCloseChangeNotification(watch))
   ok(k.QueryInformationJobObject(job,9,j,144,None))
   rec['peak_job_commit']=struct.unpack_from('<Q',j,136)[0]
   assert rc==0,rc
   assert rec['scratch_events']==258 and size(E)<256*M
   result=json.loads((E/'result.json').read_bytes())
   assert rec['sources']==sources()==result['sources']
   rec['outputs']={x.name:sha(x) for x in E.iterdir() if x.is_file()}
   rec['worker_verdict']=result['status']
   rec['status']='PASS'
  finally:
   if k.WaitForSingleObject(ph,0)!=0:k.TerminateProcess(ph,1)
   _winapi.CloseHandle(ht);_winapi.CloseHandle(hp)
except BaseException:
 rec['error']=traceback.format_exc()
 if job:k.TerminateJobObject(job,1)
finally:
 if job:k.CloseHandle(job)
 rec['elapsed_s']=round(time.monotonic()-stamp,3)
 rec['supervisor_peak_rss']=peak(H(-1))
 rec['peak_rss_upper']=rec['supervisor_peak_rss']+sum(v.get('peak_rss',v['ws'][0]) for v in rec['worker_processes'].values())
 rec['scratch_after']=size(S)
 rec['files_before_receipt']=size(E)
 rec['session_bytes_before_receipt']=size(E.parent)
 if rec['scratch_after'] or rec['elapsed_s']>=600 or rec['peak_rss_upper']>1024*M:rec['status']='BLOCKED'
 rec['controller_io']=io(H(-1))
 if 'job_final' in rec:
  rec['transfer_conservative_bytes']=sum(max(rec['job_final']['io'][i],rec['worker_io'][i])+rec['controller_io'][i] for i in (4,5))+4*M
  if rec['transfer_conservative_bytes']>=2**31 or size(E.parent)>1024*M:rec['status']='BLOCKED'
 save(receipt,rec)
 print(tag,rec['status'],rec['elapsed_s'],'s, peak RSS upper',rec['peak_rss_upper'],'scratch',rec['scratch_after'])
 if log.exists():print(log.read_bytes()[-1550:].decode('utf8','replace').encode('ascii','backslashreplace').decode())
 if 'error' in rec:print(rec['error'])
sys.exit(0 if rec['status']=='PASS' else 1)
