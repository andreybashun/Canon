import os, sys, subprocess, resource, time, json, signal
from pathlib import Path
# Conservative address-space limit + process-tree RSS sampling. No external worker.
CAP=1024**3; CHILD_AS=960*1024**2; WALL=600; SCRATCH=2*1024**3
root=Path(__file__).resolve().parent
label=sys.argv[1]; cmd=sys.argv[2:]
start=time.monotonic(); maxrss=0; count=0; reason=None; maxscratch=0

def limit():
    resource.setrlimit(resource.RLIMIT_AS,(CHILD_AS,CHILD_AS))
    resource.setrlimit(resource.RLIMIT_FSIZE,(SCRATCH,SCRATCH))

def proc_tree(pid, child_pid):
    pending=[pid,child_pid]; seen=set(); rss=0
    while pending:
        p=pending.pop()
        if p in seen: continue
        seen.add(p)
        try:
            lines=Path(f'/proc/{p}/status').read_text().splitlines()
            rss+=next((int(x.split()[1])*1024 for x in lines if x.startswith('VmRSS:')),0)
            for t in Path(f'/proc/{p}/task').iterdir():
                try: pending.extend(map(int,(t/'children').read_text().split()))
                except (FileNotFoundError,ProcessLookupError): pass
        except (FileNotFoundError,ProcessLookupError): pass
    return rss,len(seen)

def scratch():
    return sum(p.stat().st_size for p in root.rglob('*') if p.is_file())

env=os.environ.copy(); env.update({'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','MKL_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1','MPLCONFIGDIR':str(root/'mplconfig'),'TMPDIR':str(root/'tmp'),'PYTHONHASHSEED':'0'})
(root/'tmp').mkdir(exist_ok=True); (root/'mplconfig').mkdir(exist_ok=True)
with (root/(label+'.stdout')).open('w') as out,(root/(label+'.stderr')).open('w') as err:
    p=subprocess.Popen(cmd,cwd=root,env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=limit)
    while True:
        rss,n=proc_tree(os.getpid(),p.pid); maxrss=max(maxrss,rss); count=max(count,n); maxscratch=max(maxscratch,scratch())
        if rss>CAP: reason='RSS_LIMIT'
        if maxscratch>SCRATCH: reason='SCRATCH_LIMIT'
        if time.monotonic()-start>WALL: reason='WALL_LIMIT'
        if reason:
            try: os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            p.wait(); break
        if p.poll() is not None: break
        time.sleep(.025)
    rc=p.wait()
rec={'command':cmd,'exit_code':rc,'reason':reason,'wall_seconds':round(time.monotonic()-start,6),'sampled_tree_peak_RSS_bytes':maxrss,'max_tree_processes_including_monitor':count,'child_and_inherited_AS_limit_bytes':CHILD_AS,'child_maxrss_bytes':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024,'single_worker_peak_RSS_upper_bytes':(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss+resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)*1024,'monitor_maxrss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024,'max_scratch_file_bytes_sampled':maxscratch,'sampling_period_seconds':.025,'env_overrides':{k:env[k] for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','PYTHONDONTWRITEBYTECODE','PYTHONHASHSEED']},'structural_nodes':0}
(root/(label+'.resources.json')).write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n');print(json.dumps(rec,sort_keys=True))
sys.exit(rc if not reason else 125)
