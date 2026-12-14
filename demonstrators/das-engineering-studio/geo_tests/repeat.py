"""C04 compares full diagnostic bytes and contents, never averages."""
import json
from geo_core.basis import save, sha, CONF


def run(out, left, right):
    a,b = [json.loads((d/'result.json').read_bytes()) for d in (left,right)]
    files = [d/'canonical.json' for d in (left,right)]
    x,y = [json.loads(p.read_bytes()) for p in files]
    checks = dict(process=a['pid']!=b['pid'], sources=a['sources']==b['sources'],
                  reverse=a['traversal']==b['traversal'][::-1],
                  native=a['native_final']==b['native_final'],
                  frozen=a['frozen']==b['frozen']==x['frozen']==y['frozen'],
                  contents=x==y, bytes=files[0].read_bytes()==files[1].read_bytes(),
                  digest=sha(files[0])==sha(files[1])==a['canonical']==b['canonical'],
                  queries=set(x['classification'])==set(CONF['cad_queries']) and all(
                      set(data)==set(x['report']['rows']) and set(data.values())=={'MAYBE'}
                      for data in x['classification'].values()))
    diff = [k for k in x.keys()|y.keys() if x.get(k)!=y.get(k)]
    print(checks,diff)
    return dict(status='PASS' if all(checks.values()) else 'FAIL',expected='all true',
                actual=checks,differences=sorted(diff),pids=[a['pid'],b['pid']],
                digests=[a['canonical'],b['canonical']],step=a['frozen']['assembly.step'])
