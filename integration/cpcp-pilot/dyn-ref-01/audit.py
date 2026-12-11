# DYN-REF-01: independent arithmetic/record checks on native reference stdout.
import json, hashlib, itertools, collections, sys
from pathlib import Path

def git_blob(p):
    b=Path(p).read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert git_blob('check.mjs')=='86e0e36a6d582abcf5186c086f0d40c7838faa45'
assert git_blob('native-result.json')=='49b2e7cc815e692767eecd4cb249ae92818e8092'
r=json.loads(Path('native-result.json').read_text()); V=r['nodes']; E=r['edges']; I=r['initial']; certs=list(I['statuses']); tests=[]; waves={}; exchanges={}

def test(name,ok): tests.append({'name':name,'pass':bool(ok)})

def closure(seeds):
    dist=dict.fromkeys(seeds,0); q=collections.deque(seeds)
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in dist: dist[y]=dist[x]+1; q.append(y)
    return dist
adj={x:[b for a,b in E if a==x] for x in V}
for label,seed,budget in [('local','obs-A',1),('common','method',2)]:
    s=r[label]['state']; w=s['waves'][0]; dist=closure([seed]); affected=[v for v in V if v in dist]
    rounds=[[]]+[[v for v in V if v in dist and dist[v]<=i] for i in range(max(dist.values())+1)]
    calls=len(rounds); candidates=[x for x in certs if x in dist]; reviewed=candidates[:budget]; deferred=candidates[budget:]
    counters={'seed':seed,'affected':affected,'nodes':len(affected),'max_distance':max(dist.values()),'out_edges':sum(len(adj[x]) for x in dist),'round_sizes':list(map(len,rounds)),'strict_extensions':calls-1,'phi_calls':calls,'close_edge_visits':calls*len(E),'bfs_edge_visits':len(dist)*len(E),'candidates':candidates,'budget':budget,'reviewed':reviewed,'deferred':deferred,'remaining':budget-len(reviewed),'open_debt':len(candidates),'history_before':len(I['history']),'history_after':len(s['history'])}
    waves[label]=counters
    test(label+' scope/rounds/edge counters',w['affected']==affected and w['closureRounds']==rounds and w['strictExtensions']==calls-1 and counters['out_edges']==6 and counters['close_edge_visits']==55 and counters['bfs_edge_visits']==(66 if label=='local' else 77))
    test(label+' candidates/budget/deferred',w['candidates']==candidates and w['reviewed']==reviewed and w['deferred']==deferred and w['budget']==budget and w['remaining']==0 and len(deferred)==1)
    expected={x:({'status':'ENGINEER_CONTEXT','basis':'B0','reason':'NO_REVALIDATION_EVIDENCE' if x in reviewed else 'BUDGET_EXHAUSTED','obligation':'sorry_obs(Delta)','candidateOnly':True} if x in candidates else I['statuses'][x]) for x in certs}
    h=s['history']; key=json.loads(w['key']); ev=w['canonical']
    test(label+' history/B0/status/authority',len(s['waves'])==1 and r[label]['newWave'] and not r[label]['conflict'] and key==['B0',ev['evidenceKey']] and ev['basis']=='B0' and ev['targets']==[seed] and h[:len(V)]==I['history'] and len(h)==len(V)+2 and h[-2]=={'kind':'change','key':w['key'],'canonical':ev} and h[-1]=={'kind':'review-result','key':w['key'],'wave':w,'statuses':s['statuses']} and s['statuses']==expected and w['authorization'] is False)
ex=r['exchange']; actors=ex['actors']; routes=ex['routes']; tokens=ex['tokens']

def step(state):
    return {a:set(state[a]).union(*(set(state[actors[i]]) for i,j in routes if actors[j]==a)) for a in actors}
for label in ['initial','afterRefutation']:
    x=ex[label]; states=[{a:set(q[a]) for a in actors} for q in x['rounds']]; last=states[-1]
    transitions=[step(q) for q in states]; totals=[sum(map(len,q.values())) for q in states]; entries=[sum(len(q[actors[i]]) for i,j in routes) for q in states]; unions=len(states)*len(routes)
    exchanges[label]={'known_pairs':totals,'new_pairs':totals[-1]-totals[0],'strict_rounds':len(states)-1,'F_calls':len(states),'route_unions':unions,'sender_identity_occurrences':entries,'sender_identity_occurrences_total':sum(entries)}
    test(label+' synchronous transitions/fixed point',transitions[:-1]==states[1:] and transitions[-1]==last and last=={a:set(x['fixed'][a]) for a in actors} and all(p[a]<=q[a] for p,q in zip(states,states[1:]) for a in actors) and all(set(q[a])<=set(tokens) for q in states for a in actors))
    test(label+' strict rounds/new canonical pairs',len(states)-1==x['strictRounds']==2 and totals==([2,4,6] if label=='initial' else [7,8,9]) and all(len(q[a])==len(set(q[a])) for q in x['rounds'] for a in actors))
    test(label+' calls/unions/full-set occurrences',len(states)==3 and unions==12 and entries==([2,6,8] if label=='initial' else [9,11,12]))
# Both waves are independent from B0. Replay/collision were actually run by native checker.
assert r['passed']==r['total']==16
native_checks={x['name']:x['pass'] for x in r['checks']}
test('original B0, unaffected C, replay and collision',I['waves']==[] and len(I['history'])==10 and all(I['statuses'][x]=={'status':'TEST_BASE_VALID','basis':'B0'} for x in certs) and r['local']['state']['statuses']['Cert-C0']==I['statuses']['Cert-C0'] and r['replay']=={'newWave':False,'conflict':False} and r['collision']=={'newWave':False,'conflict':True} and native_checks['same canonical change returning with another version creates no new review wave'] and native_checks['same key with conflicting content not silently treated as valid replay'])
# Independent finite set counts and max distances, not a new graph or scenario.
subsets=[{v for i,v in enumerate(V) if z>>i&1} for z in range(1<<len(V))]; closed=[s for s in subsets if all(a not in s or b in s for a,b in E)]; heights=[max(closure(s).values(),default=-1)+1 for s in subsets]
token_sets=[{v for i,v in enumerate(tokens) if z>>i&1} for z in range(1<<len(tokens))]; product=[dict(zip(actors,p)) for p in itertools.product(token_sets,repeat=len(actors))]; fixed=[p for p in product if step(p)==p]
max_exchange=0
for p in product:
    q=p; n=0
    while (nxt:=step(q))!=q:
        assert n<9 and all(q[a]<=nxt[a] for a in actors); q=nxt; n+=1
    assert all(q[a]==set().union(*p.values()) for a in actors)
    max_exchange=max(max_exchange,n)
enumeration={'dependencySeeds':len(subsets),'dependencyCoverPairs':sum(len(V)-len(s) for s in subsets),'dependencyFixedSets':len(closed),'maxStrictExtensions':max(heights),'productStates':len(product),'productCoverPairs':sum(len(tokens)-len(p[a]) for p in product for a in actors),'productFixedStates':len(fixed),'maxStrictExchangeRounds':max_exchange}
test('finite class and summary counters',enumeration==r['enumeration'] and len(V)==10 and len(E)==11 and all(w['max_distance']==3 for w in waves.values()) and all(w['remaining']==0 and w['open_debt']==len(w['candidates']) for w in waves.values()) and exchanges['initial']['new_pairs']==4 and exchanges['afterRefutation']['new_pairs']==2 and exchanges['initial']['sender_identity_occurrences_total']==16 and exchanges['afterRefutation']['sender_identity_occurrences_total']==32 and native_checks['counterexample: monotone swap can alternate from incomparable initial states'])
report={'python':sys.version.split()[0],'input_blob':git_blob('native-result.json'),'checker_blob':git_blob('check.mjs'),'passed':sum(x['pass'] for x in tests),'total':len(tests),'tests':tests,'waves':waves,'exchange':exchanges,'enumeration':enumeration,'replay':r['replay'],'collision':r['collision']}
print(json.dumps(report,ensure_ascii=False,indent=2))
assert all(x['pass'] for x in tests)
