// DYN-REF-01: finite synthetic dependency closure and information propagation.
// No actual CPCP certificate, physical validation, consensus or scheduler.
function dynamicReference(){
 const nodes=["method","obs-A","obs-B","obs-C","M0","L-A0","L-B0","Cert-A0","Cert-B0","Cert-C0"];
 // Edges are source -> potential dependent, not a cycle of proof premises.
 const edges=[["method","M0"],["obs-A","M0"],["obs-B","M0"],["obs-A","L-A0"],["obs-B","L-B0"],["M0","L-A0"],["M0","L-B0"],["L-A0","Cert-A0"],["L-B0","Cert-B0"],["method","Cert-C0"],["obs-C","Cert-C0"]];
 const n=nodes.length, size=1<<n, bit=x=>1<<nodes.indexOf(x);
 const named=m=>nodes.filter((_,i)=>m&(1<<i));
 const mask=xs=>xs.reduce((a,x)=>a|bit(x),0);
 const dep=m=>edges.reduce((a,[x,y])=>m&bit(x)?a|bit(y):a,0);
 const phi=(s,seed)=>s|seed|dep(s);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), clone=x=>JSON.parse(JSON.stringify(x));
 function close(seed){
  let s=0, rounds=[0];
  for(let i=0;i<=n;i++){
   const next=phi(s,seed);
   if(next===s)return {fixed:s,rounds,strictExtensions:rounds.length-1};
   s=next;rounds.push(s);
  }
  throw Error("finite closure bound violated");
 }
 function bfs(seed){
  const seen=new Set(named(seed)),q=[...seen];
  for(let i=0;i<q.length;i++)for(const [x,y] of edges)if(x===q[i]&&!seen.has(y)){seen.add(y);q.push(y);}
  return mask([...seen]);
 }
 const checks=[], check=(name,pass)=>checks.push({name,pass:!!pass});
 let mono=true, coverPairs=0;
 for(let m=0;m<size;m++)for(let i=0;i<n;i++)if(!(m&(1<<i))){
  coverPairs++;if((phi(m,0)&~phi(m|(1<<i),0))!==0)mono=false;
 }
 const fixedSets=Array.from({length:size},(_,i)=>i).filter(s=>phi(s,0)===s);
 let allClosure=true,allMinimal=true,allReplay=true,maxRounds=0;
 for(let seed=0;seed<size;seed++){
  const r=close(seed);maxRounds=Math.max(maxRounds,r.strictExtensions);
  if(r.fixed!==bfs(seed)||phi(r.fixed,seed)!==r.fixed||r.strictExtensions>n)allClosure=false;
  if(fixedSets.some(s=>(seed&~s)===0&&(r.fixed&~s)!==0))allMinimal=false;
  if(close(r.fixed).fixed!==r.fixed)allReplay=false;
 }
 check("monotone Phi on all Boolean lattice cover pairs",mono);
 check("all seed closures reach fixed point within finite height and match independent BFS",allClosure);
 check("all seed closures are least among closed supersets",allMinimal);
 check("closure is idempotent for all seed subsets",allReplay);
 // Propagation of canonical evidence identities; a version label is not new evidence.
 // Refutation is a new record in history, not deletion or validation of the old observation.
 const actors=["A","M","B"],tokens=["obs-A@0","obs-B@0","refute-A@1"];
 const routes=[[0,1],[2,1],[1,0],[1,2]];
 function exchange(s){
  const next=s.slice();
  for(const [i,j] of routes)next[j]|=s[i];
  return next;
 }
 function settle(seed){
  let s=seed.slice(),rounds=[s.slice()];
  for(let i=0;i<=actors.length*tokens.length;i++){
   const next=exchange(s);
   if(eq(next,s))return {fixed:s,rounds,strictRounds:rounds.length-1};
   s=next;rounds.push(s.slice());
  }
  throw Error("product-lattice bound violated");
 }
 const labels=s=>Object.fromEntries(actors.map((a,i)=>[a,tokens.filter((_,j)=>s[i]&(1<<j))]));
 let exchangeMono=true,exchangeTerminates=true,exchangeReplay=true,exchangeLeast=true,maxExchange=0,productPairs=0;
 const states=Array.from({length:512},(_,z)=>[z&7,(z>>3)&7,(z>>6)&7]);
 const le=(x,y)=>x.every((v,i)=>(v&~y[i])===0);
 const productFixed=states.filter(s=>eq(exchange(s),s));
 for(const s of states){
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(!(s[i]&(1<<j))){
   const t=s.slice();t[i]|=1<<j;productPairs++;
   if(!le(exchange(s),exchange(t)))exchangeMono=false;
  }
  const f=settle(s);maxExchange=Math.max(maxExchange,f.strictRounds);
  if(!le(s,f.fixed)||!eq(exchange(f.fixed),f.fixed)||f.strictRounds>9)exchangeTerminates=false;
  if(!eq(settle(f.fixed).fixed,f.fixed)||settle(f.fixed).strictRounds!==0)exchangeReplay=false;
  if(productFixed.some(t=>le(s,t)&&!le(f.fixed,t)))exchangeLeast=false;
 }
 const initialExchange=settle([1,0,2]),afterRefutation=settle([initialExchange.fixed[0]|4,initialExchange.fixed[1],initialExchange.fixed[2]]);
 check("product-lattice exchange monotonicity and finite convergence for all 512 initial states",exchangeMono&&exchangeTerminates&&exchangeLeast);
 check("stable exchange has no new propagation round for all states",exchangeReplay);
 check("A-M-B feedback retains both primary sources without multiplication",eq(initialExchange.fixed,[3,3,3]));
 check("new refutation propagates once per actor and old source identities remain",eq(afterRefutation.fixed,[7,7,7])&&le(initialExchange.fixed,afterRefutation.fixed)&&settle(afterRefutation.fixed).strictRounds===0);
 // Monotone alone does not imply arbitrary-start iteration terminates.
 const swap=s=>[s[1],s[0]];
 check("counterexample: monotone swap can alternate from incomparable initial states",eq(swap([1,0]),[0,1])&&eq(swap(swap([1,0])),[1,0]));
 const certs=["Cert-A0","Cert-B0","Cert-C0"];
 const initial={history:nodes.map(id=>({kind:"original-record",id,basis:"B0",synthetic:true})),statuses:Object.fromEntries(certs.map(id=>[id,{status:"TEST_BASE_VALID",basis:"B0"}])),waves:[]};
 // All impacted certificates are marked before the bounded review. A timeout or
 // exhausted review budget does not make an unreviewed certificate usable.
 // Idempotence here is logical/in-memory, not an atomic concurrent registry.
 function react(state,event,budget){
  const canonical={basis:event.basis,evidenceKey:event.evidenceKey,targets:event.targets.slice().sort()};
  const key=JSON.stringify([canonical.basis,canonical.evidenceKey]);
  const prior=state.waves.find(w=>w.key===key);
  if(prior)return {state:clone(state),newWave:false,conflict:!eq(prior.canonical,canonical)};
  if(!Number.isSafeInteger(budget)||budget<0||!canonical.targets.every(x=>nodes.includes(x)))throw Error("invalid bounded request");
  const s=clone(state),closure=close(mask(canonical.targets)),affected=named(closure.fixed),candidates=certs.filter(x=>affected.includes(x));
  let remaining=budget;const reviewed=[],deferred=[];
  for(const id of candidates){
   // No sufficient replacement proof is supplied in this synthetic case.
   const reason=remaining>0?"NO_REVALIDATION_EVIDENCE":"BUDGET_EXHAUSTED";
   if(remaining>0){reviewed.push(id);remaining--;}else deferred.push(id);
   s.statuses[id]={status:"ENGINEER_CONTEXT",basis:canonical.basis,reason,obligation:"sorry_obs(Delta)",candidateOnly:true};
  }
  const wave={key,canonical,closureRounds:closure.rounds.map(named),strictExtensions:closure.strictExtensions,affected,candidates,reviewed,deferred,budget,remaining,authorization:false};
  s.waves.push(wave);
  s.history.push({kind:"change",key,canonical},{kind:"review-result",key,wave:clone(wave),statuses:clone(s.statuses)});
  return {state:s,newWave:true,conflict:false};
 }
 const deltaA={basis:"B0",evidenceKey:"refute-A@1",targets:["obs-A"],transportVersion:"M1"};
 const deltaCommon={basis:"B0",evidenceKey:"refute-method@1",targets:["method"],transportVersion:"M2"};
 const local=react(initial,deltaA,1),common=react(initial,deltaCommon,2);
 const replay=react(local.state,{...deltaA,transportVersion:"M9"},1);
 const collision=react(local.state,{...deltaA,targets:["method"]},1);
 const w=local.state.waves[0],g=common.state.waves[0];
 const prefix=(s,t)=>s.history.every((x,i)=>eq(x,t.history[i]));
 check("local change reaches exactly A/B certificate candidates",eq(w.candidates,["Cert-A0","Cert-B0"])&&w.affected.includes("M0")&&eq(local.state.statuses["Cert-C0"],initial.statuses["Cert-C0"]));
 check("common premise refutation reaches all three certificates",eq(g.candidates,certs)&&certs.every(x=>common.state.statuses[x].status==="ENGINEER_CONTEXT"));
 check("bounded review cannot leave a deferred affected certificate valid",w.reviewed.length===1&&w.deferred.length===1&&w.remaining===0&&w.reviewed.every(x=>local.state.statuses[x].reason==="NO_REVALIDATION_EVIDENCE")&&w.deferred.every(x=>local.state.statuses[x].reason==="BUDGET_EXHAUSTED")&&w.candidates.every(x=>local.state.statuses[x].status==="ENGINEER_CONTEXT"));
 check("history prefix and original certificate records survive even common refutation",prefix(initial,local.state)&&prefix(initial,common.state)&&certs.every(id=>common.state.history.some(x=>x.kind==="original-record"&&x.id===id)));
 check("same canonical change returning with another version creates no new review wave",!replay.newWave&&!replay.conflict&&eq(replay.state,local.state));
 check("same key with conflicting content not silently treated as valid replay",!collision.newWave&&collision.conflict&&eq(collision.state,local.state));
 check("no operational authorization and no mutation of initial state",!w.authorization&&!g.authorization&&initial.waves.length===0&&initial.history.length===n&&certs.every(id=>initial.statuses[id].status==="TEST_BASE_VALID"));
 return {scope:"finite synthetic DYN-REF-01; fixed basis per change; no actual certificates, real D3, learning convergence, atomic scheduler or timing",nodes,edges,enumeration:{dependencySeeds:size,dependencyCoverPairs:coverPairs,dependencyFixedSets:fixedSets.length,maxStrictExtensions:maxRounds,productStates:states.length,productCoverPairs:productPairs,productFixedStates:productFixed.length,maxStrictExchangeRounds:maxExchange},exchange:{actors,tokens,routes,initial:{rounds:initialExchange.rounds.map(labels),fixed:labels(initialExchange.fixed),strictRounds:initialExchange.strictRounds},afterRefutation:{rounds:afterRefutation.rounds.map(labels),fixed:labels(afterRefutation.fixed),strictRounds:afterRefutation.strictRounds}},initial,local,common,replay:{newWave:replay.newWave,conflict:replay.conflict},collision:{newWave:collision.newWave,conflict:collision.conflict},checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}

const result=dynamicReference();
console.log(JSON.stringify(result,null,2));
if(result.passed!==result.total)process.exitCode=1;
