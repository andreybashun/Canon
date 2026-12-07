import {readFileSync} from 'node:fs';
// C2 synthetic exchange; this runner cannot authorize operations.
function run(f, change=()=>{}) {
 const copy=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ok=(x,e)=>{if(!x)throw Error(e)};
 const child=p=>Array.from({length:8},(_,i)=>p+i);
 const seteq=(a,b)=>eq([...a].sort(),[...b].sort());
 const utc=x=>typeof x==="string"&&Number.isFinite(Date.parse(x))&&new Date(x).toISOString().replace(".000Z","Z")===x;
 ok(f.dataset_kind==="synthetic"&&f.schema_version==="0.1"&&f.canon_baseline_sha==="0e2e9704fbd0d3721ac4ae45f6e2a9dd7d4047ab"&&f.ss_baseline_sha==="fa15398e6e89bf8b908924d2e1e5023a0f923776","BASE");
 // Extract only input records. Reports supply measurements/unknowns, not a validated state.
 // Repeat statements have a typed synthetic interpretation, explicitly supplied here.
 const i=copy({tree:f.tree,t1:f.tree_versions[0],parent:"0",transforms:f.transforms,evidence:f.evidence,globals:f.global_updates,
 locals:f.locals.map((l,j)=>({k:j?"B":"A",finding:f.original_findings[j],report:l.state,weights:l.weights,query:l.query,feedback:{sent_at:l.feedback.sent_at,entries:l.feedback.entries},outcome:null,extend:false})),
 claims:[{k:"A",id:"E-REPEAT-A",previous:"F-A0",status:"confirmed",repair:true},{k:"B",id:"E-REPEAT-B",previous:"F-B1",status:"not_repeat_same_finding",repair:false}]});
 change(i);
 const t=i.tree,t1=i.t1,events=[];
 function event(kind,time,owner,data){ok(utc(time)&&(!events.length||time>=events[events.length-1].time_utc),"TIME_ORDER");events.push({sequence:events.length+1,kind,time_utc:time,owner,data:copy(data)})}
 ok(eq(t,f.tree)&&t.unit==="mm"&&t.octant_order==="x_bit+2*y_bit+4*z_bit"&&eq(t.root,{lo:[0,0,0],hi:[800,800,800]}),"TREE");
 ok(eq(t1,f.tree_versions[0])&&t1.leaves.includes(i.parent)&&seteq(t1.nodes,["",...child("")]),"TREE_VERSION");
 const box=p=>{let lo=[...t.root.lo],hi=[...t.root.hi];for(const c of p){const mid=lo.map((n,j)=>(n+hi[j])/2);for(let j=0;j<3;j++)if(Number(c)&(1<<j))lo[j]=mid[j];else hi[j]=mid[j]}return {lo,hi}};
 const cover=(r,v)=>v.leaves.filter(p=>{const b=box(p);return r.hi.every((x,j)=>x>=b.lo[j]&&(r.lo[j]<b.hi[j]||b.hi[j]===t.root.hi[j]&&r.lo[j]===b.hi[j]))});
 const volume=b=>b.hi.reduce((s,n,j)=>s*(n-b.lo[j]),1);
 const em=new Map(i.evidence.map(e=>[e.id,e])),registry=new Map(f.evidence.map(e=>[e.id,e]));
 ok(em.size===i.evidence.length,"EVIDENCE_DUPLICATE");
 function evidence(id,kind,scope,owner,cutoff){const e=em.get(id),r=registry.get(id);ok(e&&r&&e.version===r.version&&e.status==="synthetic","EVIDENCE_VERSION");ok(e.kind===kind&&e.scope===scope&&e.owner===owner,"EVIDENCE_PROVENANCE");ok(eq(e,r)&&utc(e.observed_at)&&e.observed_at<=cutoff,"EVIDENCE_CONTENT_TIME");return e}
 const sp=[];
 for(const l of i.locals){
  const k=l.k,o=l.finding,r=f.original_findings[k==="A"?0:1],id=o.identity,tx=i.transforms.find(x=>x.transform_id===o.transform_id);
  ok(eq(id,r.identity),"IDENTITY");
  ok(tx&&o.transform_id===r.transform_id&&eq(tx,f.transforms.find(x=>x.transform_id===r.transform_id))&&o.source_frame===tx.source_frame&&o.transform_version===tx.version&&tx.target_frame===t.frame_id&&tx.source_unit==="mm"&&tx.target_unit==="mm","COORDINATES");
  ok(o.tree_id===t.tree_id&&o.tree_version===t1.version&&o.geometry_version===r.geometry_version&&o.observation_version===r.observation_version,"OBS_VERSION");
  ok(utc(o.observed_at)&&o.source===r.source&&o.source.length>0&&Number.isFinite(o.position_error_mm)&&o.position_error_mm>=0&&o.source_box.lo.every((n,j)=>Number.isFinite(n)&&Number.isFinite(o.source_box.hi[j])&&n<=o.source_box.hi[j]),"SOURCE_TIME_BOX");
  const env={lo:o.source_box.lo.map((n,j)=>n+tx.translation_mm[j]-o.position_error_mm),hi:o.source_box.hi.map((n,j)=>n+tx.translation_mm[j]+o.position_error_mm)};
  ok(eq(env,o.canonical_envelope)&&env.lo.every((n,j)=>n>=t.root.lo[j]&&env.hi[j]<=t.root.hi[j]),"ENVELOPE");
  ok(seteq(o.paths,cover(env,t1))&&o.paths.length>0&&t1.nodes.includes(o.area.support_path)&&o.paths.every(p=>p.startsWith(o.area.support_path)),"ADDRESS");
  ok(o.area.unit==="mm2"&&Number.isFinite(o.area.value)&&Number.isFinite(o.area.error)&&o.area.error>=0&&o.area.value>=o.area.error&&o.area.child_allocation==="unknown","AREA");
  ok(o.evidence_ids.includes("E-OBS-"+k)&&o.evidence_ids.includes("E-TREE"),"OBS_EVIDENCE");
  evidence("E-OBS-"+k,"observation",id.finding_id,"EXTERNAL_INSPECTOR",o.observed_at);evidence("E-TREE","geometry",t.tree_id,"DER",o.observed_at);
  ok(eq(o,r),"OBS_CONTENT");
  sp.push({l,original:copy(o),finding:copy(o)});event("accept_external_finding",o.observed_at,"LOCAL_"+k,o);
 }
 ok(sp.length===2&&["aircraft_id","component_instance_id","finding_id"].every(k=>new Set(sp.map(x=>x.original.identity[k])).size===2),"MIXED_IDENTITIES");
 const p=i.parent,t2={version:"T2",parent_version:t1.version,nodes:[...t1.nodes,...child(p)],leaves:[...t1.leaves.filter(x=>x!==p),...child(p)],refined_parent:p};
 const a=sp[0];ok(a.original.paths.includes(p)&&t2.nodes.length===t1.nodes.length+8&&t1.nodes.every(x=>t2.nodes.includes(x))&&child(p).every(x=>volume(box(x))===volume(box(p))/8),"REFINE");
 a.finding={...a.finding,record_id:"SF-A-T2",tree_version:"T2",paths:cover(a.original.canonical_envelope,t2)};
 ok(eq(a.finding.area,a.original.area),"NO_NEW_INFORMATION");
 event("refine_leaf",i.locals[0].report.as_of,"DER",{parent:p,parent_box:box(p),previous:t1,next:t2,children:child(p).map(path=>({path,box:box(path),area:{kind:"unknown"}})),finding:a.finding});
 const published=[],feedback=[];
 function weights(w){ok(w.length===2&&w.every(n=>Number.isInteger(n)&&n>=0)&&w.reduce((s,n)=>s+n,0)===10000,"WEIGHT_VECTOR")}
 function publish(g,j){
  const r=f.global_updates[j];ok(g.issuer==="CPCP_MASTER"&&g.version===r.version&&g.parent_version===(j?published[0].version:null)&&g.model_version===r.model_version,"GLOBAL_VERSION");
  ok(eq(g.scope,r.scope)&&g.combination_rule==="DEMO-AVERAGE-BP-v1"&&g.physical_applicability==="not_established","GLOBAL_SCOPE");weights(g.weights_bp);
  ok(utc(g.published_at)&&utc(g.feedback_cutoff)&&g.feedback_cutoff<=g.published_at&&seteq(g.feedback_ids,feedback.map(x=>x.id))&&feedback.every(x=>x.sent_at<=g.feedback_cutoff),"FEEDBACK_CUTOFF");
  ok(g.basis_evidence_ids.length===1&&evidence(g.basis_evidence_ids[0],"model_basis",g.scope.type_id,"CPCP_MASTER",g.published_at).version===g.version&&eq(g,r),"GLOBAL_BASIS");
  published.push(copy(g));event("publish_global",g.published_at,"CPCP_MASTER",g);
 }
 const [g0,g1]=i.globals;publish(g0,0);
 function combine(g,l){weights(l.weights_bp);const n=g.weights_bp.map((x,j)=>x+l.weights_bp[j]);ok(n.every(x=>x%2===0),"ROUNDING");return n.map(x=>x/2)}
 const locals=[];
 for(const x of sp){
  const {l,finding:o}=x,k=l.k,id=o.identity,w=l.weights,rep=l.report,src=f.locals[k==="A"?0:1],q=copy(l.query),at=q.requested_horizon.origin;
  ok(eq(rep.identity,id)&&w.aircraft_id===id.aircraft_id&&w.component_instance_id===id.component_instance_id&&eq(q.identity,id),"LOCAL_IDENTITY");
  ok(rep.version===src.state.version&&rep.history_version===src.state.history_version&&rep.geometry_version===o.geometry_version&&w.version===src.weights.version&&w.model_version===src.weights.model_version,"LOCAL_VERSION");
  ok(utc(at)&&utc(rep.as_of)&&utc(w.issued_at)&&o.observed_at<=rep.as_of&&rep.as_of<=at&&w.issued_at<=at&&g0.published_at<=at,"LOCAL_TIME");
  ok(eq(q.scope,g0.scope)&&q.scope.configuration_id===id.configuration_id&&q.scope.tree_id===o.tree_id,"SCOPE");
  ok(w.evidence_ids.length===1&&evidence(w.evidence_ids[0],"model_basis",id.aircraft_id,"LOCAL_"+k,at).version===w.version&&eq(w,src.weights),"LOCAL_BASIS");
  const qm=new Map(rep.quantities.map(z=>[z.name,z]));ok(qm.size===rep.quantities.length,"QUANTITY_DUPLICATE");
  for(const [name,unit] of [["affected_area","mm2"],["aircraft_flight_hours","h"],["days_since_previous_inspection","day"]]){
   const z=qm.get(name);ok(z&&z.unit===unit&&z.status==="measured"&&z.representation.kind!=="unknown"&&z.evidence_ids.length,"MANDATORY_INPUT");
   const area=name==="affected_area";for(const e of z.evidence_ids)evidence(e,area?"observation":"history",area?id.finding_id:id.aircraft_id,area?"EXTERNAL_INSPECTOR":"IST",rep.as_of);
   if(area)ok(eq(z.representation,{kind:"interval",lo:o.area.value-o.area.error,hi:o.area.value+o.area.error}),"AREA_REPORT");
   else ok(z.representation.kind==="scalar"&&Number.isFinite(z.representation.value)&&z.representation.value>=0,"MANDATORY_VALUE");
  }
  for(const name of ["depth","residual_thickness","crack_size","flight_cycles","material_age"]){const z=qm.get(name);ok(z&&z.status==="unknown"&&z.representation.kind==="unknown"&&z.guarantee==="none","UNKNOWN_NOT_ZERO")}
  ok(eq(rep,src.state),"REPORT_CONTENT");
  const state={...rep,finding_record_id:o.record_id,compatibility:"not_established"};
  const vs={geometry:o.geometry_version,tree:o.tree_version,observation:o.observation_version,history:state.history_version,state:state.version,global_model:g0.model_version,global_weights:g0.version,local_model:w.model_version,local_weights:w.version,model_contract:g0.combination_rule,architecture_sha:f.canon_baseline_sha,ss_sha:f.ss_baseline_sha};
  ok(eq(q.versions,vs),"QUERY_VERSION");
  const h=q.requested_horizon;ok(q.criterion.status==="open"&&q.scenario_set.status==="open"&&h.scenario_set_id===q.scenario_set.id&&h.relation==="all_limits_simultaneous_until_first_reached"&&utc(h.D_utc)&&h.D_utc>at&&Number.isInteger(h.N_cycles)&&h.N_cycles>=0&&Number.isFinite(h.H_flight_hours)&&h.H_flight_hours>=0,"JOINT_HORIZON");
  ok(q.open_obligations.includes("H_HORIZON")&&q.open_obligations.includes("INITIAL_STATE_COVERAGE"),"OPEN_DEBT");
  const claims=i.claims.filter(c=>c.k===k);ok(claims.length>0,"REPEAT_UNKNOWN");
  ok(new Set(claims.map(c=>JSON.stringify([c.status,c.previous,c.repair]))).size===1,"EVIDENCE_CONFLICT");
  const c=claims[0];for(const a of claims)evidence(a.id,"confirmed_outcome",id.finding_id,"IST",at);
  ok(c.status==="confirmed"&&c.previous!==id.finding_id&&c.repair===true||c.status==="not_repeat_same_finding"&&c.previous===id.finding_id&&c.repair===false,"REPEAT_SEMANTICS");
  const repeat={status:c.status,flag:c.status==="confirmed",previous_finding_id:c.previous,evidence_ids:claims.map(x=>x.id),reason:c.status==="confirmed"?"synthetic confirmed new damage after prior repair; no physical claim":"same finding observed again"};
  ok(l.outcome===null||l.outcome==="ENGINEER_CONTEXT","UNSUPPORTED_OUTCOME");
  const result={id:"RES-"+k,query_id:q.id,identity:copy(id),assessed_at:at,versions:vs,outcome:"ENGINEER_CONTEXT",guarantee:"none",guarantee_meaning:"schema exchange only; no physical or operational guarantee",scope:q.scope,certified_horizon:null,repair:null,verified_horizon:null,recipient:"authorized engineer (demo route)",reason:"No depth bound, validated evolution/strength, horizon transfer or applicable repair/admission basis; request engineering review",evidence_ids:[...q.evidence_ids,...repeat.evidence_ids],open_obligations:q.open_obligations,review_events:["new observation","repair","configuration change","load/environment change","model or weight update","refutation","expired evidence"],repeat,authorization:false};
  const eff=combine(g0,w);event("derive_report_state",rep.as_of,"LOCAL_"+k,{state,versions:vs,effective_weights_bp:eff});
  locals.push({finding:o,state,weights:w,query:q,result,effective_weights_bp:eff,feedback:null,update_review:null});
 }
 for(const x of locals)event("engineer_context",x.result.assessed_at,"LOCAL_"+x.finding.identity.aircraft_id.slice(-1),{query:x.query,evolution:{status:"not_established",owner:"03"},RUL:{status:"not_established",obligation:"H_HORIZON"},result:x.result});
 for(const x of locals){
  const id=x.finding.identity,k=id.aircraft_id.slice(-1),l=i.locals.find(a=>a.k===k),fb=l.feedback,at=fb.sent_at;
  ok(utc(at)&&at>=x.result.assessed_at&&new Set(fb.entries.map(e=>e.evidence_id)).size===fb.entries.length,"FEEDBACK_TIME");
  for(const a of fb.entries){const e=em.get(a.evidence_id);ok(e&&e.kind===a.kind,"FEEDBACK_KIND");const owner=a.kind==="observation"?"EXTERNAL_INSPECTOR":a.kind==="history"||a.kind==="confirmed_outcome"?"IST":null;ok(owner,"FEEDBACK_KIND_UNSUPPORTED");evidence(a.evidence_id,a.kind,a.kind==="history"?id.aircraft_id:id.finding_id,owner,at)}
  ok(fb.entries.some(a=>a.kind==="observation")&&fb.entries.some(a=>a.kind==="history")&&x.result.repeat.evidence_ids.every(e=>fb.entries.some(a=>a.evidence_id===e&&a.kind==="confirmed_outcome")),"FEEDBACK_COMPLETENESS");
  x.feedback={id:"FB-"+k,identity:id,finding_record_id:x.finding.record_id,result_id:x.result.id,tree_id:t.tree_id,tree_version:x.finding.tree_version,source:"LOCAL_"+k,sent_at:at,versions:x.result.versions,entries:fb.entries,repeat:x.result.repeat};
  feedback.push(copy(x.feedback));event("accept_fleet_feedback",at,"CPCP_MASTER",x.feedback);
 }
 publish(g1,1);
 for(const x of locals){const k=x.finding.identity.aircraft_id.slice(-1);ok(i.locals.find(l=>l.k===k).extend===false,"NO_EXTENSION");ok(eq(g1.scope,x.query.scope),"G1_SCOPE");
  x.update_review={received_global_version:g1.version,previous_result_id:x.result.id,status:"reassessment_required",applicability:"not_established",automatically_extended:false,new_certified_horizon:null,candidate_effective_weights_bp:combine(g1,x.weights)};
  event("review_global_update",g1.published_at,"LOCAL_"+k,{review:x.update_review,retained_versions:x.result.versions,affected:["weight combination","state compatibility","physical applicability","RUL/H_HORIZON","decision evidence"],retained:["external observation","address","historical result"]});
 }
 const exchange={schema_version:f.schema_version,dataset_kind:f.dataset_kind,canon_baseline_sha:f.canon_baseline_sha,ss_baseline_sha:f.ss_baseline_sha,launch_sha:f.launch_sha,tree:t,tree_versions:[t1,t2],transforms:i.transforms,evidence:i.evidence,global_updates:published,original_findings:sp.map(x=>x.original),locals};
 return {exchange,events,fixture_match:eq(exchange,f),physical_validation:false,interface_sha:"38c616db9fd33053eed48b660444a7efd1154267"};
}
function test(f){
 const cases=[
 ["coordinates","COORDINATES",i=>i.locals[0].finding.source_frame="BAD"],
 ["units","COORDINATES",i=>i.transforms[0].source_unit="m"],
 ["address","ADDRESS",i=>i.locals[0].finding.paths=[]],
 ["aircraft","IDENTITY",i=>i.locals[0].finding.identity.aircraft_id="DEMO-B"],
 ["local ownership","LOCAL_IDENTITY",i=>i.locals[0].weights.aircraft_id="DEMO-B"],
 ["unknown mandatory area","MANDATORY_INPUT",i=>i.locals[0].report.quantities[0].status="unknown"],
 ["unknown depth fabricated","UNKNOWN_NOT_ZERO",i=>i.locals[0].report.quantities.find(x=>x.name==="depth").status="derived"],
 ["observation version","OBS_VERSION",i=>i.locals[0].finding.observation_version="BAD"],
 ["global version","GLOBAL_VERSION",i=>i.globals[0].version="BAD"],
 ["local version","LOCAL_VERSION",i=>i.locals[0].weights.version="BAD"],
 ["evidence version","EVIDENCE_VERSION",i=>i.evidence.find(x=>x.id==="E-OBS-A").version="BAD"],
 ["evidence conflict","EVIDENCE_CONFLICT",i=>i.claims.push({...i.claims[0],previous:"F-A1",status:"not_repeat_same_finding",repair:false})],
 ["forecast as fact","EVIDENCE_PROVENANCE",i=>i.evidence.find(x=>x.id==="E-REPEAT-A").kind="forecast"],
 ["unsupported admit","UNSUPPORTED_OUTCOME",i=>i.locals[0].outcome="CERTIFIED_ADMIT"],
 ["unsupported repair","UNSUPPORTED_OUTCOME",i=>i.locals[1].outcome="REPAIR"],
 ["renewal","NO_EXTENSION",i=>i.locals[0].extend=true],
 ["child area fabricated","AREA",i=>i.locals[0].finding.area.child_allocation="uniform"],
 ["mixed scenarios","JOINT_HORIZON",i=>i.locals[0].query.requested_horizon.scenario_set_id="BAD"],
 ["wrong recurrence","REPEAT_SEMANTICS",i=>i.claims[1].status="confirmed"],
 ["incomplete feedback","FEEDBACK_CUTOFF",i=>i.globals[1].feedback_ids=["FB-A"]],
 ["wrong issuer","GLOBAL_VERSION",i=>i.globals[0].issuer="LOCAL_A"],
 ["future feedback","FEEDBACK_CUTOFF",i=>i.locals[1].feedback.sent_at="2026-12-09T12:00:00Z"]
 ];
 const negative=cases.map(([name,expected,change])=>{let actual=null;try{run(f,change)}catch(e){actual=e.message}return {name,expected,actual,pass:expected===actual}});
 let positive=null,error=null;try{positive=run(f)}catch(e){error=e.message}
 return {pass:!!positive&&positive.fixture_match&&negative.every(x=>x.pass),positive,error,negative};
}
const fixture=JSON.parse(readFileSync(new URL('../../docs/interfaces/v0.1/C2.json',import.meta.url),'utf8'));
const report=test(fixture);
console.log(JSON.stringify(report,null,2));
if(!report.pass)process.exitCode=1;
