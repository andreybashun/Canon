import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {createHash} from 'node:crypto';
function get(obj,pointer){
 if(typeof pointer!=="string"||(!pointer.startsWith("/")&&pointer!==""))return undefined;
 return pointer===""?obj:pointer.split("/").slice(1).reduce((v,k)=>v==null?undefined:v[k.replaceAll("~1","/").replaceAll("~0","~")],obj);
}
function equal(a,b){
 if(a===b)return true;
 if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;
 const ka=Object.keys(a),kb=Object.keys(b);return ka.length===kb.length&&ka.every(k=>Object.hasOwn(b,k)&&equal(a[k],b[k]));
}
function derive(c,f){
 const records={D1:"/damage_history/0",D2:"/damage_history/1",C1:"/current_model",I1:"/event"};
 const instances=Object.fromEntries(Object.entries(records).map(([id,p])=>{
  const x=get(f,p),i=x.identity,s=x.spatial;
  return [id,{sysml:"CanonMBSE::SyntheticIntervention::"+id,kerml:"CanonKernel::"+id,record:p,role:id==="I1"?"intervention":id==="C1"?"current_state":"historical_damage",id:x.id,revision:id==="I1"?null:x.revision,t_state:x.t_state,t_known:x.t_known,identity:{pointer:p+"/identity",value:i},spatial:{pointer:p+"/spatial",value:s},componentId:{pointer:p+"/identity/component_instance_id",value:i.component_instance_id},datumId:{pointer:p+"/spatial/frame_id",value:s.frame_id,reference_geometry:{pointer:p+"/spatial/geometry_version",value:s.geometry_version},tree_version:{pointer:p+"/spatial/tree_version",value:s.tree_version},transform:{pointer:p+"/spatial/transform_id",value:s.transform_id}}}];
 }));
 const er=Object.fromEntries(f.evidence.map((e,i)=>[e.id,{pointer:"/evidence/"+i,id:e.id,t_state:e.t_state,t_known:e.t_known,source:e.source,qualification:e.qualification}]));
 function claim(record,valuePointers,statePointer,knownPointer,refPointer){
  const raw=get(f,refPointer),ids=Array.isArray(raw)?raw:[raw];
  const sp=instances[record].spatial;
  return {record,value_pointers:valuePointers,t_state:{pointer:statePointer,value:get(f,statePointer)},t_known:{pointer:knownPointer,value:get(f,knownPointer)},basis_pointer:refPointer,evidence_ids:ids,evidence_pointers:ids.map(x=>er[x].pointer),spatial_pointer:sp.pointer,path_order:sp.value.paths};
 }
 const claims={};
 for(const id of ["D1","D2","C1"]){
  const p=records[id];claims[id]=claim(id,[p+"/quantity",p+"/assessment"],p+"/t_state",p+"/t_known",p+"/assessment/evidence_ids");
 }
 // I1 is its header only, never the whole nested event; every nested assertion is separately bound.
 claims.I1=claim("I1",["/event/id","/event/identity","/event/spatial","/event/t_state","/event/t_known","/event/historical_model_id","/event/current_model_id"],"/event/t_state","/event/t_known","/event/source");
 claims.operation=claim("I1",["/event/operation"],"/event/t_state","/event/t_known","/event/source");
 claims.removal=claim("I1",["/event/removed_remaining_metal"],"/event/t_state","/event/t_known","/event/removed_remaining_metal/source");
 claims.before=claim("I1",["/event/before"],"/event/before/t_state","/event/before/t_known","/event/before/source");
 claims.corrosion=claim("I1",["/event/corrosion"],er[f.event.corrosion.source].pointer+"/t_state",er[f.event.corrosion.source].pointer+"/t_known","/event/corrosion/source");
 claims.after=claim("I1",["/event/after"],"/event/after/t_state","/event/after/t_known","/event/after/source");
 const guarantee=Object.fromEntries(["D1","D2","C1"].map(id=>{
  const p=records[id],x=get(f,p);
  return [id,{quantity:{pointer:p+"/quantity/guarantee",value:x.quantity.guarantee},assessment:{pointer:p+"/assessment/guarantee",value:x.assessment.guarantee},sufficient:{pointer:p+"/assessment/sufficient",value:x.assessment.sufficient},value_status:{pointer:p+"/quantity/status",value:x.quantity.status},assessment_query:{pointer:p+"/assessment/query",value:x.assessment.query},assessment_functional:{pointer:p+"/assessment/functional",value:x.assessment.functional},open_obligations:{pointer:p+"/assessment/open_obligations",value:x.assessment.open_obligations},sysml_guarantee_role:id==="D1"?"quantity":"assessment"}];
 }));
 const req={request_id:c.request_id,request_revision:c.request_revision,request_id_pointer:"/request_id",request_revision_pointer:"/request_revision",query_pointer:"/query"};
 const cp=(p)=>({pointer:p,value:get(c,p)});
 const fp=(p)=>({pointer:p,value:get(f,p)});
 return {
  S01:{instances,relations:{historical:{from:"I1",feature:"damage",family_id:f.event.historical_model_id,family_pointer:"/event/historical_model_id",members:["D1","D2"],selection:"latest available revision of D at the knowledge cut, retaining earlier revisions"},current:{from:"I1",feature:"currentState",target:"C1",model_id:f.event.current_model_id,model_id_pointer:"/event/current_model_id",state_pointer:"/event/after",quantity_pointer:"/current_model/quantity"},context_query:{from:"actualContext.query",target:"qAdmit",...req},return_query:{from:"actualReturn.originalRequest",target:"qAdmit",...req,meaning:"reference to original request, not an actual reviewed return"}},geometry:{material_reference:fp("/spatial/geometry_version"),current_geometry:fp("/event/after/version"),before_geometry:fp("/event/before/version"),note:"G0 material reference is not G1 actual post-intervention geometry."},real_context:{identity:cp("/identity"),spatial:cp("/spatial"),versions:cp("/versions"),query_unknown:Object.fromEntries(["N_cycles","H_flight_hours","D_utc","origin","criterion","U"].map(k=>[k,cp("/query/"+k)]))},kerML_scope:"external instance map only; no feature values assigned in KerML"},
  S02:{evidence:er,claims,spatial_index:{pointer:"/spatial/paths",order:f.spatial.paths,unit:"um",meaning:"vector index i refers to paths[i] in the common fixture material datum; not a new field measurement"},history:{pointer:"/history",records:f.history},shared_sources:{O0:["D1","D2"],"E-pre":["D2","before","corrosion"],"E-post":["C1","after"],"E-op":["I1","operation","removal"]},policy:"Required direct evidence must exist, identify the source and have established t_state/t_known no later than the claim's t_known and cut. Record availability is separate from a known quantity or qualified proof. Late/missing/unknown nested evidence cannot erase an independently recorded event. Count each source ID once; no assumption of independence.",scope:"nine fixed claims and four direct source records only; not a general transitive as-of"},
  S03:{guarantees:guarantee,joint_sufficient:fp("/joint_sufficient"),repeat:{real:cp("/repeat"),synthetic:fp("/repeat")},residual_damage:fp("/event/residual_damage"),E2:{pointer:"/sorry/E2",source_status:c.sorry.E2.status,finding:"ESTABLISHED_EVIDENCE_DEFICIT",guarantee_Q:"UNKNOWN",meaning:"Deficit established; no proof of impossibility or operational repair."},context:{outcome:cp("/outcome"),authorization:cp("/authorization"),guarantee:cp("/guarantee"),ready:cp("/return_ready"),verified_horizon:cp("/verified_horizon"),certified_horizon:cp("/certified_horizon"),repair:cp("/repair"),causes_pointer:"/sorry",requirements_pointer:"/requirements",obligations:cp("/obligations"),dependencies:cp("/dependencies")},intervention:{requirements_pointer:"/requirements",obligations:fp("/obligations"),hist_definition:fp("/hist_definition"),outcome:fp("/operational_outcome"),authorization:fp("/authorization"),ready:fp("/RETURN_READY")},gates:{registration:{model:"RegisterIntervention",role:"registration/input only",requires_RETURN_READY:false,permits_admission:false},Q_hist:{source:"intervention",pointer:"/hist_gate",criterion:f.hist_gate,role:"external historical evaluation gate",executed:false,strict_improvement_required:false},Q_admit:{source:"context",pointer:"/return_criteria",criteria:c.return_criteria,role:"external independent G1-G4 gate",executed:false,return_ready:c.return_ready,permits_admission:false}},scope:"Separate quantity guarantee, assessment guarantee and joint sufficiency. No promotion of UNKNOWN, SORRY or synthetic evidence to physical proof; no automatic repair."}
 };
}
function knownAt(map,f,id,tick){
 const q=map.S02.claims[id];if(!q||!Number.isSafeInteger(tick))return false;
 const state=get(f,q.t_state.pointer),known=get(f,q.t_known.pointer);
 if(!Number.isSafeInteger(state)||!Number.isSafeInteger(known)||state<0||known<state||known>tick||state!==q.t_state.value||known!==q.t_known.value)return false;
 const ref=get(f,q.basis_pointer),ids=Array.isArray(ref)?ref:[ref];
 if(!ids.length||!equal(ids,q.evidence_ids)||!equal(q.evidence_pointers,ids.map(id=>map.S02.evidence[id]?.pointer)))return false;
 for(const id of ids){
  const pin=map.S02.evidence[id],e=pin&&get(f,pin.pointer);
  if(!e||e.id!==id||typeof e.source!=="string"||!e.source.trim()||e.source!==pin.source||!Number.isSafeInteger(e.t_state)||!Number.isSafeInteger(e.t_known)||e.t_state<0||e.t_known<e.t_state||e.t_known>known||e.t_known>tick||e.t_state!==pin.t_state||e.t_known!==pin.t_known)return false;
 }
 if(!q.value_pointers.every(p=>get(f,p)!==undefined&&get(f,p)!==null))return false;
 const s=get(f,q.spatial_pointer);return !!s&&equal(s.paths,q.path_order)&&equal(s,map.S01.instances[q.record]?.spatial.value);
}
function cut(map,f,tick){
 const available=Object.keys(map.S02.claims).filter(id=>knownAt(map,f,id,tick));
 const D=map.S01.relations.historical.members.filter(id=>available.includes(id)).sort((a,b)=>map.S01.instances[a].revision-map.S01.instances[b].revision).at(-1)||null;
 const I=available.includes("I1")?"I1":null;
 const C=available.includes("C1")?"C1":null;
 const basis=[...new Set(available.flatMap(id=>map.S02.claims[id].evidence_ids))].sort();
 return {tick,D,C,I,available:available.sort(),evidence_ids:basis,pre:available.includes("before")?get(f,"/event/before/thickness/representation/values"):null,corrosion:available.includes("corrosion")?get(f,"/event/corrosion/quantity/representation/values"):null,removal:available.includes("removal")?get(f,"/event/removed_remaining_metal/quantity/representation/values"):null,after:available.includes("after")?get(f,"/event/after/thickness/representation/values"):null,D_quantity_status:D?get(f,map.S01.instances[D].record+"/quantity/status"):null};
}
function validate(t,c,f){
 const errors=[],check=(b,msg)=>{if(!b)errors.push(msg);};
 try {
  const map=t.semantic_correspondence,expected=derive(c,f);
  check(map.revision==="0.1-S01-S03"&&map.mode===1,"S-01 profile version");
  check(equal(map.S01,expected.S01),"S-01 instance/identity/datum/request binding");
  check(equal(map.S02,expected.S02),"S-02 source/time/spatial claim binding");
  check(equal(map.S03,expected.S03),"S-03 guarantee/UNKNOWN/gate/obligation binding");
  const a=map.S01.instances;
  check(["D1","D2","C1","I1"].every(id=>equal(a[id].identity.value,f.identity)&&equal(a[id].spatial.value,f.spatial))&&a.D1.id===a.D2.id&&a.D1.id===f.event.historical_model_id&&a.C1.id===f.event.current_model_id&&a.C1.id!==a.D1.id&&a.D1.revision<a.D2.revision&&a.D1.t_state===a.D2.t_state&&a.D1.t_known<a.D2.t_known,"S-01 common identity, family and revision consistency");
  check(equal(f.current_model.quantity,f.event.after.thickness)&&f.spatial.geometry_version===f.event.before.version&&f.event.after.version!==f.spatial.geometry_version,"S-01 G0/G1 and C1/after distinct roles");
  check(Object.values(c.identity).every(x=>x===null)&&["N_cycles","H_flight_hours","D_utc","origin","criterion","U"].every(k=>c.query[k]===null),"S-01 no synthetic actual identity or horizon");
  const cuts=[0,1,2].map(x=>cut(map,f,x));
  check(equal(map.knowledge_cuts,cuts)&&equal(cuts.map(x=>({tick:x.tick,D:x.D,C:x.C,I:x.I,pre:x.pre,corrosion:x.corrosion})),t.slices),"S-02 finite cuts agree with source and registry");
  check(cuts[0].D==="D1"&&cuts[0].D_quantity_status==="unknown"&&cuts[0].I===null&&cuts[1].D==="D1"&&cuts[1].I==="I1"&&cuts[1].C==="C1"&&cuts[1].pre===null&&cuts[1].corrosion===null&&equal(cuts[1].removal,[100,0])&&equal(cuts[1].after,[700,1000])&&cuts[2].D==="D2"&&equal(cuts[2].pre,[800,1000])&&equal(cuts[2].corrosion,[200,0])&&cuts[2].C==="C1","S-02 no future knowledge and independent event registration");
  check(equal(cuts[2].evidence_ids,["E-op","E-post","E-pre","O0"])&&map.S02.history.records.some(x=>x.id==="D@2")&&equal(f.damage_history.map(x=>x.revision),[1,2]),"S-02 no duplicate sources or lost revision");
  const pre=f.event.before.thickness.representation.values,cor=f.event.corrosion.quantity.representation.values,r=f.event.removed_remaining_metal.quantity.representation.values,post=f.event.after.thickness.representation.values;
  check(equal(f.spatial.paths,["0","1"])&&pre.every((x,i)=>x===f.nominal_um[i]-cor[i]&&post[i]===x-r[i])&&f.event.corrosion.loss_id!==f.event.removed_remaining_metal.loss_id,"S-02 common vector index and loss ledger");
  check(c.outcome==="ENGINEER_CONTEXT"&&f.operational_outcome==="ENGINEER_CONTEXT"&&c.return_ready===false&&f.RETURN_READY===false&&c.authorization===false&&f.authorization===false&&c.repair===null&&c.verified_horizon===null&&c.certified_horizon===null,"S-03 no automatic outcome or return");
  check(f.damage_history[0].assessment.sufficient===null&&f.damage_history[1].assessment.sufficient===true&&f.current_model.assessment.sufficient===true&&[...f.damage_history,f.current_model].every(x=>x.quantity.guarantee==="none"&&x.assessment.guarantee==="synthetic arithmetic only")&&f.joint_sufficient===null&&c.repeat.flag===null&&f.repeat.flag===null&&f.event.residual_damage.status==="unknown","S-03 separate guarantees, sufficient and unknown");
  check(Object.values(c.obligations).every(x=>x.status==="OPEN")&&Object.values(f.obligations).every(x=>x==="OPEN")&&Object.keys(c.dependencies).length===5,"S-03 open obligations");
  const rows=new Map(t.rows.map(x=>[x.id,x]));
  check(rows.get("E2")?.result==="ESTABLISHED_EVIDENCE_DEFICIT"&&rows.get("E2")?.guarantee_Q==="UNKNOWN","S-03 E2 fact distinct from guarantee");
  const h=rows.get("Q_hist");
  check(h?.model_roles?.RegisterIntervention==="registration/input only"&&h?.external_gate?.source==="intervention"&&h.external_gate.pointer==="/hist_gate"&&h.external_gate.executed===false&&h.result==="OPEN"&&["G1","G2","G3","G4"].every(g=>rows.get(g)?.pointer==="/return_criteria/"+g&&rows.get(g)?.result==="OPEN"),"S-03 distinct gate/input semantics");
  for(const [source,records] of [["context",c],["intervention",f]])for(const id of Object.keys(records.requirements)){const row=rows.get(id),req=records.requirements[id];check(row?.source===source&&row.pointer==="/requirements/"+id&&row.result==="OPEN"&&row.criterion===req.requirement&&row.owner===(req.owner||req.owner_and_evidence),"S-03 requirement preserved "+id);}
  for(const id of [...Object.keys(c.obligations),...Object.keys(f.obligations)])check(rows.get(id)?.result==="OPEN","S-03 obligation open "+id);
 }catch(e){errors.push("malformed finite correspondence or source: "+String(e.message));}
 return errors;
}
function controls(t,c,f){
 const clone=x=>JSON.parse(JSON.stringify(x)),tests=[];
 function run(id,name,mutate,expected){
  const a=clone(t),b=clone(c),d=clone(f);if(mutate)mutate(a,b,d);
  const errors=validate(a,b,d);
  tests.push({id,name,expected:expected||"valid",pass:expected?errors.some(e=>e.startsWith(expected)):errors.length===0,errors});
 }
 run("BASE","fixed source/instance/claim/guarantee map",null,null);
 run("S-01","I1 damage substituted with C1",(a)=>a.semantic_correspondence.S01.relations.historical.members=["C1"],"S-01 instance");
 run("S-01","wrong current-model target",(a)=>a.semantic_correspondence.S01.relations.current.target="D2","S-01 instance");
 run("S-01","foreign component in instance",(a)=>a.semantic_correspondence.S01.instances.D2.componentId.value="TEST-OTHER","S-01 instance");
 run("S-01","foreign material datum",(a)=>a.semantic_correspondence.S01.instances.C1.datumId.value="OTHER-FRAME","S-01 instance");
 run("S-01","G1 substituted for material G0",(a)=>a.semantic_correspondence.S01.geometry.material_reference.value="G1","S-01 instance");
 run("S-01","wrong revision",(a)=>a.semantic_correspondence.S01.instances.D2.revision=1,"S-01 instance");
 run("S-01","wrong original request revision",(a)=>a.semantic_correspondence.S01.relations.return_query.request_revision="v0.2","S-01 instance");
 run("S-01","actualContext bound to foreign request",(a)=>a.semantic_correspondence.S01.relations.context_query.target="otherRequest","S-01 instance");
 run("S-01","synthetic ID promoted to real context",(a,b)=>b.identity.aircraft_id="TEST-A","S-01 no synthetic");
 run("S-02","D1 observation omitted",(a)=>a.semantic_correspondence.S02.claims.D1.evidence_ids=[],"S-02 source");
 run("S-02","before substituted with E-op",(a)=>a.semantic_correspondence.S02.claims.before.evidence_pointers=["/evidence/2"],"S-02 source");
 run("S-02","D2 selected in tick 1",(a)=>a.semantic_correspondence.knowledge_cuts[1].D="D2","S-02 finite");
 run("S-02","source times mixed",(a)=>a.semantic_correspondence.S02.claims.corrosion.t_known.value=1,"S-02 source");
 run("S-02","spatial indices reversed",(a)=>a.semantic_correspondence.S02.spatial_index.order=["1","0"],"S-02 source");
 run("S-02","shared E-pre counted twice",(a)=>a.semantic_correspondence.knowledge_cuts[2].evidence_ids.push("E-pre"),"S-02 finite");
 run("S-02","old revision erased from history",(a)=>a.semantic_correspondence.S02.history.records.pop(),"S-02 source");
 // Availability controls are deliberately local diagnostics on perturbed copies, not alternate valid fixtures.
 function availability(name,mut,fn){
  const x=clone(f);mut(x);const out=cut(t.semantic_correspondence,x,2),early=cut(t.semantic_correspondence,x,1);
  tests.push({id:"S-02",name,pass:fn(out,early),cut2:out,cut1:early});
 }
 const noPre=(o,e)=>o.D==="D1"&&o.I==="I1"&&o.C==="C1"&&o.pre===null&&o.corrosion===null&&equal(o.removal,[100,0])&&equal(o.after,[700,1000])&&e.D==="D1";
 availability("late E-pre blocks D2/before/corrosion, not I1",x=>x.evidence[1].t_known=3,noPre);
 availability("missing E-pre blocks D2/before/corrosion, not I1",x=>x.evidence[1]=null,noPre);
 availability("unknown E-pre time blocks D2/before/corrosion, not I1",x=>x.evidence[1].t_known=null,noPre);
 availability("missing E-post blocks C1/after, not I1",x=>x.evidence[3]=null,o=>o.C===null&&o.after===null&&o.I==="I1"&&equal(o.removal,[100,0]));
 availability("missing E-op blocks I1/operation/removal independently",x=>x.evidence[2]=null,o=>o.I===null&&o.removal===null&&!o.available.includes("operation")&&o.C==="C1");
 availability("missing O0 blocks D1 and D2, not independent event",x=>x.evidence[0]=null,o=>o.D===null&&o.I==="I1"&&o.C==="C1");
 run("S-03","synthetic assessment promoted to quantity guarantee",(a)=>a.semantic_correspondence.S03.guarantees.D2.quantity.value="synthetic arithmetic only","S-03 guarantee");
 run("S-03","D1 sufficient despite UNKNOWN",(a)=>a.semantic_correspondence.S03.guarantees.D1.sufficient.value=true,"S-03 guarantee");
 run("S-03","joint sufficient from independent checks",(a)=>a.semantic_correspondence.S03.joint_sufficient.value=true,"S-03 guarantee");
 run("S-03","repeat unknown replaced by false",(a)=>a.semantic_correspondence.S03.repeat.real.value.flag=false,"S-03 guarantee");
 run("S-03","residual damage unknown replaced by zero",(a)=>a.semantic_correspondence.S03.residual_damage.value={status:"assumed",representation:{kind:"exact_fixture",values:[0,0]},guarantee:"none"},"S-03 guarantee");
 run("S-03","E2 deficit downgraded to unknown",(a)=>a.rows.find(r=>r.id==="E2").result="UNKNOWN","S-03 E2");
 run("S-03","E2 establishes physical impossibility",(a)=>a.semantic_correspondence.S03.E2.finding="PROVED_IMPOSSIBLE","S-03 guarantee");
 run("S-03","R6 dependency lost",(a)=>a.semantic_correspondence.S03.context.dependencies.value.R6.pop(),"S-03 guarantee");
 run("S-03","PO falsely closed",(a)=>a.semantic_correspondence.S03.context.obligations.value["PO-JOINT"].status="accepted","S-03 guarantee");
 run("S-03","HIST falsely closed",(a)=>a.rows.find(r=>r.id==="HIST-RECORD").result="PASS","S-03 obligation");
 run("S-03","registration used as gate",(a)=>a.rows.find(r=>r.id==="Q_hist").model_roles.RegisterIntervention="implements gate","S-03 distinct");
 run("S-03","registration requires RETURN_READY",(a)=>a.semantic_correspondence.S03.gates.registration.requires_RETURN_READY=true,"S-03 guarantee");
 run("S-03","historical gate replaced by G1-G4",(a)=>a.semantic_correspondence.S03.gates.Q_hist.pointer="/return_criteria","S-03 guarantee");
 run("S-03","automatic repair",(a,b)=>b.outcome="REPAIR","S-03 no automatic");
 run("S-03","automatic admission",(a,b)=>b.outcome="CERTIFIED_ADMIT","S-03 no automatic");
 return tests;
}
const root=resolve(process.argv[2]||'.');
const t=JSON.parse(readFileSync(new URL('./traceability.json',import.meta.url),'utf8'));
const hash=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const readPinned=(key)=>{
 const p=t.semantic_correspondence.source_pins[key];const raw=readFileSync(resolve(root,p.path));
 const canonical=Buffer.from(raw.toString('utf8').replace(/\r\n/g,'\n'),'utf8');
 if(hash(raw)===p.blob_sha)return {text:raw.toString('utf8'),normalization:'none'};
 if(hash(canonical)===p.blob_sha)return {text:canonical.toString('utf8'),normalization:'CRLF to LF; canonical Git blob only'};
 throw Error('source blob mismatch '+key);
};
const inputs=Object.fromEntries(['context','intervention','sysml','kerml'].map(k=>[k,readPinned(k)]));
const tests=controls(t,JSON.parse(inputs.context.text),JSON.parse(inputs.intervention.text));
console.log(JSON.stringify({passed:tests.filter(x=>x.pass).length,total:tests.length,source_binding:Object.fromEntries(Object.entries(inputs).map(([k,v])=>[k,v.normalization])),tests},null,2));
process.exitCode=tests.every(x=>x.pass)?0:1;
