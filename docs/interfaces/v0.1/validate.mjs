// C2-only checker. Not a general JSON Schema implementation, proof, or certification gate.
import {readFileSync} from 'node:fs';
function checkAll(s,b){
 const errors=[]; const fail=(where,msg)=>errors.push(where+": "+msg);
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 function shape(rule,v,p,errs){
   const bad=m=>errs.push(p+": "+m);
   if(rule.$ref)return shape(s.$defs[rule.$ref.split("/").pop()],v,p,errs);
   if(rule.oneOf){const count=rule.oneOf.filter(r=>{let e=[];shape(r,v,p,e);return !e.length}).length;if(count!==1)bad("oneOf match count "+count);return;}
   if(Object.hasOwn(rule,"const")&&!eq(rule.const,v))bad("const");
   if(rule.enum&&!rule.enum.some(x=>eq(x,v)))bad("enum");
   const ty=rule.type;
   if(ty==="object"){if(v===null||typeof v!=="object"||Array.isArray(v)){bad("object required");return;}for(const k of rule.required||[])if(!Object.hasOwn(v,k))bad("missing "+k);for(const [k,x] of Object.entries(v)){if(rule.properties[k])shape(rule.properties[k],x,p+"."+k,errs);else if(rule.additionalProperties===false)bad("extra "+k)}}
   else if(ty==="array"){if(!Array.isArray(v)){bad("array required");return;}if(v.length<(rule.minItems??0)||v.length>(rule.maxItems??Infinity))bad("array size");v.forEach((x,i)=>shape(rule.items,x,p+"["+i+"]",errs));}
   else if(ty==="string"){if(typeof v!=="string"){bad("string required");return;}if(v.length<(rule.minLength??0)||rule.pattern&&!new RegExp(rule.pattern).test(v))bad("string constraint");}
   else if(ty==="number"||ty==="integer"){if(typeof v!=="number"||!Number.isFinite(v)||ty==="integer"&&!Number.isInteger(v)||v<(rule.minimum??-Infinity))bad("number constraint");}
   else if(ty==="boolean"&&typeof v!=="boolean")bad("boolean required");
   else if(ty==="null"&&v!==null)bad("null required");
 }
 shape(s,b,"$",errors);
 if(errors.length)return errors;
 const unique=(xs)=>new Set(xs).size===xs.length;
 const sorted=xs=>[...xs].sort();
 const validTime=x=>Number.isFinite(Date.parse(x))&&new Date(x).toISOString().replace(".000Z","Z")===x;
 const visitTime=(x,p)=>{if(x&&typeof x==="object")for(const [k,v] of Object.entries(x)){if(typeof v==="string"&&(/_at$|_cutoff$|^as_of$|^origin$|^D_utc$/.test(k))&&!validTime(v))fail(p+"."+k,"invalid UTC");else if(typeof v==="object")visitTime(v,p+"."+k)}};
 visitTime(b,"$");
 const em=new Map(b.evidence.map(e=>[e.id,e]));
 const refs=(ids,p)=>{for(const id of ids)if(!em.has(id))fail(p,"missing evidence "+id)};
 if(!unique(b.evidence.map(e=>e.id)))fail("evidence","duplicate ID");
 if(b.evidence.some(e=>e.status!=="synthetic"))fail("evidence","C2 requires synthetic status");
 const walk=(x,p)=>{if(x&&typeof x==="object")for(const [k,v] of Object.entries(x)){if(k.endsWith("evidence_ids")&&Array.isArray(v))refs(v,p+"."+k);else if(typeof v==="object")walk(v,p+"."+k)}};
 walk(b,"$");
 const tr=b.tree, tv=b.tree_versions, child=p=>Array.from({length:8},(_,i)=>p+i);
 const rootLengths=tr.root.hi.map((n,i)=>n-tr.root.lo[i]);
 if(rootLengths[0]<=0||!rootLengths.every(n=>n===rootLengths[0]))fail("tree","root must be cube");
 if(tv[0].parent_version!==null||tv[0].refined_parent!==null||!eq(sorted(tv[0].nodes),sorted(["",...child("")]))||!eq(sorted(tv[0].leaves),sorted(child(""))))fail("tree T1","invalid initial full refinement");
 const p=tv[1].refined_parent;
 if(tv[1].parent_version!==tv[0].version||tv[1].version===tv[0].version||!tv[0].leaves.includes(p)||!eq(sorted(tv[1].nodes),sorted([...tv[0].nodes,...child(p)]))||!eq(sorted(tv[1].leaves),sorted([...tv[0].leaves.filter(x=>x!==p),...child(p)])))fail("tree T2","not exactly one regular refinement");
 const box=pth=>{let lo=[...tr.root.lo],hi=[...tr.root.hi];for(const c of pth){let mid=lo.map((n,i)=>(n+hi[i])/2);for(let i=0;i<3;i++)if(Number(c)&(1<<i))lo[i]=mid[i];else hi[i]=mid[i];}return {lo,hi}};
 const intersects=(a,c)=>{let d=box(c);return a.hi.every((v,i)=>v>=d.lo[i]&&(a.lo[i]<d.hi[i]||d.hi[i]===tr.root.hi[i]&&a.lo[i]===d.hi[i]))};
 const tf=new Map(b.transforms.map(x=>[x.transform_id,x]));
 if(tf.size!==2)fail("transform","duplicate ID");
 function finding(f){
  let t=tf.get(f.transform_id),v=tv.find(x=>x.version===f.tree_version);
  if(f.tree_id!==tr.tree_id||!t||!v||f.transform_version!==t?.version||f.source_frame!==t?.source_frame||t?.target_frame!==tr.frame_id){fail(f.record_id,"tree/frame/version mismatch");return;}
  let d={lo:f.source_box.lo.map((x,i)=>x+t.translation_mm[i]-f.position_error_mm),hi:f.source_box.hi.map((x,i)=>x+t.translation_mm[i]+f.position_error_mm)};
  if(f.source_box.lo.some((x,i)=>x>f.source_box.hi[i])||!eq(d,f.canonical_envelope)||d.lo.some((x,i)=>x<tr.root.lo[i]||d.hi[i]>tr.root.hi[i]))fail(f.record_id,"coordinate envelope");
  let required=v.leaves.filter(c=>intersects(d,c));
  if(!eq(sorted(f.paths),sorted(required)))fail(f.record_id,"incomplete or excessive leaf coverage");
  if(!v.nodes.includes(f.area.support_path)||!f.paths.every(x=>x.startsWith(f.area.support_path))||f.area.error>f.area.value)fail(f.record_id,"aggregate support");
  if(!f.evidence_ids.some(id=>em.get(id)?.kind==="observation"&&em.get(id)?.scope===f.identity.finding_id&&em.get(id)?.owner==="EXTERNAL_INSPECTOR"))fail(f.record_id,"observation owner/scope");
 }
 b.original_findings.forEach(finding); b.locals.forEach(x=>finding(x.finding));
 const identKeys=b.locals.map(x=>x.finding.identity);
 for(const key of ["aircraft_id","component_instance_id","finding_id"])if(!unique(identKeys.map(x=>x[key])))fail("locals","mixed "+key);
 const [g0,g1]=b.global_updates;
 if(g0.version===g1.version||g0.parent_version!==null||g1.parent_version!==g0.version||g0.feedback_ids.length||Date.parse(g0.published_at)>Date.parse(g1.published_at)||!eq(sorted(g1.feedback_ids),sorted(b.locals.map(x=>x.feedback.id))))fail("CPCP","version chain or feedback mismatch");
 for(const g of [g0,g1]){
  if(g.weights_bp.reduce((a,b)=>a+b,0)!==10000||Date.parse(g.feedback_cutoff)>Date.parse(g.published_at)||!g.basis_evidence_ids.every(id=>em.get(id)?.owner==="CPCP_MASTER"&&em.get(id)?.version===g.version))fail(g.version,"global weight owner/version/cutoff");
 }
 for(const x of b.locals){
  const {finding:f,state,query:q,result:r,weights:l,feedback:fb,update_review:u}=x, id=f.identity, vs=q.versions;
  const orig=b.original_findings.find(o=>eq(o.identity,id));
  if(!orig||!eq(orig.area,f.area)||!eq(orig.source_box,f.source_box)||!eq(orig.canonical_envelope,f.canonical_envelope)||orig.observation_version!==f.observation_version||orig.observed_at!==f.observed_at||!eq(orig.evidence_ids,f.evidence_ids))fail(f.record_id,"refinement creates information or changes identity");
  if(![state.identity,q.identity,r.identity,fb.identity].every(y=>eq(y,id))||l.aircraft_id!==id.aircraft_id||l.component_instance_id!==id.component_instance_id||state.finding_record_id!==f.record_id||q.state_id!==state.id||r.query_id!==q.id||fb.result_id!==r.id||fb.finding_record_id!==f.record_id||fb.tree_id!==f.tree_id||fb.tree_version!==f.tree_version)fail(r.id,"identity or reference mismatch");
  if(!eq(vs,r.versions)||!eq(vs,fb.versions)||vs.tree!==f.tree_version||vs.geometry!==f.geometry_version||vs.observation!==f.observation_version||vs.state!==state.version||vs.history!==state.history_version||vs.global_model!==g0.model_version||vs.global_weights!==g0.version||vs.local_model!==l.model_version||vs.local_weights!==l.version||vs.architecture_sha!==b.canon_baseline_sha||vs.ss_sha!==b.ss_baseline_sha||vs.model_contract!==g0.combination_rule||!eq(q.scope,g0.scope)||!eq(r.scope,q.scope))fail(r.id,"wrong version/scope");
  if(l.weights_bp.reduce((a,b)=>a+b,0)!==10000||!l.evidence_ids.every(id=>em.get(id)?.scope===f.identity.aircraft_id&&em.get(id)?.version===l.version)||!eq(x.effective_weights_bp,g0.weights_bp.map((g,i)=>(g+l.weights_bp[i])/2)))fail(r.id,"local ownership/weight rule");
  if(Date.parse(g0.published_at)>Date.parse(r.assessed_at)||Date.parse(l.issued_at)>Date.parse(r.assessed_at)||Date.parse(f.observed_at)>Date.parse(state.as_of)||Date.parse(state.as_of)>Date.parse(r.assessed_at)||Date.parse(fb.sent_at)<Date.parse(r.assessed_at)||Date.parse(fb.sent_at)>Date.parse(g1.feedback_cutoff))fail(r.id,"time cut");
  const names=state.quantities.map(v=>v.name);if(!unique(names))fail(state.id,"duplicate quantity");
  for(const k of ["depth","residual_thickness","crack_size","flight_cycles","material_age"]){let z=state.quantities.find(v=>v.name===k);if(!z||z.status!=="unknown"||z.representation.kind!=="unknown")fail(state.id,k+" must remain unknown in C2")}
  for(const z of state.quantities){if((z.status==="unknown")!==(z.representation.kind==="unknown")||z.status==="unknown"&&z.guarantee!=="none"||z.status!=="unknown"&&!z.evidence_ids.length||z.representation.kind==="interval"&&z.representation.lo>z.representation.hi)fail(state.id,"quantity semantics");}
  if(q.requested_horizon.scenario_set_id!==q.scenario_set.id||q.requested_horizon.origin!==r.assessed_at||Date.parse(q.requested_horizon.D_utc)<=Date.parse(q.requested_horizon.origin))fail(q.id,"joint horizon request");
  if(r.outcome!=="ENGINEER_CONTEXT"||r.guarantee!=="none"||r.certified_horizon!==null||r.verified_horizon!==null||r.repair!==null||!r.open_obligations.includes("H_HORIZON")||!r.open_obligations.includes("INITIAL_STATE_COVERAGE")||state.compatibility!=="not_established")fail(r.id,"C2 physical decision not justified");
  if(!eq(r.repeat,fb.repeat)||r.repeat.flag!==(r.repeat.status==="confirmed")||r.repeat.status==="confirmed"&&(r.repeat.previous_finding_id===id.finding_id||!r.repeat.evidence_ids.some(e=>em.get(e)?.kind==="confirmed_outcome"&&em.get(e)?.scope===id.finding_id)))fail(r.id,"repeat classification");
  for(const ent of fb.entries){let e=em.get(ent.evidence_id);if(e?.kind!==ent.kind||e.scope!==id.finding_id&&e.scope!==id.aircraft_id)fail(fb.id,"feedback provenance/kind");}
  if(u.received_global_version!==g1.version||u.previous_result_id!==r.id||!eq(u.candidate_effective_weights_bp,g1.weights_bp.map((g,i)=>(g+l.weights_bp[i])/2)))fail(r.id,"update review versions");
 }
 return errors;
}
function controls(schema,fixture){
 const cases=[
 ["wrong coordinates",b=>b.locals[0].finding.source_frame="WRONG"],
 ["missing global version",b=>delete b.locals[0].query.versions.global_weights],
 ["unknown coerced to zero",b=>{let z=b.locals[0].state.quantities.find(q=>q.name==="depth");z.representation={kind:"scalar",value:0};z.status="derived";z.guarantee="conditional_bound";z.evidence_ids=["E-OBS-A"]}],
 ["aircraft mixing",b=>b.locals[0].result.identity.aircraft_id="DEMO-B"],
 ["fake renewal",b=>b.locals[0].update_review.automatically_extended=true],
 ["parent removed",b=>b.tree_versions[1].nodes=b.tree_versions[1].nodes.filter(x=>x!=="0")],
 ["child area invented",b=>b.locals[0].finding.area.child_allocation="uniform"],
 ["missing coverage",b=>b.locals[0].finding.paths.pop()],
 ["forecast as confirmed",b=>{b.evidence.find(x=>x.id==="E-REPEAT-A").kind="forecast"}],
 ["global issuer wrong",b=>b.global_updates[0].issuer="LOCAL_A"],
 ["unsupported admit",b=>b.locals[0].result.outcome="CERTIFIED_ADMIT"],
 ["unsupported repair",b=>b.locals[1].result.outcome="REPAIR"],
 ["repeat same finding flagged",b=>{b.locals[1].result.repeat.flag=true;b.locals[1].feedback.repeat.flag=true}],
 ["feedback from future",b=>b.locals[0].feedback.sent_at="2026-12-09T12:00:00Z"],
 ["mixed scenario horizon",b=>b.locals[0].query.requested_horizon.scenario_set_id="OTHER"],
 ["missing evidence",b=>b.locals[0].finding.evidence_ids=["DOES-NOT-EXIST"]],
 ["wrong effective weights",b=>b.locals[0].effective_weights_bp=[9999,1]]
 ];
 const pos=checkAll(schema,fixture);
 return {positive:{pass:pos.length===0,errors:pos},negative:cases.map(([name,mut])=>{const b=JSON.parse(JSON.stringify(fixture));mut(b);const errs=checkAll(schema,b);return {name,pass:errs.length>0,reason:errs[0]??null}})};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const schema=read('schema.json'), fixture=read('C2.json'), matrix=read('matrix.json'), passports=read('passports.json');
const report=controls(schema,fixture);
const matrixCheck={unique_ids:new Set(matrix.rows.map(r=>r.id)).size===matrix.rows.length,complete_fields:matrix.rows.every(r=>['owner','recipient','contract','scope','version','evidence'].every(k=>r[k].length>0)),rows:matrix.rows.length,passport_refs:passports.items.every(p=>p.output_ports.every(id=>matrix.rows.some(r=>r.id===id)))};
console.log(JSON.stringify({report,matrixCheck},null,2));
if(!report.positive.pass||report.negative.some(r=>!r.pass)||!matrixCheck.unique_ids||!matrixCheck.complete_fields||!matrixCheck.passport_refs)process.exitCode=1;
