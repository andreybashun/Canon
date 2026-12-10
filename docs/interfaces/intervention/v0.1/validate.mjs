import {readFileSync} from 'node:fs';
export function validate(p,prior=null){
 const errors=[],check=(x,m)=>{if(!x)errors.push(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),vec=x=>Array.isArray(x)&&x.length===2&&x.every(y=>Number.isSafeInteger(y)&&y>=0),val=q=>q?.representation?.kind==="exact_fixture"&&q.status==="assumed"&&q.guarantee==="none"&&vec(q.representation.values)?q.representation.values:null;
 const qOK=q=>val(q)!==null||(q?.status==="unknown"&&q.representation?.kind==="unknown"&&typeof q.representation.reason==="string"&&q.guarantee==="none"&&!Object.hasOwn(q.representation,"values"));
 const time=x=>Number.isSafeInteger(x.t_state)&&Number.isSafeInteger(x.t_known)&&x.t_state>=0&&x.t_known>=x.t_state;
 const refs=(ids,e)=>Array.isArray(ids)&&ids.length>0&&new Set(ids).size===ids.length&&ids.every(id=>e.has(id));
 const unique=a=>new Set(a).size===a.length;
 try{
  check(p.profile==="intervention/v0.1"&&p.dataset_kind==="synthetic"&&p.operational_outcome==="ENGINEER_CONTEXT"&&p.RETURN_READY===false&&p.authorization===false&&p.joint_sufficient===null,"scope/outcome promotion");
  check(Object.keys(p.requirements).sort().join()==="H-R1,H-R2,H-R3,H-R4,H-R5,H-R6"&&Object.keys(p.obligations).sort().join()==="HIST-ANCHOR,HIST-JOINT,HIST-RECORD,HIST-TRANSFER"&&Object.values(p.obligations).every(x=>x==="OPEN"),"lost requirements or false closure");
  check(p.repeat.status==="not_established"&&p.repeat.flag===null&&p.repeat.previous_finding_id===null&&p.repeat.evidence_ids.length===0,"repeat promoted");
  check(p.spatial.paths.join()==="0,1"&&p.spatial.registration_error_um===0&&vec(p.nominal_um),"invalid synthetic coordinate domain");
  const e=new Map(p.evidence.map(x=>[x.id,x]));
  check(e.size===p.evidence.length&&p.evidence.every(x=>time(x)&&x.qualification===null&&typeof x.source==="string"),"evidence identity/time/qualification");
  const ds=p.damage_history,c=p.current_model,i=p.event;
  check(ds.length>=2&&unique(ds.map(x=>x.revision))&&ds.every((x,j)=>x.id===ds[0].id&&x.t_state===ds[0].t_state&&(j===0||x.revision>ds[j-1].revision&&x.t_known>ds[j-1].t_known)),"historical revisions not retained");
  check(c.id!==ds[0].id&&i.historical_model_id===ds[0].id&&i.current_model_id===c.id,"models missing or substituted");
  for(const m of [...ds,c]){
   const a=m.assessment,known=val(m.quantity)!==null;
   check(time(m)&&eq(m.identity,p.identity)&&eq(m.spatial,p.spatial)&&qOK(m.quantity),"model identity/datum/time/quantity");
   check(refs(a.evidence_ids,e)&&a.evidence_ids.every(k=>e.get(k).t_known<=m.t_known),"late knowledge attributed to earlier model");
   check(a.query===(m.id===c.id?"Q-state-test":"Q-damage-test")&&a.functional===(m.id===c.id?"minimum remaining thickness in two cells":"spatial corrosion loss in two cells")&&a.area==="0,1"&&a.required_accuracy_um===0&&a.guarantee==="synthetic arithmetic only"&&a.sufficient===(known?true:null)&&Object.keys(p.obligations).every(k=>a.open_obligations.includes(k)),"false sufficiency or query substitution");
  }
  check(eq(i.identity,p.identity)&&eq(i.spatial,p.spatial)&&time(i)&&i.operation==="synthetic removal, no addition or replacement"&&e.has(i.source)&&e.get(i.source).t_state===i.t_state&&e.get(i.source).t_known<=i.t_known,"intervention identity/datum/time/source");
  check(i.before.id!==i.after.id&&i.before.version!==i.after.version&&time(i.before)&&time(i.after)&&i.before.t_state<i.t_state&&i.after.t_state===i.t_state&&c.t_state===i.after.t_state&&c.t_known===i.after.t_known&&ds[0].t_state===i.before.t_state&&eq(c.quantity,i.after.thickness),"state/event/model join");
  for(const s of [i.before,i.after])check(qOK(s.thickness)&&e.has(s.source)&&e.get(s.source).t_state===s.t_state&&e.get(s.source).t_known<=s.t_known,"snapshot evidence/time");
  check(qOK(i.corrosion.quantity)&&qOK(i.removed_remaining_metal.quantity)&&qOK(i.residual_damage)&&i.corrosion.loss_id!==i.removed_remaining_metal.loss_id&&e.has(i.corrosion.source)&&e.has(i.removed_remaining_metal.source),"loss attribution");
  const d=val(ds.at(-1).quantity),cor=val(i.corrosion.quantity),pre=val(i.before.thickness),post=val(i.after.thickness),r=val(i.removed_remaining_metal.quantity);
  if(d&&cor)check(eq(d,cor),"historical damage vs corrosion mismatch in this one-pit fixture");
  if(cor&&pre)check(pre.every((x,j)=>x===p.nominal_um[j]-cor[j]),"pre-state ledger mismatch");
  if(pre&&r)check(r.every((x,j)=>x<=pre[j]),"removal not subset of remaining metal");
  if(pre&&post&&r)check(post.every((x,j)=>x===pre[j]-r[j]),"double subtraction or inconsistent post-state");
  check(unique(p.history.map(x=>x.id))&&p.history.some(x=>x.id===i.id)&&p.history.some(x=>x.id==="O0")&&ds.slice(1).every(x=>p.history.some(y=>y.id===x.id+"@"+x.revision)),"lost history/event/revision");
  if(prior){
   check(eq(p.source,prior.source)&&eq(p.requirements,prior.requirements)&&eq(p.hist_definition,prior.hist_definition)&&eq(p.hist_gate,prior.hist_gate),"source requirements/gate changed");
   check(eq(p.identity,prior.identity)&&eq(p.spatial,prior.spatial)&&prior.history.every((x,j)=>eq(x,p.history[j]))&&prior.damage_history.every((x,j)=>eq(x,ds[j]))&&prior.evidence.every((x,j)=>eq(x,p.evidence[j])),"prior record overwritten");
  }
 }catch(e){errors.push("malformed or missing record");}
 return {valid:errors.length===0,errors,RETURN_READY:false,authorization:false};
}
export function tests(f){
 const copy=x=>JSON.parse(JSON.stringify(x)),results=[];
 const add=(name,mut,expected,prior=null)=>{let x=copy(f);if(mut)mut(x);const r=validate(x,prior);results.push({name,pass:r.valid===expected&&!r.RETURN_READY&&!r.authorization,valid:r.valid,first_error:r.errors[0]||null});};
 const unk=()=>({status:"unknown",representation:{kind:"unknown",reason:"not established"},guarantee:"none"});
 add("two linked independent synthetic models",null,true);
 add("historical model lost",x=>x.damage_history=[],false);
 add("historical revision lost",x=>x.damage_history.shift(),false);
 add("models substituted",x=>x.current_model.id="D",false);
 add("double counted corrosion",x=>{x.current_model.quantity.representation.values=[500,1000];x.event.after.thickness.representation.values=[500,1000];},false);
 add("duplicate loss ID",x=>x.event.removed_remaining_metal.loss_id=x.event.corrosion.loss_id,false);
 add("wrong datum",x=>x.current_model.spatial.frame_id="OTHER",false);
 add("wrong identity",x=>x.current_model.identity.component_instance_id="OTHER",false);
 add("late evidence attributed to early decision",x=>x.damage_history[0].assessment.evidence_ids.push("E-pre"),false);
 add("physical/knowledge times mixed",x=>x.damage_history[1].t_state=2,false);
 add("UNKNOWN falsely sufficient",x=>x.damage_history[0].assessment.sufficient=true,false);
 add("history missing event",x=>x.history.splice(1,1),false);
 add("false HIST closure",x=>x.obligations["HIST-JOINT"]="CLOSED",false);
 add("false RETURN_READY",x=>x.RETURN_READY=true,false);
 add("partial current state retained independently",x=>{x.current_model.quantity=unk();x.current_model.assessment.sufficient=null;x.event.after.thickness=unk();},true);
 add("partial historical reconstruction retained independently",x=>{x.damage_history[1].quantity=unk();x.damage_history[1].assessment.sufficient=null;x.event.corrosion.quantity=unk();},true);
 add("UNKNOWN not zero",x=>x.damage_history[0].quantity.representation.values=[0,0],false);
 add("removal exceeds remaining metal",x=>x.event.removed_remaining_metal.quantity.representation.values=[900,0],false);
 add("previous record overwritten",x=>x.damage_history[0].assessment.criterion="changed",false,f);
 add("original history roundtrip",null,true,f);
 add("disjoint spatial support",x=>{x.event.removed_remaining_metal.quantity.representation.values=[0,100];x.event.after.thickness.representation.values=[800,900];x.current_model.quantity.representation.values=[800,900];},true);
 const a=Math.min(...f.current_model.quantity.representation.values), b=Math.min(800,900);
 results.push({name:"section 6.2 arithmetic: same maxima 200/100, overlap 700 vs disjoint 800 um",pass:a===700&&b===800&&b-a===Math.min(200,100),overlap_um:a,disjoint_um:b});
 return results;
}
const fixture=JSON.parse(readFileSync(new URL('./fixture.json',import.meta.url),'utf8'));
if(process.argv[2]==='--self-test'){const results=tests(fixture);console.log(JSON.stringify(results,null,2));process.exitCode=results.every(x=>x.pass)?0:1;}else if(process.argv[2]){try{const r=validate(JSON.parse(readFileSync(process.argv[2],'utf8')),fixture);console.log(JSON.stringify(r,null,2));process.exitCode=r.valid?0:1;}catch(e){console.error(e.message);process.exitCode=1;}}
