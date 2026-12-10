import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {validate,tests} from './validate.mjs';
function control(f,validate,tests){
 const cp=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),original=cp(f),checks=[];
 const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const unknown=reason=>({status:'UNKNOWN',reason});
 const knownTime=(x,k)=>x&&Number.isSafeInteger(x.t_state)&&Number.isSafeInteger(x.t_known)&&0<=x.t_state&&x.t_state<=x.t_known&&x.t_known<=k;
 // Only the explicitly named direct references of this two-cell fixture.
 // A slice is a diagnostic receipt, never a new intervention or C2 input.
 function cut(a,k){
  const e=new Map(a.evidence.map(x=>[x.id,x]));
  const ref=id=>e.size===a.evidence.length&&typeof id==='string'&&knownTime(e.get(id),k);
  const refs=ids=>Array.isArray(ids)&&ids.length>0&&ids.every(ref);
  const select=(record,ids,hasTime=true)=>record&&(!hasTime||knownTime(record,k))&&refs(ids)?cp(record):unknown('record or required direct source not available at cut');
  const visibleModels=a.damage_history.filter(x=>knownTime(x,k)).map(m=>select(m,m.assessment?.evidence_ids));
  const i=a.event, c=a.current_model;
  const event=knownTime(i,k)&&ref(i.source)?{
   id:i.id,identity:cp(i.identity),spatial:cp(i.spatial),t_state:i.t_state,t_known:i.t_known,operation:i.operation,source:i.source,
   historical_model_id:i.historical_model_id,current_model_id:i.current_model_id,
   before:select(i.before,[i.before?.source]),after:select(i.after,[i.after?.source]),
   corrosion:select(i.corrosion,[i.corrosion?.source],false),removed_remaining_metal:select(i.removed_remaining_metal,[i.removed_remaining_metal?.source],false),residual_damage:cp(i.residual_damage)
  }:unknown('intervention or source not available');
  const current=select(c,c?.assessment?.evidence_ids);
  const evidence=a.evidence.filter(x=>ref(x.id)).map(cp);
  const history=a.history.filter(x=>x.id==='O0'?ref('O0'):x.id===i?.id?event.id===i.id:visibleModels.some(m=>m.id+'@'+m.revision===x.id)).map(cp);
  return {tick:k,identity:cp(a.identity),reference_datum:cp(a.spatial),evidence,history,damage_history:visibleModels,current_model:current,event,
   repeat:cp(a.repeat),joint_sufficient:a.joint_sufficient,obligations:cp(a.obligations),operational_outcome:a.operational_outcome,RETURN_READY:false,authorization:false,Q_hist_executed:false,Q_admit_executed:false};
 }
 const v=validate(f,original),t=tests(f);
 check('pinned fixture validated',v.valid&&!v.RETURN_READY&&!v.authorization,v);
 check('published tests',t.length===22&&t.every(x=>x.pass),{passed:t.filter(x=>x.pass).length,total:t.length});
 const slices=[0,1,2].map(k=>cut(f,k)),[s0,s1,s2]=slices;
 const ids=s=>s.evidence.map(x=>x.id).sort();
 const val=q=>q?.representation?.values;
 const absent=x=>x?.status==='UNKNOWN';
 check('tick0 observation only and D1 unknown',eq(ids(s0),['O0'])&&s0.damage_history.length===1&&s0.damage_history[0].quantity.status==='unknown'&&absent(s0.current_model)&&absent(s0.event)&&eq(s0.history.map(x=>x.id),['O0']));
 check('tick1 event preserved; before and corrosion blocked',eq(ids(s1),['E-op','E-post','O0'])&&s1.event.id==='I1'&&absent(s1.event.before)&&absent(s1.event.corrosion)&&eq(val(s1.event.removed_remaining_metal.quantity),[100,0])&&eq(s1.history.map(x=>x.id),['O0','I1']));
 check('tick1 C1 and D1 separate',s1.damage_history.length===1&&s1.damage_history[0].quantity.status==='unknown'&&s1.damage_history[0].assessment.sufficient===null&&s1.current_model.id==='C'&&eq(val(s1.current_model.quantity),[700,1000])&&s1.current_model.assessment.sufficient===true&&s1.event.after.version==='G1');
 check('tick2 late revision and sources',eq(ids(s2),['E-op','E-post','E-pre','O0'])&&s2.damage_history.length===2&&s2.damage_history[1].revision===2&&s2.damage_history[1].t_state===0&&s2.damage_history[1].t_known===2&&eq(val(s2.damage_history[1].quantity),[200,0])&&eq(val(s2.event.before.thickness),[800,1000])&&eq(val(s2.event.corrosion.quantity),[200,0])&&eq(s2.history,f.history));
 check('old revisions and early sources retained',eq(s0.damage_history[0],s2.damage_history[0])&&eq(s1.current_model,s2.current_model)&&s1.evidence.every(x=>s2.evidence.some(y=>eq(x,y)))&&s1.history.every((x,j)=>eq(x,s2.history[j])));
 // Remove every late record physically, then re-evaluate the same earlier cut.
 const prefix=cp(f);prefix.evidence=prefix.evidence.filter(x=>x.t_known<=1);prefix.damage_history=prefix.damage_history.filter(x=>x.t_known<=1);prefix.history=prefix.history.filter(x=>x.id!=='D@2');delete prefix.event.before;delete prefix.event.corrosion;
 check('early cut independent of late extension',eq(cut(prefix,1),s1)&&eq(cut(prefix,0),s0));
 let m=cp(f);m.event.before.t_known=1;
 check('container or nested early timestamp cannot authorize late source',!validate(m).valid&&absent(cut(m,1).event.before)&&absent(cut(m,1).event.corrosion)&&cut(m,1).event.id==='I1');
 m=cp(f);m.damage_history[0].assessment.evidence_ids.push('E-pre');
 check('future source in early decision rejected',!validate(m).valid&&absent(cut(m,0).damage_history[0]));
 m=cp(f);m.evidence=m.evidence.filter(x=>x.id!=='E-pre');
 check('missing required source blocked',!validate(m).valid&&absent(cut(m,2).event.before)&&absent(cut(m,2).event.corrosion)&&absent(cut(m,2).damage_history[1])&&cut(m,2).event.id==='I1');
 m=cp(f);m.evidence.find(x=>x.id==='E-pre').t_known=null;
 check('unknown source availability blocked',!validate(m).valid&&absent(cut(m,2).event.before)&&absent(cut(m,2).event.corrosion)&&absent(cut(m,2).damage_history[1]));
 check('datum identity and geometry roles preserved',slices.every(s=>eq(s.identity,f.identity)&&eq(s.reference_datum,f.spatial))&&[...s2.damage_history,s2.current_model,s2.event].every(x=>eq(x.identity,f.identity)&&eq(x.spatial,f.spatial))&&f.spatial.geometry_version==='G0'&&s2.event.after.version==='G1'&&s2.current_model.id!==s2.damage_history[0].id);
 const p=val(s2.event.corrosion.quantity),n=val(s2.event.removed_remaining_metal.quantity),pre=val(s2.event.before.thickness),post=val(s2.event.after.thickness),sub=(a,b)=>a.map((x,j)=>x-b[j]);
 check('single accounting of each loss',eq(sub(f.nominal_um,p),pre)&&eq(sub(pre,n),post)&&eq(post,val(s2.current_model.quantity))&&n.every((x,j)=>x<=pre[j])&&s2.event.corrosion.loss_id!==s2.event.removed_remaining_metal.loss_id);
 check('shared provenance not independent',s2.event.before.source===s2.event.corrosion.source&&s2.damage_history[1].assessment.evidence_ids.includes(s2.event.before.source)&&s2.current_model.assessment.evidence_ids.includes(s2.event.after.source)&&s2.evidence.length===4);
 m=cp(f);m.current_model.quantity.representation.values=[500,1000];m.event.after.thickness.representation.values=[500,1000];check('double subtraction rejected',!validate(m).valid);
 const u=()=>({status:'unknown',representation:{kind:'unknown',reason:'not established'},guarantee:'none'});
 m=cp(f);m.current_model.quantity=u();m.current_model.assessment.sufficient=null;m.event.after.thickness=u();check('partial C keeps D',validate(m).valid&&cut(m,2).current_model.assessment.sufficient===null&&eq(cut(m,2).damage_history,s2.damage_history));
 m=cp(f);m.damage_history[1].quantity=u();m.damage_history[1].assessment.sufficient=null;m.event.corrosion.quantity=u();check('partial D keeps C',validate(m).valid&&cut(m,2).damage_history[1].assessment.sufficient===null&&eq(cut(m,2).current_model,s2.current_model));
 const alt=sub(pre,[n[1],n[0]]),overlap=Math.min(...post),disjoint=Math.min(...alt),lo=Math.min(overlap,disjoint),hi=Math.max(overlap,disjoint),width=hi-lo;
 const metrics={scalar_only_baseline_um:[lo,hi],overlap:{post_um:post,min_um:overlap,E:1-0/width,delta_lower_um:overlap-lo},disjoint:{post_um:alt,min_um:disjoint,E:1-0/width,delta_lower_um:disjoint-lo},full_fixture_C:{baseline_um:[Math.min(...val(s1.current_model.quantity)),Math.min(...val(s1.current_model.quantity))],E:null,reason:'zero baseline width; E not applicable',delta_lower_um:Math.min(...val(s2.current_model.quantity))-Math.min(...val(s1.current_model.quantity))}};
 check('information and directed gain differ',Math.max(...p)===200&&Math.max(...n)===100&&overlap===700&&disjoint===800&&width===100&&metrics.overlap.E===1&&metrics.disjoint.E===1&&metrics.overlap.delta_lower_um===0&&metrics.disjoint.delta_lower_um===100&&metrics.full_fixture_C.delta_lower_um===0,metrics);
 check('UNKNOWN and no physical or joint sufficiency',slices.every(s=>s.joint_sufficient===null&&s.repeat.flag===null&&Object.values(s.obligations).every(x=>x==='OPEN')&&s.evidence.every(x=>x.qualification===null))&&s2.event.residual_damage.status==='unknown'&&s2.current_model.quantity.guarantee==='none'&&s2.damage_history.every(x=>x.quantity.guarantee==='none'));
 check('registration is not either gate or authorization',slices.every(s=>s.operational_outcome==='ENGINEER_CONTEXT'&&!s.RETURN_READY&&!s.authorization&&!s.Q_hist_executed&&!s.Q_admit_executed)&&s1.event.id==='I1');
 check('original archive unchanged',eq(f,original));
 return {scope:'fixed two-cell fixture; direct references only, not general as-of',passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),checks,slices,metrics,open:['HIST-ANCHOR','HIST-TRANSFER','HIST-JOINT','HIST-RECORD','general transitive as-of and trusted immutable journal','PO-RETURN and atomic replay','physical guarantees','vertical composition not activated']};
}
const read=n=>readFileSync(new URL(n,import.meta.url));
const blob=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const fb=read('fixture.json'),vb=read('validate.mjs');
if(blob(fb)!=='8bba07f836f1766faf61535a16ccea296233bdff'||blob(vb)!=='9288cca413de2d4342563be7c93ca2229bc35057')throw Error('pinned input mismatch');
const report=control(JSON.parse(fb),validate,tests);
console.log(JSON.stringify(report,null,2));
if(!report.pass)process.exitCode=1;
