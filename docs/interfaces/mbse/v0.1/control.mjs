import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
function contentCheck(s,k,t,c,f,m){
 const errors=[],assert=(p,x)=>{if(!p)errors.push(x);};
 const pointer=(o,p)=>p.split("/").slice(1).reduce((a,b)=>a?.[b.replaceAll("~1","/").replaceAll("~0","~")],o);
 const names=new Set([...s.matchAll(/\b(?:part def|item def|requirement def|action def|enum def|item)\s+([A-Za-z]\w*)\b/g)].map(x=>x[1]));
 const knames=new Set([...k.matchAll(/\b(?:class|feature)\s+([A-Za-z]\w*)\b/g)].map(x=>x[1]));
 const ports=new Set(m.rows.map(x=>x.id));
 const mandatory=[...Object.keys(c.requirements),...Object.keys(f.requirements),...Object.keys(c.obligations),...Object.keys(f.obligations),...Object.keys(c.return_criteria),"Q_admit","Q_hist","E1","E2","D1-D2","I1-C1","Vertical"];
 assert(t.rows.length===mandatory.length&&new Set(t.rows.map(x=>x.id)).size===mandatory.length&&mandatory.every(id=>t.rows.some(x=>x.id===id)),"trace coverage");
 for(const r of t.rows){
  assert(r.owner&&r.criterion&&r.model_revision==="0.1"&&r.transition&&r.assertion&&r.check&&r.result&&r.evidence.every(x=>t.sources[x]),"trace fields "+r.id);
  assert(r.models.every(x=>names.has(x.split("::").at(-1)))&&r.ports.every(x=>ports.has(x)),"trace reference "+r.id);
  assert(t.sources[r.source]&&(!["context","intervention"].includes(r.source)||pointer(r.source==="context"?c:f,r.pointer)!==undefined),"trace source "+r.id);
  if(Object.hasOwn(c.requirements,r.id)||Object.hasOwn(f.requirements,r.id)){const orig=(c.requirements[r.id]||f.requirements[r.id]);assert(r.criterion===orig.requirement&&r.owner===(orig.owner||orig.owner_and_evidence)&&r.result==="OPEN","requirement drift "+r.id);}
  if(Object.hasOwn(c.obligations,r.id)||Object.hasOwn(f.obligations,r.id))assert(r.result==="OPEN","PO/HIST promotion "+r.id);
 }
 for(const p of t.projection)assert(names.has(p.sysml.split("::").at(-1))&&knames.has(p.kerml),"projection target");
 assert(/item def DamageRecord :> ModelRecord/.test(s)&&/item def StateRecord :> ModelRecord/.test(s)&&/class DamageRecord specializes ModelRecord/.test(k)&&/class StateRecord specializes ModelRecord/.test(k),"D/C typed roles");
 assert(/ref item damage : DamageRecord;/.test(s)&&/ref item currentState : StateRecord;/.test(s)&&/feature damage : DamageRecord;/.test(k)&&/feature currentState : StateRecord;/.test(k),"D/I/C reference roles");
 assert(/connect digital\.V12 to engineer\.V12;/.test(s)&&/connect engineer\.V17 to digital\.V17;/.test(s)&&/port V12 : ~ContextPort;/.test(s)&&/port V17 : ~InterventionPort;/.test(s),"port/direction");
 const en=s.match(/enum def Outcome\s*\{([^}]+)\}/)?.[1]||"";
 assert(JSON.stringify([...en.matchAll(/enum\s+(\w+);/g)].map(x=>x[1]))===JSON.stringify(["CERTIFIED_ADMIT","REPAIR","ENGINEER_CONTEXT"]),"operational enum");
 assert(c.outcome==="ENGINEER_CONTEXT"&&c.authorization===false&&c.return_ready===false&&c.repeat.flag===null&&Object.values(c.identity).every(v=>v===null)&&/outcome = Outcome::ENGINEER_CONTEXT/.test(s)&&/ready = false;/.test(s)&&!/outcome = Outcome::(?:CERTIFIED_ADMIT|REPAIR)/.test(s),"context boundary");
 assert(c.query.N_cycles===null&&c.query.H_flight_hours===null&&c.query.D_utc===null,"unknown horizon");
 assert(t.semantic_boundaries.atomic_G4==="OPEN"&&t.semantic_boundaries.general_as_of==="OPEN"&&t.semantic_boundaries.vertical==="OPEN"&&t.semantic_boundaries.real_validation==="OPEN","open boundaries");
 assert(t.rows.find(x=>x.id==="Q_hist")?.transition!==t.rows.find(x=>x.id==="Q_admit")?.transition,"gate separation");
 const slice=(tick)=>{const available=f.damage_history.filter(x=>x.t_known<=tick&&x.assessment.evidence_ids.every(id=>f.evidence.some(e=>e.id===id&&e.t_known<=tick)));const d=available.at(-1),cs=f.current_model,ev=f.event;const pre=ev.before.t_known<=tick?ev.before.thickness.representation.values:null;return {tick,D:d?"D"+d.revision:null,C:cs.t_known<=tick?"C1":null,I:ev.t_known<=tick?"I1":null,pre,corrosion:f.evidence.find(x=>x.id===ev.corrosion.source)?.t_known<=tick?ev.corrosion.quantity.representation.values:null};};
 assert(JSON.stringify([0,1,2].map(slice))===JSON.stringify(t.slices),"as-of slices");
 const part=(n)=>s.match(new RegExp("item "+n+" : [^\\n]+\\{([\\s\\S]*?)\\n        \\}"))?.[1]||"";
 for(const [n,record] of [["D1",f.damage_history[0]],["D2",f.damage_history[1]],["C1",f.current_model],["I1",f.event]]){const b=part(n);assert(b.includes("t_state = "+record.t_state+";")&&b.includes("t_known = "+record.t_known+";"),"time mapping "+n);}
 assert(part("D1").includes('valueStatus = "unknown";')&&!part("D1").includes("corrosionLossUm =")&&!part("D1").includes("sufficient = true"),"unknown D1");
 assert(part("D2").includes("corrosionLossUm = (200, 0);")&&part("C1").includes("thicknessUm = (700, 1000);")&&part("I1").includes("removalUm = (100, 0);"),"fixture values");
 const pre=f.event.before.thickness.representation.values,post=f.event.after.thickness.representation.values,p=f.event.corrosion.quantity.representation.values,r=f.event.removed_remaining_metal.quantity.representation.values;
 assert(f.event.corrosion.loss_id!==f.event.removed_remaining_metal.loss_id&&pre.every((x,i)=>x===f.nominal_um[i]-p[i]&&post[i]===x-r[i]),"loss ledger");
 assert(f.damage_history[0].assessment.sufficient===null&&f.current_model.assessment.sufficient===true&&f.joint_sufficient===null&&f.repeat.flag===null&&f.RETURN_READY===false,"separate sufficient");
 return errors;
}
function controls(s,k,t,c,f,m){
 const tests=[],clone=x=>JSON.parse(JSON.stringify(x));function run(name,change,expect){let a={s,k,t:clone(t),c:clone(c),f:clone(f),m:clone(m)};if(change)change(a);const errors=contentCheck(a.s,a.k,a.t,a.c,a.f,a.m);tests.push({name,pass:(errors.length===0)===expect,errors});}
 run("baseline source/trace/representation",null,true);
 run("missing R trace",x=>x.t.rows=x.t.rows.filter(r=>r.id!=="R2"),false);
 run("wrong model version",x=>x.t.rows[0].model_revision="0.9",false);
 run("missing typed target",x=>x.t.rows[0].models.push("AbsentType"),false);
 run("wrong port",x=>x.t.rows[0].ports.push("V99"),false);
 run("swap D/C SysML",x=>x.s=x.s.replace("ref item damage : DamageRecord","ref item damage : StateRecord"),false);
 run("swap D/C KerML",x=>x.k=x.k.replace("feature damage : DamageRecord","feature damage : StateRecord"),false);
 run("wrong port conjugation",x=>x.s=x.s.replace("port V12 : ~ContextPort;","port V12 : ContextPort;"),false);
 run("drop UNKNOWN",x=>x.s=x.s.replace('valueStatus = "unknown"','valueStatus = "assumed"'),false);
 run("late evidence moved to early model",x=>x.s=x.s.replace("t_known = 2;","t_known = 0;"),false);
 run("late data in early slice",x=>x.t.slices[1].D="D2",false);
 run("false repair",x=>x.s=x.s.replace("outcome = Outcome::ENGINEER_CONTEXT","outcome = Outcome::REPAIR"),false);
 run("close open PO",x=>x.t.rows.find(r=>r.id==="PO-JOINT").result="PASS",false);
 run("double loss",x=>x.f.event.after.thickness.representation.values[0]=500,false);
 run("merge gates",x=>x.t.rows.find(r=>r.id==="Q_hist").transition=x.t.rows.find(r=>r.id==="Q_admit").transition,false);
 return tests;
}
const root=resolve(process.argv[2]||'.');const dir=new URL('./',import.meta.url);const read=n=>readFileSync(new URL(n,dir),'utf8');const t=JSON.parse(read('traceability.json'));const load=k=>JSON.parse(readFileSync(resolve(root,t.sources[k].path),'utf8'));const tests=controls(read('CanonMBSE.sysml'),read('CanonKernel.kerml'),t,load('context'),load('intervention'),load('matrix'));console.log(JSON.stringify({passed:tests.filter(x=>x.pass).length,total:tests.length,tests},null,2));process.exitCode=tests.every(x=>x.pass)?0:1;
