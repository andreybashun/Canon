import {readFileSync} from 'node:fs';
function evaluateInternal(prior,p,review){
 const errors=[];
 const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 const str=x=>typeof x==="string"&&x.trim().length>0;
 const sha=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 const eq=(a,b)=>{if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const k=Object.keys(a);return k.length===Object.keys(b).length&&k.every(t=>Object.hasOwn(b,t)&&eq(a[t],b[t]));};
 const keys=(x,k)=>obj(x)&&Object.keys(x).length===k.length&&k.every(y=>Object.hasOwn(x,y));
 const list=x=>Array.isArray(x)&&x.every(str)&&new Set(x).size===x.length;
 const utc=x=>str(x)&&/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(x)&&!Number.isNaN(Date.parse(x))&&new Date(x).toISOString().replace(".000Z","Z")===x;
 const check=(v,e)=>{if(!v)errors.push(e);};
 const R=Object.keys(prior.requirements),PO=Object.keys(prior.obligations),G=["G1","G2","G3","G4"];
 const result=(format,g)=>({format_valid:format,checks:g,RETURN_READY:format&&G.every(k=>g[k]===true),authorization:false,errors});
 const no=()=>Object.fromEntries(G.map(k=>[k,false]));
 if(!keys(p,["profile","original_context","request_id","request_revision","identity","versions","query","spatial","history","repeat","conditions_ref","evidence","requirement_evidence","assessment","conflict","change_reason"])) {errors.push("closed return packet shape");return result(false,no());}
 check(p.profile===prior.profile&&p.request_id===prior.request_id&&eq(p.original_context,prior),"original context/request not preserved");
 check(Number.isInteger(p.request_revision)&&p.request_revision>1,"explicit new query revision required for this parameterized original");
 check(keys(p.identity,Object.keys(prior.identity))&&Object.values(p.identity).every(str),"actual identity required");
 check(keys(p.versions,Object.keys(prior.versions))&&Object.values(p.versions).every(str),"actual versions required");
 const q=p.query;
 check(keys(q,["N_cycles","H_flight_hours","D_utc","origin","criterion","U","termination_conditions"])&& (q.N_cycles===null||(Number.isInteger(q.N_cycles)&&q.N_cycles>=0))&&(q.H_flight_hours===null||(Number.isFinite(q.H_flight_hours)&&q.H_flight_hours>=0))&&utc(q.D_utc)&&utc(q.origin)&&Date.parse(q.D_utc)>Date.parse(q.origin)&&str(q.criterion)&&str(q.U)&&str(q.termination_conditions),"concrete joint query absent or invalid");
 check(keys(p.spatial,["tree_id","paths","transform_id","observation_ref","uncertainty_ref"])&&str(p.spatial.tree_id)&&Array.isArray(p.spatial.paths)&&p.spatial.paths.length>0&&new Set(p.spatial.paths).size===p.spatial.paths.length&&p.spatial.paths.every(x=>typeof x==='string'&&/^[0-7]*$/.test(x))&&str(p.spatial.transform_id)&&str(p.spatial.observation_ref)&&str(p.spatial.uncertainty_ref),"spatial observation/provenance absent");
 check(Array.isArray(p.history)&&p.history.length>prior.history.events.length&&prior.history.events.every((v,i)=>eq(v,p.history[i]))&&p.history.every(x=>keys(x,["id","source","detail"])&&Object.values(x).every(str))&&new Set(p.history.map(x=>x.id)).size===p.history.length,"history not append-only/traceable");
 check(keys(p.repeat,["status","flag","previous_finding_id","evidence_ids","reason"])&&str(p.repeat.reason)&&list(p.repeat.evidence_ids)&&((p.repeat.status==="not_established"&&p.repeat.flag===null&&p.repeat.previous_finding_id===null)||(p.repeat.status==="confirmed"&&p.repeat.flag===true&&str(p.repeat.previous_finding_id)&&p.repeat.previous_finding_id!==p.identity?.finding_id&&p.repeat.evidence_ids.length>0)||(p.repeat.status==="not_repeat_same_finding"&&p.repeat.flag===false&&p.repeat.evidence_ids.length>0)),"repeat unknown/confirmed provenance invalid");
 check(str(p.conditions_ref)&&str(p.change_reason),"conditions/change reason absent");
 check(Array.isArray(p.evidence)&&p.evidence.length>0&&p.evidence.every(x=>keys(x,["id","source","sha256","configuration_id","conditions_ref","request_revision"])&&str(x.id)&&str(x.source)&&sha(x.sha256)&&x.configuration_id===p.identity?.configuration_id&&x.conditions_ref===p.conditions_ref&&x.request_revision===p.request_revision)&&new Set(p.evidence.map(x=>x.id)).size===p.evidence.length,"evidence missing/mixed scope");
 const ev=new Map(Array.isArray(p.evidence)?p.evidence.filter(obj).map(x=>[x.id,x]):[]);
 const refs=x=>list(x)&&x.length>0&&x.every(k=>ev.has(k));
 check(keys(p.requirement_evidence,R)&&R.every(k=>refs(p.requirement_evidence[k])),"R1-R6 references incomplete");
 check(refs(p.requirement_evidence?.R6)&&p.requirement_evidence.R6.some(k=>R.slice(0,5).every(r=>!p.requirement_evidence[r]?.includes(k))),"distinct joint evidence absent");
 check(p.repeat?.evidence_ids?.every(k=>ev.has(k)),"repeat evidence unresolved");
 check(ev.has(p.spatial?.observation_ref)&&ev.has(p.spatial?.uncertainty_ref),"observation references unresolved");
 check(keys(p.assessment,["X0","T","D_M","coverage","procedure","authority"])&&Object.values(p.assessment).every(k=>refs(k)),"assessment evidence incomplete");
 check(p.conflict===null||typeof p.conflict==="boolean","conflict must remain explicit");
 if(errors.length)return result(false,no());
 // The review argument must originate from an independently controlled verifier, never from the submitted packet.
 if(!obj(review)||!eq(review.candidate,p)||!str(review.reviewer)||!str(review.review_ref)){errors.push("independent review missing or not bound to exact candidate");return result(true,no());}
 const approved=x=>obj(x)&&x.confirmed===true&&refs(x.evidence_ids);
 const requirements=review.requirements;
 const reqOK=keys(requirements,R)&&R.every(k=>approved(requirements[k])&&eq(requirements[k].evidence_ids,p.requirement_evidence[k]));
 const subjects=review.subject_obligations;
 const subjOK=keys(subjects,PO.filter(k=>k!=="PO-RETURN"))&&PO.filter(k=>k!=="PO-RETURN").every(k=>approved(subjects[k]))&&subjects["PO-JOINT"].evidence_ids.some(k=>p.requirement_evidence.R6.includes(k)&&R.slice(0,5).every(r=>!p.requirement_evidence[r].includes(k)));
 const impl=review.implementation; // independent 02/06 deployment evidence, not package evidence
 const implementationOK=obj(impl)&&impl.verified===true&&impl.profile===prior.profile&&str(impl.release_ref)&&str(impl.acceptance_ref)&&impl.acceptance_ref!==review.review_ref;
 const a=review.assessment;
 const assessmentOK=keys(a,["X0_nonempty","T_nonempty","coverage","T_subset_D_M","procedure","authority"])&&Object.values(a).every(approved)&&[["X0_nonempty","X0"],["T_nonempty","T"],["coverage","coverage"],["T_subset_D_M","D_M"],["procedure","procedure"],["authority","authority"]].every(([k,v])=>eq(a[k].evidence_ids,p.assessment[v]));
 const identityOK=approved(review.identity_history)&&review.identity_history.revision_authorized===true&&review.identity_history.history_preserved===true&&review.identity_history.repeat_preserved===true;
 const change=review.material_change;
 const seen=review.previous_basis_sha256;
 const fresh=Array.isArray(seen)&&seen.every(sha)&&approved(change)&&change.evidence_ids.some(k=>!seen.includes(ev.get(k).sha256))&&change.resolves_reason===true&&review.not_previously_consumed===true;
 const g={G1:identityOK,G2:reqOK&&subjOK&&implementationOK&&p.conflict===false,G3:assessmentOK&&p.conflict===false,G4:fresh};
 for(const k of G)if(!g[k])errors.push(k+" not independently established");
 return result(true,g);
}
export function evaluate(prior,p,review){
 try{return evaluateInternal(prior,p,review);}
 catch(e){return {format_valid:false,checks:{G1:false,G2:false,G3:false,G4:false},RETURN_READY:false,authorization:false,errors:["malformed input; fail closed"]};}
}
export function tests(c){
 const clone=x=>JSON.parse(JSON.stringify(x));const ids=Object.fromEntries(Object.keys(c.identity).map(k=>[k,"TEST-"+k]));const vers=Object.fromEntries(Object.keys(c.versions).map(k=>[k,"TEST-"+k]));
 const evidence=Array.from({length:12},(_,i)=>({id:"TEST-E"+i,source:"TEST fixture only",sha256:(i+1).toString(16).padStart(64,"0"),configuration_id:ids.configuration_id,conditions_ref:"TEST-conditions",request_revision:2}));
 const R=Object.keys(c.requirements);const refs=Object.fromEntries(R.map((k,i)=>[k,[evidence[i].id]]));
 const p={profile:c.profile,original_context:clone(c),request_id:c.request_id,request_revision:2,identity:ids,versions:vers,query:{N_cycles:1,H_flight_hours:1,D_utc:"2030-01-02T00:00:00Z",origin:"2030-01-01T00:00:00Z",criterion:"TEST criterion",U:"TEST U",termination_conditions:"TEST only; simultaneous limits"},spatial:{tree_id:"TEST-tree",paths:["0"],transform_id:"TEST-transform",observation_ref:"TEST-E6",uncertainty_ref:"TEST-E7"},history:[{id:"TEST-event",source:"TEST source",detail:"TEST binding; actual history remains unknown in original"}],repeat:clone(c.repeat),conditions_ref:"TEST-conditions",evidence,requirement_evidence:refs,assessment:{X0:["TEST-E6"],T:["TEST-E7"],D_M:["TEST-E8"],coverage:["TEST-E9"],procedure:["TEST-E10"],authority:["TEST-E11"]},conflict:false,change_reason:"TEST only"};
 const approve=evidence_ids=>({confirmed:true,evidence_ids});
 function review(x){return {candidate:clone(x),reviewer:"TEST independent verifier (mock only)",review_ref:"TEST review",requirements:Object.fromEntries(R.map(k=>[k,approve(x.requirement_evidence[k])])),subject_obligations:{"PO-OBS":approve(["TEST-E0","TEST-E1"]),"PO-TRAJ":approve(["TEST-E2","TEST-E3"]),"PO-JOINT":approve(["TEST-E5"])},implementation:{verified:true,profile:c.profile,release_ref:"TEST release",acceptance_ref:"TEST separate implementation acceptance"},assessment:Object.fromEntries([["X0_nonempty","X0"],["T_nonempty","T"],["coverage","coverage"],["T_subset_D_M","D_M"],["procedure","procedure"],["authority","authority"]].map(([k,v])=>[k,approve(x.assessment[v])])),identity_history:{...approve(["TEST-E4"]),revision_authorized:true,history_preserved:true,repeat_preserved:true},material_change:{...approve(["TEST-E5"]),resolves_reason:true},previous_basis_sha256:[],not_previously_consumed:true};}
 const results=[];
 const add=(name,mutP,mutR,expected)=>{const x=clone(p);if(mutP)mutP(x);let r=review(x);if(mutR)r=mutR(r,x)??r;const y=evaluate(c,x,r);results.push({name,pass:y.RETURN_READY===expected&&y.authorization===false&&!Object.hasOwn(y,"outcome"),format_valid:y.format_valid,RETURN_READY:y.RETURN_READY});};
 add("complete mock, eligibility only",null,null,true);
 add("canonical empty root path",x=>x.spatial.paths=[""],null,true);
 add("noncanonical root alias",x=>x.spatial.paths=["root"],null,false);
 add("malformed repeat refs",x=>x.repeat.evidence_ids=7,null,false);
 add("malformed history event",x=>x.history=[null],null,false);
 add("no independent review",null,()=>({}),false);
 add("package self-declares PO closure",x=>x.PO_RETURN="closed",null,false);
 add("lost requirement",x=>delete x.original_context.requirements.R2,null,false);
 add("lost SORRY reason",x=>delete x.original_context.sorry.E1,null,false);
 add("lost history",x=>x.history=[],null,false);
 add("lost original identity",x=>x.original_context.identity.finding_id="invented",null,false);
 add("invented repeat flag",x=>x.repeat.flag=false,null,false);
 add("unauthorized revised Q",null,r=>{r.identity_history.revision_authorized=false;},false);
 add("mixed configuration",x=>x.evidence[1].configuration_id="OTHER",null,false);
 add("missing joint evidence",x=>x.requirement_evidence.R6=x.requirement_evidence.R1,null,false);
 add("joint not accepted",null,r=>{r.subject_obligations["PO-JOINT"].confirmed=false;},false);
 add("implementation not independently accepted",null,r=>{r.implementation.verified=false;},false);
 add("unknown or empty X0",null,r=>{r.assessment.X0_nonempty.confirmed=null;},false);
 add("empty T",null,r=>{r.assessment.T_nonempty.confirmed=false;},false);
 add("no coverage",null,r=>{r.assessment.coverage.confirmed=false;},false);
 add("unknown criterion",x=>x.query.criterion=null,null,false);
 add("conflict",x=>x.conflict=true,null,false);
 add("unknown conflict",x=>x.conflict=null,null,false);
 add("unchanged basis",null,(r,x)=>{r.previous_basis_sha256=x.evidence.map(e=>e.sha256);},false);
 add("replayed basis",null,r=>{r.not_previously_consumed=false;},false);
 add("review bound to different packet",null,r=>{r.candidate.query.N_cycles=99;},false);
 add("automatic admit",x=>x.outcome="CERTIFIED_ADMIT",null,false);
 add("missing history acceptance",null,r=>{r.identity_history.history_preserved=false;},false);
 add("missing requirement acceptance",null,r=>{r.requirements.R2.confirmed=false;},false);
 results.push({name:"original research context remains ENGINEER_CONTEXT; all PO open; no actual identity or horizon",pass:c.outcome==="ENGINEER_CONTEXT"&&c.return_ready===false&&c.authorization===false&&Object.values(c.obligations).every(o=>o.status==="OPEN")&&Object.values(c.identity).every(x=>x===null)&&c.verified_horizon===null});
 return results;
}
const context=JSON.parse(readFileSync(new URL('./context.json',import.meta.url),'utf8'));
if(process.argv[2]==='--self-test'){const results=tests(context);console.log(JSON.stringify({passed:results.filter(x=>x.pass).length,total:results.length,results},null,2));process.exitCode=results.every(x=>x.pass)?0:1;}
else if(process.argv[2]){const packet=JSON.parse(readFileSync(process.argv[2],'utf8'));const result=evaluate(context,packet,null);console.log(JSON.stringify(result,null,2));process.exitCode=result.format_valid?0:1;}
