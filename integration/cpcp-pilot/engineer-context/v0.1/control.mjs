// One read-only research control. Not a production return gate or scheduler.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {isDeepStrictEqual as eq} from 'node:util';
import {evaluate,tests} from './validate.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url));
const blob=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const bytes=read('context.json'), code=read('validate.mjs');
if(blob(bytes)!=='da34cff18981dc5102cd2ee36c90bacefb02762c'||blob(code)!=='5b53d8ec0a023c302a066be635b44074156d0b66')throw Error('pinned input mismatch');
const c=JSON.parse(bytes), clone=x=>JSON.parse(JSON.stringify(x));
const initial=clone(c), results=[];
const check=(name,pass,detail)=>{results.push({name,pass:!!pass,detail});};
const noAuthorization=r=>r.authorization===false&&!Object.hasOwn(r,'outcome');
const nil=x=>Object.values(x).every(v=>v===null);
// This is the real research input, not a return packet or a mock finding.
const actual=evaluate(c,null,null);
const finalContext=clone(c); // retain the accepted output; no new subject evaluation
check('actual no new basis; no re-entry',actual.RETURN_READY===false&&noAuthorization(actual),actual);
check('finite context finalization, no admission or repair',finalContext.outcome==='ENGINEER_CONTEXT'&&finalContext.authorization===false&&finalContext.repair===null&&finalContext.verified_horizon===null&&finalContext.certified_horizon===null&&!finalContext.return_ready,{gate_calls:1,physical_calls:0,retries:0});
check('preserve whole context across serialization',eq(JSON.parse(JSON.stringify(finalContext)),initial),{context_blob:blob(bytes)});
check('Q E1 E2 R1-R6 PO G1-G4 dependencies preserved',eq(Object.keys(c.requirements),['R1','R2','R3','R4','R5','R6'])&&eq(Object.keys(c.obligations),['PO-OBS','PO-TRAJ','PO-JOINT','PO-RETURN'])&&eq(Object.keys(c.return_criteria),['G1','G2','G3','G4'])&&eq(c.dependencies,initial.dependencies)&&!!c.query.definition&&!!c.sorry.E1.text&&!!c.sorry.E2.text&&Object.values(c.obligations).every(o=>o.status==='OPEN'),{reasons:['E1','E2'],open:Object.keys(c.obligations)});
check('UNKNOWN preserved, no manufactured history',nil(c.identity)&&nil(c.versions)&&['N_cycles','H_flight_hours','D_utc','origin','criterion','U'].every(k=>c.query[k]===null)&&['tree_id','paths','transform_id','observation','uncertainty'].every(k=>c.spatial[k]===null)&&c.history.complete===null&&c.history.events.length===0&&c.repeat.flag===null&&c.repeat.previous_finding_id===null&&c.sorry.conflict_established===null&&c.sorry.open_joint_feasibility===true,{identity:c.identity,repeat:c.repeat,conflict:c.sorry.conflict_established});
const authorTests=tests(c); // existing test-only mocks, never copied into the actual result
check('published validator self-test',authorTests.length===30&&authorTests.every(t=>t.pass),{passed:authorTests.filter(t=>t.pass).length,total:authorTests.length});
// Additional isolated TEST-only packet to expose the limit of G4 replay checks.
const ids=Object.fromEntries(Object.keys(c.identity).map(k=>[k,'TEST-'+k]));
const versions=Object.fromEntries(Object.keys(c.versions).map(k=>[k,'TEST-'+k]));
const evidence=Array.from({length:12},(_,i)=>({id:'T'+i,source:'TEST only',sha256:(i+1).toString(16).padStart(64,'0'),configuration_id:ids.configuration_id,conditions_ref:'TEST conditions',request_revision:2}));
const R=Object.keys(c.requirements), references=Object.fromEntries(R.map((k,i)=>[k,['T'+i]]));
const p={profile:c.profile,original_context:clone(c),request_id:c.request_id,request_revision:2,identity:ids,versions,query:{N_cycles:1,H_flight_hours:1,D_utc:'2030-01-02T00:00:00Z',origin:'2030-01-01T00:00:00Z',criterion:'TEST only',U:'TEST only',termination_conditions:'TEST only'},spatial:{tree_id:'TEST-tree',paths:['0'],transform_id:'TEST-transform',observation_ref:'T6',uncertainty_ref:'T7'},history:[{id:'TEST-event',source:'TEST',detail:'TEST only'}],repeat:clone(c.repeat),conditions_ref:'TEST conditions',evidence,requirement_evidence:references,assessment:{X0:['T6'],T:['T7'],D_M:['T8'],coverage:['T9'],procedure:['T10'],authority:['T11']},conflict:false,change_reason:'TEST only'};
const yes=evidence_ids=>({confirmed:true,evidence_ids});
function mock(x){return {candidate:clone(x),reviewer:'TEST mock only',review_ref:'TEST review',requirements:Object.fromEntries(R.map(k=>[k,yes(x.requirement_evidence[k])])),subject_obligations:{'PO-OBS':yes(['T0','T1']),'PO-TRAJ':yes(['T2','T3']),'PO-JOINT':yes(['T5'])},implementation:{verified:true,profile:c.profile,release_ref:'TEST release',acceptance_ref:'TEST implementation acceptance'},assessment:Object.fromEntries([['X0_nonempty','X0'],['T_nonempty','T'],['coverage','coverage'],['T_subset_D_M','D_M'],['procedure','procedure'],['authority','authority']].map(([k,v])=>[k,yes(x.assessment[v])])),identity_history:{...yes(['T4']),revision_authorized:true,history_preserved:true,repeat_preserved:true},material_change:{...yes(['T5']),resolves_reason:true},previous_basis_sha256:[],not_previously_consumed:true};}
const positive=evaluate(c,p,mock(p));
check('complete mock only eligibility, not outcome',positive.RETURN_READY&&noAuthorization(positive),positive);
const rejected=(name,x,r)=>{const z=evaluate(c,x,r);check(name,z.RETURN_READY===false&&noAuthorization(z),z);};
rejected('complete packet without trusted review',p,null);
let x=clone(p);delete x.requirement_evidence.R2;rejected('incomplete requirements',x,mock(x));
x=clone(p);x.conflict=true;rejected('conflicting packet',x,mock(x));
x=clone(p);x.conflict=null;rejected('unknown conflict',x,mock(x));
let r=mock(p);r.previous_basis_sha256=p.evidence.map(e=>e.sha256);rejected('unchanged basis against supplied registry',p,r);
r=mock(p);r.not_previously_consumed=false;rejected('replay marked by supplied review',p,r);
x=clone(p);x.outcome='REPAIR';rejected('automatic repair injected',x,mock(x));
// Known limitation, not a passed production replay test: no registry mutation in evaluate.
const sameReview=mock(p), replay1=evaluate(c,p,sameReview), replay2=evaluate(c,p,sameReview);
const replayGap=replay1.RETURN_READY===true&&replay2.RETURN_READY===true;
check('expose stateless replay limitation (OPEN)',replayGap&&noAuthorization(replay1)&&noAuthorization(replay2),{first:replay1,second:replay2,atomic_replay_protection:'NOT_IMPLEMENTED'});
check('actual context not mutated by isolated controls',eq(c,initial)&&eq(finalContext,initial),{actual_return_ready:finalContext.return_ready,actual_outcome:finalContext.outcome});
const report={execution:process.version,context_blob:blob(bytes),validator_blob:blob(code),pass:results.every(x=>x.pass),passed:results.filter(x=>x.pass).length,total:results.length,results,author_tests:authorTests,actual_result_ref:'context.json',actual_outcome:finalContext.outcome,actual_return_ready:finalContext.return_ready,actual_authorization:finalContext.authorization,subject_passes:0,reentry_started:0,open:['PO-OBS','PO-TRAJ','PO-JOINT','PO-RETURN','general scheduler and cancellation','atomic replay registry','trusted substantive review']};
console.log(JSON.stringify(report,null,2));
if(!report.pass)process.exitCode=1;
