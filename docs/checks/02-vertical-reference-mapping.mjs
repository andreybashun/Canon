// V-REF-01 fixed-source correspondence check. No schema or operational model changes.
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const ref='0ae40d8526181450545071afbb8dfc72f871a12a';
function pinned(path,sha){
 const b=execFileSync('git',['show',ref+':'+path],{maxBuffer:8*1024*1024});
 const got=createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
 if(got!==sha)throw Error('source blob mismatch '+path);
 return b.toString('utf8');
}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function uniq(a){return [...new Set(a)].sort((a,b)=>a-b);}
function intersect(a,b){return a.filter(x=>b.includes(x));}
function project(r){
 const roster=r.roster.map((b,i)=>({identity:{aircraft_id:b.id,configuration_id:b.configuration,component_instance_id:null,surface_id:null,finding_id:null},factor:b.factor,exposure:b.exposure,coverage:{complete:b.complete,source_pointer:"/roster/"+i+"/complete",scope:"all eight fixture surface cells; conditional completeness only"},source_pointer:"/roster/"+i}));
 const records=r.records.map((x,i)=>({identity:{...roster.find(b=>b.identity.aircraft_id===x.board).identity,finding_id:x.finding},source:x.source,source_pointer:"/records/"+i,t_state:x.tState,t_known:x.tKnown,source_status:x.status,kind:x.status==="historical_after_intervention"?"history":"observation",support:{meaning:"exact observed footprint in synthetic common surface, not octree envelope or depth",cells:x.footprint.slice()},repeat_flag:null}));
 return {context:{configuration_id:r.context.configuration,factor:r.context.factor,exposure:r.context.exposure,t_state:r.context.tState,t_known:r.context.tKnown},roster,records,baseline:r.baseline.slice(),heldOut:r.heldOut,adverse:r.adverse};
}
function unproject(p){
 return {context:{configuration:p.context.configuration_id,factor:p.context.factor,exposure:p.context.exposure,tState:p.context.t_state,tKnown:p.context.t_known},
 roster:p.roster.map(b=>({id:b.identity.aircraft_id,configuration:b.identity.configuration_id,factor:b.factor,exposure:b.exposure,complete:b.coverage.complete})),
 records:p.records.map(x=>({board:x.identity.aircraft_id,finding:x.identity.finding_id,source:x.source,tState:x.t_state,tKnown:x.t_known,status:x.source_status,footprint:x.support.cells.slice()})),
 baseline:p.baseline,heldOut:p.heldOut,adverse:p.adverse};
}
function replay(p,useFactors=true){
 const ctx=p.context,cells=[0,1,2,3,4,5,6,7];
 const roster=p.roster.filter(b=>b.identity.configuration_id===ctx.configuration_id&&b.exposure===ctx.exposure&&(!useFactors||b.factor===ctx.factor));
 const ids=roster.map(b=>b.identity.aircraft_id);
 const accepted=p.records.filter(r=>ids.includes(r.identity.aircraft_id)&&r.source_status==="confirmed"&&r.t_state===ctx.t_state&&Number.isSafeInteger(r.t_known)&&r.t_known<=ctx.t_known);
 const byBoard=roster.map(b=>({id:b.identity.aircraft_id,complete:b.coverage.complete,footprint:uniq(accepted.filter(r=>r.identity.aircraft_id===b.identity.aircraft_id).flatMap(r=>r.support.cells))}));
 const intersections=[],provenance=[];
 for(let i=0;i<byBoard.length;i++)for(let j=i+1;j<byBoard.length;j++){
  const a=byBoard[i],b=byBoard[j],overlap=intersect(a.footprint,b.footprint);
  if(!overlap.length)continue;
  intersections.push({pair:[a.id,b.id],cells:overlap});
  for(const x of accepted.filter(r=>r.identity.aircraft_id===a.id))for(const y of accepted.filter(r=>r.identity.aircraft_id===b.id)){
   const support=intersect(x.support.cells,y.support.cells);
   if(support.length)provenance.push({identities:[x.identity,y.identity],sources:[x.source,y.source],pointers:[x.source_pointer,y.source_pointer],cells:support});
  }
 }
 const scores=cells.map(cell=>{const positive=byBoard.filter(b=>b.footprint.includes(cell)).length,negative=byBoard.filter(b=>b.complete===true&&!b.footprint.includes(cell)).length;return {cell,positive,negative,unknown:ids.length-positive-negative,denominator:ids.length,lower:positive/ids.length,upper:1-negative/ids.length};});
 const priority=scores.slice().sort((a,b)=>b.positive-a.positive||a.cell-b.cell).slice(0,2).map(x=>x.cell);
 const model={ids,byBoard,intersections,zone:uniq(intersections.flatMap(x=>x.cells)),scores,priority,sources:accepted.map(x=>x.source)};
 return {model,provenance};
}
function checkMapping(r){
 const p=project(r),u=unproject(p),fit=replay(p),m=fit.model,ignored=replay(p,false).model,checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const directA=uniq(m.intersections.filter(x=>x.pair.includes("A")).flatMap(x=>x.cells));
 const outcome=(truth,priority)=>({inspected_area:priority.length,confirmed_damaged_area:intersect(truth,priority).length,unknown_uninspected:[0,1,2,3,4,5,6,7].filter(x=>!priority.includes(x)),individual_authorization:false});
 const comparison={local:outcome(p.heldOut.truth,p.baseline),withMaster:outcome(p.heldOut.truth,m.priority),withoutFactorMatching:outcome(p.heldOut.truth,ignored.priority),adverseLocal:outcome(p.adverse.truth,p.baseline),adverseWithMaster:outcome(p.adverse.truth,m.priority)};
 check("lossless roundtrip of context/roster/observations and held-out inputs",equal(u,{context:r.context,roster:r.roster,records:r.records,baseline:r.baseline,heldOut:r.heldOut,adverse:r.adverse}));
 check("no invented component, surface or repeat-damage identity",p.records.every(x=>x.identity.component_instance_id===null&&x.identity.surface_id===null&&x.repeat_flag===null)&&p.roster.every(x=>x.identity.finding_id===null));
 check("exact match of entire original master result",equal(m,r.model));
 check("direct overlap and source-pair lineage",equal(directA,r.directA)&&equal(m.zone,[2,3])&&fit.provenance.every(x=>x.identities[0].aircraft_id!==x.identities[1].aircraft_id)&&equal(uniq(fit.provenance.flatMap(x=>x.cells)),m.zone)&&fit.provenance.filter(x=>x.identities.some(y=>y.aircraft_id==="A")).every(x=>equal(x.cells,[2])));
 check("factor scope preserved and unmatched comparator retained",equal({ids:ignored.ids,priority:ignored.priority},r.ignoredFactors)&&equal(m.ids,["A","B","C","U"]));
 check("conditional negative coverage kept separate from unknown roster",m.scores.every(x=>x.denominator===4&&x.unknown===1&&x.positive+x.negative+x.unknown===4)&&p.roster.find(x=>x.identity.aircraft_id==="U").coverage.complete===false);
 check("historical and late evidence retained in archive but excluded from current basis",p.records.some(x=>x.source==="A-A-old-obs"&&x.kind==="history"&&x.t_state===4&&x.t_known===5)&&p.records.some(x=>x.source==="U-U-late-obs"&&x.t_state===10&&x.t_known===11)&&!m.sources.includes("A-A-old-obs")&&!m.sources.includes("U-U-late-obs"));
 const withoutRepeat=clone(p);withoutRepeat.records=withoutRepeat.records.filter(x=>x.source!=="A-A1-repeat-observation");const w=replay(withoutRepeat).model;
 check("same finding, two observation sources, no second board count",p.records.filter(x=>x.identity.aircraft_id==="A"&&x.identity.finding_id==="A1").length===2&&equal(w.scores,m.scores)&&equal(w.zone,m.zone));
 // Four equal surface subareas, NOT a full 3-D octree subdivision.
 const refine=xs=>xs.flatMap(cell=>[4*cell,4*cell+1,4*cell+2,4*cell+3]);
 const refined=uniq(m.byBoard.flatMap((a,i)=>m.byBoard.slice(i+1).flatMap(b=>intersect(refine(a.footprint),refine(b.footprint)))));
 const children=fit.provenance.flatMap(x=>x.cells.flatMap(cell=>[0,1,2,3].map(k=>({parent:cell,child:4*cell+k,area:0.25,identities:x.identities,sources:x.sources,pointers:x.pointers}))));
 check("surface subdivision preserves area and references, adds no observation",equal(refined,refine(m.zone))&&refined.length/4===m.zone.length&&children.every(x=>x.sources.every(s=>m.sources.includes(s))&&x.identities.length===2&&x.area===0.25)&&equal([...new Set(children.flatMap(x=>x.sources))].sort(),[...new Set(fit.provenance.flatMap(x=>x.sources))].sort()));
 const withHeld=clone(p);withHeld.records.push({identity:{aircraft_id:"D",configuration_id:p.context.configuration_id,component_instance_id:null,surface_id:null,finding_id:"D1"},source:"synthetic held-out injection",source_pointer:null,t_state:10,t_known:10,source_status:"confirmed",kind:"observation",support:{cells:p.heldOut.truth},repeat_flag:null});
 check("held-out record cannot feed fit",equal(replay(withHeld).model,m));
 check("equal-area comparisons, adverse case, no authorization/uninspected inference",equal(comparison,r.comparison)&&Object.values(comparison).every(x=>x.inspected_area===2&&!x.individual_authorization&&x.unknown_uninspected.length===6));
 // Diagnostic sensitivity on mutated in-memory copies, not additional accepted scenarios.
 const lostCoverage=clone(p);lostCoverage.roster.find(x=>x.identity.aircraft_id==="A").coverage.complete=false;const lc=replay(lostCoverage).model;
 check("missing negative coverage is not absence",lc.scores[0].negative===2&&lc.scores[0].unknown===2&&lc.scores[2].positive===2);
 const late=clone(p);late.records.filter(x=>x.identity.aircraft_id==="B").forEach(x=>x.t_known=11);const lm=replay(late).model;
 check("late source cannot contribute overlap",!lm.intersections.some(x=>x.pair.includes("B"))&&lm.zone.length===0);
 check("same cell label does not merge different findings or sources",fit.provenance.some(x=>x.identities.some(y=>y.finding_id==="A1")&&x.identities.some(y=>y.finding_id==="B1"))&&p.records.find(x=>x.identity.aircraft_id==="F").identity.finding_id==="F1"&&p.roster.find(x=>x.identity.aircraft_id==="F").factor==="F2");
 return {scope:"read-only correspondence check of fixed V-REF-01; not C2 schema validation, new fleet model, physical validation or operational authorization",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,reproduced:{directA,zone:m.zone,priority:m.priority,ignoredFactorPriority:ignored.priority,score2:m.scores[2],score3:m.scores[3],comparison},provenance:fit.provenance,retained_archive:p.records.map(x=>({identity:x.identity,source:x.source,source_pointer:x.source_pointer,t_state:x.t_state,t_known:x.t_known,status:x.source_status})),coverage_sources:p.roster.map(x=>({aircraft_id:x.identity.aircraft_id,...x.coverage}))};
}
const input=JSON.parse(pinned('examples/vertical_reference/result.json','b798f364f0fdf5831ae8e02343b0259aa82306bf'));
const source=pinned('examples/vertical_reference/check.mjs','ae4f115a3b33b970fed5e2c75aa71097e86f3a6e');
const oracle=new Function(source.slice(0,source.indexOf('\nconst result=verticalReference();'))+'\nreturn verticalReference();')();
const result=checkMapping(input);
console.log(JSON.stringify({reference:{passed:oracle.passed,total:oracle.total,exact_match:equal(oracle,input)},mapping:result},null,2));
process.exitCode=equal(oracle,input)&&result.passed===result.total?0:1;
