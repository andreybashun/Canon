// V-REF-01 coverage correction: fixed synthetic example, not a D3 implementation.
function coverageControl(r) {
 const cells=[0,1,2,3,4,5,6,7],ctx=r.context;
 const cohort=r.roster.filter(b=>b.configuration===ctx.configuration&&b.factor===ctx.factor&&b.exposure===ctx.exposure).map(b=>b.id);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), uniq=a=>[...new Set(a)].sort((a,b)=>a-b);
 const clone=x=>JSON.parse(JSON.stringify(x));
 // Explicit synthetic premises, not inferred from complete. Each is conditional
 // on qualified exclusion and availability of the complete result package.
 const negatives=[
  {id:"NA",board:"A",cells:[0,3,4,5,6,7],tState:10,tKnown:10,qualifiedExclusion:true,resultsComplete:true,dependencies:["A-A1-obs","A-A1-repeat-observation"]},
  {id:"NB",board:"B",cells:[0,1,4,5,6,7],tState:10,tKnown:10,qualifiedExclusion:true,resultsComplete:true,dependencies:["B-B1-obs"]},
  {id:"NC",board:"C",cells:[0,1,2,5,6,7],tState:10,tKnown:10,qualifiedExclusion:true,resultsComplete:true,dependencies:["C-C1-obs"]}
 ];
 const earlySources=["A-A1-obs","C-C1-obs","A-A1-repeat-observation"];
 // Manifests stipulate master availability, not real chain finality.
 const base={id:"original-K10",k:10,positiveSources:[earlySources[0],"B-B1-obs",...earlySources.slice(1)],negativeIds:["NA","NB","NC"]};
 const k10={id:"late-B-K10",k:10,positiveSources:earlySources,negativeIds:["NA","NC"]};
 const k11={id:"late-B-K11",k:11,positiveSources:[...earlySources,"B-B1-obs","U-U-late-obs"],negativeIds:["NA","NC"]};
 const late=r.records.map(x=>x.source==="B-B1-obs"?{...x,tKnown:11}:clone(x));
 function cut(records,claims,manifest){
  const pos=records.filter(x=>manifest.positiveSources.includes(x.source)&&cohort.includes(x.board)&&x.status==="confirmed"&&x.tState===ctx.tState&&Number.isSafeInteger(x.tKnown)&&x.tKnown>=x.tState&&x.tKnown<=manifest.k);
  const posIds=new Set(pos.map(x=>x.source));
  const neg=claims.filter(x=>manifest.negativeIds.includes(x.id)&&cohort.includes(x.board)&&x.tState===ctx.tState&&Number.isSafeInteger(x.tKnown)&&x.tKnown>=x.tState&&x.tKnown<=manifest.k&&x.qualifiedExclusion===true&&x.resultsComplete===true&&Array.isArray(x.dependencies)&&x.dependencies.length>0&&x.dependencies.every(id=>posIds.has(id)));
  const byBoard=cohort.map(board=>({board,support:uniq(pos.filter(x=>x.board===board).flatMap(x=>x.footprint))}));
  const intersections=[];
  for(let i=0;i<byBoard.length;i++)for(let j=i+1;j<byBoard.length;j++){
   const a=byBoard[i],b=byBoard[j],overlap=a.support.filter(x=>b.support.includes(x));
   if(overlap.length)intersections.push({pair:[a.board,b.board],cells:overlap});
  }
  const scores=cells.map(cell=>{
   const statuses=cohort.map(board=>{
    const positive=pos.filter(x=>x.board===board&&x.footprint.includes(cell)).map(x=>x.source);
    const negative=neg.filter(x=>x.board===board&&x.cells.includes(cell)).map(x=>x.id);
    return {board,status:positive.length?(negative.length?"CONFLICT":"POSITIVE"):(negative.length?"NEGATIVE":"UNKNOWN"),positive,negative};
   });
   const p=statuses.filter(x=>x.status==="POSITIVE").length,m=statuses.filter(x=>x.status==="NEGATIVE").length,u=statuses.filter(x=>x.status==="UNKNOWN").length,conflicts=statuses.filter(x=>x.status==="CONFLICT").length;
   return {cell,positive:p,negative:m,unknown:u,conflicts,denominator:cohort.length,lower:conflicts?null:p/cohort.length,upper:conflicts?null:(cohort.length-m)/cohort.length,statuses};
  });
  return {manifest:clone(manifest),tState:ctx.tState,cohort:cohort.slice(),positiveSources:pos.map(x=>x.source),negativeClaims:neg.map(clone),scores,intersections,zone:uniq(intersections.flatMap(x=>x.cells)),priority:scores.some(x=>x.conflicts)?null:scores.slice().sort((a,b)=>b.positive-a.positive||a.cell-b.cell).slice(0,2).map(x=>x.cell),authorization:false};
 }
 const original=cut(r.records,negatives,base),early=cut(late,negatives,k10),later=cut(late,negatives,k11);
 // Reproduce the old rule only for the already identified diagnostic mutation.
 const old=early.scores.map(s=>{const m=cohort.filter(board=>r.roster.find(b=>b.id===board).complete===true&&!s.statuses.some(x=>x.board===board&&x.status==="POSITIVE")).length;return {cell:s.cell,lower:s.positive/cohort.length,upper:(cohort.length-m)/cohort.length};});
 const range=(s,i)=>[s.scores[i].lower,s.scores[i].upper];
 const completions=s=>{let sums=[0];for(const x of s.statuses){if(x.status==="CONFLICT")return null;sums=sums.flatMap(y=>x.status==="UNKNOWN"?[y,y+1]:[y+(x.status==="POSITIVE"?1:0)]);}return uniq(sums).map(x=>x/cohort.length);};
 const checks=[], check=(name,pass)=>checks.push({name,pass:!!pass});
 check("original eight scores and geometric support preserved",original.scores.every((s,i)=>["positive","negative","unknown","denominator","lower","upper"].every(k=>s[k]===r.model.scores[i][k]))&&eq(original.intersections,r.model.intersections)&&eq(original.zone,r.model.zone)&&eq(original.priority,r.model.priority));
 check("late B old incorrect upper bound reproduced", [2,3].every(i=>eq([old[i].lower,old[i].upper],[0.25,0.5])));
 check("early B remains UNKNOWN, complete flag cannot establish absence",[2,3].every(i=>early.scores[i].statuses[1].status==="UNKNOWN"&&eq(range(early,i),[0.25,0.75]))&&r.roster.find(x=>x.id==="B").complete===true);
 check("finite completions cover 3/4, excluded by old rule",[2,3].every(i=>eq(completions(early.scores[i]),[0.25,0.5,0.75])&&old[i].upper<0.75));
 check("no early use of future records or overlaps",!early.positiveSources.includes("B-B1-obs")&&!early.positiveSources.includes("U-U-late-obs")&&early.zone.length===0);
 const prefix=late.filter(x=>x.tKnown<=10);
 check("early basis independent of later archive",eq(early,cut(prefix,negatives,k10)));
 check("conditional K11 positive B narrows same epoch bounds",[2,3].every(i=>eq(range(later,i),[0.5,0.75]))&&eq(later.zone,[2,3])&&early.tState===later.tState);
 check("U late at 7 does not exclude damage on 2 or 3",[2,3].every(i=>later.scores[i].statuses[3].status==="UNKNOWN")&&later.scores[7].statuses[3].status==="POSITIVE");
 check("positive B alone does not restore its negative claims",later.scores.filter(s=>![2,3].includes(s.cell)).every(s=>s.statuses[1].status==="UNKNOWN"));
 const notAdmitted=cut(late,negatives,{...k11,id:"K11-B-not-admitted",positiveSources:k11.positiveSources.filter(x=>x!=="B-B1-obs")});
 check("local tKnown 11 alone is not master availability",[2,3].every(i=>eq(range(notAdmitted,i),[0.25,0.75])));
 const missing=late.filter(x=>x.source!=="A-A1-obs");
 const lost=cut(missing,negatives,k10);
 check("missing package dependency blocks negative A",lost.scores[3].statuses[0].status==="UNKNOWN"&&!lost.negativeClaims.some(x=>x.id==="NA"));
 // Diagnostic premise independent of the original fixture, with an empty footprint
 // and a distinct stipulated negative basis, never inferred from the future B1.
 const negRecord={board:"B",finding:"NEG-DIAGNOSTIC",source:"B-negative-basis",tState:10,tKnown:10,status:"confirmed",footprint:[]};
 const conflictClaim={id:"NB2-diagnostic",board:"B",cells:[2],tState:10,tKnown:10,qualifiedExclusion:true,resultsComplete:true,dependencies:["B-negative-basis"]};
 const diagnosticRecords=[...late,negRecord],diagnosticClaims=[...negatives,conflictClaim];
 const d10=cut(diagnosticRecords,diagnosticClaims,{...k10,id:"diagnostic-K10",positiveSources:[...k10.positiveSources,negRecord.source],negativeIds:[...k10.negativeIds,conflictClaim.id]});
 const d11=cut(diagnosticRecords,diagnosticClaims,{...k11,id:"diagnostic-K11",positiveSources:[...k11.positiveSources,negRecord.source],negativeIds:[...k11.negativeIds,conflictClaim.id]});
 check("late contradiction retains old negative basis; new conflict yields no bound or priority",d10.scores[2].statuses[1].status==="NEGATIVE"&&d11.scores[2].statuses[1].status==="CONFLICT"&&eq(range(d11,2),[null,null])&&d11.priority===null&&d10.negativeClaims.some(x=>x.id===conflictClaim.id)&&d11.negativeClaims.some(x=>x.id===conflictClaim.id));
 const area=(truth,order)=>truth.filter(x=>order.includes(x)).length;
 const comparison={positive:{local:area(r.heldOut.truth,r.baseline),master:area(r.heldOut.truth,original.priority)},adverse:{local:area(r.adverse.truth,r.baseline),master:area(r.adverse.truth,original.priority)},budget:2};
 check("same original equal-area positive and adverse comparisons",eq(comparison.positive,{local:0,master:2})&&eq(comparison.adverse,{local:2,master:0})&&r.baseline.length===2&&original.priority.length===2);
 check("old baseline and early master snapshot retained; no authorization",[original,early,later,d10,d11].every(s=>!s.authorization)&&eq(early,cut(late,negatives,k10))&&eq(original,cut(r.records,negatives,base)));
 return {scope:"fixed synthetic coverage correction; manifest availability and negative exclusion are explicit assumptions, not D3 consensus or qualified NDT",source_ref:"0ae40d8526181450545071afbb8dfc72f871a12a",negativePremises:negatives,original,early,later,oldRule:old,diagnostic:{negativeRecord:negRecord,negativeClaim:conflictClaim,early:d10,later:d11},comparison,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}

import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const bytes=readFileSync(new URL("./result.json",import.meta.url));
const pin=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
if(pin!=="b798f364f0fdf5831ae8e02343b0259aa82306bf")throw Error("source blob mismatch");
const result=coverageControl(JSON.parse(bytes.toString("utf8")));
console.log(JSON.stringify(result,null,2));
if(result.passed!==result.total)process.exitCode=1;
