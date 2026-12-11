function verticalReference() {
  const cells = [0,1,2,3,4,5,6,7];
  const context = {configuration:"SYNTH-TYPE-v1",factor:"F1",exposure:1,tState:10,tKnown:10};
  const board = (id,factor,complete) => ({id,configuration:context.configuration,factor,exposure:1,complete});
  const roster = [board("A","F1",true),board("B","F1",true),board("C","F1",true),board("U","F1",false),board("E","F2",true),board("F","F2",true)];
  const record = (b, finding, footprint, extra={}) => ({board:b,finding,source:`${b}-${finding}-obs`,tState:10,tKnown:10,status:"confirmed",footprint,...extra});
  const records = [
    record("A","A1",[1,2]), record("B","B1",[2,3]), record("C","C1",[3,4]),
    record("E","E1",[0,1]), record("F","F1",[0,1]),
    record("A","A1",[1,2],{source:"A-A1-repeat-observation"}),
    record("A","A-old",[6],{tState:4,tKnown:5,status:"historical_after_intervention"}),
    record("U","U-late",[7],{tKnown:11})
  ];
  const sortUnique = a => [...new Set(a)].sort((a,b)=>a-b);
  const intersect = (a,b) => a.filter(x=>b.includes(x));
  const union = a => sortUnique(a.flat());
  const checks = [];
  const check = (name,pass) => checks.push({name,pass:!!pass});
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  function fit(input, useFactors=true) {
    const eligible=roster.filter(b=>b.configuration===context.configuration&&b.exposure===context.exposure&&(!useFactors||b.factor===context.factor));
    const ids=eligible.map(b=>b.id);
    const accepted=input.filter(r=>ids.includes(r.board)&&r.status==="confirmed"&&r.tState===context.tState&&r.tKnown<=context.tKnown);
    const byBoard=eligible.map(b=>({id:b.id,complete:b.complete,footprint:union(accepted.filter(r=>r.board===b.id).map(r=>r.footprint))}));
    const intersections=[];
    for(let i=0;i<byBoard.length;i++)for(let j=i+1;j<byBoard.length;j++){
      const overlap=intersect(byBoard[i].footprint,byBoard[j].footprint);
      if(overlap.length)intersections.push({pair:[byBoard[i].id,byBoard[j].id],cells:overlap});
    }
    const scores=cells.map(cell=>{
      const positive=byBoard.filter(b=>b.footprint.includes(cell)).length;
      const negative=byBoard.filter(b=>b.complete&&!b.footprint.includes(cell)).length;
      return {cell,positive,negative,unknown:ids.length-positive-negative,denominator:ids.length,lower:positive/ids.length,upper:1-negative/ids.length};
    });
    const ranked=scores.slice().sort((a,b)=>b.positive-a.positive||a.cell-b.cell);
    return {ids,byBoard,intersections,zone:union(intersections.map(x=>x.cells)),scores,priority:ranked.slice(0,2).map(x=>x.cell),sources:accepted.map(r=>r.source)};
  }
  const model=fit(records);
  const ignoredFactors=fit(records,false);
  const directA=union(model.intersections.filter(x=>x.pair.includes("A")).map(x=>x.cells));
  const baseline=[0,1]; // fixed before held-out observations; local knowledge has no spatial distinction
  const heldOut={board:"D",truth:[2,3]}; // constructed synthetic oracle, not input to fit
  const adverse={board:"D-alt",truth:[0,1]};
  const outcome = (truth,priority) => ({inspected_area:priority.length,confirmed_damaged_area:intersect(truth,priority).length,unknown_uninspected:cells.filter(x=>!priority.includes(x)),individual_authorization:false});
  const comparison={local:outcome(heldOut.truth,baseline),withMaster:outcome(heldOut.truth,model.priority),withoutFactorMatching:outcome(heldOut.truth,ignoredFactors.priority),adverseLocal:outcome(adverse.truth,baseline),adverseWithMaster:outcome(adverse.truth,model.priority)};
  const removeRepeat=fit(records.filter(r=>r.source!=="A-A1-repeat-observation"));
  const refine=xs=>xs.flatMap(x=>[4*x,4*x+1,4*x+2,4*x+3]);
  const refinedZone=union(model.byBoard.flatMap((a,i)=>model.byBoard.slice(i+1).map(b=>intersect(refine(a.footprint),refine(b.footprint)))));
  check("direct A-B overlap not transitive A-B-C",eq(directA,[2])&&!model.intersections.some(x=>eq(x.pair,["A","C"])));
  check("zone is union of intersections, not union of damage footprints",eq(model.zone,[2,3]));
  check("exact surface subdivision preserves represented overlap area",eq(refinedZone,refine(model.zone))&&refinedZone.length/4===model.zone.length);
  check("exclude different external factor class from matched cohort",eq(model.ids,["A","B","C","U"])&&eq(ignoredFactors.priority,[1,0]));
  check("unknown unit remains in denominator and is not a negative",model.scores.every(x=>x.denominator===4&&x.unknown===1));
  check("repeat observation does not increase score",eq(model.scores,removeRepeat.scores)&&eq(model.zone,removeRepeat.zone));
  check("past and late evidence not used as current known evidence",!model.sources.includes("A-A-old-obs")&&!model.sources.includes("U-U-late-obs")&&model.scores[6].positive===0&&model.scores[7].positive===0);
  check("held-out board cannot feed its own master result",eq(model,fit(records.concat([record("D","D1",heldOut.truth)]))));
  check("priority comparison uses equal inspection area and gives constructed positive result",comparison.local.inspected_area===comparison.withMaster.inspected_area&&comparison.local.confirmed_damaged_area===0&&comparison.withMaster.confirmed_damaged_area===2);
  check("contrary synthetic outcome retained",comparison.adverseLocal.confirmed_damaged_area===2&&comparison.adverseWithMaster.confirmed_damaged_area===0);
  check("no authorization or inferred absence on uninspected cells",Object.values(comparison).every(x=>!x.individual_authorization&&x.unknown_uninspected.length===6));
  return {scope:"synthetic architectural reference only; no physical validation, no operational requirement or task change",context,roster,records,baseline,heldOut,adverse,model,directA,ignoredFactors:{ids:ignoredFactors.ids,priority:ignoredFactors.priority},comparison,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
const result=verticalReference();
console.log(JSON.stringify(result,null,2));
if(result.passed!==result.total)process.exitCode=1;
