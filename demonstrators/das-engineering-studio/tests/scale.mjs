// Run from the demonstrator directory with Node. The same fixture is used in Edge.
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {execFileSync} from "node:child_process";
import {cpus,totalmem} from "node:os";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
import {Space,prepareConstruction,overlaps,center,MAX_DEPTH} from "../studio/space.js";

export const sizes=[10001,100001,1000001];
export const roots=["251","433"];
export function seedRemote(space,target){
  // Breadth first, octants 0..7, entirely under AIR-T1/00. This is initial data.
  const count=(target-space.nodes.size)/8;
  if(!Number.isInteger(count) || count<1 || !space.leaves.has("00"))throw Error("fixture");
  const queue=["00"];
  for(let i=0;i<count;){
    const end=Math.min(count,queue.length);
    space.split(queue.slice(i,end));
    for(;i<end;i++)for(let j=0;j<8 && queue.length<count;j++)queue.push(queue[i]+j);
  }
  if(space.nodes.size!==target)throw Error("wrong size");
}
const pkg=JSON.parse(readFileSync("studio/data/aircraft.json"));
function build(){
  const tree=new Space(pkg.frame,pkg.initial);
  prepareConstruction(tree);
  return tree;
}
function diagnostic(){
  const t=build(),anchor=t.locate(pkg.initial.local_seed),trace=[];
  function check(paths){
    // Small reference only. No full scan in the measured processes.
    const {roots,front,belt}=t.region(paths),inside=[],touching=[];
    for(const p of t.leaves){
      if(roots.some(r=>p.startsWith(r)))inside.push(p);
      else if(roots.some(r=>overlaps(t.bounds(p),t.bounds(r))))touching.push(p);
    }
    assert.deepEqual(front,inside.sort());assert.deepEqual(belt,touching.sort());
  }
  for(const paths of [[],[""],["25","251","43"],["07","70"],["0","3","7"],[anchor,"16"]])check(paths);
  let p=anchor;
  while(p.length<MAX_DEPTH){
    const plan=t.prepare([p]),before=t.bounds(p),context=t.region([p]).belt;
    const operation=t.refine(plan);assert.deepEqual(t.bounds(p),before);
    assert(context.every(q=>t.leaves.has(q)));
    assert.throws(()=>t.refine(plan));
    p+="7";check([p,"251"]);assert.equal(t.locate(center(t.bounds(p))),p);
    trace.push({p,operation});
  }
  const missing=t.toggle([""],p);
  assert.deepEqual(t.toggle(missing,""),[""]); // 1 - 2^-60 rounds to 1 in binary64
  assert.deepEqual(t.toggle(t.toggle(missing,p),""),[]);
  const plan=t.prepare(["251",p]),version=t.version;
  assert(plan.blocked);assert.throws(()=>t.refine(plan));assert.equal(t.version,version);
  assert(t.leaves.has("251"));assert.equal(t.locate(t.bounds(p).min),p);
  const b=t.bounds(p);
  return {trace,checks:"front/belt vs scan, identity, stale plan, one missing D20 slot, blocked mixed front",
    step_mm:(b.max[0]-b.min[0])*1000,bounds:b,root:t.bounds(""),status:"PASS"};
}
function memory(){
  const {rss,heapUsed}=process.memoryUsage();return {rss,heapUsed};
}
function trial(target){
  const before=memory(),start=performance.now(),t=build();
  seedRemote(t,target);
  const setup_ms=performance.now()-start,loaded=memory(),n=t.nodes.size,leaves=t.leaves.size;
  const actions=[];
  for(let i=0;i<3;i++){
    const timings=[];
    let region;
    for(let j=0;j<9;j++){
      const a=performance.now(),f=t.frontier(roots),b=performance.now(),belt=t.neighbors(f.roots),c=performance.now();
      region={front:f.front,belt:belt.belt,visits:{front:f.visited,belt:belt.visited}};
      timings.push({front_ms:b-a,belt_ms:c-b});
    }
    const a=performance.now(),plan=t.prepare(roots),b=performance.now(),result=t.refine(plan),c=performance.now();
    assert.deepEqual(region.front,plan.front);assert.equal(result.added,16*8**i);
    assert(region.belt.every(p=>t.leaves.has(p)));assert.deepEqual(t.region(roots).belt,region.belt);
    actions.push({...region,timings,preview_ms:b-a,preview_visits:plan.visited,refine_ms:c-b,result,after:memory()});
  }
  assert(t.prepare(roots).blocked);
  return {n,leaves,setup_ms,before,loaded,actions};
}
const file=fileURLToPath(import.meta.url);
if(process.argv[1]===file){
  if(process.argv[2]==="child")console.log(JSON.stringify(trial(Number(process.argv[3]))));
  else{
    const dir=process.argv[2];mkdirSync(dir);
    const report={date:new Date().toISOString(),node:process.version,platform:process.platform,cpu:cpus()[0].model,
      total_bytes:totalmem(),roots,acceptance:"OPEN",runs:[]};
    try{
      report.deep=diagnostic();
      report.legacy=JSON.parse(execFileSync(process.execPath,["tests/space_smoke.mjs"],{encoding:"utf8"}));
      for(const n of sizes){
        const r=JSON.parse(execFileSync(process.execPath,[file,"child",String(n)],{encoding:"utf8"}));
        report.runs.push(r);
        for(const [i,action] of r.actions.entries())for(const key of ["front","belt","visits","result"])
          assert.deepEqual(action[key],report.runs[0].actions[i][key]);
        console.log(n,r.setup_ms,r.loaded,r.actions.map(a=>[a.visits,a.refine_ms]));
      }
      report.status="PASS";
    }catch(e){report.status="FAIL";report.error=e.stack;throw e;}
    finally{writeFileSync(dir+"/core.json",JSON.stringify(report,null,2)+"\n");}
  }
}
