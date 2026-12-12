import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {Space, children, center, constructionOctants, prepareConstruction} from "../studio/space.js";

const pkg=JSON.parse(readFileSync(new URL("../studio/data/aircraft.json",import.meta.url)));
const tree=new Space(pkg.frame,pkg.initial);
const anchor=tree.locate(pkg.initial.local_seed);
const parent=anchor.slice(0,-1);
assert.deepEqual(tree.normalize([anchor,parent,anchor]),[parent]);
const adjacent=tree.region([parent]).belt.find(p=>p.length!==parent.length);
const plan=tree.prepare([parent,adjacent,anchor]);
const oldBounds=new Map([...tree.nodes].map(p=>[p,tree.bounds(p)]));
const oldBelt=tree.region(plan.roots).belt;
const excluded=tree.toggle([parent],anchor);
assert.equal(tree.region(excluded).front.length,7);
assert(!tree.region(excluded).front.includes(anchor));
const volume=paths=>paths.reduce((sum,p)=>sum+(pkg.frame.side/2**p.length)**3,0);
tree.refine(plan);
assert.equal(tree.nodes.size,oldBounds.size+plan.front.length*8);
for(const p of plan.front) for(const c of children(p)) {
  assert(tree.leaves.has(c));assert.equal(tree.locate(center(tree.bounds(c))),c);
}
for(const [p,b] of oldBounds) assert.deepEqual(tree.bounds(p),b);
assert(oldBelt.every(p=>tree.leaves.has(p)));
assert.equal(volume(plan.roots),volume(tree.region(plan.roots).front));
assert.throws(()=>tree.refine(plan));
assert.equal(tree.locate([-32,32,33]),null);
assert(tree.locate([32,32,32]).startsWith("77"));
assert(tree.locate([0,0,0]).startsWith("7"));
const compact=new Space(pkg.frame,pkg.initial);
const initialNodes=[...compact.nodes];
const missing=constructionOctants.filter(p=>compact.leaves.has(p));
prepareConstruction(compact);
assert(initialNodes.every(p=>compact.nodes.has(p)));
assert.equal(compact.nodes.size,initialNodes.length+8*missing.length);
const level2=constructionOctants.flatMap(children);
assert(level2.every(p=>compact.nodes.has(p)));
assert.equal(volume(constructionOctants),32**3);assert.equal(volume(level2),32**3);
const baselineVersion=compact.version;
prepareConstruction(compact);assert.equal(compact.version,baselineVersion);
const [first,second]=constructionOctants,child=children(first)[0];
const partial=compact.toggle([first,second],child);
assert.equal(volume(partial),volume([first,second])-volume([child]));
assert.deepEqual(compact.toggle([...children(first),second],first),[second]);
assert.deepEqual(compact.toggle([child,second],first),[first,second]);
assert.deepEqual(compact.normalize([first,child,second]),[first,second]);
console.log(JSON.stringify({status:"PASS",compact_L1:constructionOctants.length,compact_L2:level2.length,
  compact_baseline_added:compact.nodes.size-initialNodes.length,anchor,roots:plan.roots,front:plan.front.length,
  added_nodes:tree.nodes.size-oldBounds.size,retained_nodes:oldBounds.size,retained_neighbor_leaves:oldBelt.length,
  core_volume_m3:volume(plan.roots),tree_version:tree.version}));
