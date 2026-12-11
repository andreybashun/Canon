import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {Space, children, center} from "../studio/space.js";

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
console.log(JSON.stringify({status:"PASS",anchor,roots:plan.roots,front:plan.front.length,
  added_nodes:tree.nodes.size-oldBounds.size,retained_nodes:oldBounds.size,retained_neighbor_leaves:oldBelt.length,
  core_volume_m3:volume(plan.roots),tree_version:tree.version}));
