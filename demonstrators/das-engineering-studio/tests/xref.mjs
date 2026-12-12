// Run against a local HTTP server rooted at studio/. No application test hooks.
import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync,mkdirSync,writeFileSync,readdirSync} from "node:fs";
import {cpus} from "node:os";
import assert from "node:assert/strict";
import local from "../studio/local-sources.js";
const {chromium}=createRequire(import.meta.url)("playwright-core");
const [dir,url]=process.argv.slice(2);
mkdirSync(dir);
const sha=b=>createHash("sha256").update(b).digest("hex");
const git=(...args)=>execFileSync("git",args,{encoding:"utf8"}).trim();
const bytes=file=>readFileSync(file);
const receipt={start:new Date(),base:git("rev-parse","HEAD"),tree:git("rev-parse","HEAD:demonstrators/das-engineering-studio/studio"),
  cpu:cpus()[0].model,node:process.version,url,viewport:{width:1536,height:960},observations:[],requests:[],external:[],errors:[],screens:{},sources:{}};
const add=(action,expected,actual)=>receipt.observations.push({action,expected,actual});
const hashInputs=()=>["master/das-air-01-m7.json","studio/data/aircraft.json","studio/space.js","tests/ACCEPTANCE-20.md"]
  .map(file=>({file,sha256:sha(bytes(file)),blob:git("hash-object",file)}));
receipt.before=hashInputs();
assert.equal(receipt.before[0].blob,"989f8490432c4a27996b2bbd21d870b78f93e64a");
assert.equal(receipt.before[1].blob,"bbf16d9bb9f3afacf88f7e640ee56fd65ff8060c");
assert.equal(receipt.before[2].blob,"ab45252b25348077a9a482d29eccef9457a7bc3c");
assert(!readdirSync("studio",{recursive:true}).some(f=>/das-air-01-m7/i.test(f)));
function verify(refs){
  for(const [key,x] of Object.entries(refs)){
    const b=bytes("studio/data/xref/"+key+".json");
    const blob=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
    assert.equal(blob,x.sha);assert.equal(sha(b),x.sha256);receipt.sources[key]=x;
  }
}
verify(local);
const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||"C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
const ctx=await browser.newContext({viewport:receipt.viewport,deviceScaleFactor:1,locale:"ru-RU",serviceWorkers:"block"});
receipt.edge=browser.version();
const p=await ctx.newPage();
p.setDefaultTimeout(12000);
p.on("pageerror",e=>receipt.errors.push(e.message));
ctx.on("request",r=>{
  const u=new URL(r.url());
  if(u.origin===new URL(url).origin)receipt.requests.push(u.pathname);
  else receipt.external.push(u.origin);
});
const click=id=>p.click("#"+id),select=(id,v)=>p.selectOption("#"+id,v);
const frame=()=>p.evaluate(()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve))));
const shot=async name=>{await frame();receipt.screens[name]=sha(await p.screenshot({path:dir+"/"+name+".jpg",type:"jpeg",quality:88}));};
const state=()=>p.evaluate(()=>({version:v.space.version,roots:v.state.roots,front:v.state.region.front,belt:v.state.region.belt,
  hidden:v.state.hidden,camera:[...v.camera.position.toArray(),...v.controls.target.toArray(),...v.camera.quaternion.toArray()]}));
const value=id=>p.locator("#"+id).textContent();
const search=q=>p.fill("#search",q);
const path=async q=>{await search(q);await p.click('[data-path="'+q+'"]');};
async function inspectCuts(k){
  await click("tick"+k);
  const views=[];
  for(let i=0;i<4;i++){
    await click("layer"+i);
    const html=await p.locator("#iPanel").innerHTML();
    if(k<2)assert(!/E-pre|D@2|fixture\/pre|L-corrosion|retrospective_revision/.test(html),"Late data at "+k);
    if(k===0)assert(!/E-op|E-post|G-plus|L-removal|700, 1000/.test(html));
    const t=await value("iPanel");
    assert(t.includes("authorization=false")&&t.includes("RETURN_READY=false"));
    if(i===1){
      assert(t.includes("D@1"));
      if(k>0)assert(t.includes("(700, 1000)")&&t.includes("(100, 0)"));
      if(k===2)assert(["D@2","(200, 0)","(800, 1000)","[700, 800]","[800, 800]"].every(x=>t.includes(x)));
      await shot("models-"+k);
    }
    if(i===3)assert(["G4","R6","HIST-ANCHOR","PO-JOINT","Q_admit","Q_hist"].every(x=>t.includes(x)));
    views.push(sha(t));
  }
  const s=JSON.parse(await p.locator("#iPanel > details.x-source pre").textContent());
  const slice=JSON.parse(bytes("studio/data/xref/control-result.json")).slices[k];
  assert.deepEqual(s,slice);
  add("I tick "+k+" / four layers","same as /slices/"+k+"; no later sources",{views,evidence:s.evidence.map(e=>e.id),history:s.history,D:s.damage_history.map(d=>d.quantity),C:s.current_model.quantity,event:s.event.id&&[s.event.before,s.event.after,s.event.corrosion,s.event.removed_remaining_metal],status:s.operational_outcome});
  return views;
}
try{
  await p.goto(url);await p.waitForSelector("#workspace[data-ready=true]");await frame();
  receipt.readyTwoFramesMs=await p.evaluate(()=>performance.now());
  await p.evaluate(async()=>{
    const {View}=await import("./view.js"),old=View.prototype.pick;
    View.prototype.pick=function(...a){window.v=this;View.prototype.pick=old;return old.apply(this,a);};
  });
  await p.hover("#scene");await p.waitForFunction(()=>window.v);
  receipt.scene=await p.evaluate(()=>{
    const gl=v.renderer.getContext(),ext=gl.getExtension("WEBGL_debug_renderer_info");
    return {renderer:ext?gl.getParameter(ext.UNMASKED_RENDERER_WEBGL):gl.getParameter(gl.RENDERER),
      meshes:v.meshes.length,triangles:v.renderer.info.render.triangles,memory:performance.memory?.usedJSHeapSize??"NOT_AVAILABLE",
      nodes:v.space.nodes.size};
  });
  await shot("overview");
  await select("ata","57");await select("role","frame");
  assert.deepEqual(await p.locator("[data-entity]").evaluateAll(es=>es.map(e=>e.dataset.entity)),["FRAME-R"]);
  await select("role","");await search("PANEL");
  for(const key of ["PANEL-R","PANEL-IN"]){
    await p.click('[data-entity="'+key+'"]');
    const facts=await value("facts");assert(facts.includes(key==="PANEL-R"?"SURF-R-OUT":"SURF-R-IN"));
    assert(facts.includes("SKIN-R-001")&&facts.includes("UNKNOWN"));add("Inspect "+key,"distinct surfaces",facts);
  }
  await search("");await select("ata","");await select("role","exterior");
  const exterior=await p.locator("[data-entity]").evaluateAll(es=>es.map(e=>e.dataset.entity));
  assert(exterior.includes("AIR-PATCH")&&exterior.includes("AIR-ENV"));add("Exterior","both no ATA",exterior);
  await select("role","");await click("local");await click("cellsTab");
  await path("344541");await path("61");await search("");
  const before=await state();assert.equal(before.roots.length,2);
  await click("isolate");await click("isolate");await click("toNeighbor");await click("local");
  assert.deepEqual((await state()).roots,before.roots);
  await select("mode","hide");await path("61");await select("mode","cell");
  await click("refine");assert(await p.isDisabled("#apply"));const plan=await value("plan");
  await shot("guard");await p.check("#includeAll");await click("apply");await p.waitForFunction(n=>v.space.version>n,before.version);
  const after=await state();assert.deepEqual(before.roots,after.roots);
  const tree=await p.evaluate(front=>front.map(parent=>({parent,present:v.space.nodes.has(parent),bounds:v.space.bounds(parent),
    children:Array.from({length:8},(_,i)=>parent+i).map(id=>({id,leaf:v.space.leaves.has(id),bounds:v.space.bounds(id)}))})),before.front);
  for(const r of tree)assert(r.present&&r.children.every(c=>c.leaf));
  assert.equal(after.front.length,before.front.length*8);
  add("Mixed D6+D2, hide 61, confirm","parents and 8 children per leaf",{before,plan,after,tree});
  await select("mode","hide");await path("61");assert.deepEqual((await state()).hidden,[]);
  await select("mode","cell");await search("");await select("level","2");await select("level","1");
  const baseline=await state();
  await click("infoTab");await p.waitForSelector("#tick0");
  const early=await inspectCuts(0),one=await inspectCuts(1);await inspectCuts(2);
  assert.deepEqual(await inspectCuts(1),one);assert.deepEqual(await inspectCuts(0),early);
  await click("layer0");await click("annotate");await p.fill("#annotation","Контур не задан");
  await click("rejectG7");assert.match(await value("writeStatus"),/Отказ/);await shot("refusal");
  await click("geoTab");await click("toNeighbor");await click("local");
  for(const axis of ["x","y","z"]){
    await select("section",axis);
    const offset={x:5.50125,y:0.4325,z:-1.38}[axis];
    await p.fill("#precise",String(offset));await p.press("#precise","Tab");
    await click("plus");assert(Number(await p.inputValue("#precise"))>offset);
    await click("minus");assert(Math.abs(Number(await p.inputValue("#precise"))-offset)<1e-12);
    await click("axial");await frame();
    assert.match(await value("sketchInfo"),/AIR-F1/);
    const plane=await value("viewName");assert(plane.includes({x:"YZ",y:"XZ",z:"XY"}[axis]));
    add("Axial sketch "+axis,"shared coordinates and version",{plane,meta:await value("sketchInfo")});
    if(axis==="y")await shot("axis");
    await click("back3d");
  }
  await select("section","");await click("infoTab");
  assert.equal(await p.inputValue("#annotation"),"Контур не задан");
  await click("saveI");assert.match(await value("writeStatus"),/подтвердите/);
  await p.check("#confirmI");await click("saveI");
  const note=JSON.parse(await p.locator("#iPanel details").filter({hasText:"Аннотация I · v1"}).locator("pre").textContent());
  assert.equal(note.identity.surface_id,"TEST-SURFACE");assert.equal(note.datum.geometry_version,"G0");
  add("Reject G7, change camera, save I","manual confirmation; annotation only",note);
  assert.deepEqual(await state(),baseline);
  await click("geoTab");
  // Fault injection for the selection guard only. No claim about boundary accuracy.
  await p.evaluate(()=>{
    const original=v.pick;window.originalPick=original;
    v.pick=()=>({path:"0".repeat(20)});
  });
  await p.click("#scene");assert.match(await value("notice"),/Неоднозначная/);
  await p.evaluate(()=>v.pick=window.originalPick);assert.deepEqual(await state(),baseline);
  add("Injected D20 raster mismatch","refusal and no mutation",await value("notice"));
  // Fleet stage
  receipt.after=hashInputs();assert.deepEqual(receipt.before,receipt.after);
  assert.deepEqual(receipt.errors,[]);
  receipt.status="PASS";
}catch(e){
  receipt.status="FAIL";receipt.error=e.stack;process.exitCode=1;await shot("failure").catch(()=>{});
}finally{
  receipt.end=new Date();await browser.close();writeFileSync(dir+"/receipt.json",JSON.stringify(receipt,null,2)+"\n");
  console.log(receipt.status,receipt.error,receipt.errors,receipt.external,receipt.observations.length);
}
