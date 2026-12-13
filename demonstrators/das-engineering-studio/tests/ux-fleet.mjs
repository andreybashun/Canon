import {createRequire} from "node:module";
import {execFileSync} from "node:child_process";
import {mkdirSync,writeFileSync,readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
const {chromium}=createRequire(import.meta.url)("playwright-core");
const [dir,url]=process.argv.slice(2);mkdirSync(dir);
const git=(...args)=>execFileSync("git",args,{encoding:"utf8"}).trim();
const hash=b=>createHash("sha256").update(b).digest("hex");
const log={base:git("rev-parse","HEAD"),tree:git("rev-parse","HEAD:demonstrators/das-engineering-studio/studio"),time:new Date(),url,
  viewport:{width:1600,height:1000},m7:hash(readFileSync("master/das-air-01-m7.json")),g7:hash(readFileSync("studio/data/aircraft.json")),errors:[],shots:{}};
assert.equal(log.m7,"d953c32bca1aa40631f078057c0b924c58ca348a8a1dacb958edac446f73c3f0");
assert.equal(log.g7,"c5555af12013e3d746e6a84519c790c9f72221bfe79affac853dbdaf150073c7");
const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||"C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
log.edge=browser.version();
const p=await browser.newPage({viewport:log.viewport,locale:"ru-RU",deviceScaleFactor:1});
p.setDefaultTimeout(10000);
p.on("pageerror",e=>log.errors.push(e.message));
p.on("console",m=>{if(m.type()==="error"&&/shader|WebGL|three.js/i.test(m.text()))log.errors.push(m.text());});
const click=id=>p.click("#"+id),select=(id,v)=>p.selectOption("#"+id,v),text=id=>p.locator("#"+id).textContent();
const frame=()=>p.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(()=>r()))));
const shot=async name=>{await frame();log.shots[name]=hash(await p.screenshot({path:dir+"/"+name+".png"}));};
const state=()=>p.evaluate(()=>({roots:v.state.roots,hidden:v.state.hidden,version:v.space.version,selected:v.state.selected,
  camera:[...v.camera.position.toArray(),...v.controls.target.toArray(),...v.camera.quaternion.toArray()],nodes:v.space.nodes.size}));
async function open(){
  await p.goto(url,{waitUntil:"domcontentloaded"});await p.waitForSelector("#workspace[data-ready=true]");
  await p.evaluate(async()=>{
    const {View}=await import("./view.js"),old=View.prototype.pick;
    const {SectionView}=await import("./section-view.js"),begin=SectionView.prototype.begin;
    View.prototype.pick=function(...a){window.v=this;return old.apply(this,a);};
    SectionView.prototype.begin=function(...a){window.d=this;return begin.apply(this,a);};
  });
  await p.hover("#scene");await p.waitForFunction(()=>window.v);await frame();
}
const opacity=()=>p.evaluate(()=>Object.fromEntries(["FUS-01","WING-R","PANEL-R"].map(id=>{
  const m=v.meshes.find(x=>x.userData.entity.id===id),{opacity,transparent,depthWrite}=m.material;
  return [id,{visible:m.visible,opacity,transparent,depthWrite}];
})));
try{
  await open();
  await click("local");await select("ata","57");await click("cellsTab");
  await p.fill("#search","344541");await p.click('#catalog [data-path="344541"]');
  await click("infoTab");await click("tick1");await click("annotate");await p.fill("#annotation","Контекст I");
  log.original=await state();
  await p.evaluate(()=>{window.shared=v.renderer;});
  await click("fleetMode");await frame();
  assert(await p.isVisible("#scene")&&await p.isVisible(".fleet-warning"));
  await shot("fleet-k10");
  const atlas=()=>p.evaluate(()=>({layer:document.querySelector("#fleetLayer").textContent,
    scores:v.state.atlas.scores,paths:v.shell.cells.map(c=>c.path),zone:v.state.atlas.zone,
    colors:v.shell.quad.material.uniforms.ratings.value.map(c=>c.toArray())}));
  log.k10=await atlas();
  assert.deepEqual(log.k10.paths,["07","16","25","34","43","52","61","70"]);
  const card=()=>text("scorePanel");
  const expected=await card();
  assert(expected.includes("[1/4, 3/4]"));assert(!expected.includes("B-B1"));
  await click("cell4");await click("cell2");assert.equal(await card(),expected);
  log.treeCard=hash(Buffer.from(await card()));await shot("tree");
  await click("cell0");await p.fill("#fleetSearch","AIR-T1/25");
  await shot("search");await p.press("#fleetSearch","Enter");assert.equal(await card(),expected);
  await click("cell3");await p.fill("#fleetSearch","V-2");await p.press("#fleetSearch","Enter");
  assert.equal(await card(),expected);log.search=hash(Buffer.from(await card()));
  await click("cell1");await frame();
  const point=await p.evaluate(()=>{
    const {visible,w,h}=v.shell.screenMap(),r=v.canvas.getBoundingClientRect(),stats={};
    let point;
    for(let j=4;j<h-4;j++)for(let i=4;i<w-4;i++){
      const ix=j*w+i,id=visible[ix*4];
      if(!id)continue;
      stats[id]=(stats[id]||0)+1;
      if(id===3&&[-3,3,-3*w,3*w].every(k=>visible[(ix+k)*4]===3))point={x:r.x+i+.5,y:r.y+h-j-.5};
    }
    return {point,stats};
  });
  log.surface=point;
  log.viewportFit=await p.evaluate(()=>{
    const {extents,w,h}=v.shell.screenMap();
    return [...extents.values()].every(([l,b,r,t])=>l>0&&b>0&&r<w-1&&t<h-1);
  });
  assert(log.viewportFit,"Entire airframe must fit the initial view");
  assert(point.point,"V-2 must be exposed in the default view");
  await p.mouse.click(point.point.x,point.point.y);
  assert.equal(await card(),expected);log.mouse=hash(Buffer.from(await card()));await shot("mouse");
  await click("release1");log.k11=await atlas();assert.deepEqual(log.k11.zone,[2,3]);
  assert((await card()).includes("[1/2, 3/4]"));await shot("fleet-k11");
  await click("release2");assert((await card()).includes("original-K10"));
  await click("release3");log.conflict=await atlas();assert.equal(log.conflict.colors[2][0],-1);
  assert((await card()).includes("CONFLICT"));await shot("diagnostic");
  await click("release0");assert.equal(await card(),expected);
  await click("atlasTab1");assert((await card()).includes("UNKNOWN"));await click("airAIR-ENV");
  await click("fleetHome");await shot("exterior");
  await p.fill("#fleetSearch","AIR-PATCH");await p.press("#fleetSearch","Enter");
  assert((await text("fleetLayer")).includes("AIR-PATCH"));await shot("patch");
  await click("airAIR-ENV");await frame();
  const xy=await p.evaluate(()=>{
    const patch=v.meshes.find(m=>m.userData.entity.id==="AIR-PATCH");
    const pos=patch.position.clone().project(v.camera),r=v.canvas.getBoundingClientRect();
    return [r.x+r.width*(pos.x+1)/2,r.y+r.height*(1-pos.y)/2];
  });
  await p.mouse.click(...xy);assert((await text("fleetLayer")).includes("AIR-PATCH"));
  await click("atlasTab2");await click("wave1");await shot("dyn");
  assert(!await p.evaluate(()=>v.state.atlas));await click("atlasTab0");
  await click("instanceMode");await frame();log.returned=await state();
  assert.deepEqual(log.original,log.returned);
  assert(await p.evaluate(()=>window.shared===v.renderer));
  assert.equal(await p.inputValue("#search"),"344541");assert.equal(await p.inputValue("#ata"),"57");
  assert.equal(await p.inputValue("#annotation"),"Контекст I");
  await shot("restored");
  assert.deepEqual(log.errors,[]);log.status="PASS";
}catch(e){log.status="FAIL";log.error=e.stack;process.exitCode=1;await shot("failure").catch(()=>{});}
finally{
  await browser.close();
  writeFileSync(dir+"/receipt.json",JSON.stringify(log,null,2)+"\n");
  console.log(log.status,log.error,log.errors,Object.keys(log.shots));
}
