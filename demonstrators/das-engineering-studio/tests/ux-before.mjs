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
  await select("representation","surface");await shot("body");log.full=await opacity();
  await select("aggregate","WING-R");await shot("context");log.context=await opacity();
  log.view=await state();await select("representation","surface-edges");await shot("edges");
  assert.deepEqual(log.errors,[]);log.status="PASS";
}catch(e){log.status="FAIL";log.error=e.stack;process.exitCode=1;await shot("failure").catch(()=>{});}
finally{
  await browser.close();
  writeFileSync(dir+"/receipt.json",JSON.stringify(log,null,2)+"\n");
  console.log(log.status,log.error,log.errors,Object.keys(log.shots));
}
