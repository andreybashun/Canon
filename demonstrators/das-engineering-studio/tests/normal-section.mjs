// Normal cuts share the AIR-T1 selection and refinement handlers with 3D.
// Run from demonstrators/das-engineering-studio against a fresh local tab.
import {createRequire} from "node:module";
import assert from "node:assert/strict";
import {mkdirSync,writeFileSync,readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
const {chromium}=createRequire(import.meta.url)("playwright-core");
const dir=process.argv[2],url=process.argv[3]||"http://127.0.0.1:8081/";
mkdirSync(dir);
const sha=bytes=>createHash("sha256").update(bytes).digest("hex");
const log={base:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),
  time:new Date().toISOString(),url,node:process.version,acceptance:"OPEN",sha:{},shots:{},errors:[],refine:[]};
for(const file of ["index.html","studio.css","app.js","section-view.js","section-geometry.js","data/aircraft.json"])
  log.sha[file]=sha(readFileSync("studio/"+file));
const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||"C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
const p=await browser.newPage({viewport:{width:1536,height:960},deviceScaleFactor:1,locale:"ru-RU"});
p.setDefaultTimeout(8000);
log.browser=browser.version();
p.on("pageerror",e=>log.errors.push(e.stack));
p.on("console",msg=>{if(msg.type()==="error" && /shader|webgl|three|uncaught/i.test(msg.text()))log.errors.push(msg.text());});
const frame=()=>p.evaluate(()=>new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(()=>done()))));
const click=id=>p.click("#"+id);
const shot=async name=>{await frame();log.shots[name]=sha(await p.screenshot({path:dir+"/"+name+".png"}));};
const state=()=>p.evaluate(()=>({roots:v.state.roots,version:v.space.version,nodes:v.space.nodes.size,
  camera:[...v.camera.position.toArray(),...v.controls.target.toArray(),...v.camera.quaternion.toArray()],
  hidden:v.state.hidden,front:v.state.region.front,plane:window.d?.active?d.cells.length:0}));
async function open(){
  await p.goto(url);
  await p.waitForSelector("#workspace[data-ready=true]");
  await p.evaluate(async()=>{
    const {View}=await import("./view.js"),{SectionView}=await import("./section-view.js");
    const old=View.prototype.pick,enter=SectionView.prototype.open;
    View.prototype.pick=function(...args){window.v=this;View.prototype.pick=old;return old.apply(this,args);};
    SectionView.prototype.open=function(...args){window.d=this;SectionView.prototype.open=enter;return enter.apply(this,args);};
  });
  const r=await p.locator("#scene").boundingBox();await p.mouse.move(r.x+15,r.y+25);
  await p.waitForFunction(()=>window.v);
}
async function contact(prefix){
  await frame();
  const point=await p.evaluate(q=>{
    const {w,h,visible}=v.shell.screenMap(),r=v.canvas.getBoundingClientRect();
    let score=Infinity,best;
    for(let y=8;y<h-8;y+=4)for(let x=8;x<w-8;x+=4){
      const k=4*((h-y-1)*w+x),cell=v.shell.cells[visible[k]+256*visible[k+1]-1];
      if(!cell?.path.startsWith(q))continue;
      const d=(x-w*.47)**2+(y-h*.45)**2;
      if(d<score){score=d;best={x:r.left+x+.5,y:r.top+y+.5,path:cell.path};}
    }
    return best;
  },prefix);
  assert(point,"No surface "+prefix);
  await p.mouse.click(point.x,point.y);assert.deepEqual((await state()).roots,[point.path]);
  return point.path;
}
async function apply(){
  const before=await state();await click("refine");
  const plan=await p.innerText("#plan");
  if(await p.isVisible("#guard"))await p.check("#includeAll");
  await click("apply");await p.waitForFunction(i=>v.space.version===i+1,before.version);await frame();
  const after=await state();assert.equal(after.nodes-before.nodes,before.front.length*8);
  assert.deepEqual(after.roots,before.roots);assert.deepEqual(after.camera,before.camera);
  log.refine.push({plan,added:after.nodes-before.nodes,version:after.version,roots:before.roots});
}
async function points(prefix){
  return p.evaluate(q=>{
    const rect=d.canvas.getBoundingClientRect(),found=[];
    for(const cell of d.cells){
      if(!cell.path.startsWith(q)||cell.hidden)continue;
      const xy=[0,1].map(i=>cell.polygon.reduce((s,p)=>s+p[i],0)/cell.polygon.length);
      const [x,y]=d.screen(xy);
      if(x<10||y<10||x>rect.width-10||y>rect.height-10)continue;
      const world=d.frame.point(...xy),leaf=v.space.locate(world.toArray());
      if(!leaf.startsWith(cell.path))throw Error("Mismatched plane and octree "+cell.path+" "+leaf);
      const area=Math.abs(cell.polygon.reduce((s,p,i)=>{
        const q=cell.polygon[(i+1)%cell.polygon.length];return s+p[0]*q[1]-p[1]*q[0];
      },0))/2;
      const dist=Math.hypot(...xy);
      found.push({x:x+rect.left,y:y+rect.top,path:cell.path,leaf,area,dist});
    }
    return found.sort((a,b)=>b.area-a.area);
  },prefix);
}
async function toggle(pt){
  await p.mouse.move(pt.x,pt.y);
  assert((await p.innerText("#tooltip")).includes("AIR-T1/"+pt.path+" ·"));
  await p.mouse.click(pt.x,pt.y);
}
async function inspectPlane(){
  await p.waitForSelector("#sectionCanvas");await frame();
  const actual=await p.evaluate(()=>{
    const {origin,normal,u,v:up}=d.frame;
    const hit=v.geometryHit();
    const n=hit?.face.normal.clone().transformDirection(hit.object.matrixWorld);
    const rows=d.contours.map(c=>[c.mesh.userData.entity.id,c.segments.length]);
    const image=d.ctx.getImageData(0,0,d.canvas.width,d.canvas.height).data;
    let white=0,cyan=0;
    for(let i=0;i<image.length;i+=4)if(image[i+3]>110){
      if(image[i]>205 && image[i+1]>210 && image[i+2]>210)white++;
      if(image[i]<120 && image[i+1]>150 && image[i+2]>160)cyan++;
    }
    return {origin:origin.toArray(),normal:normal.toArray(),tangent:u.toArray(),surfaceNormal:up.toArray(),source:d.entity,
      rows,angleCheck:n?normal.dot(n):null,originError:hit?.point.distanceTo(origin),white,cyan};
  });
  assert(actual.white>100&&actual.cyan>100);assert(Math.abs(actual.angleCheck)<1e-8);assert(actual.originError<1e-8);
  return actual;
}
try{
  await open();log.step="G7";
  await p.selectOption("#aggregate","FUS-01");await click("hideInactive");await p.selectOption("#level","2");
  const fus=await contact("");await apply();const before=await state();
  await shot("commands");
  await click("normalSection");log.fuselage=await inspectPlane();
  assert.equal((await state()).version,before.version);await shot("section");
  await click("clear");const children=await points(fus);assert(children.length>=3);
  const [a,b]=children.sort((l,r)=>l.dist-r.dist);
  log.step="frame and wheel";
  const base=await p.locator("#sectionCanvas").boundingBox();
  const span=await p.evaluate(()=>d.span);
  await p.mouse.move(base.x+base.width/2,base.y+base.height/2);
  await p.mouse.wheel(0,-320);await p.waitForFunction(z=>d.span<z,span);
  await p.mouse.wheel(0,320);await p.waitForFunction(z=>Math.abs(d.span-z)<1e-8,span);
  await p.keyboard.down("Shift");
  await p.mouse.move(a.x+3,a.y-3);await p.mouse.down();
  await p.mouse.move(a.x-3,a.y+3);await p.mouse.up();await p.keyboard.up("Shift");
  log.frame=await state();assert.deepEqual(log.frame.roots,[a.path]);await click("clear");
  log.step="toggle";await toggle(a);await toggle(b);await toggle(a);
  assert.deepEqual((await state()).roots,[b.path]);await toggle(a);
  log.multiple=await state();assert.deepEqual(log.multiple.roots,[a.path,b.path].sort());
  await shot("selection");await apply();await shot("refined");
  await click("refine");assert(await p.isDisabled("#apply"));log.nested=await p.innerText("#plan");
  await p.click('[value="cancel"]');await click("clear");
  const empty=await state();assert.deepEqual(empty.roots,[]);assert(empty.plane>0);
  log.step="visibility";
  await p.selectOption("#mode","hide");const t=(await points(a.path))[0];await toggle(t);
  assert.deepEqual((await state()).hidden,[t.path]);await toggle(t);
  assert.deepEqual((await state()).hidden,[]);await p.selectOption("#mode","cell");
  await toggle(t);await click("back3d");const back=await state();
  assert.deepEqual(back.camera,before.camera);assert.equal(back.version,empty.version);assert.deepEqual(back.roots,[t.path]);
  assert(!back.plane);log.returned=back;
  log.step="tree selection";
  await click("clear");await click("cellsTab");
  await p.locator('[data-path="'+fus+'"]').click();
  await click("normalSection");await p.waitForSelector("#sectionCanvas");
  log.treeContact=await p.evaluate(()=>d.frame.origin.toArray());await click("back3d");
  log.step="deep";
  await open();await click("local");await p.selectOption("#aggregate","PANEL-R");await click("hideInactive");
  let branch=await contact("344541");await click("normalSection");log.panel=await inspectPlane();
  for(let depth=6;depth<20;depth++){
    log.step="D"+depth;await apply();await click("clear");
    const children=await points(branch);
    assert(children.length>=2);
    const owner=await p.evaluate(()=>v.space.locate(d.frame.origin.toArray()));
    const near=children.find(c=>c.path===owner);
    assert(near,"Missing section cell at the contact point "+owner);
    assert.equal(near.path.length,depth+1);
    await toggle(near);assert.deepEqual((await state()).roots,[near.path]);
    await click("focus");await frame();branch=near.path;
  }
  log.deep=await state();assert.equal(log.deep.roots[0].length,20);
  log.finalPlane=await inspectPlane();await shot("depth20");await click("refine");assert(await p.isDisabled("#apply"));await p.click('[value="cancel"]');
  await click("clear");assert.deepEqual((await state()).roots,[]);
  assert.equal((await state()).nodes,log.deep.nodes);
  assert.deepEqual(log.errors,[]);delete log.step;log.status="PASS";
}catch(e){log.status="FAIL";log.error=e.stack;process.exitCode=1;
  await shot("failure").catch(()=>{});
}finally{
  await browser.close();writeFileSync(dir+"/protocol.json",JSON.stringify(log,null,2)+"\n");
  console.log(log.status,log.step,log.error,log.errors,log.deep);
}
