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
  const solid={visible:true,opacity:1,transparent:false,depthWrite:true};
  assert.deepEqual(log.full["FUS-01"],solid);assert.equal(log.context["FUS-01"].opacity,.65);
  assert.deepEqual(log.context["WING-R"],solid);
  const summary=p.getByText("Слои и история",{exact:true});await summary.click();
  log.slider={};
  for(const rep of ["surface-edges","surface"]){
    await select("representation",rep);
    for(const n of [0,90,35]){
      await p.locator("#transparency").evaluate((el,n)=>{el.value=n;el.dispatchEvent(new Event("input",{bubbles:true}));},n);
      const m=await opacity();log.slider[rep+n]=m;
      assert.deepEqual(m["WING-R"],solid);
      assert.deepEqual(m["FUS-01"],{visible:true,opacity:1-n/100,transparent:n>0,depthWrite:n===0});
      assert.deepEqual(log.view,await state());if(rep==="surface")await shot("context-"+n);
    }
  }
  await summary.click();await click("hideInactive");assert(!(await opacity())["FUS-01"].visible);await shot("isolated");
  const xy=await p.evaluate(()=>{
    const {visible,w,h}=v.shell.screenMap(),r=v.canvas.getBoundingClientRect();
    for(let j=4;j<h-4;j++)for(let i=4;i<w-4;i++){
      const ix=j*w+i;
      if([0,-3,3,-3*w,3*w].every(k=>visible[(ix+k)*4]))return [r.x+i+.5,r.y+h-j-.5];
    }
  });
  await p.mouse.click(...xy);log.picked=await state();assert(log.picked.roots.length);
  await click("showAll");assert.deepEqual((await state()).roots,log.picked.roots);
  await click("clear");await select("aggregate","");await click("home");
  log.geometry=await p.evaluate(async()=>{
    const {skinSection,axisFrame,thickness,skinParts}=await import("./skin.js");
    const {Vector3,Box3}=await import("three");
    const {SectionFrame}=await import("./section-geometry.js");
    const panel=v.meshes.find(m=>m.userData.entity.id==="PANEL-R");
    const n=new Vector3(0,1,0).transformDirection(panel.matrixWorld);
    const u=new Vector3(1,0,0).transformDirection(panel.matrixWorld);
    const pt=window.panelTop=panel.position.clone().addScaledVector(n,.0325);
    const fit=up=>{
      const ys=skinSection(panel,new SectionFrame(pt,u,up)).flat().map(p=>p[1]);
      return Math.max(...ys)-Math.min(...ys);
    };
    const parts={},excluded=[];
    for(const m of v.meshes){
      const e=m.userData.entity.id,k=m.userData.partIndex;
      const c=new Box3().setFromObject(m).getCenter(new Vector3());
      const count=skinSection(m,axisFrame("z",c.z)).length;
      if(k===0&&skinParts.has(e))parts[e]=count;
      else if(count)excluded.push([e,k,count]);
    }
    const fus=v.meshes.find(m=>m.userData.entity.id==="FUS-01");
    const ring=skinSection(fus,axisFrame("z",0));
    // Every connected convex polygon lies outside the central open disk.
    const gap=Math.min(...ring.map(poly=>{
      const [a,b]=poly[0];
      return Math.min(...poly.map(([x,y])=>(a*x+b*y)/Math.hypot(a,b)));
    }));
    return {thickness,parts,excluded,gap,pt:pt.toArray(),perp:fit(n),oblique:fit(n.clone().add(new Vector3(0,0,1)))};
  });
  const g=log.geometry;assert.equal(g.thickness,.002);assert.equal(Object.keys(g.parts).length,11);
  assert(Object.values(g.parts).every(n=>n>0));assert.deepEqual(g.excluded,[]);assert(g.gap>1);
  assert(Math.abs(g.perp-.002)<1e-8);assert(Math.abs(g.oblique-.002*Math.SQRT2)<1e-8);
  const section=async(axis,value)=>{
    await select("section",axis);await p.fill("#precise",String(value));await p.press("#precise","Tab");await frame();
    assert(await p.isVisible("#skinKey"));
  };
  log.cuts={};
  for(const axis of ["x","y","z"]){
    await section(axis,0);
    const caps=await p.evaluate(()=>v.caps.caps.map(c=>c.source.userData.entity.id));
    assert(caps.includes("FUS-01"));if(axis==="z")await shot("axial-3d");
    await click("axial");await frame();
    const flat=await p.evaluate(()=>d.contours.filter(c=>c.skin.length&&c.mesh.visible).map(c=>c.mesh.userData.entity.id));
    log.cuts[axis]={caps,flat};assert.deepEqual(flat,caps);
    if(axis==="z"){
      await shot("flat");
      await p.evaluate(()=>{
        const ring=d.contours.find(c=>c.mesh.userData.entity.id==="FUS-01").skin;
        window.crown=ring.flat().reduce((a,b)=>b[1]>a[1]?b:a);
        [d.x,d.y]=crown;d.span=.12;d.schedule();
      });
      await shot("crown-flat");
    }
    await click("back3d");
    if(axis==="z"){
      await p.evaluate(()=>v.look([...crown,0],.18,[0,.12,1]));
      await shot("crown-3d");
    }
  }
  await select("section","");await click("home");await click("local");await select("aggregate","PANEL-R");await click("hideInactive");
  await section("z",-1.38);
  await p.evaluate(()=>v.look(panelTop.toArray(),.08,[0,0,1]));await shot("axial-3d-detail");
  log.detail=await p.evaluate(()=>v.caps.caps.map(c=>[c.source.userData.entity.id,c.mesh.geometry.attributes.position.count]));
  assert(log.detail.some(([id,n])=>id==="PANEL-R"&&n>0));
  const target=await p.evaluate(()=>{
    const rect=v.canvas.getBoundingClientRect();
    const mid=panelTop.clone();mid.y-=.001;mid.project(v.camera);
    const x=rect.x+(1+mid.x)*rect.width/2,y=rect.y+(1-mid.y)*rect.height/2;
    v.aim({clientX:x,clientY:y});
    const hit=v.geometryHit();
    return {x,y,cap:hit?.object.userData.cap,address:v.surfaceShell.cut.at(hit.point)?.path};
  });
  log.target=target;assert(target.cap);
  await p.mouse.click(target.x,target.y);assert.deepEqual((await state()).roots,[target.address]);
  await click("clear");
  const detail=async name=>{
    await p.evaluate(()=>{if(d.axial)[d.x,d.y]=d.frame.project(panelTop);d.span=.05;d.schedule();});
    await shot(name);
    const result=await p.evaluate(()=>{
      const data=d.ctx.getImageData(0,0,d.canvas.width,d.canvas.height).data;let amber=0;
      for(let i=0;i<data.length;i+=4)if(data[i]===193&&data[i+1]===139&&data[i+2]===76)amber++;
      return {amber,entity:d.entity,mmPerPx:1000/d.scale,roots:v.state.roots};
    });
    log[name]=result;assert(result.amber>1000);assert(await p.isVisible("#skinKey"));
  };
  await click("axial");await detail("flat-detail");await click("back3d");
  await select("section","");if(await p.isEnabled("#clear"))await click("clear");
  await p.evaluate(()=>v.look(panelTop.toArray(),.3,[0,1,.15]));await frame();
  await click("scene");log.panel=await state();assert(log.panel.roots.length);
  await click("normalSection");await p.waitForSelector("#sectionCanvas");await detail("normal");
  await click("fleetMode");await frame();assert(await p.isVisible("#scene"));assert(!await p.isVisible("#sectionCanvas"));
  await click("instanceMode");await frame();assert(await p.isVisible("#sectionCanvas"));
  assert.equal(await p.evaluate(()=>d.span),.05);
  assert.equal(log.normal.entity,"PANEL-R");assert.deepEqual(log.normal.roots,log.panel.roots);
  await click("back3d");assert.deepEqual(await state(),log.panel);
  assert.deepEqual(log.errors,[]);log.status="PASS";
}catch(e){log.status="FAIL";log.error=e.stack;process.exitCode=1;await shot("failure").catch(()=>{});}
finally{
  await browser.close();
  writeFileSync(dir+"/receipt.json",JSON.stringify(log,null,2)+"\n");
  console.log(log.status,log.error,log.errors,Object.keys(log.shots));
}
