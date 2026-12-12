// Node + Playwright Core, Windows Edge. No test globals in the released application.
import {createRequire} from "node:module";
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync,readdirSync} from "node:fs";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {seedRemote,sizes,roots} from "./scale.mjs";
const {chromium}=createRequire(import.meta.url)("playwright-core");
const dir=process.argv[2],url=process.argv[3]||"http://127.0.0.1:8081/";
mkdirSync(dir);
const hash=b=>createHash("sha256").update(b).digest("hex");
const report={utc:new Date().toISOString(),node:process.version,url,source:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),
  sha256:{},acceptance:"OPEN",runs:[],screens:{},errors:[]};
for(const name of [...readdirSync("studio").filter(f=>/\.(js|html|css)$/.test(f)),"data/aircraft.json"])
  report.sha256[name]=hash(readFileSync("studio/"+name));
const frame=p=>p.evaluate(()=>new Promise(done=>requestAnimationFrame(()=>requestAnimationFrame(()=>done(performance.now())))));
const shot=async(p,name)=>{await frame(p);report.screens[name]=hash(await p.screenshot({path:dir+"/"+name+".png"}));};
async function session(n,run){
  const start=performance.now();
  const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||"C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
  report.browser=browser.version();
  try{
    const p=await browser.newPage({viewport:{width:1536,height:960},deviceScaleFactor:1,locale:"ru-RU"});
    p.setDefaultTimeout(15000);
    p.on("pageerror",e=>report.errors.push(e.stack));
    p.on("console",e=>{if(e.type()==="error" && /shader|webgl|three|uncaught/i.test(e.text()))report.errors.push(e.text());});
    if(n){
      // Only initial data are replaced. UI commands below use the normal handlers.
      await p.route("**/app.js",async route=>{
        const response=await route.fetch(),js=await response.text();
        assert(js.includes("  prepareConstruction(space);"));
        await route.fulfill({response,body:js.replace("  prepareConstruction(space);",
          "  prepareConstruction(space); const startSeed=performance.now();("+seedRemote.toString()+")(space,"+n+");window.seed_ms=performance.now()-startSeed;")});
      });
      await p.addInitScript(()=>{
        window.uploads=[];
        const gl=WebGL2RenderingContext.prototype,original=gl.texSubImage2D;
        gl.texSubImage2D=function(...args){
          const data=args.find(a=>ArrayBuffer.isView(a));
          if(data && args[4]===128 && args[5]===128)window.uploads.push(data.byteLength);
          return original.apply(this,args);
        };
      });
    }
    const [data]=await Promise.all([p.waitForResponse(r=>r.url()===new URL("data/aircraft.json",url).href),p.goto(url)]);
    assert.equal(hash(await data.body()),report.sha256["data/aircraft.json"]);
    await p.waitForSelector("#workspace[data-ready=true]");
    const cold={navigation_to_two_raf_ms:await frame(p),launch_to_ready_ms:performance.now()-start};
    await p.evaluate(async()=>{
      const {View}=await import("./view.js"),pick=View.prototype.pick;
      View.prototype.pick=function(e){window.v=this;View.prototype.pick=pick;return pick.call(this,e);};
    });
    const box=await p.locator("#scene").boundingBox();
    await p.mouse.move(box.x+10,box.y+10);
    await p.waitForFunction(()=>window.v);
    const gpu=await p.evaluate(()=>{
      const gl=v.renderer.getContext(),debug=gl.getExtension("WEBGL_debug_renderer_info");
      return {renderer:debug?gl.getParameter(debug.UNMASKED_RENDERER_WEBGL):gl.getParameter(gl.RENDERER),
        version:gl.getParameter(gl.VERSION),bits:gl.getShaderPrecisionFormat(gl.FRAGMENT_SHADER,gl.HIGH_FLOAT).precision};
    });
    await run(p,{...cold,gpu});
    assert.deepEqual(report.errors,[]);
  }finally{await browser.close();}
}
const state=p=>p.evaluate(()=>({roots:v.state.roots,hidden:v.state.hidden,version:v.space.version,nodes:v.space.nodes.size,
  cells:v.shell.cells.length,hover:v.shell.hover,ghost:v.shell.quad.material.uniforms.restoreId.value,
  front:v.state.region.front,belt:v.state.region.belt,visits:v.state.region.visited,slots:v.shell.cut.usedSlots}));
async function sample(p,paths,depth){
  // Pick an interior texel, then independently test its ray against the actual G7 triangles.
  return p.evaluate(({paths,depth})=>{
    const {visible,w,h}=v.shell.screenMap(),rect=v.canvas.getBoundingClientRect();
    const id=(x,y)=>{const k=((h-1-y)*w+x)*4;return visible[k]+256*visible[k+1];};
    const matches=new Set(v.shell.cells.flatMap((c,i)=>c.path.length===depth && paths.some(q=>c.path.startsWith(q))?[i+1]:[]));
    let best,score=Infinity;
    for(let y=4;y<h-4;y+=3)for(let x=4;x<w-4;x+=3){
      const key=id(x,y);if(!matches.has(key))continue;
      const d=(x-w/2)**2+(y-h/2)**2;
      if(d>=score || [id(x-3,y),id(x+3,y),id(x,y-3),id(x,y+3)].some(i=>i!==key))continue;
      score=d;best={x:rect.left+x+.5,y:rect.top+y+.5,path:v.shell.cells[key-1].path};
    }
    if(!best)return null;
    v.aim({clientX:best.x,clientY:best.y});const point=v.geometryHit()?.point;
    return {...best,ray:point && v.shell.cut.at(point)?.path,point:point?.toArray()};
  },{paths,depth});
}
async function select(p,hit){
  assert(hit);assert.equal(hit.path,hit.ray);
  await p.mouse.move(hit.x,hit.y);assert.equal((await state(p)).hover,hit.path);
  await p.mouse.click(hit.x,hit.y);
}
async function confirm(p,guard=false){
  const version=(await state(p)).version;
  await p.click("#refine");const plan=await p.innerText("#plan");
  assert.equal(await p.isDisabled("#apply"),guard);
  if(guard)await p.check("#includeAll");
  await p.click("#apply");await p.waitForFunction(n=>v.space.version===n+1,version);
  await frame(p);return plan;
}
async function controls(p,cold){
  const log=report.controls={cold,deep:[],clicks:[]};
  report.current="navigation and expansion";
  await p.click("#cellsTab");
  for(const path of ["2","4"])await p.locator('[data-path="'+path+'"]').locator("..").locator(".exp").click();
  for(const path of ["25","43"])await p.click('[data-path="'+path+'"]');
  log.before=await state(p);assert.equal(log.before.cells,8);
  await p.click("#expand");log.opened=await state(p);
  assert.equal(log.opened.cells,22);assert.equal(log.opened.version,log.before.version);
  await p.selectOption("#level","2");assert(await p.isDisabled("#expand"));
  assert.equal((await state(p)).cells,64);
  await p.click("#local");log.panel=await state(p);
  await p.click("#toNeighbor");log.neighbor=await state(p);
  for(const s of [log.panel,log.neighbor])assert.deepEqual(s.roots,["25","43"]);
  await p.click("#refine");assert(await p.isDisabled("#apply"));await shot(p,"guard");
  await p.click('[value="cancel"]');await p.click("#clear");await p.click("#home");await p.click("#objectsTab");
  await p.selectOption("#level","2");
  report.current="toggle, hover, visibility";
  for(const path of ["251","340","433","340"]){
    const hit=await sample(p,[path],3);await select(p,hit);
    log.clicks.push({hit,roots:(await state(p)).roots});
  }
  assert.deepEqual(log.clicks.map(x=>x.roots),[["251"],["251","340"],["251","340","433"],roots]);
  await p.mouse.click(400,160);assert.deepEqual((await state(p)).roots,roots);
  const target=log.clicks[1].hit;
  await p.mouse.move(target.x,target.y);await shot(p,"selection");
  log.colors=await p.evaluate(()=>["251","340"].map(q=>{
    const index=v.shell.cellsByPath.get(q);
    return Array.from(v.shell.styles.image.data.slice(index*4,index*4+4));
  }));
  assert.notDeepEqual(...log.colors);
  await p.selectOption("#mode","hide");await p.mouse.click(target.x,target.y);
  log.masked=await state(p);assert.deepEqual(log.masked.hidden,[target.path]);
  await p.mouse.move(0,0);await p.mouse.move(target.x,target.y);
  log.ghost=await state(p);assert(log.ghost.ghost>0);
  await shot(p,"restore");
  await p.mouse.click(target.x,target.y);assert.deepEqual((await state(p)).hidden,[]);
  assert.deepEqual((await state(p)).roots,roots);
  await p.selectOption("#mode","cell");
  log.multi=[];
  for(let i=0;i<2;i++){
    const plan=await confirm(p,i>0),after=await state(p);
    assert.deepEqual(after.roots,roots);assert.equal(after.front.length,16*8**i);
    log.multi.push({plan,after});
  }
  await shot(p,"multizone");
  report.current="single branch to D20";
  await p.click("#clear");await p.click("#home");await p.click("#local");
  await p.selectOption("#aggregate","PANEL-R");await p.click("#hideInactive");
  let parent="344541";
  for(let d=6;d<=20;d++){
    report.current="D"+d;
    const hit=await sample(p,[parent],d);
    const row={d,hit};log.deep.push(row);await select(p,hit);
    const before=await state(p);assert.deepEqual(before.roots,[hit.path]);
    await p.click("#focus");await frame(p);
    Object.assign(row,await p.evaluate(path=>{
      const box=v.space.bounds(path);
      return {bounds:box,step_mm:(box.max[0]-box.min[0])*1000,near:v.camera.near,eye:v.controls.getDistance()};
    },hit.path));
    if(d===20)break;
    row.plan=await confirm(p);const after=await state(p);
    assert.equal(after.nodes-before.nodes,8);assert.deepEqual(after.roots,before.roots);
    assert.deepEqual(after.belt,before.belt);assert.equal(after.front.length,8);
    row.result={version:after.version,added:after.nodes-before.nodes,slots:after.slots};
    parent=hit.path;await p.click("#clear");
  }
  log.precision=await p.evaluate(()=>{
    const {visible,w,h}=v.shell.screenMap(),r=v.canvas.getBoundingClientRect();
    const a={count:0,disagreements:0,away_from_edge:0,max_delta_mm:0,examples:[],lines:0};
    for(let i=2;i<visible.length;i+=4)if(visible[i]>0)a.lines++;
    for(let x=4;x<w;x+=13)for(let y=4;y<h;y+=13){
      const k=4*((h-y-1)*w+x),cell=v.shell.cells[visible[k]+256*visible[k+1]-1];
      if(!cell || cell.path.length!==20)continue;
      v.aim({clientX:r.left+x+.5,clientY:r.top+y+.5});
      const point=v.geometryHit()?.point,ray=point && v.space.locate(point.toArray());
      a.count++;
      if(cell.path===ray)continue;
      a.disagreements++;
      const delta=point?1000*Math.max(0,...point.toArray().map((q,i)=>Math.max(cell.box.min[i]-q,q-cell.box.max[i]))):Infinity;
      if(delta>.002)a.away_from_edge++;
      a.max_delta_mm=Math.max(a.max_delta_mm,delta);
      if(a.examples.length<5)a.examples.push({x,y,gpu:cell.path,ray,delta});
    }
    return a;
  });
  assert(log.precision.count>0 && log.precision.lines>0);
  await shot(p,"depth20");await p.click("#refine");
  log.limit=await p.innerText("#plan");assert(await p.isDisabled("#apply"));await shot(p,"limit");
  console.log("D20",log.deep.at(-1),log.precision);
}
async function measure(p,cold){
  const initial=await state(p),n=initial.nodes;
  const row={n,cold,actions:[]};report.runs.push(row);
  const cdp=await p.context().newCDPSession(p);
  row.heapLoaded=await cdp.send("Runtime.getHeapUsage");
  row.seed_ms=await p.evaluate(()=>window.seed_ms);
  await p.selectOption("#level","2");
  for(const q of roots)await select(p,await sample(p,[q],3));
  await p.evaluate(()=>{
    const shell=v.shell,old=shell.setState,draw=shell.draw;
    shell.setState=function(...args){
      const start=performance.now();old.apply(this,args);window.cut_ms=performance.now()-start;
    };
    shell.draw=function(...args){
      const start=performance.now();draw.apply(this,args);window.overlay_ms=performance.now()-start;
    };
    document.getElementById("apply").addEventListener("click",()=>{
      window.clicked=performance.now();window.uploads=[];window.finished=null;
    },true);
    document.getElementById("confirm").addEventListener("close",()=>{
      const updated=performance.now();
      requestAnimationFrame(()=>requestAnimationFrame(()=>{
        window.finished={click_to_update_ms:updated-clicked,click_to_two_raf_ms:performance.now()-clicked,
          cut_ms,overlay_ms,uploads:[...uploads],cells:shell.cells.length,slots:shell.cut.usedSlots,
          id_pixels:[shell.ids.width,shell.ids.height],id_bytes:shell.screenMap().visible.byteLength};
      }));
    });
  });
  for(let i=0;i<3;i++){
    const before=await state(p);assert.deepEqual(before.roots,roots);
    const target=await sample(p,[roots[0]],3+i);assert(target);
    const pick=await p.evaluate(t=>{
      const times=[];
      for(let k=0;k<9;k++){
        const a=performance.now(),hit=v.pick({clientX:t.x,clientY:t.y});
        times.push({ms:performance.now()-a,path:hit.path});
      }
      return times;
    },target);
    assert(pick.every(x=>x.path===target.path));
    await confirm(p,i>0);await p.waitForFunction(()=>window.finished);
    const metrics=await p.evaluate(()=>window.finished);
    const after=await state(p);
    row.actions.push({front:before.front,belt:before.belt,visits:before.visits,pick,metrics,added:after.nodes-before.nodes,
      version:after.version,heap:await cdp.send("Runtime.getHeapUsage")});
    assert.equal(after.nodes-before.nodes,16*8**i);assert.deepEqual(after.belt,before.belt);
    assert(metrics.uploads.length>0);
  }
  console.log(n,cold,row.actions.map(a=>a.metrics));
}
try{
  report.current="interaction";await session(null,controls);
  for(const size of sizes){
    report.current="Edge "+size;await session(size,measure);
    const r=report.runs.at(-1);assert.equal(r.n,size);
    for(const [i,a] of r.actions.entries()){
      const baseline=report.runs[0].actions[i];
      for(const field of ["front","belt","visits","added","version"])assert.deepEqual(a[field],baseline[field]);
      for(const field of ["cells","slots","id_bytes"])assert.equal(a.metrics[field],baseline.metrics[field]);
    }
  }
  delete report.current;report.status="PASS";
}catch(e){report.status="FAIL";report.failure=e.stack;console.error(e,report.errors);process.exitCode=1;}
finally{writeFileSync(dir+"/protocol.json",JSON.stringify(report,null,2)+"\n");}
