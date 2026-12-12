// Windows preliminary comparison. Run from demonstrators/das-engineering-studio.
const {chromium}=require("playwright-core");
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto"),{execFileSync}=require("node:child_process");
const sha=b=>createHash("sha256").update(b).digest("hex");
const out=process.argv[2],urlA=process.argv[3]||"http://127.0.0.1:8080/",urlB=process.argv[4]||"http://127.0.0.1:8081/";
if(!out || fs.existsSync(out))throw Error("Supply a fresh evidence folder");
fs.mkdirSync(out,{recursive:true});
const report={scope:"DAS-NAV-01 isolated B / preliminary browser comparison",owner_comparison:"OPEN",measurement:"NOT_RUN",
  base:"bd0bc47ccb18797c308f946c3e655b684c6d43a9",source_checkout:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),
  utc:new Date().toISOString(),urlA,urlB,node:process.version,platform:process.platform,steps:[],screens:[],errors:[]};
async function observe(page){
  const probe=await page.evaluateHandle(async()=>{
    const T=await import("three"),{View}=await import("./view.js");let v;
    const original=View.prototype.pick;
    View.prototype.pick=function(e){v=this;View.prototype.pick=original;return original.call(this,e);};
    return {
      camera(){return {eye:v.camera.position.toArray(),target:v.controls.target.toArray(),quaternion:v.camera.quaternion.toArray()};},
      pose(c){v.camera.position.fromArray(c.eye);v.controls.target.fromArray(c.target);v.controls.update();},
      state(){return {domain:v.state.domain,roots:v.state.roots,hidden:v.state.hidden,level:v.state.level,
        nodes:v.space.nodes.size,version:v.space.version,hover:v.shell.hover,preview:[...v.shell.preview],
        count:v.shell.cells.length,ghost:v.shell.quad.material.uniforms.restoreId?.value};},
      survey(){
        const shell=v.shell,{visible,extents,w,h}=shell.screenMap(),rect=v.canvas.getBoundingClientRect();
        const paths={},addresses=[...extents.keys()].map(i=>shell.cells[i-1].path);
        const ray=new T.Raycaster(),mesh=v.meshes.filter(m=>m.visible && !m.userData.volume);
        let intersections=0,linePixels=0,pixels=0;const mismatches=[];
        const at=(x,y)=>{const k=((h-1-y)*w+x)*4;return visible[k]+256*visible[k+1];};
        for(let k=0;k<visible.length;k+=4){if(visible[k+3])pixels++;if(visible[k+2]>64)linePixels++;}
        for(let y=3;y<h-3;y+=5)for(let x=3;x<w-3;x+=5){
          const id=at(x,y);if(!id || ![[2,0],[-2,0],[0,2],[0,-2]].every(([dx,dy])=>at(x+dx,y+dy)===id))continue;
          const p=shell.cells[id-1].path;
          if(paths[p]?.only && intersections>170)continue;
          ray.setFromCamera(new T.Vector2(2*(x+.5)/w-1,1-2*(y+.5)/h),v.camera);
          const hits=ray.intersectObjects(mesh,false).filter(h=>!v.clip || v.clip.distanceToPoint(h.point)>=0);
          const rawPaths=hits.map(h=>v.space.locate(h.point.toArray()));
          const first=rawPaths.find(q=>q!==null && !v.state.hidden.some(r=>q.startsWith(r)));
          intersections++;
          if(!first?.startsWith(p)){mismatches.push({p,first});continue;}
          const only=rawPaths.every(q=>q?.startsWith(p));
          if(!paths[p] || (!paths[p].only && only))paths[p]={p,only,id:hits[0].object.userData.entity.id,
            xy:[rect.left+(x+.5)*rect.width/w,rect.top+(y+.5)*rect.height/h]};
        }
        return {pixels,linePixels,intersections,mismatches,paths,addresses};
      },
      // Sample the original scene colors, without the ID/interaction overlay. A second
      // sample with the aircraft masked provides a reference for genuinely empty pixels.
      color(xy){
        const shell=v.shell,r=v.renderer,[x,y]=shell.pixel(...xy);
        const rt=new T.WebGLRenderTarget(shell.ids.width,shell.ids.height);
        const prior=r.getRenderTarget(),flags=v.meshes.map(m=>m.visible);
        const read=()=>{r.render(v.scene,v.camera);const bytes=new Uint8Array(4);r.readRenderTargetPixels(rt,x,y,1,1,bytes);return [...bytes];};
        try{r.setRenderTarget(rt);const actual=read();v.meshes.forEach(m=>m.visible=false);return {actual,background:read()};}
        finally{v.meshes.forEach((m,i)=>m.visible=flags[i]);r.setRenderTarget(prior);rt.dispose();v.schedule();}
      }
    };
  });
  const r=await page.locator("#scene").boundingBox();await page.mouse.move(r.x+r.width/2,r.y+r.height/2);
  return probe;
}
async function run(){
  const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||"C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
  try{
    report.browser=browser.version();const context=await browser.newContext({viewport:{width:1536,height:960},deviceScaleFactor:1,locale:"ru-RU"});
    async function open(url){
      const p=await context.newPage();p.setDefaultTimeout(9000);
      p.on("pageerror",e=>report.errors.push(e.message));
      p.on("console",e=>{if(e.type()==="error" && /shader|webgl|three|uncaught/i.test(e.text()))report.errors.push(e.text());});
      const [resp]=await Promise.all([p.waitForResponse(r=>r.url()===new URL("data/aircraft.json",url).href),p.goto(url)]);
      await p.waitForSelector("#workspace[data-ready=true]");
      return {page:p,hash:sha(await resp.body()),probe:await observe(p)};
    }
    const a=await open(urlA),b=await open(urlB),p=b.page;
    const get=id=>p.locator("#"+id),choose=(id,value)=>get(id).selectOption(value),click=id=>get(id).click();
    const frame=page=>page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))));
    const state=()=>b.probe.evaluate(o=>o.state()),camera=()=>b.probe.evaluate(o=>o.camera());
    const survey=async()=>{const s=await b.probe.evaluate(o=>o.survey());assert.deepEqual(s.mismatches,[]);return s;};
    const color=xy=>b.probe.evaluate((o,x)=>o.color(x),xy);
    async function shot(page,file){
      await frame(page);const img=await page.screenshot({path:path.join(out,file)});report.screens.push({file,sha256:sha(img)});
    }
    async function step(name,fn){report.current=name;const result=await fn();report.steps.push({name,status:"PASS",actual:result});}
    await step("A и B: G7, единый ракурс, L1 и L2",async()=>{
      assert.equal(a.hash,b.hash);assert.equal(b.hash,sha(fs.readFileSync(path.join(__dirname,"../studio/data/aircraft.json"))));
      assert.equal((await state()).count,8);assert.equal((await state()).domain,"surface");
      const pose=await camera();await a.probe.evaluate((o,c)=>o.pose(c),pose);
      const aPose=await a.probe.evaluate(o=>o.camera());
      for(const key of ["eye","target","quaternion"])assert(aPose[key].every((n,i)=>Math.abs(n-pose[key][i])<1e-10));
      await a.page.mouse.move(4,4);await shot(a.page,"A-same-camera.png");await p.mouse.move(4,4);await shot(p,"B-same-camera.png");
      const l1=await survey();await choose("level","2");assert.equal((await state()).count,64);
      const l2=await survey();assert(l2.linePixels>0 && l2.intersections>0);
      return {release_sha256:b.hash,pose,referencePose:aPose,l1:l1.addresses,l2:l2.addresses,raySamples:l2.intersections,partitionPixels:l2.linePixels};
    });
    let target,neighbor;
    await step("Скрытие части одного фюзеляжа и адресное восстановление",async()=>{
      await choose("representation","surface");await choose("aggregate","FUS-01");await click("hideInactive");
      const s=await survey(),points=Object.values(s.paths);
      target=points.find(v=>v.only && v.p!=="34");assert(target,"No single-region fuselage ray");
      neighbor=points.find(v=>v.p!==target.p);assert(neighbor);
      const start=await color(target.xy),other=await color(neighbor.xy);
      assert.notDeepEqual(start.actual,start.background);assert.notDeepEqual(other.actual,other.background);
      await p.mouse.move(...target.xy);assert.equal((await state()).hover,target.p);await shot(p,"B-surface-hover.png");
      await p.mouse.click(...target.xy);assert.equal(await get("inspectId").innerText(),"AIR-T1/"+target.p);
      await choose("mode","hide");await p.mouse.click(...target.xy);await frame(p);
      const after=await color(target.xy),remaining=await color(neighbor.xy);
      assert.deepEqual(after.actual,after.background);assert.deepEqual(other.actual,remaining.actual);
      assert.deepEqual((await state()).roots,[target.p]);assert.deepEqual((await state()).hidden,[target.p]);
      await p.mouse.move(4,4);await shot(p,"B-hidden.png");
      await p.mouse.move(...target.xy);assert.match(await get("tooltip").innerText(),/скрытая область/);
      const ghost=(await state()).ghost;assert(ghost>0);await shot(p,"B-restore-contour.png");
      await p.mouse.click(...target.xy);assert.deepEqual((await state()).hidden,[target.p]);
      await p.keyboard.down("Alt");await p.mouse.click(...target.xy);await p.keyboard.up("Alt");await frame(p);
      assert.deepEqual((await state()).hidden,[]);assert.deepEqual((await color(target.xy)).actual,start.actual);
      await choose("mode","cell");return {target,neighbor,before:start,after,unchangedNeighbor:remaining,restored:await color(target.xy)};
    });
    await step("Скрытие рамкой и восстановление одного адреса среди нескольких",async()=>{
      const r=await get("scene").boundingBox(),before=await state();
      await choose("mode","hide");await p.keyboard.down("Shift");
      await p.mouse.move(r.x+2,r.y+2);await p.mouse.down();
      await p.mouse.move(r.x+r.width-2,r.y+r.height-2,{steps:5});await frame(p);
      const framed=(await state()).preview.sort();assert(framed.includes(target.p) && framed.includes(neighbor.p));
      await p.mouse.up();await p.keyboard.up("Shift");assert.deepEqual((await state()).hidden.sort(),framed);
      await p.mouse.move(...target.xy);assert((await get("tooltip").innerText()).includes("AIR-T1/"+target.p+" ·"));
      await p.keyboard.down("Alt");await p.mouse.click(...target.xy);await p.keyboard.up("Alt");
      const restored=await state();assert.deepEqual(restored.hidden.sort(),framed.filter(q=>q!==target.p));
      assert.deepEqual(restored.roots,before.roots);assert.equal(restored.version,before.version);
      await click("undoHide");assert.deepEqual((await state()).hidden.sort(),framed);
      await click("undoHide");assert.deepEqual((await state()).hidden,[]);
      await choose("mode","cell");return {hiddenByWindow:framed,restored:target.p,stillHidden:restored.hidden};
    });
    await step("Групповая рамка, показ дочерних областей и выбор после refine",async()=>{
      const r=await get("scene").boundingBox(),cam=await camera();
      await p.keyboard.down("Shift");await p.mouse.move(r.x+r.width-3,r.y+3);await p.mouse.down();
      await p.mouse.move(r.x+3,r.y+r.height-3,{steps:5});await frame(p);
      const preview=(await state()).preview.sort();assert(preview.length>=2);await shot(p,"B-frame.png");
      await p.mouse.up();await p.keyboard.up("Shift");assert.deepEqual((await state()).roots.sort(),preview);
      assert.deepEqual(await camera(),cam);
      const s=await survey();
      // L2 region with a real fuselage crossing of the next Z plane at +/-8 m.
      const parent=["70","25","61","34"].find(q=>s.paths[q]);
      assert(parent);await p.mouse.click(...s.paths[parent].xy);const before=await state();
      await click("refine");const plan=await get("plan").innerText();await click("apply");await frame(p);
      const refined=await state();assert.equal(refined.version,before.version+1);
      const after=await survey(),kids=Object.keys(after.paths).filter(q=>q.startsWith(parent)&&q.length===parent.length+1);
      assert(kids.length>=2,"No intersecting children for "+parent);
      assert(after.linePixels>s.linePixels);const kid=after.paths[kids[0]];
      await p.mouse.move(...kid.xy);assert.equal((await state()).hover,kid.p);
      await p.mouse.click(...kid.xy);assert.equal(await get("inspectId").innerText(),"AIR-T1/"+kid.p);
      await p.mouse.move(4,4);await shot(p,"B-local-refine.png");
      return {preview,parent,plan,kids,chosen:kid.p,beforeLines:s.linePixels,afterLines:after.linePixels,nodes:[before.nodes,refined.nodes]};
    });
    await step("Внешний объём, обратно к конструкции, камера и рабочая область",async()=>{
      const before=await state(),pose=await camera();await choose("domain","volume");const volume=await state();
      assert.deepEqual(volume.roots,before.roots);assert.equal(volume.version,before.version);
      assert.deepEqual(await camera(),pose);await choose("domain","surface");assert.deepEqual(await camera(),pose);
      const back=await state();assert.deepEqual(back.hidden,before.hidden);
      await click("home");assert.equal((await state()).version,before.version);
      return {address:back.roots,treeVersion:back.version,eye:pose.eye};
    });
    delete report.current;assert.deepEqual(report.errors,[]);report.status="PASS";
  }finally{await browser.close();}
}
run().catch(e=>{report.status="FAIL";report.failure=e.stack;process.exitCode=1;}).finally(()=>{
  fs.writeFileSync(path.join(out,"protocol.json"),JSON.stringify(report,null,2)+"\n");
  console.log(report.status,report.current||"",report.failure||"",report.errors.slice(0,2));
});
