// Windows preliminary comparison. Run from demonstrators/das-engineering-studio.
const {chromium}=require("playwright-core");
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto"),{execFileSync}=require("node:child_process");
const sha=b=>createHash("sha256").update(b).digest("hex");
const out=process.argv[2],urlA=process.argv[3]||"http://127.0.0.1:8080/",urlB=process.argv[4]||"http://127.0.0.1:8081/";
if(!out || fs.existsSync(out))throw Error("Supply a fresh evidence folder");
fs.mkdirSync(out,{recursive:true});
const report={scope:"DAS-NAV-01 compact construction and cumulative selection",owner_comparison:"OPEN",measurement:"NOT_RUN",
  base:"6e57b52eb52ce6a417565a54377720733058c62e",source_checkout:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),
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
      coverage(){
        const cells=v.shell.cells,space=v.space;
        return {global:space.bounds(""),count:cells.length,
          min:[0,1,2].map(i=>Math.min(...cells.map(c=>c.box.min[i]))),
          max:[0,1,2].map(i=>Math.max(...cells.map(c=>c.box.max[i]))),
          sides:[...new Set(cells.flatMap(c=>c.box.max.map((n,i)=>n-c.box.min[i])))],
          paths:cells.map(c=>c.path),valid:cells.every(c=>space.nodes.has(c.path) &&
            JSON.stringify(space.bounds(c.path))===JSON.stringify(c.box) &&
            space.locate(c.box.max.map((n,i)=>(n+c.box.min[i])/2)).startsWith(c.path))};
      },
      selection(){
        const highlighted=v.shell.cells.filter((c,i)=>{
          const rgba=v.shell.styles.image.data,k=(i+1)*4;
          return rgba[k]===255 && rgba[k+1]===189 && rgba[k+2]===98;
        }).map(c=>c.path);
        return {roots:[...v.state.roots],highlighted};
      },
      childrenOf(paths){return paths.map(p=>Array.from({length:8},(_,i)=>p+i).filter(c=>v.space.nodes.has(c)));},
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
          if(!paths[p] || (!paths[p].only && only))paths[p]={p,only,leaf:v.space.leaves.has(p),id:hits[0].object.userData.entity.id,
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
      const checkCover=async(count,side,depth)=>{
        const cover=await b.probe.evaluate(o=>o.coverage());
        assert.deepEqual(cover.global,{min:[-32,-32,-32],max:[32,32,32]});
        assert.deepEqual(cover.min,[-16,-16,-16]);assert.deepEqual(cover.max,[16,16,16]);
        assert.deepEqual(cover.sides,[side]);assert.equal(new Set(cover.paths).size,count);
        assert(cover.valid && cover.paths.every(q=>q.length===depth));return cover;
      };
      const level1=await checkCover(8,16,2),version=(await state()).version,l1=await survey();
      await choose("level","2");const level2=await checkCover(64,8,3);
      assert.equal((await state()).version,version);await shot(p,"compact-L2.png");
      const l2=await survey();assert(l2.linePixels>0 && l2.intersections>0);
      assert(l2.linePixels>l1.linePixels);return {release_sha256:b.hash,pose,referencePose:aPose,level1,level2,l1:l1.addresses,l2:l2.addresses,raySamples:l2.intersections,partitionPixels:l2.linePixels};
    });
    let target,neighbor;
    await step("Скрытие части одного фюзеляжа и адресное восстановление",async()=>{
      await choose("representation","surface");await choose("aggregate","FUS-01");await click("hideInactive");
      const s=await survey(),points=Object.values(s.paths);
      target=points.find(v=>v.only);assert(target,"No single-region fuselage ray");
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
    await step("Накопительный выбор, снятие повторным кликом и refine оставшегося ядра",async()=>{
      await click("clear");await click("showAll");await choose("aggregate","");
      await choose("representation","wire");
      const cam=await camera(),r=await get("scene").boundingBox(),s=await survey();
      const candidates=Object.values(s.paths).filter(v=>v.leaf);
      const points=[];
      for(const v of candidates)if(!points.some(o=>o.p.slice(0,2)===v.p.slice(0,2)))points.push(v);
      assert(points.length>=3);const three=points.slice(0,3),trace=[];
      async function assertCore(paths){
        const expected=paths.slice().sort();
        const marked=await b.probe.evaluate(o=>o.selection());
        assert.deepEqual(marked.roots.slice().sort(),expected);
        assert.deepEqual(marked.highlighted.slice().sort(),expected);
        const chips=await get("zones").locator(".chip").allTextContents();
        assert.deepEqual(chips.slice().sort(),expected.map(q=>"AIR-T1/"+q));
        trace.push(expected);return expected;
      }
      for(const [i,v] of three.entries()){
        await p.mouse.move(...v.xy);assert.equal((await state()).hover,v.p);
        await p.mouse.click(...v.xy);await p.mouse.move(4,4);await assertCore(three.slice(0,i+1).map(o=>o.p));
      }
      await shot(p,"three-selected.png");
      await p.mouse.click(...three[1].xy);await p.mouse.move(4,4);
      const remaining=await assertCore([three[0].p,three[2].p]);await shot(p,"two-remaining.png");
      await p.mouse.move(r.x+5,r.y+6);assert.equal((await state()).hover,null);
      await p.mouse.click(r.x+5,r.y+6);await assertCore(remaining);
      assert.deepEqual(await camera(),cam);
      const before=await state();await click("refine");const plan=await get("plan").innerText();
      const coreLine=plan.split("\n").find(line=>line.startsWith("Ядро:"));
      assert.equal(coreLine,"Ядро: "+remaining.map(q=>"AIR-T1/"+q).join(", "));
      assert.match(plan,/Фронт \(2\)/);await shot(p,"confirmed-core.png");
      await click("apply");await frame(p);
      const refined=await state();assert.equal(refined.version,before.version+1);assert.equal(refined.nodes-before.nodes,16);
      assert.deepEqual(refined.roots,remaining);
      const children=await b.probe.evaluate((o,paths)=>o.childrenOf(paths),three.map(v=>v.p));
      assert.deepEqual(children.map(a=>a.length),[8,0,8]);
      const after=await survey();const displayed=after.addresses.filter(q=>remaining.some(p=>q.startsWith(p)));
      assert(remaining.every(p=>displayed.some(q=>q.startsWith(p) && q.length===p.length+1)));
      await p.mouse.move(4,4);await shot(p,"refined-core.png");
      return {clickTrace:trace,removed:three[1].p,remaining,plan,children,visibleChildren:displayed,nodes:[before.nodes,refined.nodes]};
    });
    await step("Показ и скрытие вспомогательных вокселей с сохранением камеры и ядра",async()=>{
      const before=await state(),pose=await camera(),pixels=await survey();await get("voxels").check();await frame(p);const volume=await state();
      assert.deepEqual(volume.roots,before.roots);assert.equal(volume.version,before.version);
      assert.deepEqual(await camera(),pose);assert.deepEqual((await survey()).addresses,pixels.addresses);
      await get("voxels").uncheck();assert.deepEqual(await camera(),pose);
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
