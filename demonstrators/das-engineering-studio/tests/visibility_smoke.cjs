// Preliminary owner walkthrough. Use a fresh output directory and the running studio.
const {chromium}=require("playwright-core");
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {createHash}=require("node:crypto");
const {execFileSync}=require("node:child_process");
const hash=b=>createHash("sha256").update(b).digest("hex");
const out=process.argv[2],url=process.argv[3]||"http://127.0.0.1:8080/";
if(!out || fs.existsSync(out))throw Error("Supply a new evidence directory");
fs.mkdirSync(out,{recursive:true});
const report={started:new Date().toISOString(),base:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),
  scope:"Предварительный браузерный контроль DAS-NAV-01",owner_acceptance:"OPEN",measurement:"NOT_RUN",
  url,platform:process.platform,node:process.version,playwright:require("playwright-core/package.json").version,
  viewport:{width:1536,height:960},steps:[],screenshots:[],errors:[]};

async function run(){
  const browser=await chromium.launch({executablePath:process.env.EDGE_PATH||
    "C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
  let action="Загрузка рабочего места";
  try{
    report.browser=browser.version();
    const page=await browser.newPage({viewport:report.viewport,locale:"ru-RU",deviceScaleFactor:1});
    page.setDefaultTimeout(9000);
    const sourceResponses=[];
    page.on("response",r=>{
      const u=new URL(r.url());
      if(u.origin===new URL(url).origin && ["/","/app.js","/space.js","/view.js","/shell.js","/gestures.js","/studio.css","/geometry.js"].includes(u.pathname))
        sourceResponses.push(r);
    });
    page.on("pageerror",e=>report.errors.push(e.message));
    page.on("console",m=>{if(m.type()==="error" && /WebGL|shader|THREE|Uncaught/i.test(m.text()))report.errors.push(m.text());});
    const el=id=>page.locator("#"+id),select=(id,v)=>el(id).selectOption(v),click=id=>el(id).click();
    const read=id=>el(id).innerText(),frame=()=>page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))));
    async function shot(file){await frame();const b=await page.screenshot({path:path.join(out,file)});report.screenshots.push({file,sha256:hash(b)});}
    async function step(name,fn){action=name;const actual=await fn();report.steps.push({name,actual,status:"PASS"});}
    const [release]=await Promise.all([page.waitForResponse(r=>r.url()===new URL("data/aircraft.json",url).href),page.goto(url)]);
    const bytes=await release.body();
    report.geometry={version:JSON.parse(bytes).geometry_version,sha256:hash(bytes)};
    assert.equal(hash(bytes),hash(fs.readFileSync(path.join(__dirname,"../studio/data/aircraft.json"))));
    await page.waitForSelector("#workspace[data-ready=true]");await frame();
    // Observe the production view. Input, filtering, refinement and navigation all use the UI.
    const probe=await page.evaluateHandle(async()=>{
      const {View}=await import("./view.js"),T=await import("three");
      let v;const original=View.prototype.pick;
      View.prototype.pick=function(e){v=this;return original.call(this,e);};
      function mask(){
        const {shell,canvas}=v;shell.ensure();
        const w=shell.ids.width,h=shell.ids.height,data=new Uint8Array(w*h*4);
        v.renderer.readRenderTargetPixels(shell.ids,0,0,w,h,data);
        const rect=canvas.getBoundingClientRect();
        const index=(x,y)=>{const k=4*(x+(h-y-1)*w);return data[k]+256*data[k+1];};
        return {w,h,rect,index,cells:shell.cells};
      }
      return {
        state(){return {cells:v.shell.cells.map(c=>c.path),roots:v.state.roots,hidden:v.state.hidden,
          camera:v.camera.matrixWorld.toArray(),version:v.space.version,preview:[...v.shell.preview],
          materials:v.meshes.map(m=>({id:m.userData.entity.id,shown:m.visible,alpha:m.material.opacity,color:m.material.color.getHexString()}))};},
        samples(prefix){
          const {w,h,rect,index,cells}=mask(),byPath={};
          for(let y=3;y<h-3;y+=3)for(let x=3;x<w-3;x+=3){
            const id=index(x,y);if(!id)continue;
            const p=cells[id-1].path;
            if(byPath[p] || !p.startsWith(prefix))continue;
            if([[3,0],[-3,0],[0,3],[0,-3]].every(([dx,dy])=>index(x+dx,y+dy)===id))
              byPath[p]=[rect.left+x+.5,rect.top+y+.5];
          }
          return byPath;
        },
        auditDepth(){
          // Independent ray/box intersections across the screen, including partial silhouettes.
          const {w,h,index,cells}=mask(),boxes=cells.map(c=>new T.Box3(new T.Vector3(...c.box.min),new T.Vector3(...c.box.max)));
          const ray=new T.Raycaster(),pt=new T.Vector3(),ndc=new T.Vector2(),visible=new Set();
          let tested=0;const mismatches=[];
          for(let y=13;y<h;y+=31)for(let x=17;x<w;x+=29){
            const id=index(x,y);
            ray.setFromCamera(ndc.set(2*(x+.5)/w-1,1-2*(y+.5)/h),v.camera);
            const hits=[];
            boxes.forEach((box,i)=>{if(ray.ray.intersectBox(box,pt))hits.push([pt.distanceTo(ray.ray.origin),i+1]);});
            hits.sort((a,b)=>a[0]-b[0]);
            const nearest=hits.filter(a=>a[0]-hits[0][0]<.0001).map(a=>a[1]);
            tested++;if(id)visible.add(cells[id-1].path);
            if(hits.length?!nearest.includes(id):id!==0)mismatches.push({x,y,id,nearest});
          }
          return {tested,visible:[...visible].sort(),mismatches};
        }
      };
    });
    const b=await el("scene").boundingBox();await page.mouse.move(b.x+b.width/2,b.y+b.height/2);
    const state=()=>probe.evaluate(p=>p.state()),samples=(prefix="")=>probe.evaluate((p,s)=>p.samples(s),prefix);
    const roots=async()=>(await state()).roots;
    async function tap(p,xy){
      await page.mouse.move(...xy);await frame();const hover=await read("tooltip");
      assert(hover.startsWith("AIR-T1/"+p+" · L"+p.length),hover);
      await page.mouse.click(...xy);assert.equal(await read("inspectId"),"AIR-T1/"+p);
      return {hover,inspector:await read("inspectId")};
    }
    async function audit(){const r=await probe.evaluate(p=>p.auditDepth());assert.deepEqual(r.mismatches,[]);return r;}
    async function drag(a,z,cancel=false){
      await page.keyboard.down("Shift");await page.mouse.move(...a);await page.mouse.down();
      await page.mouse.move(...z,{steps:5});await frame();
      assert(await el("marquee").isVisible());
      const preview=(await state()).preview.sort();
      if(cancel)await page.keyboard.press("Escape");
      else await shot("frame-"+(z[0]>a[0]?"window":"crossing")+"-"+await el("mode").inputValue()+".png");
      await page.mouse.up();await page.keyboard.up("Shift");
      assert(!(await el("marquee").isVisible()));return preview;
    }
    let initial,point,front;
    await step("Оболочка L1 и L2, проверка ближайшего октанта лучом",async()=>{
      initial=await state();assert.equal(initial.cells.length,8);assert.equal(await el("representation").inputValue(),"wire");
      const l1=await audit();assert(l1.visible.length<8);await page.mouse.move(8,8);await shot("overview-l1.png");
      await select("level","2");assert.equal((await state()).cells.length,64);
      const l2=await audit();assert(l2.visible.length<64 && l2.visible.length>8);
      const choices=await samples();front=Object.keys(choices).find(p=>p==="77")||Object.keys(choices)[0];
      point=choices[front];const picked=await tap(front,point);
      return {l1,l2,picked};
    });
    await step("ATA и агрегат, прозрачность, скрытие фона, сохранение ядра",async()=>{
      const before=await state();await select("ata","57");await select("aggregate","WING-R");
      const after=await state(),wing=after.materials.find(m=>m.id==="WING-R"),fuselage=after.materials.find(m=>m.id==="FUS-01");
      assert(wing.shown && fuselage.shown && wing.alpha>fuselage.alpha);
      await shot("filter.png");await click("hideInactive");const hidden=await state();
      assert(!hidden.materials.find(m=>m.id==="FUS-01").shown);assert(hidden.cells.length<after.cells.length);
      assert.deepEqual(hidden.camera,before.camera);assert.deepEqual(hidden.roots,before.roots);
      await click("showAll");assert.equal((await state()).cells.length,64);
      await select("aggregate","");await select("ata","");
      return {wing,fuselage,cellsAfterHide:hidden.cells,core:hidden.roots};
    });
    await step("Скрытие передней ячейки, открытие следующей, отмена и скрытие родителя",async()=>{
      // The central ray crosses several cells; choose an interior pixel with a back layer.
      point=[b.x+b.width/2,b.y+b.height/2];
      await page.mouse.move(...point);front=(await read("tooltip")).match(/AIR-T1\/(\d+)/)[1];
      await select("mode","hide");await page.mouse.click(...point);await page.mouse.move(point[0]+1,point[1]);
      const next=(await read("tooltip")).match(/AIR-T1\/(\d+)/)[1];assert.notEqual(next,front);
      await shot("peeled.png");await click("undoHide");await page.mouse.move(...point);
      assert((await read("tooltip")).startsWith("AIR-T1/"+front+" ·"));
      await click("cellsTab");const parent=front[0];await page.locator('[data-path="'+parent+'"]').click();
      assert(!(await state()).cells.some(p=>p.startsWith(parent)));
      await select("level","1");assert(!(await state()).cells.includes(parent));
      await click("showAll");await select("level","2");await select("mode","cell");
      return {front,next,hiddenParent:parent};
    });
    await step("Оконная и пересекающая рамки, предварительный результат, Esc",async()=>{
      const r=await el("scene").boundingBox();
      const a=[r.x+4,r.y+4],z=[r.x+r.width*.66,r.y+r.height-4];
      const camera=(await state()).camera,window=await drag(a,z);
      assert(window.length>0);assert.deepEqual((await roots()).sort(),window);
      const right=[z[0],a[1]],left=[a[0],z[1]],cancelled=await drag(right,left,true);
      assert(cancelled.length>window.length);assert.deepEqual((await roots()).sort(),window);
      await select("mode","hide");const crossing=await drag(right,left);
      assert.deepEqual(crossing,cancelled);assert.deepEqual((await state()).hidden.sort(),crossing);
      assert(window.every(p=>crossing.includes(p)));
      assert.deepEqual((await state()).camera,camera);
      await click("showAll");await select("mode","cell");return {window,crossing,cancelled};
    });
    await step("Сечение по границе, захват видимого среза",async()=>{
      await click("clear");await select("section","y");
      const s=await state();assert.equal(s.cells.length,16);
      const checked=await audit();assert.equal(checked.visible.length,16);
      const r=await el("scene").boundingBox();
      const picked=await drag([r.x+r.width-4,r.y+4],[r.x+4,r.y+r.height-4]);
      assert.deepEqual(picked,s.cells.sort());assert.deepEqual((await roots()).sort(),picked);
      await shot("section.png");await select("section","");return {slice:checked,selected:picked};
    });
    await step("Локальная область G7, два refine с подтверждением и выбор малых потомков",async()=>{
      await click("local");await click("isolate");await select("section","y");await click("provenance");
      const seed=(await roots())[0],startVersion=(await state()).version,history=await read("history"),passes=[];
      let parent=seed;
      for(let i=0;i<2;i++){
        await click("refine");const plan=await read("plan");assert.match(plan,/Добавится узлов: 8\b/);
        if(i===0){await page.getByRole("button",{name:"Отмена",exact:true}).click();
          assert.equal((await state()).version,startVersion);await click("refine");}
        await click("apply");await frame();assert.equal((await state()).version,startVersion+i+1);
        const candidates=await samples(parent),child=Object.keys(candidates).find(p=>p.length===parent.length+1);
        assert(child,"No directly selectable child of "+parent);const picked=await tap(child,candidates[child]);
        passes.push({parent,child,plan,picked});parent=child;
      }
      await page.mouse.move(5,5);await shot("refined-cell.png");
      assert.equal(await read("history"),history);await click("home");const after=await state();
      assert.equal(after.version,startVersion+2);assert.equal(after.cells.length,8);
      assert.deepEqual(after.roots,[parent]);return {seed,passes,afterHomeVersion:after.version,history};
    });
    await step("Раскрытие существующего уровня и повторный refine на объёмной оболочке",async()=>{
      const start=await state(),coarse="7";
      await tap(coarse,(await samples())[coarse]);await click("expand");
      assert.equal((await state()).version,start.version);
      let parent="77";await tap(parent,(await samples(coarse))[parent]);
      const picks=[];
      for(let i=0;i<2;i++){
        await click("refine");await click("apply");await frame();
        const candidates=await samples(parent),child=Object.keys(candidates).find(p=>p.length===parent.length+1);
        assert(child);picks.push(await tap(child,candidates[child]));parent=child;
      }
      const r=await el("scene").boundingBox(),x=r.x+r.width*.5,y=r.y+r.height*.46;
      await page.mouse.move(x,y);await page.mouse.down({button:"middle"});
      assert(await el("pivot").isVisible());
      await page.mouse.move(x+67,y-28,{steps:6});await page.mouse.up({button:"middle"});await frame();
      const rotated=await audit();assert.notDeepEqual((await state()).camera,start.camera);
      await page.mouse.move(4,4);await shot("volume-refine.png");
      await click("home");assert.equal((await state()).cells.length,8);
      return {picks,rotated,tree:await read("treeVersion")};
    });
    report.source_sha256={};
    for(const r of sourceResponses)report.source_sha256[new URL(r.url()).pathname]=hash(await r.body());
    assert.deepEqual(report.errors,[]);report.status="PASS";
  }catch(e){report.status="FAIL";report.failure={action,error:e.stack};process.exitCode=1;}
  finally{await browser.close();}
}
run().catch(e=>{report.status="FAIL";report.failure=String(e);process.exitCode=1;}).finally(()=>{
  report.finished=new Date().toISOString();
  fs.writeFileSync(path.join(out,"protocol.json"),JSON.stringify(report,null,2)+"\n");
  console.log(report.status,report.steps.length,report.failure||"");
});
