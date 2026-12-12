// Preliminary UI smoke. Run against a local studio server; write a fresh evidence directory.
const {chromium} = require("playwright-core");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const {execFileSync} = require("node:child_process");
const folder=path.resolve(process.argv[2] || "evidence/nav-preview");
const url=process.argv[3] || "http://127.0.0.1:8080/";
const edge=process.env.EDGE_PATH || "C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe";
const sha=bytes=>crypto.createHash("sha256").update(bytes).digest("hex");
const date=()=>new Date().toISOString();
const report={scope:"DAS-NAV-01 preliminary browser functionality; stages 2 and 3",started_utc:date(),
  source_base:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),url,
  measurement_acceptance:"NOT_RUN",application_acceptance_20:"NOT_RUN",DAS_01_to_05:"NOT_RUN",
  node:process.version,playwright:require("playwright-core/package.json").version,viewport:{width:1536,height:960},
  steps:[],screenshots:[],responses:[],page_errors:[]};
async function run(){
  if(fs.existsSync(folder))throw Error("Use a new evidence directory: "+folder);
  fs.mkdirSync(folder,{recursive:true});
  let browser,action="Запуск";
  try{
    browser=await chromium.launch({executablePath:edge,headless:false,args:["--no-default-browser-check"]});
    report.browser=browser.version();report.platform=process.platform+" "+require("node:os").release();
    report.cpu=require("node:os").cpus()[0].model;
    const page=await browser.newPage({viewport:report.viewport,deviceScaleFactor:1,locale:"ru-RU"});
    page.setDefaultTimeout(9000);
    page.on("pageerror",err=>report.page_errors.push(err.message));
    page.on("response",r=>{const u=new URL(r.url());report.responses.push({url:u.origin+u.pathname,status:r.status()});});
    const tool=id=>page.locator("#"+id),read=id=>tool(id).innerText();
    async function step(name,expected,run){action=name;const actual=await run();report.steps.push({action:name,expected,actual,status:"PASS"});}
    async function shot(name){
      await page.mouse.move(8,8);
      await page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))));
      const bytes=await page.screenshot({path:path.join(folder,name)});
      report.screenshots.push({file:name,sha256:sha(bytes)});
    }
    await step("Открыть рабочее место","Полная сцена, фиксированный корень, две внешние зоны",async()=>{
      const [release]=await Promise.all([
        page.waitForResponse(r=>r.url()===new URL("data/aircraft.json",url).href),
        page.goto(url,{waitUntil:"domcontentloaded"})
      ]);
      const bytes=await release.body(),pkg=JSON.parse(bytes);
      assert.equal(sha(bytes),sha(fs.readFileSync(path.join(__dirname,"../studio/data/aircraft.json"))));
      report.package={product:pkg.product,release:pkg.manifest.release,master:pkg.master_version,
        geometry:pkg.geometry_version,sha256:sha(bytes)};
      await page.waitForSelector("#workspace[data-ready=true]");
      assert.equal(await page.locator('[data-entity^="AIR-"]').count(),2);
      const gl=await tool("scene").evaluate(c=>{
        const gl=c.getContext("webgl2"),ext=gl.getExtension("WEBGL_debug_renderer_info");
        return gl.getParameter(ext?ext.UNMASKED_RENDERER_WEBGL:gl.RENDERER);
      });
      report.renderer=gl;
      const initialView=await tool("representation").inputValue();
      assert.equal(initialView,"wire");
      const images={};
      for(const [mode,file] of [["wire","wireframe.png"],["wire-inner","wireframe-internal.png"],
          ["surface","overview.png"],["surface-edges","body-edges.png"]]){
        await tool("representation").selectOption(mode);await shot(file);
        images[mode]=sha(await tool("scene").screenshot());
      }
      assert.equal(new Set(Object.values(images)).size,4);
      await tool("representation").selectOption("surface");
      await tool("mode").selectOption("object");
      const b=await tool("scene").boundingBox(),found=new Set();
      // Use the current camera so the check also works with the full root in view.
      const pixels=await page.evaluate(async()=>{
        const {View}=await import("./view.js"),T=await import("three");
        const prior=View.prototype.pick;let points;
        try{
          View.prototype.pick=function(event){
            points=[-1,1].map(sign=>new T.Vector3(sign*8,.15+.045*8,-2.05).project(this.camera).toArray());
            return prior.call(this,event);
          };
          document.getElementById("scene").dispatchEvent(new PointerEvent("pointermove"));
        }finally{View.prototype.pick=prior;}
        return points;
      });
      for(const sign of [-1,1]){
        const [x,y]=pixels[sign<0?0:1];
        await page.mouse.move(b.x+(1+x)*b.width/2,b.y+(1-y)*b.height/2);
        await page.waitForFunction(id=>document.getElementById("tooltip").textContent.startsWith(id+" ·"),
          sign<0?"WING-L":"WING-R");
        found.add((await read("tooltip")).split(" · ")[0]);
      }
      assert.deepEqual([...found].sort(),["WING-L","WING-R"]);
      return {facts:await read("facts"),initialView,canvas_sha256_by_mode:images,visible_wing_picks:[...found]};
    });
    await step("Орбита, сдвиг, масштаб и выбор мышью","Наведение и щелчок по геометрии открывают ту же сущность в инспекторе",async()=>{
      const b=await tool("scene").boundingBox(), x=b.x+b.width/2,y=b.y+b.height/2;
      await page.mouse.move(x,y);await page.mouse.down();await page.mouse.move(x+42,y+18,{steps:6});await page.mouse.up();
      await page.mouse.down({button:"right"});await page.mouse.move(x+55,y+24,{steps:4});await page.mouse.up({button:"right"});
      await page.mouse.wheel(0,-95);
      for(const [dx,dy] of [[0,0],[-.05,.02],[.06,0],[-.12,.03],[.12,-.02]]){
        await page.mouse.move(x+b.width*dx,y+b.height*dy);
        if(await tool("tooltip").isVisible()){
          const text=await read("tooltip"), id=text.split(" · ")[0];
          if(id.startsWith("AIR-"))continue;
          await page.mouse.click(x+b.width*dx,y+b.height*dy);assert.equal(await read("inspectId"),id);
          return {hover:text,selected:id};
        }
      }throw Error("Aircraft pick missing");
    });
    await step("ATA 57 и геометрическая роль","Крыло совпадает напрямую; внешняя среда включается только как контекст",async()=>{
      await tool("aggregate").selectOption("");
      await tool("ata").selectOption("57");assert.equal(await page.locator('[data-entity="FUS-01"]').count(),0);
      assert.match(await page.locator('[data-entity="AIR-PATCH"]').innerText(),/контекст/);
      await tool("aircontext").uncheck();assert.equal(await page.locator('[data-entity="AIR-PATCH"]').count(),0);
      await tool("aircontext").check();await tool("role").selectOption("boundary");
      const ids=await page.locator("[data-entity]").evaluateAll(items=>items.map(i=>i.dataset.entity));
      assert(ids.includes("PANEL-IN") && ids.includes("PANEL-R") && !ids.includes("WING-R"));
      await tool("role").selectOption("");return ids;
    });
    let panelAddress;
    await step("Панель, фокус, изоляция и слой истории","Локальный объект и стороны различимы по ID; видны версия, источник и история",async()=>{
      await tool("local").click();await tool("provenance").check();
      assert.equal(await read("inspectId"),"PANEL-R");panelAddress=await read("selectionTag");
      const facts=await read("facts");assert.match(facts,/SURF-R-OUT/);assert.match(facts,/PANEL-IN/);
      assert.match(await read("history"),/Наблюдений: 0/);
      const rect=await tool("scene").boundingBox();
      await page.mouse.move(rect.x+rect.width/2,rect.y+rect.height/2);
      const panelHit=await read("tooltip");assert.match(panelHit,/^PANEL-R ·/);
      await shot("panel.png");await tool("isolate").click();assert.equal(await tool("isolate").getAttribute("aria-pressed"),"true");
      await shot("isolated-panel.png");
      await tool("isolate").click();await tool("inspectorToggle").click();assert(!(await tool("inspector").isVisible()));
      await tool("inspectorToggle").click();return {facts,history:await read("history"),address:panelAddress,panelHit};
    });
    await step("Сечение Y, пространственный выбор","Щелчок по плоскости сечения выбирает адрес AIR-T1",async()=>{
      await tool("section").selectOption("y");await tool("mode").selectOption("cell");
      const b=await tool("scene").boundingBox();await page.mouse.click(b.x+b.width*.52,b.y+b.height*.50);
      assert.match(await read("inspectId"),/^AIR-T1\//);
      await shot("section.png");const id=await read("inspectId");await tool("section").selectOption("");return id;
    });
    await step("Смешанное ядро и структурное refine +1","Предпросмотр показывает фактический фронт, скрытые опоры и пояс. Отмена сохраняет дерево, подтверждение добавляет восьмёрки",async()=>{
      await tool("local").click();await tool("cellsTab").click();
      const leaf=panelAddress.split("/")[1].trim(),parent=leaf.slice(0,-1);
      const btn=p=>page.locator('[data-path="'+p+'"]');
      await btn(parent).click();
      const candidates=await tool("neighbor").locator("option").evaluateAll(items=>items.map(o=>o.value));
      const other=candidates.find(p=>p.length!==parent.length);assert(other);
      await tool("neighbor").selectOption(other);await tool("addNeighbor").click();
      const roots=await tool("zones").locator(".chip").allTextContents();assert.equal(roots.length,2);
      await tool("role").selectOption("interior");await tool("refine").click();
      const plan=await read("plan"),front=Number(plan.match(/Фронт \((\d+)\)/)[1]);
      assert(front>1);assert.match(plan,/Вне фильтра \(фоновый контекст\): AIR-T1\//);
      const before=await read("treeVersion");await page.getByRole("button",{name:"Отмена",exact:true}).click();
      assert.equal(await read("treeVersion"),before);
      await tool("refine").click();await shot("refine.png");await tool("apply").click();
      await page.waitForFunction(()=>document.getElementById("treeVersion").textContent.includes("v2"));
      const after=await read("treeVersion");
      const count=s=>Number(s.match(/(\d+) лист/)[1]);
      assert.equal(count(after)-count(before),front*7);assert.equal(await btn(parent).count(),1);
      await tool("role").selectOption("");await tool("lattice").check();await shot("refined-core.png");
      return {before,roots,plan,after};
    });
    await step("Переход в пояс и возврат к панели","Сосед доступен из ядра; общий вид и повторный выбор сохраняют адрес панели, версию геометрии и историю",async()=>{
      const next=await tool("neighbor").inputValue();await tool("toNeighbor").click();assert.equal(await read("inspectId"),"AIR-T1/"+next);
      await tool("home").click();await tool("role").selectOption("");await tool("ata").selectOption("");
      await tool("objectsTab").click();await page.locator('[data-entity="AIR-PATCH"]').click();
      assert.match(await read("facts"),/Без ATA/);
      await tool("focus").click();await shot("exterior.png");
      await tool("aggregate").selectOption("");
      await page.locator('[data-entity="PANEL-R"]').click();assert.equal(await read("selectionTag"),panelAddress);
      assert.match(await read("treeVersion"),/v2/);assert.match(await read("history"),/Наблюдений: 0/);
      assert((await read("facts")).includes(report.package.geometry+" / CFG-01"));
      return {neighbor:next,restored:await read("facts"),history:await read("history")};
    });
    assert.deepEqual(report.page_errors,[]);report.status="PASS";
  }catch(err){report.status="FAIL";report.failure={action,error:err.message};process.exitCode=1;}
  finally{
    if(browser)await browser.close();
    report.finished_utc=date();fs.writeFileSync(path.join(folder,"protocol.json"),JSON.stringify(report,null,2)+"\n");
    console.log(report.status,report.steps.length,report.failure||"");
  }
}
run().catch(e=>{console.error(e);process.exitCode=1;});
