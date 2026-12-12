// Regression for flush glazing and an off-axis middle-button orbit on the running studio.
const {chromium}=require("playwright-core");
const assert=require("node:assert/strict");
const fs=require("node:fs/promises");
const path=require("node:path");
async function run(){
  const destination=process.argv[2];
  if(!destination)throw Error("Usage: node tests/glazing_orbit.cjs <new evidence directory> [studio URL]");
  const browser=await chromium.launch({executablePath:process.env.EDGE_PATH ||
    "C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe",headless:false});
  try{
    const page=await browser.newPage({viewport:{width:1440,height:900}});
    const errors=[];page.on("pageerror",e=>errors.push(e.message));
    await page.goto(process.argv[3]||"http://127.0.0.1:8080/");
    await page.waitForSelector("#workspace[data-ready=true]");
    await page.locator("#mode").selectOption("object");
    const probe=await page.evaluateHandle(async()=>{
      const {View}=await import("./view.js"), T=await import("three");
      let view,anchor;
      const pick=View.prototype.pick;
      View.prototype.pick=function(event){view=this;return pick.call(this,event);};
      return {
        closeup(){
          if(view.meshes.some(m=>m.userData.entity.id==="PYL-R")){
            view.look([4,-.8,1.5],8.3,[1,-.08,.24]);
            const byId=id=>view.meshes.filter(m=>m.userData.entity.id===id);
            function distances(mesh,direction,origin){
              const hits=new T.Raycaster(new T.Vector3(...origin),new T.Vector3(...direction)).intersectObject(mesh,false);
              if(!hits.length)throw Error("Missing profile intersection: "+mesh.userData.entity.id);
              return hits.map(h=>h.point);
            }
            const engines=[["L",-4],["R",4]].map(([side,x])=>{
              const [wing]=byId("WING-"+side),[nacelle]=byId("NAC-"+side),[pylon]=byId("PYL-"+side);
              const front=(mesh,y)=>distances(mesh,[0,0,-1],[x,y,10])[0].z;
              const column=mesh=>distances(mesh,[0,-1,0],[x,3,.8]).map(p=>p.y);
              const w=column(wing),n=column(nacelle),p=column(pylon);
              const corners=pylon.userData.entity.parts[0].points.map(pt=>pt[1]);
              return {side,wingParts:byId("WING-"+side).length,inletAhead:front(nacelle,nacelle.userData.entity.anchor[1])-front(wing,.15),
                pylonHeight:Math.max(...corners)-Math.min(...corners),
                verticalGap:w.at(-1)-n[0],wingJoint:p[0]-w.at(-1),engineJoint:n[0]-p.at(-1)};
            });
            return {engines,panes:byId("GLZ-01").length};
          }
          view.look([1.36,.57,2.3],3.9,[1,.16,.32]);
          const panes=view.meshes.filter(m=>m.userData.flush);
          const host=view.meshes.find(m=>m.userData.entity.id==="FUS-01");
          const ray=new T.Raycaster(),pos=new T.Vector3(),dir=new T.Vector3();
          let maxGap=0,vertices=0;
          for(const pane of panes){
            const attr=pane.geometry.getAttribute("position");
            for(let i=0;i<attr.count;i+=Math.max(1,Math.floor(attr.count/12))){
              pos.fromBufferAttribute(attr,i);dir.set(-Math.sign(pos.x),0,0);
              ray.set(pos.clone().addScaledVector(dir,-.10),dir);
              const hit=ray.intersectObject(host,false)[0];
              if(!hit)throw Error("Glass vertex missing its host triangle");
              maxGap=Math.max(maxGap,hit.point.distanceTo(pos));vertices++;
            }
          }
          return {panes:panes.length,vertices,maxGap};
        },
        anchorPixel(){
          const mesh=view.meshes.find(m=>m.userData.flush && Math.abs(m.geometry.attributes.position.getZ(0)-1.26)<.16 &&
            m.geometry.attributes.position.getX(0)>0);
          if(mesh)mesh.geometry.computeBoundingSphere();
          const point=mesh?mesh.geometry.boundingSphere.center.clone():new T.Vector3(4.73,
            view.meshes.find(m=>m.userData.entity.id==="NAC-R").userData.entity.anchor[1],3.4);
          const ndc=point.project(view.camera), r=view.canvas.getBoundingClientRect();
          const x=r.left+(1+ndc.x)*r.width/2,y=r.top+(1-ndc.y)*r.height/2;
          const hit=view.pick({clientX:x,clientY:y});anchor=hit.point;
          return {x,y,id:hit.id};
        },
        sample(){
          const pt=anchor.clone().project(view.camera),r=view.canvas.getBoundingClientRect();
          return {x:(1+pt.x)*r.width/2,y:(1-pt.y)*r.height/2,
            eye:view.camera.position.toArray(),radius:anchor.distanceTo(view.camera.position)};
        }
      };
    });
    const canvas=page.locator("#scene"),box=await canvas.boundingBox();
    await page.mouse.move(box.x+box.width/2,box.y+box.height/2);
    const surface=await probe.evaluate(p=>p.closeup());
    const version=await page.locator("#productVersion").textContent();
    const hasPylons=Array.isArray(surface.engines);
    if(hasPylons){
      assert.equal(surface.panes,0);
      assert.equal(surface.engines.length,2);
      for(const e of surface.engines)assert(e.wingParts===1 && e.inletAhead>0 && e.verticalGap>0 && e.wingJoint>0 && e.engineJoint>0);
      if(!version.endsWith("G2")){
        const g2=JSON.parse(await fs.readFile(path.join(__dirname,"../evidence/airframe-g2/protocol.json"),"utf8"));
        for(const e of surface.engines){
          const old=g2.surface.engines.find(item=>item.side===e.side);
          assert(Math.abs(e.inletAhead-old.inletAhead)<1e-5);
          assert(Math.abs(e.verticalGap-old.verticalGap/2.5)<1e-5);
          assert(Math.abs(e.pylonHeight-1.275/2.5)<1e-5);
        }
      }
    }else assert(surface.panes>0 && surface.maxGap<.00001);
    await fs.mkdir(destination,{recursive:true});
    for(const [mode,file] of [["wire","wire.png"],["surface","body.png"]]){
      await page.locator("#representation").selectOption(mode);await page.mouse.move(3,3);
      await page.evaluate(()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r))));
      await canvas.screenshot({path:path.join(destination,file)});
    }
    const target=await probe.evaluate(p=>p.anchorPixel());
    assert.equal(target.id,hasPylons?"NAC-R":"GLZ-01");await page.mouse.move(target.x,target.y);
    const before=await probe.evaluate(p=>p.sample());
    assert(Math.abs(before.x-box.width/2)>30);
    await page.mouse.down({button:"middle"});
    assert(await page.locator("#pivot").isVisible());
    const pressed=await probe.evaluate(p=>p.sample());assert.deepEqual(pressed,before);
    await page.mouse.move(target.x+92,target.y-38,{steps:10});
    const rotated=await probe.evaluate(p=>p.sample());
    const drift=Math.hypot(before.x-rotated.x,before.y-rotated.y);
    assert(drift<.01 && Math.abs(rotated.radius-before.radius)<.000001);
    assert(Math.hypot(...rotated.eye.map((v,i)=>v-before.eye[i]))>.3);
    await page.mouse.up({button:"middle"});assert(!(await page.locator("#pivot").isVisible()));
    await page.mouse.move(target.x,target.y);assert((await page.locator("#tooltip").innerText()).startsWith(target.id+" ·"));
    const after=await probe.evaluate(p=>p.sample());assert.deepEqual(rotated,after);
    await page.mouse.wheel(0,-100);
    await page.waitForFunction(([probe,radius])=>probe.sample().radius<radius,[probe,after.radius]);
    const zoom=await probe.evaluate(p=>p.sample());assert(zoom.radius<after.radius);
    assert.deepEqual(errors,[]);
    const result={status:"PASS",browser:browser.version(),surface,target:target.id,anchor_drift_px:drift,
      radius_before:before.radius,radius_after:rotated.radius,wheel_radius:zoom.radius,page_errors:errors};
    await fs.writeFile(path.join(destination,"protocol.json"),JSON.stringify(result,null,2)+"\n");
    console.log(JSON.stringify(result));
  }finally{await browser.close();}
}
run().catch(error=>{console.error(error);process.exitCode=1;});
