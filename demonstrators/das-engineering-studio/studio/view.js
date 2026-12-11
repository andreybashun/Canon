import * as T from "three";
import {OrbitControls} from "./vendor/three-r180/OrbitControls.js";
import {makePart} from "./geometry.js";
import {center,overlaps} from "./space.js";

const v3=a=>new T.Vector3(...a);
const cubeEdges=[[0,1],[2,3],[4,5],[6,7],[0,2],[1,3],[4,6],[5,7],[0,4],[1,5],[2,6],[3,7]];
function segments(boxes,color,opacity) {
  const pts=[];
  for (const {min,max} of boxes) {
    for (const edge of cubeEdges) for (const corner of edge) {
      for(let i=0;i<3;i++) pts.push((corner&(1<<i))?max[i]:min[i]);
    }
  }
  const geo=new T.BufferGeometry();
  geo.setAttribute("position",new T.Float32BufferAttribute(pts,3));
  return new T.LineSegments(geo,new T.LineBasicMaterial({color,transparent:true,opacity,depthWrite:false}));
}
export class View {
  constructor(canvas,records,space,onPick,onHover,onZoom) {
    this.space=space; this.canvas=canvas;
    this.renderer=new T.WebGLRenderer({canvas,antialias:true,alpha:true});
    this.renderer.setPixelRatio(Math.min(devicePixelRatio,2));
    this.renderer.localClippingEnabled=true;
    this.scene=new T.Scene(); this.camera=new T.PerspectiveCamera(36,1,.015,600);
    this.controls=new OrbitControls(this.camera,canvas);
    this.controls.minDistance=.15; this.controls.maxDistance=160;
    this.controls.enableDamping=false; this.controls.zoomToCursor=true;
    this.scene.add(new T.HemisphereLight(0xf0faff,0x71838c,2.25));
    const sun=new T.DirectionalLight(0xffffff,2.55);sun.position.set(-9,17,14);this.scene.add(sun);
    this.grid=new T.GridHelper(84,42,0x375365,0x273b4a);this.grid.position.y=-4.12;
    this.grid.material.transparent=true;this.grid.material.opacity=.48;this.scene.add(this.grid);
    this.overlay=new T.Group(); this.scene.add(this.overlay);
    this.meshes=[]; this.support=new Map();
    const skinPart=records.find(e=>e.id==="FUS-01").parts.find(p=>p.kind==="loft");
    const skin=makePart(skinPart);
    for (const e of records) {
      const boxes=[];
      for (const part of e.parts) {
        const mesh=part===skinPart?skin:makePart(part,e.id==="GLZ-01"?skin.geometry:null);
        mesh.userData.entity=e;
        this.scene.add(mesh);this.meshes.push(mesh);
        mesh.updateMatrixWorld(true);
        const box=new T.Box3().setFromObject(mesh);
        boxes.push({min:box.min.toArray(),max:box.max.toArray()});
      }
      this.support.set(e.id,boxes);
    }
    this.ray=new T.Raycaster();
    this.bindPivotOrbit(()=>onHover(null));
    this.controls.addEventListener("change",()=>{
      const local=this.controls.getDistance()<13;
      if(local!==this.local){this.local=local;onZoom(local);}
      this.schedule();
    });
    let down;
    canvas.addEventListener("pointerdown",e=>{down=[e.clientX,e.clientY,e.button];});
    canvas.addEventListener("pointerup",e=>{
      if(down && down[2]===0 && Math.hypot(e.clientX-down[0],e.clientY-down[1])<4) {
        const hit=this.pick(e); if(hit) onPick(hit,e.shiftKey||e.ctrlKey||e.metaKey);
      }
      down=null;
    });
    canvas.addEventListener("pointermove",e=>onHover(e.buttons?null:this.pick(e),e));
    canvas.addEventListener("pointerleave",()=>onHover(null));
    new ResizeObserver(()=>{
      const w=canvas.clientWidth,h=canvas.clientHeight;
      this.camera.aspect=w/Math.max(1,h);this.camera.updateProjectionMatrix();
      this.renderer.setSize(w,h,false);this.schedule();
    }).observe(canvas);
  }
  bindPivotOrbit(clearHover) {
    const canvas=this.canvas, marker=document.getElementById("pivot");
    let drag=null;
    const finish=()=>{
      if(!drag)return;
      const id=drag.id;drag=null;marker.hidden=true;this.controls.enabled=true;
      if(canvas.hasPointerCapture(id))canvas.releasePointerCapture(id);
    };
    canvas.addEventListener("pointerdown",event=>{
      if(event.button!==1 || event.pointerType==="touch" || event.buttons!==4)return;
      event.preventDefault();event.stopImmediatePropagation();
      const hit=this.pick(event);
      const camera=this.camera,target=this.controls.target;
      const back=camera.position.clone().sub(target).normalize();
      const plane=new T.Plane().setFromNormalAndCoplanarPoint(back,target);
      const pivot=hit?.point ?? this.ray.ray.intersectPlane(plane,new T.Vector3());
      if(!pivot)return;
      drag={id:event.pointerId,x:event.clientX,y:event.clientY,pivot,
        eye:camera.position.clone().sub(pivot),aim:target.clone().sub(pivot),
        right:new T.Vector3(1,0,0).applyQuaternion(camera.quaternion),
        polar:back.angleTo(camera.up)};
      this.controls.enabled=false;canvas.setPointerCapture(event.pointerId);clearHover();
      const rect=canvas.getBoundingClientRect();
      marker.style.left=(event.clientX-rect.left)+"px";marker.style.top=(event.clientY-rect.top)+"px";marker.hidden=false;
    },true);
    canvas.addEventListener("pointermove",event=>{
      if(!drag || drag.id!==event.pointerId)return;
      event.stopImmediatePropagation();event.preventDefault();
      if(!(event.buttons&4)){finish();return;}
      const scale=2*Math.PI*this.controls.rotateSpeed/canvas.clientHeight;
      const yaw=(drag.x-event.clientX)*scale;
      const polar=T.MathUtils.clamp(drag.polar+(drag.y-event.clientY)*scale,.001,Math.PI-.001);
      const rotation=new T.Quaternion().setFromAxisAngle(this.camera.up,yaw)
        .multiply(new T.Quaternion().setFromAxisAngle(drag.right,polar-drag.polar));
      // Rotate both endpoints of the sight line: an off-axis pivot keeps its screen pixel.
      this.camera.position.copy(drag.eye).applyQuaternion(rotation).add(drag.pivot);
      this.controls.target.copy(drag.aim).applyQuaternion(rotation).add(drag.pivot);
      this.controls.update();
    },true);
    for(const type of ["pointerup","pointercancel","lostpointercapture"])canvas.addEventListener(type,event=>{
      if(drag?.id===event.pointerId){event.stopImmediatePropagation();finish();}
    },true);
    canvas.addEventListener("auxclick",e=>{if(e.button===1)e.preventDefault();});
    window.addEventListener("blur",finish);
  }
  schedule() {
    if(this.frame) return;
    this.frame=requestAnimationFrame(()=>{
      this.frame=0;this.renderer.render(this.scene,this.camera);
      const ctx=document.getElementById("axes").getContext("2d");
      ctx.clearRect(0,0,86,86);ctx.font="11px Consolas";
      const inv=this.camera.quaternion.clone().invert();
      for(const [axis,vector,color] of [["X",[1,0,0],"#e5ad91"],["Y",[0,1,0],"#a2d3ac"],["Z",[0,0,1],"#90c3e1"]]){
        const p=v3(vector).applyQuaternion(inv);
        ctx.strokeStyle=ctx.fillStyle=color;ctx.beginPath();ctx.moveTo(42,43);
        ctx.lineTo(42+22*p.x,43-22*p.y);ctx.stroke();ctx.fillText(axis,39+31*p.x,46-31*p.y);
      }
    });
  }
  overview() {
    const distance=Math.max(47,64/Math.max(.5,this.canvas.clientWidth/this.canvas.clientHeight));
    this.look([0,.15,-.35],distance,[.82,.80,1.16]);
  }
  look(at,distance,dir) {
    const d=dir?v3(dir):this.camera.position.clone().sub(this.controls.target);
    this.controls.target.fromArray(at);
    this.camera.position.copy(d.normalize().multiplyScalar(distance).add(this.controls.target));
    this.controls.update();this.schedule();
  }
  focusBounds(b) {
    this.look(center(b),Math.max(.7,Math.hypot(...b.max.map((v,i)=>v-b.min[i]))*1.7));
  }
  focusEntity(id) {
    const box=new T.Box3();
    for(const b of this.support.get(id)) box.union(new T.Box3(v3(b.min),v3(b.max)));
    this.focusBounds({min:box.min.toArray(),max:box.max.toArray()});
  }
  setState(s) {
    this.state=s;
    const {region,space}=s, roots=region.roots.map(p=>space.bounds(p));
    const axis=s.section ? "xyz".indexOf(s.section) : -1;
    this.clip=axis<0?null:new T.Plane(v3([0,1,2].map(i=>i===axis?-1:0)),s.offset);
    const planes=this.clip?[this.clip]:[];
    for (const mesh of this.meshes) {
      const e=mesh.userData.entity, context=s.contextOnly(e);
      const isolated=!s.isolate || (s.selected && region.roots.length===1 ? e.id===s.selected :
        this.support.get(e.id).some(b=>roots.some(r=>overlaps(r,b))));
      mesh.visible=(s.matches(e)||context) && isolated && (!e.detail || this.local || e.id===s.selected);
      const selected=e.id===s.selected;
      const wire=s.representation.startsWith("wire");
      mesh.material.colorWrite=mesh.userData.volume || !wire;
      mesh.material.color.set(selected?"#ffc878":mesh.userData.color);
      mesh.material.emissive.set(selected?"#593819":"#000000");
      if(mesh.userData.volume) mesh.material.opacity=selected?.16:(context?.022:.033);
      mesh.material.clippingPlanes=planes;
      for (const child of mesh.children) {
        child.material.clippingPlanes=planes;
        if(child.userData.hiddenEdges)child.visible=s.representation==="wire-inner";
        if(child.userData.framework){
          child.visible=s.representation!=="surface";
          child.material.color.set(selected?"#ffbf68":!wire?"#365568":
            e.role==="boundary"?"#8cd7cc":"#c2dce3");
        }
      }
    }
    for(const obj of [...this.overlay.children]) {
      this.overlay.remove(obj); obj.geometry.dispose(); obj.material.dispose();
    }
    const draw=(paths,color,opacity)=>{if(paths.length)this.overlay.add(segments(paths.map(p=>space.bounds(p)),color,opacity));};
    if(s.lattice) draw([...space.leaves].filter(s.visibleCell),"#5998af",.18);
    if(s.showBelt) draw(region.belt,"#49bfb4",.38);
    draw(region.roots,"#ffc46f",.96);
    if(region.roots.length && s.lattice) draw(region.front,"#ffbc6a",.62);
    if(this.clip){
      const b=space.bounds("");
      b.min[axis]=s.offset;b.max[axis]=s.offset;
      this.overlay.add(segments([b],"#88aef7",.9));
      // Outline every leaf intersected by the active slice.
      const slice=[...space.leaves].map(p=>space.bounds(p)).filter(b=>b.min[axis]<=s.offset && s.offset<=b.max[axis]);
      for(const b of slice){b.min[axis]=s.offset;b.max[axis]=s.offset;}
      this.overlay.add(segments(slice,"#749bcc",.33));
    }
    this.schedule();
  }
  pick(event) {
    if(!this.state) return null;
    const rect=this.canvas.getBoundingClientRect();
    this.ray.setFromCamera(new T.Vector2((event.clientX-rect.left)/rect.width*2-1,
      1-(event.clientY-rect.top)/rect.height*2),this.camera);
    const s=this.state;
    if(s.mode==="cell" && this.clip){
      const point=this.ray.ray.intersectPlane(this.clip,new T.Vector3());
      if(!point)return null;
      const path=s.space.locate(point.toArray());
      return path===null?{outside:true}:{path,point};
    }
    const hits=this.ray.intersectObjects(this.meshes.filter(m=>m.visible),false)
      .filter(h=>!this.clip || this.clip.distanceToPoint(h.point)>=-1e-6);
    const first=hits.find(h=>!h.object.userData.volume) ?? hits[0];
    // Coincident glazing wins over its host skin, also when only its contour is shown.
    const hit=hits.find(h=>h.object.userData.flush && first && h.distance<=first.distance+1e-5) ?? first;
    if(hit) {
      const path=s.space.locate(hit.point.toArray());
      return {id:s.mode==="cell"?null:hit.object.userData.entity.id,path,point:hit.point};
    }
    if(s.mode==="cell") {
      let best=null,point=null,dist=Infinity;
      for(const p of s.space.leaves){
        const b=s.space.bounds(p);
        const pt=this.ray.ray.intersectBox(new T.Box3(v3(b.min),v3(b.max)),new T.Vector3());
        if(pt && this.ray.ray.origin.distanceTo(pt)<dist){dist=this.ray.ray.origin.distanceTo(pt);best=p;point=pt;}
      }
      return best===null?{outside:true}:{path:best,point};
    }
    return null;
  }
}
