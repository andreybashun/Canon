import * as T from "three";
import {OrbitControls} from "./vendor/three-r180/OrbitControls.js";
import {SkinCaps} from "./skin.js";
import {makePart} from "./geometry.js";
import {center,overlaps} from "./space.js";
import {Shell} from "./shell.js";
import {SurfaceShell} from "./surface-shell.js";
import {bindSelection} from "./gestures.js";

const v3=a=>new T.Vector3(...a);
export class View {
  constructor(canvas,records,space,onPick,onFrame,onHover,onZoom) {
    this.space=space; this.canvas=canvas;
    this.renderer=new T.WebGLRenderer({canvas,antialias:true,alpha:true});
    this.renderer.setPixelRatio(Math.min(devicePixelRatio,2));
    this.renderer.localClippingEnabled=true;
    this.scene=new T.Scene(); this.camera=new T.PerspectiveCamera(36,1,.015,600);
    this.controls=new OrbitControls(this.camera,canvas);
    this.controls.minDistance=.00012; this.controls.maxDistance=160;
    this.controls.enableDamping=false; this.controls.zoomToCursor=true;
    this.scene.add(new T.HemisphereLight(0xf0faff,0x71838c,2.25));
    const sun=new T.DirectionalLight(0xffffff,2.55);sun.position.set(-9,17,14);this.scene.add(sun);
    this.grid=new T.GridHelper(84,42,0x375365,0x273b4a);this.grid.position.y=-4.12;
    this.grid.material.transparent=true;this.grid.material.opacity=.48;this.scene.add(this.grid);
    this.volumeShell=new Shell(this.renderer,this.camera);
    this.shell=this.volumeShell;
    this.meshes=[]; this.support=new Map();
    const skinPart=records.find(e=>e.id==="FUS-01").parts.find(p=>p.kind==="loft");
    const skin=makePart(skinPart);
    for (const e of records) {
      const boxes=[];
      for (const part of e.parts) {
        const mesh=part===skinPart?skin:makePart(part,e.id==="GLZ-01"?skin.geometry:null);
        mesh.userData.entity=e;mesh.userData.partIndex=e.parts.indexOf(part);
        this.scene.add(mesh);this.meshes.push(mesh);
        mesh.updateMatrixWorld(true);
        const box=new T.Box3().setFromObject(mesh);
        boxes.push({min:box.min.toArray(),max:box.max.toArray()});
      }
      this.support.set(e.id,boxes);
    }
    this.surfaceShell=new SurfaceShell(this.renderer,this.camera,space,this.meshes);
    this.caps=new SkinCaps(this);
    this.ray=new T.Raycaster();
    this.clearHover=bindSelection(this,{onClick:onPick,onFrame,onHover});
    this.bindPivotOrbit(this.clearHover);
    this.cameraChanged=()=>{
      this.camera.near=Math.min(.015,this.controls.getDistance()*.02);
      this.camera.updateProjectionMatrix();
      this.shell.invalidate();this.volumeShell.invalidate();this.clearHover();
      const local=this.controls.getDistance()<13;
      if(local!==this.local){this.local=local;onZoom(local);}
      this.schedule();
    };
    this.controls.addEventListener("change",this.cameraChanged);
    // OrbitControls may suppress sub-millimetre translations below its event epsilon.
    for(const type of ["wheel","pointermove"])canvas.addEventListener(type,e=>{
      if((e.buttons || type==="wheel") && this.controls.getDistance()<.05)this.cameraChanged();
    });
    new ResizeObserver(()=>{
      const w=canvas.clientWidth,h=canvas.clientHeight;
      this.camera.aspect=w/Math.max(1,h);this.camera.updateProjectionMatrix();
      this.renderer.setSize(w,h,false);this.volumeShell.invalidate();this.shell.invalidate();this.clearHover();this.schedule();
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
      this.aim(event);
      const hit=this.geometryHit() ?? this.pick(event);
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
      this.frame=0;this.surfaceShell.cut.setOrigin(this.camera);this.renderer.render(this.scene,this.camera);
      if(this.state?.voxels)this.volumeShell.draw();
      this.shell.draw();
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
    // Fit all eight root corners with the accepted orientation and perspective.
    const dir=v3([.82,.80,1.16]).normalize(), target=v3([0,.15,-.35]);
    const right=new T.Vector3().crossVectors(this.camera.up,dir).normalize();
    const up=new T.Vector3().crossVectors(dir,right);
    const tan=Math.tan(T.MathUtils.degToRad(this.camera.fov/2)),aspect=this.canvas.clientWidth/Math.max(1,this.canvas.clientHeight);
    const {min,max}=this.surfaceMode ? this.constructionBounds() : this.space.bounds("");
    let distance=0;
    for(let i=0;i<8;i++){
      const v=v3([i&1?max[0]:min[0],i&2?max[1]:min[1],i&4?max[2]:min[2]]).sub(target);
      distance=Math.max(distance,v.dot(dir)+1.09*Math.max(Math.abs(v.dot(up))/tan,Math.abs(v.dot(right))/(tan*aspect)));
    }
    this.controls.maxDistance=Math.max(160,distance*1.1);
    this.look(target.toArray(),distance,dir.toArray());
  }
  constructionBounds(){
    const total=new T.Box3();
    for(const mesh of this.meshes)if(!mesh.userData.volume||this.state?.exterior)total.union(new T.Box3().setFromObject(mesh));
    return {min:total.min.toArray(),max:total.max.toArray()};
  }
  look(at,distance,dir) {
    const d=dir?v3(dir):this.camera.position.clone().sub(this.controls.target);
    this.controls.target.fromArray(at);
    this.camera.position.copy(d.normalize().multiplyScalar(distance).add(this.controls.target));
    this.controls.update();this.cameraChanged();
  }
  focusBounds(b) {
    this.look(center(b),Math.max(.0002,Math.hypot(...b.max.map((v,i)=>v-b.min[i]))*1.7));
  }
  focusEntity(id) {
    const box=new T.Box3();
    for(const b of this.support.get(id)) box.union(new T.Box3(v3(b.min),v3(b.max)));
    this.focusBounds({min:box.min.toArray(),max:box.max.toArray()});
  }
  setState(s) {
    this.state=s;this.surfaceMode=s.domain==="surface";
    this.shell=this.surfaceMode?this.surfaceShell:this.volumeShell;
    this.surfaceShell.cut.uniforms.maskConstruction.value=this.surfaceMode&&!s.exterior;
    const {region,space}=s, roots=region.roots.map(p=>space.bounds(p));
    const axis=s.section ? "xyz".indexOf(s.section) : -1;
    this.clip=axis<0?null:new T.Plane(v3([0,1,2].map(i=>i===axis?-1:0)),s.offset);
    const planes=this.clip?[this.clip]:[];
    for (const mesh of this.meshes) {
      const e=mesh.userData.entity, context=s.contextOnly(e);
      const isolated=!s.isolate || (s.coreEntity ? e.id===s.coreEntity :
        this.support.get(e.id).some(b=>roots.some(r=>overlaps(r,b))));
      const active=s.matches(e),ghost=s.filtered && !active;
      mesh.visible=(!this.surfaceMode || !mesh.userData.volume) && isolated && (!ghost || !s.hideInactive) &&
        (!e.detail || this.local || e.id===s.selected || e.id===s.aggregate) &&
        !(e.role==="exterior" && s.filtered && !active && !context && !s.aircontext);
      if(s.exterior && mesh.userData.volume)mesh.visible=e.role==="exterior";
      const accent=s.filtered ? active : e.id===s.selected;
      const wire=s.representation.startsWith("wire"),volume=mesh.userData.volume;
      mesh.material.colorWrite=volume || !wire;
      mesh.material.color.set(accent?"#ffc878":mesh.userData.color);
      mesh.material.emissive.set(accent?"#593819":"#000000");
      const opacity=volume?(ghost?.009:accent?.11:.022):ghost?(wire?.09:1-s.contextTransparency/100):1;
      mesh.material.transparent=volume || opacity<1;
      mesh.material.depthWrite=!volume && opacity===1 && !mesh.userData.flush;
      mesh.material.opacity=opacity;
      mesh.material.clippingPlanes=planes;
      if(s.exterior && volume){
        mesh.material.color.set(e.id==="AIR-PATCH"?"#68efdb":"#99bffc");
        mesh.material.opacity=e.id===s.exterior ? .14:.035;
      }
      for (const child of mesh.children) {
        const mat=child.material;
        mat.clippingPlanes=planes;mat.transparent=true;
        if(child.userData.hiddenEdges){
          child.visible=s.representation==="wire-inner";mat.opacity=ghost?.12:.65;
        }else{
          child.userData.baseVisible=volume || s.representation!=="surface";
          child.userData.baseColor=accent?"#ffbe67":volume?"#529294":!wire?"#365568":
            e.role==="boundary"?"#8cd7cc":"#c2dce3";
          child.userData.baseOpacity=ghost?(volume?.09:.18):volume?.24:accent?1:.78;
          if(s.exterior && volume){
            child.userData.baseColor=e.id==="AIR-PATCH"?"#68efdb":"#99bffc";
            child.userData.baseOpacity=e.id===s.exterior?1:.4;
          }
          child.visible=child.userData.baseVisible;mat.color.set(child.userData.baseColor);
          mat.opacity=child.userData.baseOpacity;
        }
      }
    }
    this.caps.update(s);
    if(s.voxels)this.volumeShell.setState({...s,lattice:true});
    this.hoverId=null;this.shell.setState(s,planes);this.clearHover();this.schedule();
  }
  highlight(hit){
    const path=hit?.restore?null:hit?.path ?? null;
    const id=this.surfaceMode && !hit?.object?null:hit?.id ?? null;
    if(this.surfaceMode){
      this.shell.setRestore(hit?.restore?hit.path:null);this.schedule();
    }
    if(this.shell.hover!==path){
      this.shell.hover=path;if(this.state)this.shell.restyle();this.schedule();
    }
    if(this.hoverId===id)return;
    for(const mesh of this.meshes){
      if(mesh.userData.entity.id!==id && mesh.userData.entity.id!==this.hoverId)continue;
      const lit=mesh.userData.entity.id===id;
      for(const line of mesh.children){
        if(line.userData.hiddenEdges)continue;
        line.visible=lit || line.userData.baseVisible;
        line.material.color.set(lit?"#91f5fc":line.userData.baseColor);
        line.material.opacity=lit?1:line.userData.baseOpacity;
      }
    }
    this.hoverId=id;this.schedule();
  }
  aim(event){
    const rect=this.canvas.getBoundingClientRect();
    this.camera.updateMatrixWorld();
    this.ray.setFromCamera(new T.Vector2((event.clientX-rect.left)/rect.width*2-1,
      1-(event.clientY-rect.top)/rect.height*2),this.camera);
  }
  geometryHit(){
    const hits=this.ray.intersectObjects([...this.meshes,...this.caps.caps.map(c=>c.mesh)].filter(m=>m.visible),false)
      .filter(h=>{
        if(this.clip && this.clip.distanceToPoint(h.point)<-1e-6)return false;
        if(!this.surfaceMode)return true;
        const cell=this.surfaceShell.cut.at(h.point);
        return cell && !cell.hidden && !cell.omitted;
      });
    const first=hits.find(h=>!h.object.userData.volume) ?? hits[0];
    return hits.find(h=>h.object.userData.flush && first && h.distance<=first.distance+1e-5) ?? first;
  }
  pick(event){
    if(!this.state)return null;
    this.aim(event);
    if(this.state.exterior){
      const hits=this.ray.intersectObjects(this.meshes.filter(m=>m.visible&&m.userData.volume),false);
      const obj=(hits.find(h=>h.object.userData.entity.id==="AIR-PATCH")??hits[0])?.object;
      return obj?{id:obj.userData.entity.id,object:true}:null;
    }
    if(this.state.fleet&&!this.state.atlas)return null;
    const cell=this.shell.at(event.clientX,event.clientY);
    if(this.surfaceMode && this.state.mode==="hide"){
      const ghost=this.shell.nearestHidden(event.clientX,event.clientY,!!cell);
      if(ghost)return {path:ghost.path,restore:true};
    }
    if(this.surfaceMode && (!cell || this.state.mode!=="object"))return cell?{path:cell.path}:null;
    const geo=this.geometryHit(),id=geo?.object.userData.entity.id;
    if(this.surfaceMode)return {path:cell.path,id,point:geo?.point,object:Boolean(id)};
    if(this.state.mode==="object" && geo){
      return {id,path:this.space.locate(geo.point.toArray()),point:geo.point,object:true};
    }
    if(!cell || this.state.mode==="object")return null;
    const {min,max}=cell.box;
    const point=this.ray.ray.intersectBox(new T.Box3(v3(min),v3(max)),new T.Vector3());
    return {path:cell.path,id,point};
  }
}
