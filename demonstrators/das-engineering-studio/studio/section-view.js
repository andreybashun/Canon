import {bindSelection} from "./gestures.js";
import {axisFrame,skinSection,cutColor} from "./skin.js";
import {surfaceContact,normalFrame} from "./section-geometry.js";

// Convex section polygons. Test both the window axes and the polygon edge normals.
function crosses(poly,x0,y0,x1,y1){
  const outside=([x,y],[u,v])=>{
    const dx=u-x,dy=v-y;
    return dx*((dx>0?y1:y0)-y)-dy*((dy>0?x0:x1)-x)<0;
  };
  return !poly.every(([x])=>x<x0) && !poly.every(([x])=>x>x1) &&
    !poly.every(([,y])=>y<y0) && !poly.every(([,y])=>y>y1) &&
    !poly.some((a,i)=>outside(a,poly[(i+1)%poly.length]));
}

export class SectionView {
  constructor(canvas,view,handlers){
    this.canvas=canvas;this.view=view;this.ctx=canvas.getContext("2d");
    this.shell=this;this.controls={enabled:true};this.preview=new Set();
    this.clearHover=bindSelection(this,handlers);
    this.bindNavigation();
    new ResizeObserver(()=>this.schedule()).observe(canvas);
  }
  get active(){return !!this.frame;}
  open(path,hit){
    const contact=surfaceContact(this.view,path,hit);
    if(!contact)return false;
    this.axial=false;
    return this.begin(normalFrame(contact,this.view.camera),path,contact.entity);
  }
  openAxis(axis,offset,active){
    const i="xyz".indexOf(axis);
    const frame=axisFrame(axis,offset);
    this.axial=true;
    const path=active && frame.polygon(this.view.space.bounds(active))?active:"";
    this.begin(frame,path,["YZ","XZ","XY"][i]+" · "+axis.toUpperCase()+" = "+offset+" м");
  }
  begin(frame,path,entity){
    this.frame=frame;this.path=path;this.entity=entity;
    this.contours=this.view.meshes.filter(m=>!m.userData.volume)
      .map(mesh=>({mesh,segments:this.frame.segments(mesh),skin:skinSection(mesh,frame)}))
      .filter(c=>c.segments.length||c.skin.length);
    this.canvas.hidden=false;
    if(!this.fit(path)){this.close();return false;}
    // Start at the picked point, even for a large cell touching the skin at one corner.
    if(!this.axial){this.x=0;this.y=0;}
    else if(!path)this.span=42;
    return true;
  }
  close(){
    this.clearHover();this.frame=null;this.contours=[];this.cells=[];
    this.canvas.hidden=true;this.pan=null;
  }
  setState(s){
    this.state=s;
    this.clearHover();
    // Same finite set of displayed addresses as the construction. Intersect
    // the actual cells, not a 2D subdivision independent of the volume.
    this.cells=[];
    for(const cell of this.view.surfaceShell.cells){
      if(cell.omitted)continue;
      const polygon=this.frame.polygon(cell.box);
      if(polygon)this.cells.push({...cell,polygon});
    }
    this.belt=new Set();
    if(s.showBelt)for(const p of s.region.belt)for(let i=0;i<=p.length;i++)this.belt.add(p.slice(0,i));
    this.schedule();
  }
  fit(path){
    const polygon=this.frame.polygon(this.view.space.bounds(path));
    if(!polygon)return false;
    this.x=polygon.reduce((n,p)=>n+p[0],0)/polygon.length;
    this.y=polygon.reduce((n,p)=>n+p[1],0)/polygon.length;
    this.span=2.4*this.view.space.frame.side/2**path.length;
    this.schedule();return true;
  }
  get scale(){return Math.min(this.canvas.clientWidth,this.canvas.clientHeight)/this.span;}
  screen([u,v]){
    return [this.canvas.clientWidth/2+(u-this.x)*this.scale,this.canvas.clientHeight/2-(v-this.y)*this.scale];
  }
  local(clientX,clientY){
    const r=this.canvas.getBoundingClientRect();
    return [this.x+(clientX-r.left-r.width/2)/this.scale,this.y-(clientY-r.top-r.height/2)/this.scale];
  }
  pick(e){
    const point=this.frame.point(...this.local(e.clientX,e.clientY));
    const cell=this.view.surfaceShell.cut.at(point);
    if(!cell || cell.omitted || (cell.hidden && this.state.mode!=="hide"))return null;
    return {path:cell.path,restore:cell.hidden};
  }
  inFrame(start,end){
    const [ax,ay]=this.local(...start),[bx,by]=this.local(...end);
    const x0=Math.min(ax,bx),x1=Math.max(ax,bx),y0=Math.min(ay,by),y1=Math.max(ay,by);
    return this.cells.filter(c=>!c.hidden && (ax>bx?crosses(c.polygon,x0,y0,x1,y1):
      c.polygon.every(([x,y])=>x>=x0&&x<=x1&&y>=y0&&y<=y1))).map(c=>c.path);
  }
  highlight(hit){
    if(this.hover!==hit?.path){this.hover=hit?.path;this.schedule();}
  }
  restyle(){this.schedule();}
  bindNavigation(){
    const canvas=this.canvas;
    canvas.addEventListener("wheel",e=>{
      e.preventDefault();if(!this.controls.enabled)return;
      const [u,v]=this.local(e.clientX,e.clientY),before=this.span;
      const delta=e.deltaY*(e.deltaMode===1?16:e.deltaMode===2?100:1);
      this.span=Math.max(.000025,Math.min(100,before*Math.exp(Math.max(-.25,Math.min(.25,delta*.00065)))));
      this.x=u+(this.x-u)*this.span/before;this.y=v+(this.y-v)*this.span/before;
      this.clearHover();this.schedule();
    },{passive:false});
    canvas.addEventListener("contextmenu",e=>e.preventDefault());
    canvas.addEventListener("pointerdown",e=>{
      if(e.button!==2 || !this.controls.enabled)return;
      canvas.setPointerCapture(e.pointerId);
      this.pan={id:e.pointerId,x:this.x,y:this.y,left:e.clientX,top:e.clientY};
    });
    canvas.addEventListener("pointermove",e=>{
      const p=this.pan;if(!p || e.pointerId!==p.id)return;
      this.x=p.x-(e.clientX-p.left)/this.scale;this.y=p.y+(e.clientY-p.top)/this.scale;
      this.schedule();
    });
    for(const type of ["pointerup","pointercancel","lostpointercapture"])canvas.addEventListener(type,()=>this.pan=null);
  }
  schedule(){
    if(this.pending || !this.active)return;
    this.pending=requestAnimationFrame(()=>{this.pending=0;if(this.active)this.draw();});
  }
  draw(){
    const c=this.ctx,canvas=this.canvas,w=canvas.clientWidth,h=canvas.clientHeight;
    if(!w || !h)return;
    const ratio=this.view.renderer.getPixelRatio();
    if(canvas.width!==Math.round(w*ratio))canvas.width=Math.round(w*ratio);
    if(canvas.height!==Math.round(h*ratio))canvas.height=Math.round(h*ratio);
    c.setTransform(ratio,0,0,ratio,0,0);c.clearRect(0,0,w,h);
    const s=this.state,mask=new Path2D(),grid=new Path2D(),accents=[];
    for(const {path,polygon,hidden} of this.cells){
      const points=polygon.map(p=>this.screen(p));
      if(!crosses(points.slice().reverse(),0,0,w,h))continue;
      const outline=new Path2D();
      for(const [i,pt] of points.entries())i?outline.lineTo(...pt):outline.moveTo(...pt);
      outline.closePath();
      const hover=this.hover===path||this.preview.has(path),selected=s.roots.some(p=>path.startsWith(p));
      if(hidden){
        if(hover){c.fillStyle="#79edbd42";c.fill(outline);accents.push([outline,"#79edbd"]);}
        continue;
      }
      mask.addPath(outline);grid.addPath(outline);
      c.fillStyle=selected?"#ffbd625e":hover?"#7eacff70":this.belt.has(path)?"#49bfb422":"#97c6ce0b";
      c.fill(outline);
      if(selected || hover)accents.push([outline,hover?(s.mode==="hide"?"#ff7366":"#86b9ff"):"#ffbd62"]);
    }
    if(s.lattice){c.lineWidth=1.15;c.strokeStyle="#52c4ce";c.stroke(grid);}
    c.lineWidth=2;
    for(const [outline,color] of accents){c.strokeStyle=color;c.stroke(outline);}
    c.save();c.clip(mask);
    c.lineJoin="round";c.lineCap="round";
    for(const {mesh,segments} of this.contours){
      if(!mesh.visible)continue;
      const e=mesh.userData.entity;
      c.globalAlpha=s.matches(e)?1:.28;
      c.beginPath();
      for(const [a,b] of segments){c.moveTo(...this.screen(a));c.lineTo(...this.screen(b));}
      c.lineWidth=4;c.strokeStyle="#132733";c.stroke();
      c.lineWidth=2;c.strokeStyle="#f2f8fa";c.stroke();
    }
    // True model-space polygons, clipped to the same visible AIR-T1 cells.
    // Fill as one consistently wound path to avoid internal antialiasing seams.
    const material=new Path2D();
    for(const {mesh,skin} of this.contours)if(mesh.visible)for(const poly of skin){
      poly.forEach((point,i)=>i?material.lineTo(...this.screen(point)):material.moveTo(...this.screen(point)));
      material.closePath();
    }
    c.globalAlpha=1;c.fillStyle=cutColor;c.fill(material);
    if(s.lattice){c.lineWidth=1.15;c.strokeStyle="#52c4ce";c.stroke(grid);}
    const [x,y]=this.screen([0,0]);
    c.globalAlpha=1;c.beginPath();c.arc(x,y,4,0,2*Math.PI);
    c.fillStyle="#132733";c.fill();c.lineWidth=1.5;c.strokeStyle="#f2f8fa";c.stroke();
    c.restore();
    this.drawScale(c,w,h);
    const fmt=v=>v.toArray().map(x=>Number(x.toPrecision(8))).join(" ");
    const f=this.frame;
    document.getElementById("sketchInfo").textContent=[
      "G7 · AIR-F1 · AIR-T1 v"+s.space.version+" · м · начало "+fmt(f.origin),
      "u ("+fmt(f.u)+")   v ("+fmt(f.v)+")",
      "1 px ≈ "+Number((1000/this.scale).toPrecision(4))+" мм · шаг сетки не задаёт точность"
    ].join("\n");
  }
  drawScale(c,w,h){
    const factor=10**Math.floor(Math.log10(100/this.scale));
    const size=([5,2,1].find(k=>factor*k*this.scale<=100)??1)*factor;
    const right=w-20,y=h-20;
    const unit=size<.001?"мкм":size<1?"мм":"м";
    const label=Number((size*(size<.001?1e6:size<1?1000:1)).toPrecision(3))+" "+unit;
    c.strokeStyle=c.fillStyle="#d6e6ec";c.lineWidth=1.5;c.font="12px Segoe UI";c.textAlign="right";
    c.beginPath();c.moveTo(right-size*this.scale,y-5);c.lineTo(right-size*this.scale,y);
    c.lineTo(right,y);c.lineTo(right,y-5);c.stroke();c.fillText(label,right,y-9);
  }
}
