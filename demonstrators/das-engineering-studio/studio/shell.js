import * as T from "three";
import {children} from "./space.js";

// A cut through the existing tree. A hidden descendant also forces its ancestors
// open so that a coarser box cannot cover the hole when the display level changes.
export function displayCells(s) {
  const split=new Set(s.expanded), hidden=new Set(s.hidden);
  for(const p of hidden) for(let i=0;i<p.length;i++)split.add(p.slice(0,i));
  if(s.isolate)for(const p of s.roots)for(let i=0;i<p.length;i++)split.add(p.slice(0,i));
  const result=[], axis="xyz".indexOf(s.section || "-");
  const top=s.space.bounds("").max[axis];
  function visit(path){
    if(hidden.has(path))return;
    const box=s.space.bounds(path);
    if(axis>=0 && (s.offset<box.min[axis] || s.offset>box.max[axis] ||
        (s.offset===box.max[axis] && s.offset!==top)))return;
    if(!s.space.leaves.has(path) && (path.length<s.level || split.has(path))){
      children(path).forEach(visit);return;
    }
    if(s.hideInactive && !s.visibleCell(path))return;
    if(s.isolate && !s.region.roots.some(r=>path.startsWith(r)||r.startsWith(path)))return;
    if(axis>=0)box.min[axis]=box.max[axis]=s.offset;
    result.push({path,box});
  }
  if(s.lattice)visit("");
  return result;
}

// Each covered pixel contains the nearest cell's index and its face axis.
// Both the contour shader and pointer operations consume this exact texture.
const idMaterial=new T.ShaderMaterial({
  side:T.DoubleSide,blending:T.NoBlending,
  vertexShader:`
    flat varying float cellId;
    flat varying float faceAxis;
    void main(){
      cellId=float(gl_InstanceID+1);
      faceAxis=dot(abs(normal),vec3(1.,2.,3.));
      gl_Position=projectionMatrix*modelViewMatrix*instanceMatrix*vec4(position,1.);
    }`,
  fragmentShader:`
    flat varying float cellId;
    flat varying float faceAxis;
    void main(){
      gl_FragColor=vec4(mod(cellId,256.),floor(cellId/256.),faceAxis,255.)/255.;
    }`
});
const styleColors=[
  [0,0,0,0], [116,161,180,9], [72,194,179,15], [255,189,98,67],
  [126,172,255,86], [255,115,102,75], [96,119,131,4], [255,189,98,103]
];
const styleSize=128; // Display IDs only, independent of the size of AIR-T1.
export class Shell {
  constructor(renderer,camera){
    this.renderer=renderer;this.camera=camera;
    this.ids=new T.WebGLRenderTarget(1,1,{minFilter:T.NearestFilter,magFilter:T.NearestFilter});
    this.scene=new T.Scene();this.overlay=new T.Scene();this.screenCamera=new T.Camera();
    this.cube=new T.BoxGeometry();
    this.styles=new T.DataTexture(new Uint8Array(styleSize*styleSize*4),styleSize,styleSize);
    const material=new T.ShaderMaterial({
      uniforms:{ids:{value:this.ids.texture},styles:{value:this.styles},stroke:{value:1}},
      transparent:true,depthTest:false,depthWrite:false,
      vertexShader:"void main(){ gl_Position=vec4(position.xy,0.,1.); }",
      fragmentShader:`
        uniform sampler2D ids,styles;
        uniform int stroke;
        ivec3 sampleId(ivec2 p){
          if(any(lessThan(p,ivec2(0))) || any(greaterThanEqual(p,textureSize(ids,0))))return ivec3(0);
          return ivec3(texelFetch(ids,p,0).rgb*255.+.5);
        }
        void main(){
          ivec2 p=ivec2(gl_FragCoord.xy);
          ivec3 id=sampleId(p);
          int n=id.x+256*id.y;
          if(n==0)discard;
          vec4 style=texelFetch(styles,ivec2(n%128,n/128),0);
          ivec2 d=ivec2(stroke,0);
          bool edge=any(notEqual(id,sampleId(p+d))) || any(notEqual(id,sampleId(p-d))) ||
                    any(notEqual(id,sampleId(p+d.yx))) || any(notEqual(id,sampleId(p-d.yx)));
          gl_FragColor=vec4(style.rgb,edge?min(.96,.35+3.*style.a):style.a);
        }`
    });
    this.quad=new T.Mesh(new T.PlaneGeometry(2,2),material);
    this.quad.frustumCulled=false;this.overlay.add(this.quad);
    this.cells=[];this.preview=new Set();this.dirty=true;
  }
  setState(s){
    this.state=s;this.cells=displayCells(s);
    if(this.instances){this.scene.remove(this.instances);this.instances.dispose();}
    this.instances=new T.InstancedMesh(this.cube,idMaterial,this.cells.length);
    const m=new T.Matrix4();
    for(const [i,{box}] of this.cells.entries()){
      const {min,max}=box;
      m.makeScale(...max.map((n,k)=>n-min[k])).setPosition(...max.map((n,k)=>(n+min[k])/2));
      this.instances.setMatrixAt(i,m);
    }
    this.instances.frustumCulled=false;this.scene.add(this.instances);
    this.hover=null;this.preview.clear();this.restyle();this.invalidate();
  }
  restyle(){
    const s=this.state, belt=new Set();
    if(s.showBelt)for(const p of s.region.belt)for(let i=0;i<=p.length;i++)belt.add(p.slice(0,i));
    for(const [i,{path}] of this.cells.entries()){
      let style=1;
      if(s.filtered && !s.visibleCell(path))style=6;
      if(belt.has(path))style=2;
      if(s.roots.some(r=>path.startsWith(r)))style=3;
      if(this.hover===path || this.preview.has(path))style=s.mode==="hide"?5:style===3?7:4;
      this.styles.image.data.set(styleColors[style],(i+1)*4);
    }
    this.styles.needsUpdate=true;
  }
  invalidate(){this.dirty=true;this.snapshot=null;}
  ensure(){
    const r=this.renderer,canvas=r.domElement;
    if(canvas.width!==this.ids.width || canvas.height!==this.ids.height){
      this.ids.setSize(canvas.width,canvas.height);this.invalidate();
    }
    if(!this.dirty)return;
    this.camera.updateMatrixWorld();
    const target=r.getRenderTarget(),color=r.getClearColor(new T.Color()),alpha=r.getClearAlpha();
    r.setRenderTarget(this.ids);r.setClearColor(0,0);r.clear();r.render(this.scene,this.camera);
    r.setRenderTarget(target);r.setClearColor(color,alpha);this.dirty=false;
  }
  draw(){
    this.ensure();
    this.quad.material.uniforms.stroke.value=Math.max(1,Math.round(this.renderer.getPixelRatio()));
    const r=this.renderer,auto=r.autoClear;
    r.autoClear=false;r.render(this.overlay,this.screenCamera);r.autoClear=auto;
  }
  pixel(x,y){
    const rect=this.renderer.domElement.getBoundingClientRect();
    return [Math.floor((x-rect.left)*this.ids.width/rect.width),
      this.ids.height-1-Math.floor((y-rect.top)*this.ids.height/rect.height)];
  }
  at(x,y){
    this.ensure();
    const [px,py]=this.pixel(x,y);
    if(px<0 || py<0 || px>=this.ids.width || py>=this.ids.height)return null;
    const bytes=new Uint8Array(4);
    this.renderer.readRenderTargetPixels(this.ids,px,py,1,1,bytes);
    return this.cells[bytes[0]+bytes[1]*256-1] || null;
  }
  inFrame(start,end){
    this.ensure();
    const w=this.ids.width,h=this.ids.height;
    if(!this.snapshot){
      this.snapshot=new Uint8Array(w*h*4);
      this.renderer.readRenderTargetPixels(this.ids,0,0,w,h,this.snapshot);
    }
    const a=this.pixel(...start),b=this.pixel(...end),ids=new Set();
    const lo=a.map((v,i)=>Math.max(0,Math.min(v,b[i])));
    const hi=a.map((v,i)=>Math.min((i?h:w)-1,Math.max(v,b[i])));
    for(let y=lo[1];y<=hi[1];y++){
      for(let x=lo[0],k=(y*w+lo[0])*4;x<=hi[0];x++,k+=4){
        const id=this.snapshot[k]+256*this.snapshot[k+1];if(id)ids.add(id);
      }
    }
    const crossing=end[0]<start[0],paths=[];
    for(const id of ids){
      const {path,box}=this.cells[id-1];
      if(crossing || this.contained(box,lo,hi))paths.push(path);
    }
    return paths;
  }
  contained({min,max},lo,hi){
    const p=new T.Vector3(),w=this.ids.width,h=this.ids.height;
    for(let i=0;i<8;i++){
      p.set(i&1?max[0]:min[0],i&2?max[1]:min[1],i&4?max[2]:min[2]).project(this.camera);
      const x=(p.x+1)*w/2,y=(p.y+1)*h/2;
      if(p.z < -1 || p.z>1 || x<lo[0] || x>hi[0]+1 || y<lo[1] || y>hi[1]+1)return false;
    }
    return true;
  }
}
