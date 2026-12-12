import * as T from "three";
import {Shell} from "./shell.js";
import {SurfaceCut,lookupGLSL} from "./surface-cut.js";

const copyTarget=()=>new T.WebGLRenderTarget(1,1,{minFilter:T.NearestFilter,magFilter:T.NearestFilter});
const vertex=`
#include <clipping_planes_pars_vertex>
varying vec3 regionWorld;
void main(){
  vec4 mvPosition=modelViewMatrix*vec4(position,1.);
  regionWorld=(modelMatrix*vec4(position,1.)).xyz;
  gl_Position=projectionMatrix*mvPosition;
  #include <clipping_planes_vertex>
}`;
const fragment=lookupGLSL+`
#include <clipping_planes_pars_fragment>
uniform int passKind;
void main(){
  #include <clipping_planes_fragment>
  vec3 px=fwidth(regionWorld),lo,hi;
  ivec2 region=regionAt(regionWorld,lo,hi);
  if(region.y!=passKind)discard;
  // Distance to an actual spatial split on this triangle, in screen pixels.
  // A triangle coplanar with a split must not be painted as one wide line.
  vec3 dist=min(abs(regionWorld-lo),abs(hi-regionWorld));
  vec3 edge=(1.-smoothstep(vec3(.25),vec3(1.4),dist/max(px,vec3(1e-7))))*step(vec3(1e-7),px);
  gl_FragColor=vec4(float(region.x%256)/255.,float(region.x/256)/255.,max(edge.x,max(edge.y,edge.z)),1.);
}`;
const overlay=`
uniform sampler2D ids,ghosts,styles;
uniform int restoreId,stroke;
uniform bool lines;
int keyAt(sampler2D map,ivec2 p){
  if(any(lessThan(p,ivec2(0))) || any(greaterThanEqual(p,textureSize(map,0))))return 0;
  ivec2 id=ivec2(texelFetch(map,p,0).rg*255.+.5);
  return id.x+256*id.y;
}
void main(){
  ivec2 p=ivec2(gl_FragCoord.xy);vec3 sampleValue=texelFetch(ids,p,0).rgb;
  ivec2 id=ivec2(sampleValue.rg*255.+.5);int key=id.x+256*id.y;
  ivec2 d=ivec2(stroke,0);
  if(restoreId!=0 && keyAt(ghosts,p)==restoreId){
    bool contour=keyAt(ghosts,p+d)!=restoreId || keyAt(ghosts,p-d)!=restoreId ||
      keyAt(ghosts,p+d.yx)!=restoreId || keyAt(ghosts,p-d.yx)!=restoreId;
    gl_FragColor=vec4(.50,.93,.74,contour?.94:.21);return;
  }
  if(key==0)discard;
  vec4 style=texelFetch(styles,ivec2(key%128,key/128),0);
  float line=lines?sampleValue.b:0.;
  vec3 ink=style.a>.06?style.rgb:vec3(.23,.78,.83);
  if(style.a>.1 && (keyAt(ids,p+d)!=key || keyAt(ids,p-d)!=key ||
       keyAt(ids,p+d.yx)!=key || keyAt(ids,p-d.yx)!=key))line=1.;
  gl_FragColor=vec4(mix(style.rgb,ink,line),max(style.a*1.8,.94*line));
}`;

export class SurfaceShell extends Shell {
  constructor(renderer,camera,space,meshes){
    super(renderer,camera);
    this.cut=new SurfaceCut(space.frame);this.ghosts=copyTarget();
    this.idMaterial=new T.ShaderMaterial({vertexShader:vertex,fragmentShader:fragment,
      side:T.DoubleSide,blending:T.NoBlending,clipping:true,
      uniforms:{...this.cut.uniforms,passKind:{value:0}}});
    this.pairs=[];
    for(const source of meshes){
      if(source.userData.volume)continue;
      source.traverse(o=>this.cut.bind(o.material));
      const proxy=new T.Mesh(source.geometry,this.idMaterial);
      proxy.matrixAutoUpdate=false;proxy.matrix.copy(source.matrixWorld);
      this.scene.add(proxy);this.pairs.push({source,proxy});
    }
    const m=this.quad.material;
    m.uniforms.ghosts={value:this.ghosts.texture};m.uniforms.restoreId={value:0};
    m.uniforms.lines={value:true};m.fragmentShader=overlay;
  }
  setState(s,planes){
    this.state=s;this.cells=this.cut.update(s);
    this.cellsByPath=new Map(this.cells.map((c,i)=>[c.path,i+1]));
    this.idMaterial.clippingPlanes=planes;
    for(const {source,proxy} of this.pairs)proxy.visible=source.visible;
    this.hasHidden=this.cells.some(c=>c.hidden && !c.omitted);
    this.quad.material.uniforms.lines.value=s.lattice;
    this.setRestore(null);this.hover=null;this.preview.clear();this.restyle();this.invalidate();
  }
  setRestore(path){this.quad.material.uniforms.restoreId.value=this.cellsByPath?.get(path)||0;}
  invalidate(){super.invalidate();this.map=null;}
  ensure(){
    const r=this.renderer,c=r.domElement;
    const changed=this.dirty || this.ids.width!==c.width || this.ids.height!==c.height;
    if(!changed)return;
    super.ensure();
    if(!this.hasHidden)return;
    this.ghosts.setSize(c.width,c.height);
    const old=r.getRenderTarget(),color=r.getClearColor(new T.Color()),alpha=r.getClearAlpha();
    this.idMaterial.uniforms.passKind.value=1;
    r.setRenderTarget(this.ghosts);r.setClearColor(0,0);r.clear();r.render(this.scene,this.camera);
    r.setRenderTarget(old);r.setClearColor(color,alpha);this.idMaterial.uniforms.passKind.value=0;
  }
  // A snapshot is only needed for frame selection or searching the empty background.
  screenMap(){
    this.ensure();if(this.map)return this.map;
    const w=this.ids.width,h=this.ids.height,visible=new Uint8Array(w*h*4);
    this.renderer.readRenderTargetPixels(this.ids,0,0,w,h,visible);
    const ghost=this.hasHidden?new Uint8Array(w*h*4):null;
    if(ghost)this.renderer.readRenderTargetPixels(this.ghosts,0,0,w,h,ghost);
    const extents=new Map(),tiles=new Map(),tileSide=32;
    for(let y=0;y<h;y++)for(let x=0,k=y*w*4;x<w;x++,k+=4){
      const id=visible[k]+visible[k+1]*256;
      if(id){
        const e=extents.get(id);
        if(!e)extents.set(id,[x,y,x,y]);
        else{e[0]=Math.min(e[0],x);e[2]=Math.max(e[2],x);e[3]=y;}
      }
      if(ghost && (ghost[k] || ghost[k+1])){
        const tx=x-x%tileSide,ty=y-y%tileSide,key=ty*w+tx;
        if(!tiles.has(key))tiles.set(key,[tx,ty]);
      }
    }
    this.map={w,h,visible,ghost,extents,tiles:[...tiles.values()],tileSide};return this.map;
  }
  inFrame(start,end){
    const {w,h,visible,extents}=this.screenMap(),a=this.pixel(...start),b=this.pixel(...end);
    const x0=Math.max(0,Math.min(a[0],b[0])),x1=Math.min(w-1,Math.max(a[0],b[0]));
    const y0=Math.max(0,Math.min(a[1],b[1])),y1=Math.min(h-1,Math.max(a[1],b[1]));
    const found=new Set();
    if(end[0]>=start[0]){
      for(const [id,[l,b,r,t]] of extents)if(l>=x0 && r<=x1 && b>=y0 && t<=y1)found.add(id);
    }else{
      for(let y=y0;y<=y1;y++)for(let x=x0,k=(y*w+x0)*4;x<=x1;x++,k+=4){
        const id=visible[k]+256*visible[k+1];if(id)found.add(id);
      }
    }
    return [...found].map(id=>this.cells[id-1].path);
  }
  nearestHidden(clientX,clientY){
    if(!this.hasHidden)return null;
    const {w,h,ghost,tiles,tileSide}=this.screenMap(),[x,y]=this.pixel(clientX,clientY);
    let best=Infinity,id=0;
    const ranked=tiles.map(([tx,ty])=>{
      const dx=Math.max(tx-x,x-tx-tileSide+1,0),dy=Math.max(ty-y,y-ty-tileSide+1,0);
      return {tx,ty,lower:dx*dx+dy*dy};
    }).sort((a,b)=>a.lower-b.lower);
    for(const {tx,ty,lower} of ranked){
      if(lower>best)break;
      for(let j=ty;j<Math.min(h,ty+tileSide);j++)for(let i=tx;i<Math.min(w,tx+tileSide);i++){
        const k=(j*w+i)*4;
        const candidate=ghost[k]+256*ghost[k+1];if(!candidate)continue;
        const d=(x-i)**2+(y-j)**2;
        if(d<best){best=d;id=candidate;}
      }
      if(best===0)break;
    }
    return id?this.cells[id-1]:null;
  }
}
