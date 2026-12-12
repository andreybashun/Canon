import * as T from "three";
import {children,constructionOctants,digits,MAX_DEPTH} from "./space.js";

const SIDE=128, BRANCH=3, HIDDEN=1, OMIT=2;
// Reserve the full compact baseline, including both possible L settings.
// Each open branch consumes one eight-entry block, plus one slot for the root.
export function fitsDisplay(s,extra=[]) {
  const branches=new Set(["",...digits,...constructionOctants,...s.expanded,...extra]);
  for(const path of [...s.roots,...s.hidden,...extra]){
    for(let i=0;i<path.length;i++)branches.add(path.slice(0,i));
  }
  return 1+8*branches.size<=SIDE*SIDE;
}
// RG is a child-block offset for a branch, or a surface region ID for a leaf.
// B encodes visible, explicitly hidden, excluded by isolation, or branch.
export class SurfaceCut {
  constructor(frame){
    this.frame=frame;
    this.bytes=new Uint8Array(SIDE*SIDE*4);
    this.texture=new T.DataTexture(this.bytes,SIDE,SIDE);
    this.uniforms={cutOrigin:{value:new T.Vector3()},cutNodes:{value:this.texture},cutMin:{value:new T.Vector3(...frame.min)},
      cutSide:{value:frame.side},maskConstruction:{value:false}};
  }
  // Dyadic translation keeps the region interpolation local at close zoom.
  setOrigin(camera){
    this.uniforms.cutOrigin.value.copy(camera.position).round();
  }
  update(s){
    const split=new Set(s.expanded),hidden=s.hidden;
    function openPath(p){for(let i=0;i<p.length;i++)split.add(p.slice(0,i));}
    for(const p of hidden)openPath(p);
    for(const p of s.roots)openPath(p);
    const cells=[];this.leaves=new Map();let next=1;
    const visit=(path,index)=>{
      // Keep the AIR-T1 lookup and split-plane ownership. Only the eight inner
      // depth-two cells contribute area IDs to the construction display.
      if(path.length===2 && !constructionOctants.includes(path)){
        this.bytes.set([0,0,OMIT,255],index*4);
        this.leaves.set(path,{path,omitted:true});return;
      }
      const masked=hidden.some(r=>path.startsWith(r));
      const omitted=s.isolate && !s.roots.some(r=>r.startsWith(path)||path.startsWith(r));
      let code,kind;
      if(path.length<2 || (!masked && !omitted && !s.space.leaves.has(path) &&
          (path.length<s.level+1 || split.has(path)))){
        code=next;next+=8;kind=BRANCH;
        children(path).forEach((child,i)=>visit(child,code+i));
      }else{
        const cell={path,box:s.space.bounds(path),hidden:masked,omitted};
        cells.push(cell);this.leaves.set(path,cell);
        code=cells.length;kind=omitted?OMIT:masked?HIDDEN:0;
      }
      this.bytes.set([code%256,code>>8,kind,255],index*4);
    };
    visit("",0);this.usedSlots=next;this.texture.needsUpdate=true;return cells;
  }
  at(point){
    const p=point.toArray(),min=[...this.frame.min];
    let side=this.frame.side,path="";
    if(p.some((n,i)=>n<min[i] || n>min[i]+side))return null;
    while(!this.leaves.has(path)){
      side/=2;let digit=0;
      for(let i=0;i<3;i++)if(p[i]>=min[i]+side){min[i]+=side;digit|=1<<i;}
      path+=digit;
    }
    return this.leaves.get(path);
  }
  // Apply the same mask to the original shaded mesh, the wireframe, and dashed edges.
  bind(material){
    material.onBeforeCompile=shader=>{
      Object.assign(shader.uniforms,this.uniforms);
      shader.vertexShader="uniform vec3 cutOrigin; varying vec3 regionWorld;\n"+shader.vertexShader.replace("#include <project_vertex>",
        "#include <project_vertex>\nregionWorld=mat3(modelMatrix)*transformed+(modelMatrix[3].xyz-cutOrigin);");
      shader.fragmentShader=lookupGLSL+"\n"+shader.fragmentShader.replace("#include <clipping_planes_fragment>",
        "#include <clipping_planes_fragment>\nif(maskConstruction){vec3 lo,hi;if(regionAt(regionWorld,lo,hi).y!=0)discard;}");
    };
    material.needsUpdate=true;
  }
}

// AIR-T1 split-plane ownership is upper-inclusive at each split.
export const lookupGLSL=`
varying vec3 regionWorld;
uniform sampler2D cutNodes;
uniform vec3 cutMin,cutOrigin;
uniform float cutSide;
uniform bool maskConstruction;
ivec2 regionAt(vec3 world,out vec3 lo,out vec3 hi){
  lo=cutMin-cutOrigin;hi=lo+cutSide;
  if(any(lessThan(world,lo)) || any(greaterThan(world,hi)))return ivec2(0,2);
  int index=0;
  for(int d=0;d<=${MAX_DEPTH};d++){
    ivec3 item=ivec3(texelFetch(cutNodes,ivec2(index%128,index/128),0).rgb*255.+.5);
    int code=item.r+256*item.g;
    if(item.b!=3)return ivec2(code,item.b);
    vec3 mid=(lo+hi)*.5,bits=step(mid,world);
    index=code+int(dot(bits,vec3(1.,2.,4.)));
    lo=mix(lo,mid,bits);hi=mix(mid,hi,bits);
  }
  return ivec2(0,2);
}`;
