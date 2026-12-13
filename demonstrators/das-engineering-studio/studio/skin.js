import * as T from "three";
import {SectionFrame} from "./section-geometry.js";

// G7 display references only. No material property is inferred from a role.
// Index 0 is the exterior part on each of these released entities.
export const skinParts=new Map([
  ["FUS-01","loft"],["WING-L","prism"],["WING-R","prism"],
  ["STAB-L","prism"],["STAB-R","prism"],["FIN-01","prism"],
  ["NAC-L","loft"],["NAC-R","loft"],["PYL-L","prism"],["PYL-R","prism"],
  ["PANEL-R","box"]
]);
export const thickness=.002, cutColor="#c18b4c";
const cache=new WeakMap();
const vector=p=>new T.Vector3(...p);
const normal=(a,b,c)=>new T.Triangle(a,b,c).getNormal(new T.Vector3());
const EPS=1e-10;

export function axisFrame(axis,offset){
  const i="xyz".indexOf(axis);
  const vec=k=>new T.Vector3().setComponent(k,1);
  return new SectionFrame(vec(i).multiplyScalar(offset),vec(i===0?1:0),vec(i===2?1:2));
}

// Solve n·delta = -h on the distinct adjacent planar faces. At a sharp
// corner the join is a miter, not a second coating on the other side.
function miter(normals){
  const basis=[],delta=new T.Vector3();
  for(const n of normals){
    const v=n.clone();
    for(const unit of basis)v.addScaledVector(unit,-v.dot(unit));
    if(v.lengthSq()<1e-8)continue;
    v.normalize();delta.addScaledVector(v,(-thickness-n.dot(delta))/n.dot(v));
    basis.push(v);
    if(basis.length===3)break;
  }
  return delta;
}

function prepare(mesh,part){
  const {index,attributes:{position}}=mesh.geometry;
  const outer=[],faces=[],ids=new Map(),adjacent=[];
  function vertex(i){
    const p=new T.Vector3().fromBufferAttribute(position,i).applyMatrix4(mesh.matrixWorld);
    const key=index?i:p.toArray().join(",");
    if(!ids.has(key)){ids.set(key,outer.length);outer.push(p);adjacent.push([]);}
    return ids.get(key);
  }
  // Prism triangulation does not have a single prescribed winding. Orient
  // both polygon caps by extrusion and side quads by the signed rim area.
  let axis,winding,n;
  if(part.kind==="prism"){
    n=part.points.length/2;
    const rim=part.points.slice(0,n).map(vector);
    axis=vector(part.points[n]).sub(rim[0]);
    const area=new T.Vector3();
    rim.forEach((v,i)=>area.add(new T.Vector3().crossVectors(v,rim[(i+1)%n])));
    winding=Math.sign(area.dot(axis));
  }
  const up=new T.Vector3(0,1,0).transformDirection(mesh.matrixWorld);
  for(let k=0;k<(index?.count??position.count);k+=3){
    const indices=[0,1,2].map(i=>vertex(index?index.getX(k+i):k+i));
    const dir=normal(...indices.map(i=>outer[i]));
    if(!dir.lengthSq())continue;
    if(part.kind==="box" && dir.dot(up)<.999)continue; // SKIN-R-001, exterior +Y only
    if(part.kind==="prism"){
      if(k/3<2*(n-2)){
        if(dir.dot(axis)*(k/3%2?1:-1)<0)dir.negate();
      }else if(winding<0)dir.negate();
    }
    for(const i of indices)adjacent[i].push(dir);
    faces.push(indices.sort((a,b)=>a-b));
  }
  const inner=outer.map((p,i)=>{
    const normals=adjacent[i];
    if(part.kind!=="loft")return p.clone().add(miter(normals));
    // Loft rings share vertices. Offset down the averaged outward normal.
    // At an end ring keep the sharp join with the original planar closure.
    const wall=new T.Vector3();let end;
    for(const n of normals){
      if(Math.abs(n.z)>1-1e-12)end=n;
      else wall.add(n);
    }
    wall.normalize();
    const delta=end?miter([end,wall]):wall.multiplyScalar(-thickness);
    return p.clone().add(delta);
  });
  return {outer,inner,faces,distances:new Float64Array(outer.length*2)};
}

// Intersect only straddling face strips. A shared side always has the
// same diagonal (ordered vertex keys). No solid mesh or voxel fill.
function intersect(vertices,ds,frame,polygons){
  const points=[];
  for(let i=0;i<4;i++){
    if(Math.abs(ds[i])<=EPS)points.push(vertices[i]);
    for(let j=0;j<i;j++){
      const a=ds[i],b=ds[j];
      if((a>EPS&&b< -EPS)||(a< -EPS&&b>EPS))
        points.push(vertices[i].clone().lerp(vertices[j],a/(a-b)));
    }
  }
  if(points.length<3)return;
  const xy=points.map(p=>frame.project(p));
  let u=0,v=0;
  for(const [x,y] of xy){u+=x;v+=y;}
  u/=xy.length;v/=xy.length;
  xy.sort(([x,y],[a,b])=>Math.atan2(y-v,x-u)-Math.atan2(b-v,a-u));
  polygons.push(xy);
}
export function skinSection(mesh,frame){
  const e=mesh.userData.entity,part=e.parts[0];
  if(skinParts.get(e.id)!==part.kind || mesh.userData.partIndex!==0)return [];
  let shape=cache.get(mesh);
  if(!shape){shape=prepare(mesh,part);cache.set(mesh,shape);}
  const {outer,inner,faces,distances:d}=shape,polygons=[];
  const len=outer.length;
  for(let i=0;i<len;i++){
    d[i]=frame.distance(outer[i]);d[i+len]=frame.distance(inner[i]);
  }
  for(const [a,b,c] of faces){
    const A=a+len,B=b+len,C=c+len;
    if(Math.min(d[a],d[b],d[c],d[A],d[B],d[C])>EPS ||
       Math.max(d[a],d[b],d[c],d[A],d[B],d[C])< -EPS)continue;
    // Three local simplices of a closed strip, consumed immediately.
    intersect([outer[a],outer[b],outer[c],inner[c]],[d[a],d[b],d[c],d[C]],frame,polygons);
    intersect([outer[a],outer[b],inner[b],inner[c]],[d[a],d[b],d[B],d[C]],frame,polygons);
    intersect([outer[a],inner[a],inner[b],inner[c]],[d[a],d[A],d[B],d[C]],frame,polygons);
  }
  return polygons;
}

// Per-source, single-plane cache. A colour cap participates in the same
// visibility and picking pass. Never insert it in the G7 source list.
export class SkinCaps {
  constructor(view){
    this.view=view;this.caps=[];
    this.material=new T.MeshBasicMaterial({color:cutColor,side:T.DoubleSide,toneMapped:false});
    view.surfaceShell.cut.bind(this.material);
    const id=view.surfaceShell.idMaterial;
    this.ids=new T.ShaderMaterial({vertexShader:id.vertexShader,fragmentShader:id.fragmentShader,
      side:T.DoubleSide,uniforms:id.uniforms,blending:T.NoBlending});
  }
  update(s){
    const view=this.view;
    const key=s.section?s.section+"/"+s.offset+"/"+view.meshes.map(m=>+m.visible).join(""):"";
    if(key!==this.key){
      for(const {mesh,proxy} of this.caps){
        view.scene.remove(mesh);view.surfaceShell.scene.remove(proxy);mesh.geometry.dispose();
      }
      this.caps=[];this.key=key;
      if(key){
        const frame=axisFrame(s.section,s.offset);
        for(const source of view.meshes){
          if(!source.visible||!view.clip.intersectsBox(new T.Box3().setFromObject(source)))continue;
          const polygons=skinSection(source,frame);
          if(!polygons.length)continue;
          const points=[];
          for(const q of polygons)for(let i=1;i<q.length-1;i++)
            for(const p of [q[0],q[i],q[i+1]])points.push(...frame.point(...p).toArray());
          const geo=new T.BufferGeometry();
          geo.setAttribute("position",new T.Float32BufferAttribute(points,3));
          const mesh=new T.Mesh(geo,this.material),proxy=new T.Mesh(geo,this.ids);
          mesh.userData.entity=source.userData.entity;mesh.userData.cap=true;
          view.scene.add(mesh);view.surfaceShell.scene.add(proxy);
          this.caps.push({source,mesh,proxy});
        }
      }
    }
    for(const {source,mesh,proxy} of this.caps)mesh.visible=proxy.visible=source.visible;
  }
}
