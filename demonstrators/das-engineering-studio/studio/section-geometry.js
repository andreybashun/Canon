import * as T from "three";

// The drawing and its inverse share one orthonormal frame in AIR-F1 metres.
const EPS=1e-10;
const mean=points=>points.reduce((sum,p)=>sum.add(p),new T.Vector3()).divideScalar(points.length);
function crossEdge(a,b,da,db,out){
  if(Math.abs(da)<=EPS)out.push(a);
  if((da>EPS && db< -EPS) || (da< -EPS && db>EPS))out.push(a.clone().lerp(b,da/(da-db)));
}

export class SectionFrame {
  constructor(origin,right,up){
    this.origin=origin.clone();
    this.u=right.clone().normalize();
    this.normal=new T.Vector3().crossVectors(this.u,up).normalize();
    if(!this.normal.lengthSq())throw Error("Не определена ориентация сечения");
    this.v=new T.Vector3().crossVectors(this.normal,this.u);
  }
  project(point){
    const d=point.clone().sub(this.origin);
    return [d.dot(this.u),d.dot(this.v)];
  }
  point(x,y){
    return this.origin.clone().addScaledVector(this.u,x).addScaledVector(this.v,y);
  }
  distance(p){return this.normal.dot(p)-this.normal.dot(this.origin);}
  polygon({min,max}){
    const corners=[],distances=[],points=[];
    for(let i=0;i<8;i++){
      const p=new T.Vector3(i&1?max[0]:min[0],i&2?max[1]:min[1],i&4?max[2]:min[2]);
      corners.push(p);distances.push(this.distance(p));
      if(Math.abs(distances[i])<=EPS)points.push(p);
    }
    for(let i=0;i<8;i++)for(const bit of [1,2,4]){
      if((i&bit) || Math.abs(distances[i])<=EPS)continue;
      crossEdge(corners[i],corners[i+bit],distances[i],distances[i+bit],points);
    }
    if(points.length<3)return null;
    // A plane coincident with a shared face belongs to the upper child.
    const middle=mean(points);
    if(middle.toArray().some((x,i)=>x>=max[i]))return null;
    const [x,y]=this.project(middle);
    const angle=([a,b])=>Math.atan2(b-y,a-x);
    return points.map(p=>this.project(p)).sort((a,b)=>angle(a)-angle(b));
  }
  // Intersect the released triangle mesh once for each plane, independently of refine.
  segments(mesh){
    const geo=mesh.geometry,pos=geo.attributes.position,index=geo.index;
    const vertices=[],distances=[],segments=[];
    for(let i=0;i<pos.count;i++){
      const p=new T.Vector3().fromBufferAttribute(pos,i).applyMatrix4(mesh.matrixWorld);
      vertices.push(p);distances.push(this.distance(p));
    }
    for(let k=0;k<(index?.count??pos.count);k+=3){
      const i=index?index.getX(k):k,j=index?index.getX(k+1):k+1,l=index?index.getX(k+2):k+2;
      const a=distances[i],b=distances[j],c=distances[l];
      if(Math.min(a,b,c)>EPS || Math.max(a,b,c)< -EPS)continue;
      const hits=[];
      crossEdge(vertices[i],vertices[j],a,b,hits);
      crossEdge(vertices[j],vertices[l],b,c,hits);
      crossEdge(vertices[l],vertices[i],c,a,hits);
      // Skip coplanar triangles. Adjacent non-coplanar faces provide the rim.
      if(hits.length===2)segments.push(hits.map(p=>this.project(p)));
    }
    return segments;
  }
}

// Fallback for tree selection or when the click landed on a raster boundary.
// Clip each candidate face, so a point outside the chosen cell is never used.
function clip(poly,k,value,sign){
  const out=[];
  for(let i=0;i<poly.length;i++){
    const a=poly[i],b=poly[(i+1)%poly.length];
    crossEdge(a,b,sign*(a.getComponent(k)-value),sign*(b.getComponent(k)-value),out);
    if(sign*(a.getComponent(k)-value)>EPS)out.push(a);
  }
  return out;
}
export function surfaceContact(view,path,hit){
  const {min,max}=view.space.bounds(path),box=new T.Box3(new T.Vector3(...min),new T.Vector3(...max));
  const middle=box.getCenter(new T.Vector3()),tri=new T.Triangle();
  const includes=p=>p.toArray().every((v,i)=>v>=min[i] && v<max[i]);
  const visible=p=>{
    const cell=view.surfaceShell.cut.at(p);
    return cell && !cell.hidden && !cell.omitted && (!view.clip || view.clip.distanceToPoint(p)>=-EPS);
  };
  if(hit?.object.visible && !hit.object.userData.cap && includes(hit.point) && visible(hit.point)){
    const normal=hit.face.normal.clone().applyNormalMatrix(new T.Matrix3().getNormalMatrix(hit.object.matrixWorld));
    if(normal.lengthSq())return {point:hit.point,normal,entity:hit.object.userData.entity.id};
  }
  let nearest=Infinity,contact=null;
  for(const mesh of view.meshes){
    if(!mesh.visible || mesh.userData.volume || !box.intersectsBox(new T.Box3().setFromObject(mesh)))continue;
    const {index,attributes:{position}}=mesh.geometry;
    for(let i=0;i<(index?.count??position.count);i+=3){
      tri.setFromAttributeAndIndices(position,index?index.getX(i):i,index?index.getX(i+1):i+1,index?index.getX(i+2):i+2);
      for(const p of [tri.a,tri.b,tri.c])p.applyMatrix4(mesh.matrixWorld);
      if(!box.intersectsTriangle(tri))continue;
      let poly=[tri.a,tri.b,tri.c];
      for(let k=0;k<3 && poly.length;k++)poly=clip(clip(poly,k,min[k],1),k,max[k],-1);
      if(!poly.length)continue;
      const point=mean(poly),dist=middle.distanceToSquared(point);
      if(dist>=nearest || !includes(point) || !visible(point))continue;
      const normal=tri.getNormal(new T.Vector3());
      if(!normal.lengthSq())continue;
      nearest=dist;contact={point,normal,entity:mesh.userData.entity.id};
    }
  }
  return contact;
}
export function normalFrame(contact,camera){
  const {point,normal}=contact,up=normal.clone();
  if(up.dot(camera.position.clone().sub(point))<0)up.negate();
  // A surface normal alone does not fix the rotation of the cutting plane.
  const right=new T.Vector3(1,0,0).applyQuaternion(camera.quaternion).projectOnPlane(up);
  if(right.lengthSq()<1e-8)right.set(0,1,0).applyQuaternion(camera.quaternion).projectOnPlane(up);
  return new SectionFrame(point,right,up);
}
