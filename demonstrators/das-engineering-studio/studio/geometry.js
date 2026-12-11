import * as T from "three";

const sectors=96;
const turn=2*Math.PI;
// Monotone Hermite interpolation through the released sections avoids overshooting the skin.
function loftRows(stations,cap) {
  const slopes=stations.slice(1).map((b,i)=>b.map((v,k)=>(v-stations[i][k])/(b[0]-stations[i][0])));
  const frame=stations.at(-1);
  const length=cap ? cap.tip_z-frame[0] : 0;
  const fair=cap?.transition==="curvature_matched";
  const last=stations.length-1;
  const span=frame[0]-stations[last-1][0];
  // Each meridian meets the first frame with the same tangent from both sides.
  const join=cap ? [1,(Math.sqrt(cap.radius_x*length)-frame[1])/length,
    (Math.sqrt(cap.radius_y*length)-frame[2])/length,0] : null;
  function tangent(i,k){
    if(fair && i===last-1 && k===3)return 3*slopes[last-1][3];
    if(fair && i===last)return k===3?0:2*slopes[last-1][k]-tangent(last-1,k);
    if(join && i===stations.length-1)return join[k];
    const a=slopes[Math.max(0,i-1)][k], b=slopes[Math.min(slopes.length-1,i)][k];
    return a*b>0 ? 2*a*b/(a+b) : 0;
  }
  const rows=[];
  for(let i=0;i<stations.length-1;i++){
    const a=stations[i],b=stations[i+1],dz=b[0]-a[0];
    const steps=Math.max(fair && i>=last-3?32:cap && i===last-1?16:4,Math.ceil(dz/.4));
    for(let j=0;j<steps;j++){
      const t=j/steps,u=1-t;
      rows.push(a.map((v,k)=>k===0?v+t*dz:
        u*u*((1+2*t)*v+t*dz*tangent(i,k))+t*t*((3-2*t)*b[k]-u*dz*tangent(i+1,k))));
    }
  }
  rows.push(frame);
  if(cap){
    // The last station interval is quadratic in each half-width. Continue its
    // first two derivatives through the frame. At the pole keep the specified radius.
    function amplitude(k,t){
      if(!fair)return frame[k]+join[k]*length*t;
      const slope=tangent(last,k), curvature=(slope-tangent(last-1,k))/span;
      const linear=slope*length, quadratic=(curvature*length*length+frame[k])/2;
      const pole=Math.sqrt((k===1?cap.radius_x:cap.radius_y)*length);
      const cubic=pole-frame[k]-linear-quadratic;
      return frame[k]+t*(linear+t*(quadratic+t*cubic));
    }
    // z = z_frame + length*sin(a). The cos(a) factor closes the shell
    // with a vertical profile tangent and the specified radius at the pole.
    for(let i=1;i<32;i++){
      const a=i*Math.PI/64, t=Math.sin(a), scale=Math.cos(a);
      rows.push([frame[0]+length*t,amplitude(1,t)*scale,amplitude(2,t)*scale,frame[3]]);
    }
    rows.push([cap.tip_z,0,0,frame[3]]);
  }
  return rows;
}
function makeLoft(part) {
  const vertices=[], faces=[], n=sectors, rows=loftRows(part.stations,part.nose_cap);
  const rings=part.nose_cap?rows.slice(0,-1):rows;
  for (const [z,rx,ry,y] of rings) {
    for (let i=0;i<n;i++) {
      const a=i*2*Math.PI/n;
      vertices.push(part.cx+rx*Math.cos(a), y+ry*Math.sin(a), z);
    }
  }
  for (let j=0;j<rings.length-1;j++) {
    for (let i=0;i<n;i++) {
      const a=j*n+i,b=j*n+(i+1)%n;
      faces.push(a,b,a+n,b,b+n,a+n);
    }
  }
  const end=(rings.length-1)*n;
  for (let i=1;i<n-1;i++)faces.push(0,i+1,i);
  if(part.nose_cap){
    const pole=vertices.length/3;
    const [z,,,y]=rows.at(-1);vertices.push(part.cx,y,z);
    for(let i=0;i<n;i++)faces.push(end+i,end+(i+1)%n,pole);
  }else{
    for(let i=1;i<n-1;i++)faces.push(end,end+i,end+i+1);
  }
  const geo=new T.BufferGeometry();
  geo.setAttribute("position",new T.Float32BufferAttribute(vertices,3));
  geo.setIndex(faces); geo.computeVertexNormals();
  geo.userData.rows=rows;
  return geo;
}

// Clip a footprint in (azimuth, z) to each host triangle. Barycentric interpolation
// places its vertices and normals on that exact rendered triangle, including at a seam.
function glazingSkin(part,host) {
  const rows=host.userData.rows, [x,y,z]=part.c,[sx,sy,sz]=part.s;
  const j=rows.findIndex(r=>r[0]>=z);
  const a=rows[Math.max(0,j-1)], b=rows[j], t=a===b?0:(z-a[0])/(b[0]-a[0]);
  const [,rx,ry,cy]=a.map((v,i)=>T.MathUtils.lerp(v,b[i],t));
  const angle=Math.atan2((y-cy)/ry,x/rx);
  const sn=Math.sin(angle),cs=Math.cos(angle);
  const width=Math.hypot(sx*sn,sy*cs)/Math.hypot(rx*sn,ry*cs);
  const outline=Array.from({length:64},(_,i)=>new T.Vector2(angle+width*Math.cos(turn*i/64),z+sz*Math.sin(turn*i/64)));
  const positions=[],normals=[], step=turn/sectors;
  function clip(poly,a,b){
    const side=p=>(b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x);
    const out=[];
    for(let i=0;i<poly.length;i++){
      const p=poly[i],q=poly[(i+1)%poly.length],dp=side(p),dq=side(q);
      if(dp>=0)out.push(p);
      if((dp<0)!==(dq<0))out.push(p.clone().lerp(q,dp/(dp-dq)));
    }
    return out;
  }
  function patch(tri,ids){
    let poly=outline;
    for(let k=0;k<3 && poly.length;k++)poly=clip(poly,tri[k],tri[(k+1)%3]);
    if(poly.length<3)return;
    const [a,b,c]=tri,area=(b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
    for(let i=1;i<poly.length-1;i++)for(const p of [poly[0],poly[i],poly[i+1]]){
      const v=((p.x-a.x)*(c.y-a.y)-(p.y-a.y)*(c.x-a.x))/area;
      const w=((b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x))/area;
      for(const [attr,target] of [["position",positions],["normal",normals]]){
        const values=host.getAttribute(attr), result=new T.Vector3();
        for(const [k,weight] of [1-v-w,v,w].entries())result.addScaledVector(new T.Vector3().fromBufferAttribute(values,ids[k]),weight);
        target.push(...result.toArray());
      }
    }
  }
  for(let row=0;row<rows.length-1;row++){
    const lo=rows[row][0],hi=rows[row+1][0];if(hi<z-sz || lo>z+sz)continue;
    for(let s=Math.floor((angle-width)/step);s<=Math.floor((angle+width)/step);s++){
      const p=new T.Vector2(s*step,lo),q=new T.Vector2((s+1)*step,lo);
      const r=new T.Vector2(p.x,hi),u=new T.Vector2(q.x,hi);
      const l=row*sectors+T.MathUtils.euclideanModulo(s,sectors), h=row*sectors+T.MathUtils.euclideanModulo(s+1,sectors);
      patch([p,q,r],[l,h,l+sectors]);patch([q,u,r],[h,h+sectors,l+sectors]);
    }
  }
  const geo=new T.BufferGeometry();
  geo.setAttribute("position",new T.Float32BufferAttribute(positions,3));
  geo.setAttribute("normal",new T.Float32BufferAttribute(normals,3));
  return geo;
}
function makePrism(points) {
  const n=points.length/2, vertices=[];
  const face=points.slice(0,n).map(p=>new T.Vector3(...p));
  const normal=face[1].clone().sub(face[0]).cross(face[2].clone().sub(face[0]));
  const axis=normal.toArray().map(Math.abs);
  const omit=axis.indexOf(Math.max(...axis));
  const flat=face.map(v=>new T.Vector2(...v.toArray().filter((_,i)=>i!==omit)));
  const tri=(a,b,c)=>vertices.push(...points[a],...points[b],...points[c]);
  for (const [a,b,c] of T.ShapeUtils.triangulateShape(flat,[])) {
    tri(a,b,c); tri(a+n,c+n,b+n);
  }
  for (let i=0;i<n;i++) {const j=(i+1)%n;tri(i,j,i+n);tri(j,j+n,i+n);}
  const geo=new T.BufferGeometry();
  geo.setAttribute("position",new T.Float32BufferAttribute(vertices,3));
  geo.computeVertexNormals(); return geo;
}
// Draw station rings and generatrices instead of the triangulation diagonals.
function framework(part, geo) {
  const points=[];
  function strip(curve) {
    for(let i=1;i<curve.length;i++) points.push(...curve[i-1],...curve[i]);
  }
  function ring(fn,steps=32) {strip(Array.from({length:steps+1},(_,i)=>fn(i*2*Math.PI/steps)));}
  if(part.kind==="loft"){
    const point=([z,rx,ry,y],a)=>[part.cx+rx*Math.cos(a),y+ry*Math.sin(a),z];
    for(const station of part.stations)ring(a=>point(station,a),sectors);
    for(let i=0;i<12;i++) strip(geo.userData.rows.map(s=>point(s,i*Math.PI/6)));
  }else if(part.kind==="ellipsoid"){
    ring(a=>[Math.cos(a),Math.sin(a),0]);ring(a=>[Math.cos(a),0,Math.sin(a)]);
    ring(a=>[0,Math.cos(a),Math.sin(a)]);
  }else{
    return new T.EdgesGeometry(geo,12);
  }
  const result=new T.BufferGeometry();
  result.setAttribute("position",new T.Float32BufferAttribute(points,3));return result;
}
export function makePart(part,glazingHost) {
  let geo;
  if(glazingHost)geo=glazingSkin(part,glazingHost);
  else switch (part.kind) {
    case "loft": geo=makeLoft(part); break;
    case "prism": geo=makePrism(part.points); break;
    case "ellipsoid": geo=new T.SphereGeometry(1,32,20); break;
    case "box": geo=new T.BoxGeometry(...part.s); break;
    case "volume": geo=new T.BoxGeometry(...part.max.map((v,i)=>v-part.min[i])); break;
    default: throw Error("Неизвестная форма "+part.kind);
  }
  const volume=part.kind==="volume";
  const mat=new T.MeshStandardMaterial({color:part.color,roughness:.65,metalness:.12,
    side:T.DoubleSide,transparent:volume,opacity:volume?.035:1,depthWrite:!volume});
  const mesh=new T.Mesh(geo,mat);
  if (part.c && !glazingHost) mesh.position.fromArray(part.c);
  if (part.kind==="ellipsoid" && !glazingHost) mesh.scale.fromArray(part.s);
  if (part.rz) mesh.rotation.z=part.rz;
  if (volume) mesh.position.fromArray(part.max.map((v,i)=>(v+part.min[i])/2));
  if (volume) {
    const line=new T.LineSegments(new T.EdgesGeometry(geo,25),
      new T.LineBasicMaterial({color:volume?"#529294":"#526c7b",transparent:true,opacity:volume?.34:.42}));
    mesh.add(line);
  }
  if(!volume){
    const edges=glazingHost ? new T.EdgesGeometry(geo,180) : framework(part,geo);
    const frame=new T.LineSegments(edges,new T.LineBasicMaterial({color:"#bee1e9",depthWrite:false}));
    frame.userData.framework=true;frame.renderOrder=1;mesh.add(frame);
    const hidden=new T.LineSegments(edges,new T.LineDashedMaterial({color:"#88bbca",dashSize:.14,gapSize:.10,
      depthFunc:T.GreaterDepth,transparent:true,opacity:.8,depthWrite:false}));
    hidden.computeLineDistances();hidden.userData.hiddenEdges=true;hidden.renderOrder=2;mesh.add(hidden);
    // Fill depth first so the same surface occludes rear edges in each mode.
    mesh.renderOrder=-2;mat.polygonOffset=true;mat.polygonOffsetFactor=1;mat.polygonOffsetUnits=1;
    if(glazingHost){
      mesh.userData.flush=true;mesh.renderOrder=-1;mat.polygonOffsetFactor=-1;
      mat.depthWrite=false;
    }
  }
  mesh.userData.volume=volume; mesh.userData.color=part.color;
  return mesh;
}
