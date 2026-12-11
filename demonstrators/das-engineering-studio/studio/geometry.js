import * as T from "three";

function makeLoft(part) {
  const vertices=[], faces=[], n=40;
  for (const [z,rx,ry,y] of part.stations) {
    for (let i=0;i<n;i++) {
      const a=i*2*Math.PI/n;
      vertices.push(part.cx+rx*Math.cos(a), y+ry*Math.sin(a), z);
    }
  }
  for (let j=0;j<part.stations.length-1;j++) {
    for (let i=0;i<n;i++) {
      const a=j*n+i,b=j*n+(i+1)%n;
      faces.push(a,b,a+n,b,b+n,a+n);
    }
  }
  const end=(part.stations.length-1)*n;
  for (let i=1;i<n-1;i++) faces.push(0,i+1,i,end,end+i,end+i+1);
  const geo=new T.BufferGeometry();
  geo.setAttribute("position",new T.Float32BufferAttribute(vertices,3));
  geo.setIndex(faces); geo.computeVertexNormals();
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
    for(const station of part.stations)ring(a=>point(station,a),40);
    for(let i=0;i<10;i++) strip(part.stations.map(s=>point(s,i*Math.PI/5)));
  }else if(part.kind==="ellipsoid"){
    ring(a=>[Math.cos(a),Math.sin(a),0]);ring(a=>[Math.cos(a),0,Math.sin(a)]);
    ring(a=>[0,Math.cos(a),Math.sin(a)]);
  }else{
    return new T.EdgesGeometry(geo,12);
  }
  const result=new T.BufferGeometry();
  result.setAttribute("position",new T.Float32BufferAttribute(points,3));return result;
}
export function makePart(part) {
  let geo;
  switch (part.kind) {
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
  if (part.c) mesh.position.fromArray(part.c);
  if (part.kind==="ellipsoid") mesh.scale.fromArray(part.s);
  if (part.rz) mesh.rotation.z=part.rz;
  if (volume) mesh.position.fromArray(part.max.map((v,i)=>(v+part.min[i])/2));
  if (volume) {
    const line=new T.LineSegments(new T.EdgesGeometry(geo,25),
      new T.LineBasicMaterial({color:volume?"#529294":"#526c7b",transparent:true,opacity:volume?.34:.42}));
    mesh.add(line);
  }
  if(!volume){
    const edges=framework(part,geo);
    const frame=new T.LineSegments(edges,new T.LineBasicMaterial({color:"#bee1e9",depthWrite:false}));
    frame.userData.framework=true;frame.renderOrder=1;mesh.add(frame);
    const hidden=new T.LineSegments(edges,new T.LineDashedMaterial({color:"#88bbca",dashSize:.14,gapSize:.10,
      depthFunc:T.GreaterDepth,transparent:true,opacity:.8,depthWrite:false}));
    hidden.computeLineDistances();hidden.userData.hiddenEdges=true;hidden.renderOrder=2;mesh.add(hidden);
    // Fill depth first so the same surface occludes rear edges in each mode.
    mesh.renderOrder=-2;mat.polygonOffset=true;mat.polygonOffsetFactor=1;mat.polygonOffsetUnits=1;
  }
  mesh.userData.volume=volume; mesh.userData.color=part.color;
  return mesh;
}
