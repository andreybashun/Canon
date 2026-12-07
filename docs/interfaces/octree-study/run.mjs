// DER-REFINE-HASH-01 — research control, not an airworthiness or geometry proof.
// Node wrapper; exact experiment also run in available JS environment.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const inputPath=process.argv[2];
if(!inputPath)throw Error('node run.mjs path/to/grid_crm_dpw4_MB-structured.su2');
const data=readFileSync(inputPath);
const blob=createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
if(blob!=='26fe7047477f0a7d2dff7d631d8574dda64e10f6')throw Error('wrong source Git blob: '+blob+'; use the exact original bytes, not converted CRLF');
function experiment(content,hash){
const lines=content.split(/\r?\n/);const np=lines.findIndex(x=>x.startsWith("NPOIN")), count=Number(lines[np].split("=")[1]);const raw=lines.slice(np+1,np+1+count).map(x=>x.trim().split(/\s+/).map(Number));if(raw.some((p,i)=>p[3]!==i))throw Error("point numbering");const pts=raw.map(p=>[p[0]-2.374992022324311,p[2]-5,-p[1]]);const quads=[],fuse=[];for(let i=0;i<lines.length;i++)if(lines[i].startsWith("MARKER_TAG")){const tag=lines[i].split("=")[1].trim(),k=Number(lines[i+1].split("=")[1]);if(["HTP","Wing","fuselage"].includes(tag)){for(const line of lines.slice(i+2,i+2+k)){let a=line.trim().split(/\s+/).map(Number);if(a[0]!==9||a.length!==5)throw Error("nonquad");const v=a.slice(1).map(i=>pts[i]);quads.push(v);if(tag==="fuselage")fuse.push(v)}}}
const sub=(a,b)=>a.map((x,i)=>x-b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],mid=(a,b)=>a.map((x,i)=>(x+b[i])/2);
const tris=quads.flatMap(([a,b,c,d])=>[[a,b,c],[a,c,d]]),alt=quads.flatMap(([a,b,c,d])=>[[a,b,d],[b,c,d]]);
function split(t){let [a,b,c]=t,ab=mid(a,b),bc=mid(b,c),ca=mid(c,a);return [[a,ab,ca],[ab,b,bc],[ca,bc,c],[ab,bc,ca]]}
const unitAxes=[[1,0,0],[0,1,0],[0,0,1]],eps=1e-10;
function prep(t){const e=[sub(t[1],t[0]),sub(t[2],t[1]),sub(t[0],t[2])];return [...unitAxes,cross(e[0],e[1]),...e.flatMap(v=>unitAxes.map(u=>cross(v,u)))].flatMap(v=>{let norm=Math.hypot(...v);if(norm<1e-18)return [];const u=v.map(x=>x/norm),pro=t.map(p=>dot(p,u));return [{x:u[0],y:u[1],z:u[2],r:u.reduce((s,x)=>s+Math.abs(x),0),lo:Math.min(...pro),hi:Math.max(...pro)}]})}
function hit(a,x,y,z,h){for(let k=0;k<a.length;k++){let v=a[k],p=v.x*x+v.y*y+v.z*z,r=h*v.r+eps;if(p+r<v.lo||p-r>v.hi)return false}return true}
const root={x:64,y:64,z:64,h:128,path:""};
function voxelize(T,depth,box=root){let set=new Set();for(let t of T){const a=prep(t);function rec(x,y,z,h,p){if(!hit(a,x,y,z,h))return;if(p.length===depth){set.add(p);return}let q=h/2;for(let i=0;i<8;i++)rec(x+(i&1?q:-q),y+(i&2?q:-q),z+(i&4?q:-q),q,p+i)}rec(box.x,box.y,box.z,box.h,box.path)}return set}
function describe(s){let parents=new Set();for(let p of s){for(let i=0;i<p.length;i++)parents.add(p.slice(0,i))}let header="root=-64,-64,-64;L=256;order=x+2y+4z;closed-cover;eps=1e-10;";return {surface_cells:s.size,internal_nodes:parents.size,total_nodes:1+8*parents.size,hash:hash(header+"surface\n"+[...s].sort().join("\n")),topologyHash:hash(header+"internal\n"+[...parents].sort().join("\n"))}}
function compare(a,b){let n=0;for(let x of a)if(b.has(x))n++;return {intersection:n,union:a.size+b.size-n,symmetric_difference:a.size+b.size-2*n,jaccard:n/(a.size+b.size-n),identical:a.size===b.size&&a.size===n}}
if(hash("abc")!=="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")throw Error("SHA test");
const output={quads:quads.length,triangles:tris.length,fuselage_quads:fuse.length,unit_assumption:"source numbers treated as metres for algorithm test only",transform:"(x-2.374992022324311,z-5,-y); not actual aircraft datum",levels:[]};
for(let d of [11,12]){let base=voxelize(tris,d),rev=voxelize([...tris].reverse().map(t=>[t[2],t[0],t[1]]),d),ret=voxelize(tris.flatMap(split),d),other=voxelize(alt,d),shift=voxelize(tris.map(t=>t.map(p=>[p[0]+0.0001,p[1],p[2]])),d);output.levels.push({depth:d,cell_mm:256000/2**d,base:describe(base),reorder:{...compare(base,rev),...describe(rev)},subdivision:{...compare(base,ret),...describe(ret)},alternate_diagonal:{...compare(base,other),...describe(other)},shift_0_1mm:{...compare(base,shift),...describe(shift)}})}
let ft=fuse.flatMap(([a,b,c,d])=>[[a,b,c],[a,c,d]]);let sel=ft.filter(t=>Math.hypot(...cross(sub(t[1],t[0]),sub(t[2],t[0])))>0.05).sort((a,b)=>Math.abs(a[0][0]-25)-Math.abs(b[0][0]-25))[0];let target=sel[0].map((_,i)=>(sel[0][i]+sel[1][i]+sel[2][i])/3);function locate(target,depth){let b={...root};for(let k=0;k<depth;k++){let j=(target[0]>=b.x?1:0)+(target[1]>=b.y?2:0)+(target[2]>=b.z?4:0),h=b.h/2;b={x:b.x+(j&1?h:-h),y:b.y+(j&2?h:-h),z:b.z+(j&4?h:-h),h,path:b.path+j}}return b}
const region=locate(target,13);const local=ft.filter(t=>hit(prep(t),region.x,region.y,region.z,region.h+0.002));if(!local.length)throw Error("empty local");output.local_region={path:region.path,center:[region.x,region.y,region.z],side_mm:region.h*2000,nearby_triangles:local.length,description:"synthetic ROI on actual fuselage mesh, not a measured pit"};output.local_levels=[];
for(let d of [19,20]){let base=voxelize(local,d,region),rev=voxelize([...local].reverse().map(t=>[t[2],t[0],t[1]]),d,region),ret=voxelize(local.flatMap(split),d,region),normal=cross(sub(sel[1],sel[0]),sub(sel[2],sel[0])),norm=Math.hypot(...normal);normal=normal.map(x=>x/norm);let shift=(mm)=>voxelize(local.map(t=>t.map(p=>p.map((x,i)=>x+normal[i]*mm/1000))),d,region);let s1=shift(.1),s2=shift(1);output.local_levels.push({depth:d,cell_mm:256000/2**d,base:describe(base),reorder:{...compare(base,rev),hash:describe(rev).hash,topologyHash:describe(rev).topologyHash},subdivision:{...compare(base,ret),hash:describe(ret).hash,topologyHash:describe(ret).topologyHash},shift_0_1mm:{...compare(base,s1),hash:describe(s1).hash},shift_1mm:{...compare(base,s2),hash:describe(s2).hash}})}
return output;
}
const output=experiment(data.toString('utf8'),s=>createHash('sha256').update(s,'ascii').digest('hex'));
console.log(JSON.stringify(output,null,2));
