// Paths are octant strings; the empty path names the fixed root.
export const MAX_DEPTH=20, MAX_FRONT=512;
export const digits = Array.from({length:8}, (_, i) => String(i));
// In each global octant the child towards the origin reverses all three bits.
export const constructionOctants = digits.map(d => d + String(7 - Number(d)));
export function prepareConstruction(space) {
  const missing = constructionOctants.filter(path => space.leaves.has(path));
  if (missing.length) space.refine(space.prepare(missing));
}

export const children = path => digits.map(digit => path + digit);
export const overlaps = (a,b) => a.min.every((v,i) => v <= b.max[i] && a.max[i] >= b.min[i]);
export const contains = (a,b) => a.min.every((v,i) => v <= b.min[i] && a.max[i] >= b.max[i]);
export const center = b => b.min.map((v,i) => (v+b.max[i])/2);

export class Space {
  constructor(frame, initial) {
    this.frame = frame;
    this.nodes = new Set([""]);
    this.leaves = new Set([""]);
    this.version = 1;
    for (let i=0; i<initial.uniform_depth; i++) this.split([...this.leaves]);
    while (this.locate(initial.local_seed).length < initial.local_depth) {
      this.split([this.locate(initial.local_seed)]);
    }
  }
  bounds(path) {
    const min = [...this.frame.min];
    let side = this.frame.side;
    for (const digit of path) {
      side /= 2;
      min.forEach((_,i) => { if (Number(digit) & (1<<i)) min[i] += side; });
    }
    return {min, max:min.map(v=>v+side)};
  }
  locate(point) {
    const root = this.bounds("");
    if (point.some((v,i)=>!Number.isFinite(v) || v<root.min[i] || v>root.max[i])) return null;
    const min=[...root.min];let side=this.frame.side,p="";
    while (!this.leaves.has(p)) {
      side/=2;let digit=0;
      for(let i=0;i<3;i++)if(point[i]>=min[i]+side){min[i]+=side;digit|=1<<i;}
      p+=digit;
    }
    return p;
  }
  split(front) {
    if(front.some(p=>p.length>=MAX_DEPTH || !this.leaves.has(p)))throw Error("Недопустимый фронт");
    for (const p of front) {
      this.leaves.delete(p);
      for (const child of children(p)) { this.nodes.add(child); this.leaves.add(child); }
    }
  }
  normalize(paths) {
    const result=[];
    for (const path of [...new Set(paths)].sort()) {
      if (!this.nodes.has(path)) throw Error("Неизвестный адрес");
      if (!result.length || !path.startsWith(result.at(-1))) result.push(path);
    }
    return result;
  }
  toggle(selection, path) {
    const parent = selection.find(p=>path.startsWith(p));
    if (parent === undefined) {
      const descendants=selection.filter(p=>p.startsWith(path));
      // Count depth-20 slots exactly, even when a single slot is missing from the root.
      const slots=p=>8n**BigInt(MAX_DEPTH-p.length);
      if(descendants.reduce((n,p)=>n+slots(p),0n)===slots(path))return selection.filter(p=>!p.startsWith(path));
      return this.normalize([...selection,path]);
    }
    const remaining = selection.filter(p=>p!==parent);
    for (let depth=parent.length; depth<path.length; depth++) {
      remaining.push(...children(path.slice(0,depth)).filter(p=>!path.startsWith(p)));
    }
    return this.normalize(remaining);
  }
  frontier(paths) {
    const roots=this.normalize(paths),front=[];
    let visited=0;
    const visit=p=>{
      visited++;
      if(this.leaves.has(p))front.push(p);
      else children(p).forEach(visit);
    };
    roots.forEach(visit);
    return {roots,front,visited};
  }
  neighbors(roots) {
    const core=new Set(roots),belt=[];
    let visited=0;
    // Closed boxes include face, edge and corner contacts. Never enter the core.
    const visit=(p,candidates)=>{
      visited++;
      if(core.has(p))return;
      const box=this.bounds(p),near=candidates.filter(b=>overlaps(b,box));
      if(!near.length)return;
      if(this.leaves.has(p))belt.push(p);
      else for(const child of children(p))visit(child,near);
    };
    if(roots.length)visit("",roots.map(p=>this.bounds(p)));
    return {belt,visited};
  }
  region(paths) {
    const {roots,front,visited}=this.frontier(paths);
    const neighbors=this.neighbors(roots);
    return {roots,front,belt:neighbors.belt,visited:{front:visited,neighbors:neighbors.visited}};
  }
  prepare(paths) {
    const {roots,front,visited}=this.frontier(paths);
    const blocked=!front.length || front.length>MAX_FRONT || front.some(p=>p.length>=MAX_DEPTH);
    const nested=roots.some(p=>!this.leaves.has(p));
    return {roots,front,version:this.version,blocked,nested,visited};
  }
  refine(plan) {
    const current=this.prepare(plan.roots);
    if (plan.version!==this.version || current.blocked ||
        JSON.stringify(current.front)!==JSON.stringify(plan.front)) throw Error("Требуется новый предпросмотр");
    this.split(current.front);
    this.version++;
    return {visited:current.visited,added:current.front.length*8,version:this.version};
  }
}
