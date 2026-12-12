// Paths are octant strings; the empty path names the fixed root.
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
    let p="";
    while (!this.leaves.has(p)) {
      const mid=center(this.bounds(p));
      p += point.reduce((code,v,i)=>code + (v>=mid[i] ? 1<<i : 0),0);
    }
    return p;
  }
  split(front) {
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
      // Disjoint dyadic addresses have exact binary volume fractions.
      const coverage=descendants.reduce((v,p)=>v+8**(path.length-p.length),0);
      if(coverage===1)return selection.filter(p=>!p.startsWith(path));
      return this.normalize([...selection,path]);
    }
    const remaining = selection.filter(p=>p!==parent);
    for (let depth=parent.length; depth<path.length; depth++) {
      remaining.push(...children(path.slice(0,depth)).filter(p=>!path.startsWith(p)));
    }
    return this.normalize(remaining);
  }
  region(paths) {
    const roots=this.normalize(paths), boxes=roots.map(p=>this.bounds(p));
    const front=[], belt=[];
    for (const p of this.leaves) {
      if (roots.some(r=>p.startsWith(r))) front.push(p);
      else if (boxes.some(b=>overlaps(b,this.bounds(p)))) belt.push(p);
    }
    return {roots,front,belt};
  }
  prepare(paths) {
    const {roots,front}=this.region(paths);
    const blocked=!front.length || front.some(p=>p.length>=12) || this.nodes.size+front.length*8>4097;
    return {roots,front,version:this.version,blocked};
  }
  refine(plan) {
    const current=this.prepare(plan.roots);
    if (plan.version!==this.version || current.blocked ||
        JSON.stringify(current.front)!==JSON.stringify(plan.front)) throw Error("Требуется новый предпросмотр");
    this.split(current.front);
    this.version++;
  }
}
