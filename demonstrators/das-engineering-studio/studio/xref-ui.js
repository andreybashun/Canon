// Only read pinned artifacts. No remote resolution or model execution.
export async function readPackage(manifest){
  const records=await Promise.all(Object.entries(manifest).map(async ([name,ref])=>{
    const res=await fetch("./data/xref/"+name+".json",{cache:"no-store"});
    if(!res.ok)throw Error(name+" HTTP "+res.status);
    const bytes=await res.arrayBuffer();
    const digest=await crypto.subtle.digest("SHA-256",bytes);
    const hash=Array.from(new Uint8Array(digest),x=>x.toString(16).padStart(2,"0")).join("");
    if(hash!==ref.sha256)throw Error("Не совпадает SHA-256 "+name);
    return [name,JSON.parse(new TextDecoder("utf-8",{fatal:true}).decode(bytes))];
  }));
  return Object.fromEntries(records);
}

export const $=id=>document.getElementById(id);
export function element(tag,label,cls){
  const el=document.createElement(tag);
  if(label!=null)el.textContent=label;
  if(cls)el.className=cls;
  return el;
}
export const paragraph=text=>element("p",text);
export function button(id,label,action){
  const b=element("button",label);
  b.type="button";b.id=id;b.onclick=action;
  return b;
}
export function choices(id,labels,selected,action){
  const bar=element("div",null,"x-options");
  labels.forEach((label,i)=>{
    const b=button(id+i,label,()=>action(i));
    b.setAttribute("aria-pressed",String(i===selected));
    bar.append(b);
  });
  return bar;
}
export function fields(entries){
  const dl=element("dl",null,"facts");
  for(const [label,value] of Object.entries(entries))
    dl.append(element("dt",label),element("dd",String(value??"UNKNOWN")));
  return dl;
}
export function card(label,...content){
  const box=element("div",null,"x-card");
  box.append(element("h3",label),...content);
  return box;
}
export function details(label,...content){
  const el=element("details");
  el.append(element("summary",label),...content);
  return el;
}
// Only expand a caller-selected field or time slice, never the entire archive.
export function source(ref,path,value){
  const label=ref.path.split("/").at(-1)+" #"+path;
  const el=details(label,element("p",ref.repo+" @ "+ref.ref+"\n"+ref.path+"\nblob "+ref.sha,"x-origin"));
  el.className="x-source";
  if(value!==undefined)el.append(element("pre",JSON.stringify(value,null,2)));
  return el;
}
