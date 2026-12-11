import {Space, children, center, contains, overlaps} from "./space.js";
import {View} from "./view.js";

const $=id=>document.getElementById(id);
const roles={material:"Конструкция",interior:"Внутренняя полость",exterior:"Внешняя область",
  boundary:"Граница",mixed:"Смешанная ячейка",unknown:"Неизвестно"};
const ataNames={"06":"Зоны и размеры","24":"Электропитание","53":"Фюзеляж","54":"Гондолы",
  "55":"Оперение","56":"Остекление","57":"Крыло","71":"Силовая установка"};
function node(tag,text,cls) {
  const el=document.createElement(tag); if(text!==undefined) el.textContent=text;
  if(cls) el.className=cls; return el;
}
function option(select,value,label){select.add(new Option(label,value));}
function facts(container,rows) {
  const dl=node("dl",undefined,"facts");
  for(const [label,value] of rows){dl.append(node("dt",label),node("dd",value));}
  container.replaceChildren(dl);
}
let noticeTimer;
function notice(message) {clearTimeout(noticeTimer);$("notice").textContent=message;$("notice").hidden=false;
  noticeTimer=setTimeout(()=>$("notice").hidden=true,3500);}
async function start(){
  const response=await fetch("./data/aircraft.json");if(!response.ok) throw Error("HTTP "+response.status);
  const data=await response.json(), records=data.entities;
  const byId=new Map(records.map(e=>[e.id,e])), space=new Space(data.frame,data.initial);
  const anchors=new Map(records.map(e=>[e.id,space.locate(e.anchor)]));
  const addr=p=>data.frame.tree_id+"/"+(p||"ε");
  const state={space,selected:null,active:null,roots:[],isolate:false,tab:"objects",mode:"object",
    representation:$("representation").value,lattice:false,showBelt:true,section:"",offset:0};
  const opened=new Set([""]); let region,preview,view;
  const cache=new Map();
  const {geometry_version:version, configuration:cfg}=data;
  $("productVersion").textContent="Синтетический самолёт · "+version;
  const ata=()=>$("ata").value, role=()=>$("role").value;
  state.matches=e=>(!ata()||e.ata.includes(ata()))&&(!role()||e.role===role());
  state.contextOnly=e=>e.role==="exterior" && $("aircontext").checked && !!ata() &&
    (!role()||role()==="exterior") && !state.matches(e);
  function cell(p){
    if(cache.has(p))return cache.get(p);
    const b=space.bounds(p),hits=[],inside=[];
    for(const e of records){
      const boxes=view.support.get(e.id);
      if(boxes.some(box=>overlaps(box,b))) hits.push(e);
      if(e.parts.some((part,i)=>(part.kind==="volume" || (part.kind==="box" && !part.rz)) &&
          contains(boxes[i],b)))inside.push(e);
    }
    // Solid bounds are conservative supports. Only explicit cuboids certify containment.
    const classification=hits.length===0?"unknown":
      (hits.length===1 && inside.includes(hits[0])?hits[0].role:"mixed");
    const value={hits,classification};cache.set(p,value);return value;
  }
  state.visibleCell=p=>{
    if(!ata()&&!role())return true;
    const {hits,classification}=cell(p);
    return (!ata() || hits.some(e=>e.ata.includes(ata()))) &&
      (!role() || classification===role() || hits.some(e=>e.role===role()));
  };
  function reveal(p){for(let i=0;i<p.length;i++)opened.add(p.slice(0,i));}
  function select(path,id=null,add=false) {
    if(path===null){notice("Вне корневой области AIR-T1");return;}
    state.roots=add?space.toggle(state.roots,path):[path];
    state.active=path; state.selected=id;
    if(!state.roots.length)state.isolate=false;
    reveal(path);refresh();
  }
  function pick(hit,add){if(hit.outside){notice("Вне корневой области AIR-T1");return;}
    select(hit.path,hit.id||null,add);}
  function hover(hit,event) {
    const tip=$("tooltip");tip.hidden=!hit;
    if(!hit)return;
    const e=byId.get(hit.id);
    tip.textContent=hit.outside?"Вне AIR-T1":e?e.id+" · "+roles[e.role]+" · "+version:
      addr(hit.path)+" · "+roles[cell(hit.path).classification]+" · "+version;
    const rect=$("viewport").getBoundingClientRect();
    tip.style.left=Math.max(4,Math.min(rect.width-tip.offsetWidth-4,event.clientX-rect.left+12))+"px";
    tip.style.top=Math.max(4,Math.min(rect.height-tip.offsetHeight-4,event.clientY-rect.top+12))+"px";
  }
  view=new View($("scene"),records,space,pick,hover,local=>{
    $("viewName").textContent=local?"ЛОКАЛЬНЫЙ ВИД":"ОБЩИЙ ВИД";
    if(view && region)view.setState({...state,region});
  });
  for(const code of [...new Set(records.flatMap(e=>e.ata))].sort())option($("ata"),code,code+" · "+ataNames[code]);
  for(const [key,label] of Object.entries(roles))option($("role"),key,label);
  function makeButton(text,handler,cls){
    const b=node("button",text,cls);b.onclick=handler;return b;
  }
  function catalog(){
    const list=$("catalog");const scroll=list.scrollTop;list.replaceChildren();
    $("objectsTab").setAttribute("aria-pressed",state.tab==="objects");
    $("cellsTab").setAttribute("aria-pressed",state.tab==="cells");
    if(state.tab==="objects"){
      for(const [key,label] of Object.entries(roles)){
        const items=records.filter(e=>e.role===key&&(state.matches(e)||state.contextOnly(e)));
        if(!items.length)continue;
        list.append(node("div",label,"group"));
        for(const e of items){
          const btn=makeButton("",ev=>select(anchors.get(e.id),e.id,ev.shiftKey||ev.ctrlKey),"item");
          btn.dataset.entity=e.id;btn.classList.toggle("active",state.selected===e.id);
          const sw=node("span",undefined,"swatch");sw.style.background=e.parts[0].color;
          btn.append(sw,node("span",e.label),node("small",state.contextOnly(e)?"контекст":e.ata.join("/")));
          list.append(btn);
        }
      }
      if(!list.children.length)list.append(node("p","Нет видимых объектов","meta"));
    }else{
      function row(p){
        const el=node("div",undefined,"tree-row");el.style.paddingLeft=(p.length*9)+"px";
        el.classList.toggle("active",state.roots.includes(p));
        const leaf=space.leaves.has(p);
        const exp=makeButton(leaf?"·":opened.has(p)?"▾":"▸",()=>{opened.has(p)?opened.delete(p):opened.add(p);catalog();},"exp");
        exp.disabled=leaf;exp.setAttribute("aria-label","Развернуть или свернуть "+addr(p));
        const btn=makeButton((p||"Корень")+"  ·  "+(leaf?"лист":"узел"),ev=>select(p,null,ev.shiftKey||ev.ctrlKey));
        btn.dataset.path=p;btn.title=addr(p);
        if(!state.visibleCell(p))btn.append(node("small"," · скрыт"));
        el.append(exp,btn);list.append(el);
        if(!leaf&&opened.has(p))children(p).forEach(row);
      }row("");
    }
    list.scrollTop=scroll;
  }
  function inspect(){
    const e=byId.get(state.selected), p=state.active;
    $("inspectName").textContent=e?.label??(p===null?"Пространство самолёта":"Октант "+(p||"ε"));
    $("inspectId").textContent=e?.id??(p===null?data.product:addr(p));
    const rows=[["Геометрия",version+" / "+cfg]];
    if(e){
      rows.push(["Роль",roles[e.role]],["ATA",e.ata.join(" / ")||"Без ATA"],["Опорный адрес",addr(anchors.get(e.id))],
        ["Выбранная ячейка",addr(p)],["Видимость",state.matches(e)?"Прямое совпадение":state.contextOnly(e)?"Контекст":"Скрыт фильтром"]);
      for(const [key,label] of [["instance_id","Экземпляр"],["surface_id","Поверхность"],["place_id","Место"],["peer","Связь"]]){
        if(e[key]) rows.push([label,e[key]]);
      }
      rows.push(["Источник",e.source+" @ "+data.master_version]);
    }else if(p!==null){
      const c=cell(p),b=space.bounds(p);
      rows.push(["Класс",roles[c.classification]],["Глубина",p.length],["Шаг, м",b.max[0]-b.min[0]],
        ["От, м",b.min.join(" / ")],["До, м",b.max.join(" / ")],["Опоры геометрии",c.hits.map(e=>e.id).join(", ")||"UNKNOWN"]);
    }else rows.push(["Дерево",data.frame.tree_id],["Корень","64 × 64 × 64 м"],["Оси","+X вправо · +Y вверх · +Z нос"],["Источник",data.product+" / "+data.master_version]);
    facts($("facts"),rows);
    $("history").hidden=!$("provenance").checked;
    $("history").textContent=data.manifest.history.map(h=>h.id+" · "+h.source_version+" → "+h.geometry_version).join(" / ")+" / "+cfg+
      ". Наблюдений: "+data.manifest.observations.length+". Физическое состояние: UNKNOWN.";
    $("zones").replaceChildren();
    if(state.roots.length){
      const paths=node("div",undefined,"zones");
      for(const r of state.roots)paths.append(node("span",addr(r),"chip"));
      $("zones").append(paths,node("div","Листьев: "+region.front.length+" · пояс: "+region.belt.length+
        " · скрыто фильтром: "+region.front.filter(p=>!state.visibleCell(p)).length,"meta"));
    }else $("zones").append(node("div","Выберите объект или октант в сцене либо дереве.","meta"));
    for(const id of ["clear","refine","isolate"])$(id).disabled=!state.roots.length;
    $("focus").disabled=p===null;$("isolate").setAttribute("aria-pressed",state.isolate);
    $("neighborsSection").hidden=!region.belt.length;
    const old=$("neighbor").value;$("neighbor").replaceChildren();
    for(const path of region.belt)option($("neighbor"),path,addr(path));
    if(region.belt.includes(old))$("neighbor").value=old;
    $("selectionTag").textContent=(p===null?"AIR-F1":addr(p))+" / м";
    $("treeVersion").textContent="AIR-T1 · v"+space.version+" · "+space.leaves.size+" лист.";
  }
  function refresh(){
    region=space.region(state.roots);catalog();inspect();view.setState({...state,region});
  }
  function focus(){if(state.selected)view.focusEntity(state.selected);else if(state.active!==null)view.focusBounds(space.bounds(state.active));}
  function section(axis,offset){state.section=axis;state.offset=offset;$("section").value=axis;
    $("offset").value=offset;$("sliceRow").hidden=!axis;$("offsetLabel").textContent=axis.toUpperCase()+" = "+Number(offset.toFixed(2))+" м";}
  for(const id of ["ata","aircontext","provenance"])$(id).onchange=refresh;
  $("role").onchange=()=>{
    if(["unknown","mixed"].includes(role())){
      state.lattice=$("lattice").checked=true;state.tab="cells";
    }
    refresh();
  };
  $("lattice").onchange=()=>{state.lattice=$("lattice").checked;refresh();};
  $("representation").onchange=()=>{state.representation=$("representation").value;refresh();};
  $("belt").onchange=()=>{state.showBelt=$("belt").checked;refresh();};
  $("mode").onchange=()=>{state.mode=$("mode").value;refresh();};
  for(const [id,tab] of [["objectsTab","objects"],["cellsTab","cells"]])$(id).onclick=()=>{state.tab=tab;catalog();};
  $("inspectorToggle").onclick=()=>{const hidden=$("inspector").hidden=!$("inspector").hidden;
    $("workspace").classList.toggle("folded",hidden);$("inspectorToggle").setAttribute("aria-expanded",!hidden);};
  $("local").onclick=()=>{select(anchors.get("PANEL-R"),"PANEL-R");view.look(byId.get("PANEL-R").anchor,5.6,[.55,1.1,1]);};
  $("home").onclick=()=>{state.isolate=false;section("",0);view.overview();refresh();};
  $("focus").onclick=focus;
  $("isolate").onclick=()=>{state.isolate=!state.isolate;refresh();};
  $("clear").onclick=()=>{state.roots=[];state.selected=null;state.active=null;state.isolate=false;refresh();};
  $("section").onchange=()=>{const axis=$("section").value,i="xyz".indexOf(axis);
    const at=state.selected?byId.get(state.selected).anchor:state.active===null?[0,0,0]:center(space.bounds(state.active));
    section(axis,axis?Number(at[i].toFixed(2)):0);refresh();};
  $("offset").oninput=()=>{section(state.section,Number($("offset").value));view.setState({...state,region});};
  $("toNeighbor").onclick=()=>{select($("neighbor").value);focus();};
  $("addNeighbor").onclick=()=>select($("neighbor").value,null,true);
  $("refine").onclick=()=>{
    preview=space.prepare(state.roots);
    const hidden=preview.front.filter(p=>!state.visibleCell(p));
    const support=new Set(preview.front.flatMap(p=>cell(p).hits));
    const hiddenRecords=[...support].filter(e=>!state.matches(e)).map(e=>e.id);
    const lines=["Дерево AIR-T1 v"+preview.version+" · геометрия "+version,
      "Ядро: "+preview.roots.map(addr).join(", "),"Фронт ("+preview.front.length+"): "+preview.front.map(addr).join(", "),
      "Скрытые фильтром листья: "+(hidden.map(addr).join(", ")||"нет"),
      "Опоры вне прямого фильтра: "+(hiddenRecords.join(", ")||"нет"),"Соседний пояс вне операции: "+region.belt.length,
      "Добавится узлов: "+preview.front.length*8];
    if(preview.blocked)lines.push("Предел рабочего места: глубина 12, до 4097 узлов. Уменьшите область.");
    $("plan").replaceChildren(node("div",lines.join("\n"),"meta"));$("apply").disabled=preview.blocked;
    $("confirm").returnValue="";$("confirm").showModal();
  };
  $("confirm").onclose=()=>{
    if($("confirm").returnValue==="apply" && preview){
      try{space.refine(preview);refresh();notice("Добавлено узлов: "+preview.front.length*8);}
      catch(error){notice(error.message);}
    }
    preview=null;
  };
  refresh();view.overview();
  $("workspace").dataset.ready="true";
}
start().catch(error=>{console.error(error);$("notice").hidden=false;$("notice").textContent="Ошибка рабочего места: "+error.message;});
