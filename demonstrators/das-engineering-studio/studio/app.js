import {fleetBridge} from "./fleet-bridge.js";
import {mountFleet} from "./xref-fleet.js";
import {mountLocal} from "./xref-local.js";
import {fitsDisplay} from "./surface-cut.js";
import {MAX_DEPTH, MAX_FRONT, Space, prepareConstruction, children, center, contains, overlaps} from "./space.js";
import {View} from "./view.js";
import {SectionView} from "./section-view.js";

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
  // Keep the released anchor addresses before preparing the compact L2 baseline.
  prepareConstruction(space);
  const addr=p=>data.frame.tree_id+"/"+(p||"ε");
  const state={space,selected:null,coreEntity:null,active:null,roots:[],isolate:false,tab:"objects",mode:"cell",
    domain:"surface",voxels:false,level:1,expanded:new Set(),hidden:[],hideInactive:false,aggregate:"",
    contextTransparency:35,representation:$("representation").value,lattice:true,showBelt:true,section:"",offset:0};
  const step=d=>{
    const metres=data.frame.side/2**d;
    return metres>=1?metres+" м":metres*1000+" мм";
  };
  let lastRoots, lastVersion, expandable=[];
  function allowed(changes={},extra=[]){
    if(fitsDisplay({...state,...changes},extra))return true;
    notice("Предел разметки. Сверните раскрытые ветви через общий вид или сократите выбор.");
    return false;
  }
  const opened=new Set([""]); let region,preview,view,drawing,contact;
  const cache=new Map();
  const {geometry_version:version, configuration:cfg}=data;
  $("productVersion").textContent="Синтетический самолёт · "+version;
  const ata=()=>$("ata").value, role=()=>$("role").value;
  function showInfo(open){
    $("geometryPanel").hidden=open;$("information").hidden=!open;
    $("geoTab").setAttribute("aria-pressed",!open);
    $("infoTab").setAttribute("aria-pressed",open);
  }
  $("geoTab").onclick=()=>showInfo(false);
  $("infoTab").onclick=()=>showInfo(true);
  let fleet;
  const loadFleet=()=>mountFleet(data,fleet).catch(e=>{$("masterInfo").textContent="Флот недоступен. "+e.message;});
  mountLocal().catch(e=>{$("iPanel").textContent="Данные I/EC недоступны. "+e.message;});
  state.matches=e=>(!state.aggregate||e.id===state.aggregate)&&(!ata()||e.ata.includes(ata()))&&(!role()||(role()==="frame"?e.id==="FRAME-R":e.role===role()));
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
    if(!state.filtered)return true;
    const {hits,classification}=cell(p);
    return hits.some(state.matches) || (!ata()&&!state.aggregate&&role()===classification);
  };
  function expandTo(p){for(let i=0;i<p.length;i++)state.expanded.add(p.slice(0,i));}
  function hide(paths){
    const hidden=space.normalize([...state.hidden,...paths]);
    if(!allowed({hidden}))return;
    state.hidden=hidden;refresh();
  }
  function toggleVisibility(path){
    const root=state.hidden.find(r=>path.startsWith(r));
    if(root===undefined)return hide([path]);
    state.hidden=state.hidden.filter(p=>p!==root);refresh();
  }
  function reveal(p){for(let i=0;i<p.length;i++)opened.add(p.slice(0,i));}
  function select(path) {
    if(path===null){notice("Вне корневой области AIR-T1");return;}
    const roots=space.toggle(state.roots,path);
    if(!allowed({roots},[path]))return;
    state.roots=roots;
    state.active=state.roots.some(r=>path.startsWith(r))?path:state.roots.at(-1)??null;
    state.selected=null;expandTo(path);
    if(!state.roots.length)state.isolate=false;
    reveal(path);refresh();
  }
  function inspectEntity(id,path){
    state.selected=id;state.active=path;showInfo(false);refresh();
  }
  function pick(hit){
    if(fleet.active){fleet.pick(hit);return;}
    // Do not silently trust a raster ID at the numerical limit.
    if(!drawing.active && view.surfaceMode && !hit.restore){
      const face=view.geometryHit();
      const cpu=face && view.surfaceShell.cut.at(face.point)?.path;
      if((hit.path.length===MAX_DEPTH || cpu?.length===MAX_DEPTH) && cpu!==hit.path){
        notice("Неоднозначная граница D20. Выберите адрес в дереве или на сечении.");return;
      }
    }
    if(state.mode==="hide"){toggleVisibility(hit.path);return;}
    if(hit.object){inspectEntity(hit.id,hit.path);return;}
    if(!drawing.active)contact=view.geometryHit();
    select(hit.path);
  }
  function applyFrame(paths,add){
    if(fleet.active)return;
    if(!drawing.active && paths.some(p=>p.length===MAX_DEPTH)){
      notice("Рамка содержит D20. Уточните адреса в дереве или на сечении.");return;
    }
    if(state.mode==="hide"){hide(paths);return;}
    const roots=space.normalize(add?[...state.roots,...paths]:paths);
    if(!allowed({roots}))return;
    state.roots=roots;
    state.active=paths[0];state.selected=null;state.coreEntity=null;reveal(paths[0]);refresh();
  }
  function hover(hit,event) {
    const tip=$("tooltip");tip.hidden=!hit;
    if(!hit)return;
    if(fleet.active){
      tip.textContent=hit.id??("AIR-T1/"+hit.path+" · V-"+Number(hit.path[0]));
      const r=$("viewport").getBoundingClientRect();
      tip.style.left=Math.max(0,Math.min(r.width-tip.offsetWidth,event.clientX-r.left+10))+"px";
      tip.style.top=Math.max(0,Math.min(r.height-tip.offsetHeight,event.clientY-r.top+10))+"px";
      return;
    }
    const e=byId.get(hit.id),address=addr(hit.path)+" · глубина "+hit.path.length+" · "+step(hit.path.length);
    tip.textContent=hit.restore?address+" · ЛКМ восстановит участок":hit.object?e.id+" · "+roles[e.role]+" · "+version+" · "+address:
      address+(state.mode==="hide"?" · ЛКМ скроет участок":"");
    const rect=$("viewport").getBoundingClientRect();
    tip.style.left=Math.max(4,Math.min(rect.width-tip.offsetWidth-4,event.clientX-rect.left+12))+"px";
    tip.style.top=Math.max(4,Math.min(rect.height-tip.offsetHeight-4,event.clientY-rect.top+12))+"px";
  }
  view=new View($("scene"),records,space,pick,applyFrame,hover,local=>{
    if(fleet?.active){view.setState(view.state);return;}
    if(!drawing?.active)$("viewName").textContent=local?"ЛОКАЛЬНЫЙ ВИД":"ОБЩИЙ ВИД";
    if(view && region)view.setState({...state,region});
  });
  fleet=fleetBridge(view,space,refresh);loadFleet();
  $("fleetHome").onclick=()=>view.overview();
  drawing=new SectionView($("sectionCanvas"),view,{onClick:pick,onFrame:applyFrame,onHover:hover});
  function changeDrawing(enabled,axial=false){
    if(enabled){
      if(axial)drawing.openAxis(state.section,state.offset,state.active);
      else if(state.active===null || !drawing.open(state.active,contact)){
        notice("Нет видимой поверхности G7 в ячейке. Выберите участок на конструкции.");return;
      }
      if(state.mode==="object")state.mode=$("mode").value="cell";
      state.lattice=$("lattice").checked=true;
    }else drawing.close();
    $("workspace").classList.toggle("in-section",enabled);
    $("back3d").hidden=$("sectionKey").hidden=!enabled;
    $("normalSection").hidden=enabled;
    $("mode").querySelector('[value="object"]').disabled=enabled;
    $("voxels").disabled=enabled;
    $("wheelHint").textContent=enabled?"Колесо · масштаб":"Колесо · масштаб, удерживать для поворота";
    $("viewName").textContent=enabled?(axial?"ОСЕВОЕ СЕЧЕНИЕ · ":"НОРМАЛЬНОЕ СЕЧЕНИЕ · ")+drawing.entity:
      view.local?"ЛОКАЛЬНЫЙ ВИД":"ОБЩИЙ ВИД";
    refresh();
  }
  $("axial").onclick=()=>changeDrawing(true,true);
  $("normalSection").onclick=()=>changeDrawing(true);
  $("back3d").onclick=()=>changeDrawing(false);
  for(const code of [...new Set(records.flatMap(e=>e.ata))].sort())option($("ata"),code,code+" · "+ataNames[code]);
  for(const e of records)option($("aggregate"),e.id,e.label);
  for(const [key,label] of Object.entries(roles))option($("role"),key,label);
  option($("role"),"frame","Силовой набор · FRAME-R");
  $("search").oninput=catalog;
  function makeButton(text,handler,cls){
    const b=node("button",text,cls);b.onclick=handler;return b;
  }
  function catalog(){
    const q=$("search").value.trim().toLowerCase();
    const list=$("catalog");const scroll=list.scrollTop;list.replaceChildren();
    $("objectsTab").setAttribute("aria-pressed",state.tab==="objects");
    $("cellsTab").setAttribute("aria-pressed",state.tab==="cells");
    if(state.tab==="objects"){
      for(const [key,label] of Object.entries(roles)){
        const items=records.filter(e=>e.role===key&&(state.matches(e)||state.contextOnly(e))&&[e.label,e.id,e.instance_id,e.surface_id,e.place_id,e.pn].some(v=>v?.toLowerCase().includes(q)));
        if(!items.length)continue;
        list.append(node("div",label,"group"));
        for(const e of items){
          const btn=makeButton("",()=>{inspectEntity(e.id,anchors.get(e.id));},"item");
          btn.dataset.entity=e.id;btn.classList.toggle("active",state.selected===e.id);
          const sw=node("span",undefined,"swatch");sw.style.background=e.parts[0].color;
          btn.append(sw,node("span",e.label),node("small",state.contextOnly(e)?"контекст":e.ata.join("/")));
          list.append(btn);
        }
      }
      if(!list.children.length)list.append(node("p","Нет видимых объектов","meta"));
    }else{
      function row(p){
        const el=node("div",undefined,"tree-row");el.style.paddingLeft=(Math.min(p.length,7)*9)+"px";
        el.classList.toggle("active",state.roots.includes(p));
        const leaf=space.leaves.has(p);
        const exp=makeButton(leaf?"·":opened.has(p)?"▾":"▸",()=>{opened.has(p)?opened.delete(p):opened.add(p);catalog();},"exp");
        exp.disabled=leaf;exp.setAttribute("aria-label","Развернуть или свернуть "+addr(p));
        const btn=makeButton((p||"Корень")+"  ·  "+(leaf?"лист":"узел"),()=>state.mode==="hide"?toggleVisibility(p):select(p));
        btn.dataset.path=p;btn.title=addr(p);
        if(state.hidden.some(r=>p.startsWith(r)) || (state.hideInactive && !state.visibleCell(p)))btn.append(node("small"," · скрыт"));
        el.append(exp,btn);list.append(el);
        if(!q&&!leaf&&opened.has(p))children(p).forEach(row);
      }if(!q)row("");
      else {
        const prefix=q.replace(/^air-t1\//,"");
        let count=0;
        for(const p of space.nodes)if(p.startsWith(prefix)){
          if(++count>100){list.append(node("p","Первые 100. Уточните адрес.","meta"));break;}
          row(p);
        }
      }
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
        ["Выбранная ячейка",addr(p)],["Видимость",state.matches(e)?"Прямое совпадение":state.hideInactive?"Скрыт":"Фон"]);
      for(const [key,label] of [["instance_id","Экземпляр"],["surface_id","Поверхность"],["place_id","Место"],["peer","Связь"]]){
        if(e[key]) rows.push([label,e[key]]);
      }
      rows.push(["PN / slot","UNKNOWN"],["Наблюдения G7",data.manifest.observations.length],
        ["Источник",e.source+" @ "+data.master_version],["Поле G7","/entities/"+records.indexOf(e)]);
      if(e.id==="PANEL-IN"||e.id==="PANEL-R")rows.push(["Узел","Правое крыло"]);
    }else if(p!==null){
      const c=cell(p),b=space.bounds(p);
      rows.push(["Класс",roles[c.classification]],["Глубина",p.length],["Шаг",step(p.length)],
        ["От, м",b.min.join(" / ")],["До, м",b.max.join(" / ")],["Опоры геометрии",c.hits.map(e=>e.id).join(", ")||"UNKNOWN"]);
    }else rows.push(["Дерево",data.frame.tree_id],["Глобальный корень","64 × 64 × 64 м"],["Куб конструкции","−16…+16 м по каждой оси"],["Оси","+X вправо · +Y вверх · +Z нос"],["Источник",data.product+" / "+data.master_version]);
    facts($("facts"),rows);
    $("history").hidden=!$("provenance").checked;
    $("history").textContent=data.manifest.history.map(h=>h.id+" · "+h.source_version+" → "+h.geometry_version).join(" / ")+" / "+cfg+
      ". Наблюдений: "+data.manifest.observations.length+". Физическое состояние: UNKNOWN.";
    $("zones").replaceChildren();
    if(state.roots.length){
      const paths=node("div",undefined,"zones");
      for(const r of state.roots)paths.append(node("span",addr(r),"chip"));
      $("zones").append(paths,node("div","Листьев: "+region.front.length+" · пояс: "+region.belt.length+
        " · вне фильтра: "+region.front.filter(p=>!state.visibleCell(p)).length,"meta"));
    }else $("zones").append(node("div","Щёлкните по конструкции или адресу в дереве.","meta"));
    for(const id of ["clear","refine","isolate"])$(id).disabled=!state.roots.length;
    const shown=drawing.active?drawing.cells:view.shell.cells;
    expandable=shown.filter(c=>!c.hidden && !c.omitted &&
      !space.leaves.has(c.path) && state.roots.some(r=>c.path.startsWith(r))).map(c=>c.path);
    $("expand").disabled=!state.lattice || !expandable.length;
    $("expand").textContent=expandable.length?"Раскрыть узлы · "+expandable.length:"Раскрыть узлы";
    $("expand").title=expandable.length?"Показать существующих детей без изменения дерева":"В выбранном срезе нет свёрнутых узлов";
    $("clickHint").textContent=state.mode==="hide"?"ЛКМ · скрыть или восстановить":
      state.mode==="object"?"ЛКМ · осмотреть объект":"ЛКМ · добавить или снять";
    $("showAll").disabled=!state.hidden.length && !state.hideInactive;
    $("hideInactive").disabled=!state.filtered || state.hideInactive;
    $("normalSection").disabled=p===null || !state.roots.some(r=>p.startsWith(r));
    $("focus").disabled=p===null;$("isolate").setAttribute("aria-pressed",state.isolate);
    $("neighborsSection").hidden=!region.belt.length;
    const old=$("neighbor").value;$("neighbor").replaceChildren();
    for(const path of region.belt)option($("neighbor"),path,addr(path));
    if(region.belt.includes(old))$("neighbor").value=old;
    $("selectionTag").textContent=drawing.active?(drawing.axial?"Опора · ":"↑ нормаль · ")+addr(drawing.path):
      (p===null?"AIR-F1":addr(p))+" / м";
    if(!drawing.active)$("sketchInfo").textContent="";
    $("skinKey").hidden=!drawing.active&&!state.section;
    $("treeVersion").textContent="AIR-T1 · v"+space.version+" · "+space.leaves.size+" лист.";
  }
  function refresh(){
    state.filtered=Boolean(ata()||role()||state.aggregate);state.aircontext=$("aircontext").checked;
    if(lastRoots!==state.roots || lastVersion!==space.version){
      region=space.region(state.roots);lastRoots=state.roots;lastVersion=space.version;
    }
    const snapshot={...state,region};
    view.setState(snapshot);
    if(drawing.active)drawing.setState(snapshot);
    catalog();inspect();
  }
  function focus(){
    if(state.active===null || !allowed({},[state.active]))return;
    if(drawing.active){
      if(!drawing.fit(state.active)){notice("Ячейка вне плоскости сечения");return;}
      expandTo(state.active);reveal(state.active);refresh();return;
    }
    expandTo(state.active);reveal(state.active);refresh();
    if(state.selected)view.focusEntity(state.selected);
    else view.focusBounds(space.bounds(state.active));
  }
  function section(axis,offset){state.section=axis;state.offset=offset;$("section").value=axis;
    $("offset").value=$("precise").value=offset;
    $("sliceRow").hidden=!axis;$("offsetLabel").textContent=axis.toUpperCase()+", м";
  }
  function moveCut(value){
    if(!Number.isFinite(value)||value< -32||value>32){
      $("precise").value=state.offset;notice("Смещение в метрах от −32 до 32");return;
    }
    section(state.section,value);refresh();
  }
  $("precise").onchange=()=>moveCut($("precise").valueAsNumber);
  for(const [id,sign] of [["minus",-1],["plus",1]])$(id).onclick=()=>{
    const depth=state.active?.length ?? 2;
    moveCut(state.offset+sign*space.frame.side/2**(depth+3));
  };
  for(const id of ["ata","aircontext","provenance"])$(id).onchange=refresh;
  $("role").onchange=()=>{
    if(["unknown","mixed"].includes(role())){
      state.lattice=$("lattice").checked=true;state.tab="cells";
    }
    refresh();
  };
  $("aggregate").onchange=()=>{state.aggregate=$("aggregate").value;refresh();};
  $("voxels").onchange=()=>{state.voxels=$("voxels").checked;refresh();};
  $("level").onchange=()=>{state.level=Number($("level").value);state.expanded.clear();refresh();};
  $("hideInactive").onclick=()=>{state.hideInactive=true;refresh();};
  $("showAll").onclick=()=>{state.hidden=[];state.hideInactive=false;refresh();};
  $("expand").onclick=()=>{
    if(!allowed({},expandable))return;
    const count=expandable.length;
    for(const path of expandable){expandTo(path);state.expanded.add(path);reveal(path);opened.add(path);}
    refresh();notice("Раскрыто узлов: "+count+" · дерево без изменений, v"+space.version);
  };
  $("lattice").onchange=()=>{state.lattice=$("lattice").checked;refresh();};
  $("transparency").oninput=()=>{
    state.contextTransparency=Number($("transparency").value);
    $("transparencyValue").textContent=state.contextTransparency+"%";refresh();
  };
  $("representation").onchange=()=>{state.representation=$("representation").value;refresh();};
  $("belt").onchange=()=>{state.showBelt=$("belt").checked;refresh();};
  $("mode").onchange=()=>{state.mode=$("mode").value;refresh();};
  for(const [id,tab] of [["objectsTab","objects"],["cellsTab","cells"]])$(id).onclick=()=>{state.tab=tab;catalog();};
  $("inspectorToggle").onclick=()=>{const hidden=$("inspector").hidden=!$("inspector").hidden;
    $("workspace").classList.toggle("folded",hidden);$("inspectorToggle").setAttribute("aria-expanded",!hidden);};
  $("local").onclick=()=>{if(drawing.active)changeDrawing(false);const path=anchors.get("PANEL-R");
    if(!allowed({},[path]))return;
    expandTo(path);reveal(path);inspectEntity("PANEL-R",path);view.look(byId.get("PANEL-R").anchor,5.6,[.55,1.1,1]);};
  $("home").onclick=()=>{if(drawing.active)changeDrawing(false);state.isolate=false;state.expanded.clear();state.level=1;$("level").value="1";section("",0);view.overview();refresh();};
  $("focus").onclick=focus;
  $("isolate").onclick=()=>{state.isolate=!state.isolate;refresh();};
  $("clear").onclick=()=>{contact=null;state.roots=[];state.selected=null;state.coreEntity=null;state.active=null;state.isolate=false;refresh();};
  $("section").onchange=()=>{const axis=$("section").value,i="xyz".indexOf(axis);
    const at=state.selected?byId.get(state.selected).anchor:state.active===null?[0,0,0]:center(space.bounds(state.active));
    section(axis,axis?at[i]:0);refresh();};
  $("offset").oninput=()=>{section(state.section,Number($("offset").value));view.setState({...state,region});};
  $("toNeighbor").onclick=()=>{state.active=$("neighbor").value;state.selected=null;focus();};
  $("addNeighbor").onclick=()=>select($("neighbor").value);
  $("refine").onclick=()=>{
    preview=space.prepare(state.roots);
    const depths=new Map();
    for(const p of preview.front)depths.set(p.length,(depths.get(p.length)||0)+1);
    const steps=[...depths].sort(([a],[b])=>a-b).map(([d,n])=>
      n+" × глубина "+d+" · "+step(d)+(d<MAX_DEPTH?" → "+step(d+1):" · предел"));
    const overflow=!preview.blocked && !fitsDisplay(state,preview.front);
    const hidden=preview.front.filter(p=>!state.visibleCell(p));
    const manuallyHidden=preview.front.filter(p=>state.hidden.some(r=>p.startsWith(r)));
    const support=new Set(preview.front.flatMap(p=>cell(p).hits));
    const hiddenRecords=[...support].filter(e=>!state.matches(e)).map(e=>e.id);
    const lines=["AIR-T1 v"+preview.version+" · "+version+" · пояс вне операции: "+region.belt.length,
      "Ядро: "+preview.roots.map(addr).join(", "),...steps,
      "Фронт ("+preview.front.length+"): "+preview.front.map(addr).join(", ")];
    let outside=0;
    if(drawing.active){
      const onPlane=preview.front.filter(p=>drawing.frame.polygon(space.bounds(p))).length;
      outside=preview.front.length-onPlane;
      lines.push("В плоскости: "+onPlane+" · вне плоскости: "+outside+
        ". Refine изменит объёмные ячейки целиком.");
    }
    if(hidden.length)lines.push("Вне фильтра: "+hidden.map(addr).join(", "));
    if(manuallyHidden.length)lines.push("Скрыты вручную: "+manuallyHidden.map(addr).join(", "));
    if(hiddenRecords.length)lines.push("Опоры вне фильтра: "+hiddenRecords.join(", "));
    if(preview.blocked)lines.push("Операция недоступна. Предел глубины "+MAX_DEPTH+", за раз до "+MAX_FRONT+" листьев. Выберите меньший фронт.");
    else if(overflow)lines.push("Предел видимой разметки. Сверните раскрытые ветви или сократите выбор.");
    else lines.push("Добавится узлов: "+preview.front.length*8+" · версия после операции v"+(preview.version+1));
    $("plan").replaceChildren(node("div",lines.join("\n"),"meta"));
    const guard=(!!state.section && !drawing.active) || preview.nested || manuallyHidden.length>0 || (state.hideInactive && hidden.length>0) ||
      outside>0;
    $("guardText").textContent=outside?"Включить весь фронт, в том числе листья вне сечения":
      "Включить весь фронт, в том числе скрытые отсечением и вложенные листья";
    $("guard").hidden=!guard || preview.blocked || overflow;
    $("includeAll").checked=false;
    $("apply").disabled=preview.blocked || overflow || guard;
    $("includeAll").onchange=()=>$("apply").disabled=preview.blocked || overflow || !$("includeAll").checked;
    $("confirm").returnValue="";$("confirm").showModal();
  };
  $("confirm").onclose=()=>{
    if($("confirm").returnValue==="apply" && preview && !$("apply").disabled){
      try{const result=space.refine(preview);
        for(const p of preview.front){expandTo(p);state.expanded.add(p);opened.add(p);}
        state.lattice=$("lattice").checked=true;refresh();notice("Добавлено узлов: "+result.added+" · AIR-T1 v"+result.version);}
      catch(error){notice(error.message);}
    }
    preview=null;
  };
  refresh();view.overview();
  $("workspace").dataset.ready="true";
}
start().catch(error=>{console.error(error);$("notice").hidden=false;$("notice").textContent="Ошибка рабочего места: "+error.message;});
