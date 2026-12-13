import {constructionOctants as paths} from "./space.js";
import refs from "./fleet-sources.js";
import {$,readPackage,element,paragraph,button,choices,fields,card,details,source} from "./xref-ui.js";

const vr=refs["fleet-receipt"],coverage=refs["coverage-result"];
const native=refs["native-result"],dr=refs["dyn-receipt"];
const route="06-DAS-XREF-01-ROUTE §4 · 39bf3d9c8bf19171085e6eb8593e12aec0ae6007";
const fraction=new Map([[0,"0"],[.25,"1/4"],[.5,"1/2"],[.75,"3/4"],[1,"1"]]);
const interval=s=>s.lower===null?"CONFLICT · null":"["+fraction.get(s.lower)+", "+fraction.get(s.upper)+"]";
const cases=["early","later","original","diagnostic/later"];
function table(columns,rows){
  const t=element("table");
  const head=t.createTHead().insertRow();
  for(const label of columns)head.append(element("th",label));
  const body=t.createTBody();
  for(const row of rows){
    const tr=body.insertRow();
    for(const value of row)tr.insertCell().textContent=value;
  }
  return t;
}

function masterCandidate(ref,cut){
  const diagnostic=ref==="diagnostic/later";
  const candidate=card(diagnostic?"Диагностика МЦД · CONFLICT":"Отдельно · кандидат МЦД",
    ...(diagnostic?[element("p","Не использовать как мастер-кандидата. Интервал ячейки 2 и приоритет null.","x-alert")]:[]),
    paragraph("V-REF-01 · "+cut.manifest.id+" · F1 / SYNTH-TYPE-v1 · t_state "+cut.tState+" · K="+cut.manifest.k),
    paragraph("Условный манифест. Локальное t_known источника само по себе не подтверждает его включение."),
    fields({"Получение версии ЦД":null,"Принятие":null,"Сопоставимость":null,"Применимость":null}),
    paragraph("ЦД → МЦД · V15 → V04. Наблюдения и подтверждённые исходы."),
    paragraph("МЦД → ЦД · V04/V05/V16 и V17. Версии модели, приоритет и основания. Обмен не выполняется. Локальные параметры сохранены."),
    paragraph("Получение ≠ принятие ≠ допуск. Физический фокус не переносится."),
    source(coverage,"/"+ref+"/manifest",cut.manifest));
  candidate.id="candidate";return candidate;
}

function damage(data,cut,ref,index,choose){
  const s=cut.scores[index],m=cut.manifest;
  const cells=element("div",null,"fleet-cells");
  for(const score of cut.scores){
    const b=button("cell"+score.cell,"Ячейка "+score.cell,()=>choose(score.cell));
    b.dataset.octant=paths[score.cell];
    b.dataset.find=[score.cell,"v-"+score.cell,"cell "+score.cell,"cell"+score.cell,"ячейка "+score.cell,
      paths[score.cell],"air-t1/"+paths[score.cell]].join("|");
    b.setAttribute("aria-pressed",score.cell===index);
    b.classList.toggle("zone",cut.zone.includes(score.cell));
    b.append(element("span",interval(score)));cells.append(b);
  }
  const zone=cut.zone.length?"{"+cut.zone.join(", ")+"}":"∅";
  const result=card("Ячейка "+index+"  ·  "+interval(s),
    paragraph("Положительных "+s.positive+"   /   отрицательных "+s.negative+"   /   неизвестных "+s.unknown+"   /   конфликтов "+s.conflicts),
    table(["Борт","Статус","Свидетельства"],s.statuses.map(r=>[r.board,r.status,[...r.positive,...r.negative].join(" · ")||"UNKNOWN"])),
    paragraph("A1 и повтор дают один вклад. complete=true не подтверждает отрицание. NC зависит от C-C1-obs."),
    source(coverage,"/"+ref+"/scores/"+index,s));
  if(ref==="later"||ref==="diagnostic/later")result.append(paragraph("B1 условно доступен в K11. U-late относится лишь к ячейке 7. Остальные области не становятся отрицательными."));
  if(ref==="diagnostic/later")result.append(element("p","Отдельная диагностика. В ячейке 2 B-B1-obs и NB2-diagnostic конфликтуют. Интервал и приоритет null.","x-alert"));
  const rationale=card("Зона "+zone,
    paragraph(cut.intersections.map(p=>p.pair.join(" ∩ ")+" = {"+p.cells.join(", ")+"}").join(" · ")||"Нет доступных пересечений. Повреждаемость не исключена."),
    paragraph("Приоритет · "+JSON.stringify(cut.priority)+". Нижняя граница задаёт кандидата для уже назначенного контроля."),
    source(coverage,"/"+ref+"/intersections",cut.intersections),source(coverage,"/"+ref+"/zone",cut.zone),
    source(coverage,"/"+ref+"/priority",cut.priority));
  if(ref==="original"){
    const comparison=data["coverage-result"].comparison;
    rationale.append(paragraph("Исходный случай. A ∩ C пусто. Прямой след A = {2}."),
      source(vr,"/reference/directA",data["fleet-receipt"].reference.directA),
      details("Сравнение · отдельные искусственные исходы",
        paragraph("Без учёта факторов приоритет [1,0] относится к другому составу. Бюджет 2, исходы 0 → 2 и 2 → 0. Общий выигрыш не установлен."),
        source(vr,"/reference/ignoredFactors",data["fleet-receipt"].reference.ignoredFactors),
        source(coverage,"/comparison",comparison)));
  }
  $("atlas").replaceChildren(element("h3","AIR-T1 / L1 · V 0…7"),cells);
  $("scorePanel").replaceChildren(element("div","V-REF-01  /  "+m.id,"eyebrow"),element("h1","Атлас повреждаемости"),
    paragraph("F1 · SYNTH-TYPE-v1 · exposure 1 · t_state "+cut.tState+" · "+cut.cohort.join("/")+" · знаменатель "+s.denominator),
    paragraph("Опора V-"+index+" → AIR-T1/"+paths[index]+" · условно"),result,rationale);
  $("basis").replaceChildren(card("Основания · K"+m.k,
    paragraph(m.id+" · условный мастер-манифест. Время знания локального источника и доступность мастеру раздельны."),
    paragraph("E/F относятся к F2. D и D-alt отложены. Все четверо исключены из fit."),
    paragraph("Доступны · "+m.positiveSources.join(", ")),
    details("Локальные источники и эпохи",
      paragraph("Время среза K относится к манифесту. Даты отдельного original не переносятся на поздний вариант."),
      ...data["fleet-receipt"].reference.records.flatMap((record,i)=>{
        if(!m.positiveSources.includes(record.source))return [];
        if(record.board==="B"&&ref!=="original")return [paragraph("B1 · K11 · локальное t_known этой версии UNKNOWN")];
        return [source(vr,"/reference/records/"+i,record)];
      })),
    ...cut.negativeClaims.map((c,i)=>details(c.id+" ← "+c.dependencies.join(", "),source(coverage,"/"+ref+"/negativeClaims/"+i,c))),
    source(coverage,"/"+ref+"/manifest",m),source(vr,"/coverage/"+ref,cut),
    paragraph("Refine не создаёт свидетельств. Рейтинг не определяет глубину пита, вероятность отказа или допуск. authorization="+cut.authorization)));
}

function factors(reference,geometry){
  const air=geometry.entities.filter(e=>e.role==="exterior");
  $("scorePanel").replaceChildren(element("div","V-REF-01  /  УСЛОВНЫЕ КЛАССЫ","eyebrow"),element("h1","Атлас внешних факторов"),
    card("Эпоха V · t_state "+reference.context.tState,
      table(["Класс","Борта","Экспозиция"],["F1","F2"].map(f=>[f,reference.roster.filter(r=>r.factor===f).map(r=>r.id).join(" · "),reference.context.exposure])),
      paragraph("Классы из roster. Охват и значения физических воздействий UNKNOWN. Совпадение областей не доказывает причинность."),
      source(vr,"/reference/context",reference.context),source(vr,"/reference/roster",reference.roster)),
    card("G7 · отдельная схема внешней области",
      table(["ID","Область","Адрес опоры AIR-F1, м"],air.map(e=>[e.id,e.label,e.anchor.join(" / ")])),
      paragraph("Встречная привязка F1/F2 к G7 не установлена. Выберите внешний объём в дереве или на виде. ")));
  $("basis").replaceChildren(card("Внешняя роль · exterior",
    ...air.map(e=>details(e.id+" · /entities/"+geometry.entities.indexOf(e),
      element("pre",JSON.stringify(e,null,2)))),
    paragraph("G7 · studio/data/aircraft.json · AIR-T1. ATA не назначен. Фактор, время воздействия и источник измерения UNKNOWN.")));
}

function dynamics(data,choice,choose){
  const k=choice?"common":"local",a=data["native-result"],r=data["dyn-receipt"],w=r.waves[k];
  const state=a[k].state,c=state.waves[0].canonical;
  $("scorePanel").replaceChildren(element("div","DYN-REF-01  /  НЕЗАВИСИМЫЕ АЛЬТЕРНАТИВЫ","eyebrow"),
    element("h1","Изменение основания"),choices("wave",["B0 → obs-A","B0 → method"],choice,choose),
    card(c.basis+" · "+c.evidenceKey,
      paragraph("Источник изменения · "+w.seed+"   /   Затронуто "+w.nodes+" из "+a.nodes.length+" узлов"),
      paragraph(w.affected.join(" · ")),
      fields({"Кандидатов":w.candidates.length,"Reviewed":w.reviewed.length,"Deferred":w.deferred.length,
        "Открытый долг":w.open_debt,"История":w.history_before+" → "+w.history_after}),
      table(["Узел","Разбор","Статус и основание"],Object.entries(state.statuses).map(([id,v])=>[
        id,w.reviewed.includes(id)?"reviewed":w.deferred.includes(id)?"deferred":"вне волны",
        [v.status,v.reason,v.obligation].filter(Boolean).join(" · ")])),
      paragraph("Reviewed не подтверждает повторную проверку. TEST_BASE_VALID ограничен полнотой исходного графа и неизменностью оснований. sorry_obs(Delta) обозначает долг."),
      source(dr,"/waves/"+k,w),source(native,"/"+k+"/state",state)),
    card("Повтор и коллизия",
      paragraph("Тот же канонический ключ под transportVersion M9 · новая волна "+a.replay.newWave+". Иные targets при том же ключе · conflict="+a.collision.conflict+". Источник пояснения M9 — "+route),
      source(native,"/replay",a.replay),source(native,"/collision",a.collision)));
  $("basis").replaceChildren(card("Отдельный граф B0",
    paragraph("Обе реакции начинаются с одних 10 записей. История V и I не участвует."),
    source(native,"/initial",a.initial),source(native,"/edges",a.edges),
    paragraph("Расширения "+w.strict_extensions+" · вызовы "+w.phi_calls+" · просмотры рёбер "+w.close_edge_visits+". Это счётчики, время не измерялось."),
    paragraph("Строгие раунды "+r.exchange.initial.strict_rounds+" и "+r.exchange.afterRefutation.strict_rounds+". При устойчивом повторе 0. "+route),
    source(dr,"/exchange",r.exchange),source(native,"/exchange",a.exchange),
    element("p","Реальный барьер, доставка, атомарность и сроки OPEN. Новых сертификатов нет. authorization=false.","x-alert")));
}

export async function mountFleet(geometry,bridge){
  const data=await readPackage(refs),v=data["coverage-result"];
  if(JSON.stringify(v)!==JSON.stringify(data["fleet-receipt"].coverage))throw Error("Расхождение V");
  const cuts=[v.early,v.later,v.original,v.diagnostic.later];
  let tab=0,index=2,wave=0,version=0,external="AIR-PATCH";
  const queries=["","",""];
  function search(){
    const q=$("fleetSearch").value.trim().toLowerCase();
    queries[tab]=$("fleetSearch").value;
    const buttons=[...$("atlas").querySelectorAll("[data-find]")];
    let count=0;
    for(const b of buttons){
      b.hidden=!!q&&!b.dataset.find.split("|").some(k=>k.startsWith(q));
      if(!b.hidden)count++;
    }
    $("fleetEmpty").hidden=count>0;
  }
  $("fleetSearch").oninput=search;
  $("fleetSearch").onkeydown=e=>{
    const matches=$("atlas").querySelectorAll("[data-find]:not([hidden])");
    if(e.key==="Enter"&&matches.length===1)matches[0].click();
  };
  function choose(i){
    if(i<0){$("fleetEmpty").hidden=false;return;}
    index=i;queries[0]="";render();
  }
  function selectExternal(id){
    if(!["AIR-PATCH","AIR-ENV"].includes(id))return;
    external=id;queries[1]="";render();
  }
  function render(){
    const ref=cases[version],cut=cuts[version];
    $("fleetNav").replaceChildren(element("div","МЦД  /  G7","eyebrow"),
      choices("atlasTab",["Повреждаемость","Внешние факторы","Изменение основания"],tab,i=>{tab=i;render();}));
    $("fleetSearchRow").hidden=tab===2;
    $("fleetSearch").value=queries[tab];
    $("fleetSearch").placeholder=tab===1?"AIR-ENV или AIR-PATCH":"V-2 или AIR-T1/25";
    $("atlas").replaceChildren();
    if(tab===0){
      $("fleetNav").append(element("h3","Срез V · t_state 10"),choices("release",cuts.map(x=>x.manifest.id),version,i=>{version=i;render();}));
      damage(data,cut,ref,index,choose);
      $("fleetLayer").textContent=cut.manifest.id+"   /   V-"+index+" → AIR-T1/"+paths[index];
    }else if(tab===1){
      factors(data["fleet-receipt"].reference,geometry);
      for(const id of ["AIR-PATCH","AIR-ENV"]){
        const b=button("air"+id,id,()=>selectExternal(id));b.dataset.find=id.toLowerCase();
        b.setAttribute("aria-pressed",external===id);$("atlas").append(b);
      }
      $("fleetLayer").textContent=external+" · область и интенсивность UNKNOWN";
      $("scorePanel").prepend(card(external,paragraph("Внешний контекст G7. Фактор UNKNOWN, физической привязки к F1/F2 нет.")));
    }else{
      dynamics(data,wave,i=>{wave=i;render();});
      $("fleetLayer").textContent="DYN · B0 · геометрическая привязка UNKNOWN";
    }
    $("fleetLegend").hidden=tab!==0;
    $("fleetHint").textContent=tab===0?"ЛКМ · выбрать ячейку V":tab===1?"ЛКМ · внешний объём G7. F1/F2 не привязаны.":"DYN · самостоятельная карточка, G7 для ориентира";
    $("fleetInspector").scrollTop=0;
    $("masterInfo").replaceChildren(masterCandidate(ref,cut));
    if(tab!==2)search();
    bridge.draw(tab,cut,index,external,hit=>{
      if(tab===0)choose(paths.indexOf(hit.path));
      if(tab===1)selectExternal(hit.id);
    });
  }
  function mode(fleet){
    if(fleet===bridge.active)return;
    $("fleet").hidden=!fleet;
    $("fleetMode").setAttribute("aria-pressed",fleet);
    $("instanceMode").setAttribute("aria-pressed",!fleet);
    $("treeVersion").hidden=fleet;
    $("notice").hidden=true;
    if(fleet){bridge.enter();render();}
    else bridge.leave();
  }
  $("instanceMode").onclick=()=>mode(false);
  $("fleetMode").onclick=()=>mode(true);
  $("fleetMode").disabled=false;
  $("masterInfo").replaceChildren(masterCandidate(cases[version],cuts[version]));
}
