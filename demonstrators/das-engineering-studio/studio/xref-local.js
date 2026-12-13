import refs from "./local-sources.js";
import {$,readPackage,element,paragraph,button,choices,fields,card,details,source} from "./xref-ui.js";

const vector=v=>v?"("+v.join(", ")+") мкм":"UNKNOWN";
const interval=v=>"["+v.join(", ")+"] мкм";
const times=e=>"t_state "+e.t_state+" · t_known "+e.t_known;
const control=refs["control-result"],receipt=refs["intervention-receipt"];

function verifyCuts(data){
  const cuts=data["intervention-receipt"].cuts,fixture=data.fixture;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  return data["control-result"].slices.map((s,k)=>{
    const cut=cuts[k],e=s.event;
    if(k!==cut.tick || k!==s.tick || !same(s.identity,fixture.identity) ||
       !same(s.reference_datum,fixture.spatial) ||
       !same(s.evidence.map(r=>r.id),cut.evidence) ||
       !same(s.history.map(r=>r.id),cut.history) ||
       !same(s.damage_history.map(m=>m.revision),cut.D.map(m=>m.revision)) ||
       !same(s.current_model.quantity?.representation.values??null,cut.C) ||
       !same(e.before?.thickness?.representation.values??null,cut.before) ||
       !same(e.corrosion?.quantity?.representation.values??null,cut.corrosion) ||
       !same(e.removed_remaining_metal?.quantity.representation.values??null,cut.removal) ||
       s.evidence.some(r=>r.t_known>k) || s.authorization!==false || s.RETURN_READY!==false)
      throw Error("Несогласованные источники I");
    return s;
  });
}

function models(s,data){
  const base="/slices/"+s.tick;
  const items=[...s.damage_history];
  if(s.current_model.id)items.push(s.current_model);
  const cards=items.map((m,i)=>{
    const a=m.assessment,q=m.quantity;
    return card(m.id+"@"+m.revision+(m.id==="D"?"  ·  Утрата":"  ·  Остаточная толщина"),
      paragraph(times(m)),element("strong",vector(q.representation.values)),
      fields({"Основание":a.evidence_ids.join(", "),"Статус":q.status+" / "+q.representation.kind,
        "Гарантия величины":q.guarantee,[a.query]: "sufficient = "+(a.sufficient??"UNKNOWN"),
        "Гарантия оценки":a.guarantee}),
      source(control,base+(m.id==="D"?"/damage_history/"+i:"/current_model"),m));
  });
  if(!s.current_model.id)cards.push(paragraph("C и I1 недоступны на этом срезе."));
  if(s.event.id){
    const e=s.event;
    cards.push(card("I1 · Условное снятие",paragraph(times(e)+" · "+e.source+" · без замены и добавления"),
      fields({"До":vector(e.before.thickness?.representation.values),
        "Коррозия":vector(e.corrosion.quantity?.representation.values),
        "Снято · E-op":vector(e.removed_remaining_metal.quantity.representation.values),
        "После · G1 · E-post":vector(e.after.thickness.representation.values),
        residual_damage:"UNKNOWN"}),
      paragraph(e.before.source?e.before.source+" — один источник для D@2, состояния до и коррозии. Потерю повторно не вычитать.":"Раннее состояние из C не восстанавливается."),
      source(control,base+"/event",e)));
  }
  if(s.tick===2){
    const m=data["intervention-receipt"].metrics;
    const variant=v=>interval([v.min_um,v.min_um])+" · E="+v.E+" · прирост "+v.delta_lower_um+" мкм";
    cards.push(details("Отдельное сравнение · scalar-only",
      paragraph("Без независимой C. Два размещения максимумов 200 и 100 мкм. Принятый синтетический результат."),
      fields({"Базис":interval(m.scalar_only_baseline_um),"Совпадение":variant(m.overlap),"Раздельно":variant(m.disjoint)}),
      paragraph("Полная I отдельно. C известна с tick 1, "+interval(m.full_fixture_C.baseline_um)+". Ширина 0, E неприменима, прирост от поздней D — 0 мкм."),
      source(receipt,"/metrics",m)));
  }
  return [paragraph("Номинал N0 "+vector(data.fixture.nominal_um)+". Порядок ячеек 0, 1. Точность 0 относится только к условной арифметике."),source(refs.fixture,"/nominal_um",data.fixture.nominal_um),...cards];
}

function grounds(f,ec){
  const group=(ref,obj,paths)=>paths.map(k=>details(k+" · "+Object.keys(obj[k]).join(" · "),
    ...Object.entries(obj[k]).map(([id,item])=>source(ref,"/"+k+"/"+id,item))));
  return [
    card("I · Q_hist · оценка не запущена",
      paragraph("Минимальная остаточная толщина заданной области. Скрытая форма и трещина UNKNOWN. Для нового прохода нужны существенные основания и проверка применимости."),
      source(refs.fixture,"/hist_gate",f.hist_gate),source(refs.fixture,"/hist_definition",f.hist_definition),
      ...group(refs.fixture,f,["requirements","obligations"])),
    card("EC · Q_admit · отдельный запрос",paragraph(ec.request_id+" · "+ec.request_revision+" · "+ec.outcome),
      paragraph("Нижняя обшивка фюзеляжа. Нет связи с TEST-PIT или крылом G7. Фактические ID, N/H/D, критерий и U — UNKNOWN."),
      paragraph("E1. В объявленном семействе устье не определяет скрытую форму. E2. Свидетельств недостаточно. Невозможность допуска не доказана."),
      fields({authorization:ec.authorization,RETURN_READY:ec.return_ready,"Горизонт":ec.verified_horizon}),
      source(refs.context,"/query",ec.query),source(refs.context,"/sorry",ec.sorry),
      ...group(refs.context,ec,["requirements","dependencies","obligations","return_criteria"]),
      paragraph("R и PO открыты. G1–G4 приведены для просмотра, проверка не выполняется."))];
}

function observation(s,drafts,notes,render){
  const k=s.tick,o=s.evidence.find(e=>e.id==="O0");
  const sketch=element("div",null,"x-sketch");
  for(const path of s.reference_datum.paths)sketch.append(element("span","TEST-TREE / "+path));
  const body=card("O0 · Питтинг",paragraph(times(o)+" · "+o.source),
    paragraph("Условный эскиз G0 · две ячейки без масштаба. Контур и положение устья не заданы."),sketch,
    fields({"Устье · мм, мм²":"UNKNOWN","Глубина · мкм":"UNKNOWN","Фото":"UNKNOWN","Квалификация":o.qualification,
      "Метод":o.method,"Неопределённость":o.uncertainty}),source(refs.fixture,"/evidence/0",o));
  if(!drafts.has(k)){
    body.append(button("annotate","Добавить аннотацию",()=>{drafts.set(k,"");render();}));
  }else{
    const field=element("textarea");field.id="annotation";field.maxLength=400;field.value=drafts.get(k);
    field.placeholder="Комментарий к области O0";
    field.oninput=()=>drafts.set(k,field.value);
    const confirm=element("input");confirm.type="checkbox";confirm.id="confirmI";
    const label=element("label",null,"check");label.append(confirm,"Подтверждаю TEST-PANEL / TEST-SURFACE · TEST-TREE T1 / 0, 1 · G0 · tick "+k);
    const status=element("p",null,"x-alert");status.setAttribute("role","status");status.id="writeStatus";
    const save=button("saveI","Сохранить в I",()=>{
      if(!confirm.checked||!field.value.trim()){status.textContent="Введите текст и подтвердите область I.";return;}
      notes.push({type:"demo_annotation",revision:notes.filter(n=>n.cut===k).length+1,identity:s.identity,datum:s.reference_datum,
        source:"fixture/O0",observation:o,cut:k,text:field.value.trim(),qualification:null});
      drafts.delete(k);render();
    });
    body.append(paragraph("Аннотация в памяти вкладки. Нового измерения нет. Черновики раздельны по срезам."),field,label,
      save,button("rejectG7","Перенести на G7",()=>{status.textContent="Отказ. Нет физической привязки TEST-TREE/G0 к AIR-T1/G7. Черновик сохранён.";}),
      status);
  }
  return [body,...notes.filter(n=>n.cut===k).map(n=>details("Аннотация I · v"+n.revision+" · tick "+n.cut,paragraph(n.text),element("pre",JSON.stringify(n,null,2))))];
}

export async function mountLocal(){
  const data=await readPackage(refs),slices=verifyCuts(data);
  const drafts=new Map(),notes=[];
  let tick=0,tab=0;
  function render(){
    const s=slices[tick],panel=$("iPanel"),id=s.identity,d=s.reference_datum;
    const content=[
      ()=>observation(s,drafts,notes,render),
      ()=>models(s,data),
      ()=>[card("Версии · "+s.history.map(x=>x.id).join(" → "),
        ...s.history.map((h,i)=>source(control,"/slices/"+tick+"/history/"+i,h)),
        ...s.evidence.map(e=>details(e.id+" · "+times(e),paragraph(e.source+" · "+e.method+" · "+e.uncertainty),
          source(refs.fixture,"/evidence/"+data.fixture.evidence.findIndex(v=>v.id===e.id),e))),
        source(receipt,"/cuts/"+tick,data["intervention-receipt"].cuts[tick]))],
      ()=>grounds(data.fixture,data.context)
    ];
    const address=details("Адрес и версии · "+id.component_instance_id,
      fields({"Борт":id.aircraft_id,"Конфигурация":id.configuration_id,"Экземпляр":id.component_instance_id,
        "Поверхность":id.surface_id,"Находка":id.finding_id,"PN / slot / ATA":null,"Датум":d.frame_id,
        "Привязка":d.transform_id+" · 0 мкм только внутри I"}),
      source(refs.fixture,"/identity",id),source(refs.fixture,"/spatial",d),source(refs.fixture,"/versions",data.fixture.versions));
    panel.replaceChildren(element("h2","I  /  "+id.finding_id+"   ·   "+d.geometry_version),
      paragraph("TEST-TREE T1 / 0, 1 · мкм · tick. Самостоятельная синтетическая запись. Наложение на G7 недоступно."),
      paragraph("Срез знания · t_known ≤ "+tick),choices("tick",["0","1","2"],tick,i=>{tick=i;render();}),
      element("div",s.operational_outcome+" · authorization="+s.authorization+" · RETURN_READY="+s.RETURN_READY,"x-alert"),
      address,choices("layer",["Наблюдение","Модели D/C","История","Основания и контекст"],tab,i=>{tab=i;render();}),
      paragraph("joint_sufficient, repeat, residual_damage — UNKNOWN"),...content[tab](),
      source(control,"/slices/"+tick,s));
  }
  render();
}
