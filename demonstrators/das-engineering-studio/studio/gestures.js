// Capture Shift + primary before OrbitControls receives the pointer.
export function bindSelection(view,{onClick,onFrame,onHover}){
  const {canvas}=view,box=document.getElementById("marquee");
  let drag=null,down=null,pending=0;
  const position=e=>[e.clientX,e.clientY];
  function preview(){
    pending=0;if(!drag)return;
    const {start,end,shell}=drag,rect=canvas.getBoundingClientRect();
    const paths=shell.inFrame(start,end);
    shell.preview=new Set(paths);shell.restyle();view.schedule();
    box.hidden=false;
    Object.assign(box.style,{left:Math.min(start[0],end[0])-rect.left+"px",
      top:Math.min(start[1],end[1])-rect.top+"px",width:Math.abs(start[0]-end[0])+"px",
      height:Math.abs(start[1]-end[1])+"px"});
    box.classList.toggle("crossing",end[0]<start[0]);
    box.querySelector("span").textContent=(end[0]<start[0]?"Пересечение":"Внутри")+" · "+paths.length;
    return paths;
  }
  function finish(){
    if(!drag)return;
    const id=drag.id;drag=null;down=null;cancelAnimationFrame(pending);pending=0;
    box.hidden=true;view.shell.preview.clear();view.shell.restyle();view.schedule();view.controls.enabled=true;
    if(canvas.hasPointerCapture(id))canvas.releasePointerCapture(id);
  }
  canvas.addEventListener("pointerdown",e=>{
    if(e.button!==0)return;
    down=position(e);
    if(!e.shiftKey || view.state.mode==="object")return;
    e.preventDefault();e.stopImmediatePropagation();view.controls.enabled=false;
    drag={id:e.pointerId,start:down,end:down,shell:view.shell};canvas.setPointerCapture(e.pointerId);
    view.highlight(null);onHover(null);
  },true);
  canvas.addEventListener("pointermove",e=>{
    if(drag){
      if(e.pointerId!==drag.id)return;
      e.stopImmediatePropagation();drag.end=position(e);
      if(!pending)pending=requestAnimationFrame(preview);
      return;
    }
    const hit=e.buttons?null:view.pick(e);
    view.highlight(hit);onHover(hit,e);
  },true);
  canvas.addEventListener("pointerup",e=>{
    if(drag && drag.id===e.pointerId){
      e.stopImmediatePropagation();drag.end=position(e);
      const paths=drag.shell.inFrame(drag.start,drag.end);
      const click=Math.hypot(e.clientX-drag.start[0],e.clientY-drag.start[1])<4;
      finish();
      if(click){const hit=view.pick(e);if(hit)onClick(hit,true,e.altKey);}
      else if(paths.length)onFrame(paths,e.ctrlKey||e.metaKey);
      return;
    }
    if(e.button===0 && down && Math.hypot(e.clientX-down[0],e.clientY-down[1])<4){
      const hit=view.pick(e);if(hit)onClick(hit,e.ctrlKey||e.metaKey||e.shiftKey,e.altKey);
    }
    down=null;
  },true);
  const clear=()=>{view.highlight(null);onHover(null);};
  canvas.addEventListener("pointerleave",clear);
  for(const type of ["pointercancel","lostpointercapture"])canvas.addEventListener(type,e=>{
    if(e.pointerId===drag?.id)finish();down=null;
  });
  window.addEventListener("keydown",e=>{if(e.key==="Escape" && drag){e.preventDefault();finish();}});
  window.addEventListener("blur",finish);
  return clear;
}
