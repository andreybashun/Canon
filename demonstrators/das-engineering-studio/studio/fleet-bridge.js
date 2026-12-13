// Only the renderer, G7 meshes and camera controls are shared. V owns a fixed
// L1 projection, independent of instance expansion, selection and visibility.
import {constructionOctants as paths} from "./space.js";
import {$} from "./xref-ui.js";

export function fleetBridge(view,space,refresh){
  let instance,fleet,select;
  const pose=()=>({eye:view.camera.position.clone(),target:view.controls.target.clone(),rotation:view.camera.quaternion.clone()});
  function restore(p){
    view.camera.position.copy(p.eye);view.controls.target.copy(p.target);
    view.camera.quaternion.copy(p.rotation);view.camera.updateMatrixWorld();
    view.cameraChanged();
  }
  return {
    get active(){return !!instance;},
    enter(){
      instance=pose();
      $("workspace").classList.add("fleet-open");
      $("tooltip").hidden=true;
      if(fleet)restore(fleet);
      else view.look([0,.15,-.35],39,[.56,1.25,1]);
    },
    leave(){
      fleet=pose();$("workspace").classList.remove("fleet-open");
      restore(instance);instance=null;refresh();
    },
    pick(hit){select?.(hit);},
    draw(tab,cut,index,external,choose){
      const damage=tab===0,factors=tab===1;
      select=choose;
      // Use only depth-two addresses for V. No per-child scores or evidence.
      const roots=damage?[paths[index]]:[];
      view.setState({space,domain:"surface",mode:"cell",level:1,expanded:new Set(),roots,
        hidden:[],isolate:false,hideInactive:false,region:{roots,belt:[]},filtered:false,
        showBelt:false,lattice:damage,aircontext:true,voxels:false,representation:"surface",
        matches:()=>true,contextOnly:()=>false,selected:null,section:"",
        atlas:damage?{scores:cut.scores,zone:cut.zone,index}:null,
        exterior:factors?external:null,fleet:true});
    }
  };
}