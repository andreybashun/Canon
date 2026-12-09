import {readFileSync} from 'node:fs';
const schema=JSON.parse(readFileSync(new URL('./S3-evidence.schema.json',import.meta.url),'utf8'));
function validate(schema,data,path="$",errors=[]){
  function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ak=Object.keys(a),bk=Object.keys(b);return ak.length===bk.length&&ak.every(k=>Object.hasOwn(b,k)&&equal(a[k],b[k]));}
  if(Object.hasOwn(schema,"const")){if(!equal(data,schema.const))errors.push(path+": differs from fixed S3 checkpoint contract");return errors;}
  if(schema.type!=="object")throw Error("unsupported schema node "+path);
  if(data===null||typeof data!=="object"||Array.isArray(data)){errors.push(path+": expected object");return errors;}
  for(const k of schema.required)if(!Object.hasOwn(data,k))errors.push(path+"."+k+": missing");
  for(const k of Object.keys(data)){if(!Object.hasOwn(schema.properties,k))errors.push(path+"."+k+": unexpected");else validate(schema.properties[k],data[k],path+"."+k,errors);}
  return errors;
}
function selfTest(schema){
  function example(s){return Object.hasOwn(s,"const")?JSON.parse(JSON.stringify(s.const)):Object.fromEntries(Object.entries(s.properties).map(([k,v])=>[k,example(v)]));}
  const fixture=example(schema);const results=[];
  const pos=validate(schema,fixture);results.push({name:"positive fixed-snapshot fixture (test only)",pass:pos.length===0});
  const tests={
    aircraft_id:x=>x.aircraft_id="DEMO-A",
    calendar_origin:x=>x.records["S1-BOUND"].origin="2026-12-09T00:00:00Z",
    NHD:x=>x.N_cycles=100,
    admit:x=>x.outcome="CERTIFIED_ADMIT",
    verified_horizon:x=>x.verified_horizon=15552000,
    accepted:x=>x.records["S1-BOUND"].status="accepted",
    missing_record:x=>delete x.records["FE-GEOMETRY"],
    fake_tau:x=>x.records["S1-BOUND"].tau_D.representation={kind:"scalar",value:0},
    wrong_unit:x=>x.records["S1-BOUND"].depth_upper.unit="m",
    inward_round:x=>x.records["S1-BOUND"].depth_upper_outward="0.41251",
    exact_rational:x=>x.records["S1-BOUND"].depth_upper_exact="1/2",
    source_sha:x=>x.records["NX-H040-Z12"].source[0].blob_sha="0".repeat(40),
    swap_run:x=>x.records["NX-H040-Z12"].run_ref="h0413_z12",
    archive_hash:x=>x.records["NX-H0413-Z12"].raw_archive.sha256="0".repeat(64),
    sampled_to_bound:x=>x.records["NX-H040-Z12"].sampled_VM_max.guarantee="conditional_bound",
    synthetic_to_physical:x=>x.records["NX-H0413-Z12"].scope="physical endpoint",
    fe_shape:x=>x.records["FE-GEOMETRY"].shape_coverage_proven=true,
    fe_as_stress:x=>x.records["FE-GEOMETRY"].stress_bound=54,
    fake_L:x=>x.records["MECH-CERT-CONDITION"].L.representation={kind:"scalar",value:12.8},
    unknown_to_zero:x=>x.records["MECH-CERT-CONDITION"].uniform_mechanical_bound.representation={kind:"scalar",value:0},
    M2:x=>x.records["MECH-CERT-CONDITION"].M2_accepted=true,
    drop_conditions:x=>x.records["S1-BOUND"].conditions.pop(),
    wrong_case:x=>x.case="C2",
    drop_open:x=>x.open_obligations.pop()
  };
  for(const [name,mutate] of Object.entries(tests)){const x=example(schema);mutate(x);const errors=validate(schema,x);results.push({name,pass:errors.length>0,first_error:errors[0]||null});}
  // Independent exact rational outward checks, not floating-point comparisons.
  function frac(s){const [a,b]=s.split("/");return [BigInt(a),BigInt(b)];}
  function decimal(s){const [a,b=""]=s.split(".");return [BigInt(a+b),10n**BigInt(b.length)];}
  function cmp(a,b){return a[0]*b[1]-b[0]*a[1];}
  const s=fixture.records["S1-BOUND"];
  const depth=frac(s.depth_upper_exact),thickness=frac(s.residual_thickness_lower_exact);
  results.push({name:"outward upper/lower and exact thickness complement",pass:cmp(decimal(s.depth_upper_outward),depth)>=0n&&cmp(decimal(s.residual_thickness_lower_outward),thickness)<=0n&&depth[0]*thickness[1]+thickness[0]*depth[1]===depth[1]*thickness[1]});
  return results;
}
const arg=process.argv[2];
if(arg==='--self-test'){const results=selfTest(schema);console.log(JSON.stringify({passed:results.filter(x=>x.pass).length,total:results.length,results},null,2));process.exitCode=results.every(x=>x.pass)?0:1;}
else if(arg){try{const errors=validate(schema,JSON.parse(readFileSync(arg,'utf8')));console.log(JSON.stringify({valid:errors.length===0,errors},null,2));process.exitCode=errors.length?1:0;}catch(e){console.error(e.message);process.exitCode=1;}}
else{console.error('usage: node validate.mjs --self-test | <S3-evidence.json>');process.exitCode=2;}
