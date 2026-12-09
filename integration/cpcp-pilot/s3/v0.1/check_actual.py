# 06: independent fixed-profile intake checks, not physical validation.
from pathlib import Path
import copy, json, subprocess, hashlib, importlib.metadata, tempfile
from fractions import Fraction
from jsonschema import Draft202012Validator

p=Path(__file__).resolve().parent
load=lambda f:json.loads((p/f).read_text(encoding='utf-8'))
def blob_sha(path):
    q=path.read_bytes()
    return hashlib.sha1(b'blob '+str(len(q)).encode()+b'\0'+q).hexdigest()
for name,expected in [
    ('S3-evidence.json','526839d5c8ec08ecdea568f10ceb121d968a3d45'),
    ('S3-evidence.schema.json','7c0d99cac189ed1171f003127cacc629773337bd'),
    ('validate.mjs','38cb20dbd12c0c081b7c3d1f9799fc3fb6033f1e'),
]:
    assert blob_sha(p/name)==expected,name
q=(p/'S3-evidence.json').read_bytes()
assert len(q)==16397 and hashlib.sha256(q).hexdigest()=='c515dc12013ed4bd5e66e6300a3f5b65b34163bd41e4ca2d2f88421d272f7859'
base=load('S3-evidence.json'); schema=load('S3-evidence.schema.json')
Draft202012Validator.check_schema(schema)
validator=Draft202012Validator(schema)
validator.validate(base)
mutations=[
 ('wrong_case',['case'],'C2'),
 ('wrong_card',['card'],'03-PIT-CAND-01 v0.13'),
 ('wrong_source_commit',['source_commit'],'0'*40),
 ('wrong_run',['records','NX-H040-Z12','run_ref'],'h0413_z12'),
 ('wrong_archive',['records','NX-H0413-Z12','raw_archive','sha256'],'0'*64),
 ('wrong_units',['records','NX-H040-Z12','sampled_VM_max','unit'],'Pa'),
 ('wrong_mesh',['records','NX-H0413-Z12','CHEXA_count'],37631),
 ('missing_output',['records','NX-H040-Z12','sampled_VM_max'],None),
 ('physical_endpoint',['records','NX-H0413-Z12','scope'],'physical endpoint'),
 ('sampled_as_bound',['records','NX-H040-Z12','sampled_VM_max','guarantee'],'conditional_bound'),
 ('assumed_as_measured',['records','S1-BOUND','initial_depth','status'],'measured'),
 ('drop_condition',['records','S1-BOUND','conditions'],['tau_D>0; tau_D numerical value unknown']),
 ('unknown_to_zero',['records','MECH-CERT-CONDITION','L','representation'],{'kind':'scalar','value':0}),
 ('shape_coverage',['records','FE-GEOMETRY','shape_coverage_proven'],True),
 ('M2_promoted',['records','MECH-CERT-CONDITION','M2_accepted'],True),
 ('accepted',['records','S1-BOUND','status'],'accepted'),
 ('aircraft',['aircraft_id'],'DEMO-A'),
 ('calendar',['records','S1-BOUND','origin'],'2026-12-09T00:00:00Z'),
 ('N',['N_cycles'],100),('H',['H_flight_hours'],100),('D',['D_utc'],'2026-12-15T00:00:00Z'),
 ('verified_horizon',['verified_horizon'],15552000),('infinite_RUL',['RUL'],'infinite'),
 ('certified_admit',['outcome'],'CERTIFIED_ADMIT'),('repair',['outcome'],'REPAIR'),
 ('full_no_crossing',['records','S1-BOUND','outcome'],'NO_CROSSING_THROUGH_T'),
 ('drop_open',['open_obligations'],[x for x in base['open_obligations'] if x!='H_HORIZON'])]
def node(arg):
    r=subprocess.run(['node',str(p/'validate.mjs'),str(arg)],capture_output=True,text=True)
    return r.returncode,json.loads(r.stdout)
code,selftest=node('--self-test')
assert code==0 and selftest['passed']==selftest['total']==26
code,instance=node(p/'S3-evidence.json')
assert code==0 and instance=={'valid':True,'errors':[]}
results=[]
with tempfile.TemporaryDirectory() as tmp:
    path_out=Path(tmp)/'mutation.json'
    for name,path,value in mutations:
        x=copy.deepcopy(base);target=x
        for k in path[:-1]: target=target[k]
        if name=='missing_output':del target[path[-1]]
        else: target[path[-1]]=value
        path_out.write_text(json.dumps(x),encoding='utf-8')
        rc,jr=node(path_out);pe=list(validator.iter_errors(x))
        ok=rc==1 and jr['valid'] is False and len(jr['errors'])>0 and bool(pe)
        results.append({'name':name,'pass':ok,'node_exit':rc,'node_error':jr['errors'][0] if jr['errors'] else None,'jsonschema_error_path':list(pe[0].absolute_path) if pe else None})
        assert ok,name
s=base['records']['S1-BOUND'];d=Fraction(s['depth_upper_exact']);h=Fraction(s['residual_thickness_lower_exact'])
assert d+h==1 and d<=Fraction(s['depth_upper_outward']) and h>=Fraction(s['residual_thickness_lower_outward']) and s['time_window_s']==[0,180*86400]
assert d==Fraction('0.400')+Fraction('9.705589e-6')*Fraction('0.024')*15552000*1000/(3*Fraction('96485.33212'))
assert Fraction(base['records']['FE-GEOMETRY']['F_inverse_minus_I_norm_upper_exact'])<Fraction(base['records']['FE-GEOMETRY']['F_inverse_minus_I_norm_outward'])
assert Fraction(base['records']['FE-GEOMETRY']['detJ_lower_exact'])>0
print(json.dumps({'node':subprocess.check_output(['node','--version'],text=True).strip(),'jsonschema':importlib.metadata.version('jsonschema'),'self_test':selftest,'instance':instance,'actual_mutations':results,'exact_arithmetic':True},indent=2))
