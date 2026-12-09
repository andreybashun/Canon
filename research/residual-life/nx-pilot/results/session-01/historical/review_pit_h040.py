"""NX-MECH-01 two-run ASCII review, limited to uploaded flat/base and pit_h040/base.
Not a generic Nastran parser, an OP2 decoder, or a solver/physical certificate.
Usage: python review_pit_h040.py --flat FLAT.zip --pit PIT.zip --out REVIEW.json
The local region mean is an exploratory proposal for subsequent mesh comparison,
not a retroactively established acceptance criterion for the completed runs.
"""
from pathlib import Path
from collections import Counter
from decimal import Decimal as D
import argparse, hashlib, json, re, math, zipfile, tempfile
def require(x,msg):
 if not x: raise ValueError(msg)
def num(s): return D(s or '0')
def deck(path):
 lines=path.read_text(encoding='latin1').splitlines(); begin=lines.index('BEGIN BULK'); head=[s.strip() for s in lines[:begin] if s.strip() and not s.startswith('$')]; cards=[]; i=begin+1
 while i<len(lines):
  line=lines[i]; i+=1
  if not line.strip() or line.startswith('$'): continue
  if line.startswith('ENDDATA'): break
  if ',' in line:
   fields=line.split(','); name=fields.pop(0)
   if name=='CHEXA':
    mark=fields.pop(); following=lines[i].split(','); i+=1;require(following.pop(0)==mark,'bad continuation');fields+=following
  else:
   name=line[:8].strip(); w=16 if name.endswith('*') else 8;fields=[line[j:j+w].strip() for j in range(8,72,w)]
   if name in ('GRID*','CHEXA'):
    following=lines[i];i+=1;require(following.startswith('*' if name=='GRID*' else '+'),'bad continuation'); fields += [following[j:j+w].strip() for j in range(8,72,w)]
   name=name.rstrip('*')
  while fields and not fields[-1]: fields.pop()
  cards.append((name,fields))
 grids={}; elems={}; spc={}; forces={}; mats={}; props={}; params={}; counts=Counter()
 for name,a in cards:
  counts[name]+=1
  if name=='GRID':
   k=int(a[0]);require(k not in grids and num(a[1])==0 and all(num(s)==0 for s in a[5:]),'GRID coord/extra');grids[k]=tuple(num(s) for s in a[2:5])
  elif name=='CHEXA':
   k=int(a[0]);require(k not in elems and len(a)==10,'CHEXA');elems[k]=tuple(map(int,a[1:]))
  elif name=='SPC':
   require(len(a)==4 and a[0]=='1','SPC')
   for c in a[2]:
    k=(int(a[1]),int(c));require(k not in spc,'duplicate SPC');spc[k]=num(a[3])
  elif name=='FORCE':
   require(len(a)==7 and a[0]=='10' and num(a[2])==0,'FORCE');k=int(a[1]);require(k not in forces,'duplicate FORCE');forces[k]=tuple(num(a[3])*num(s) for s in a[4:])
  elif name=='MAT1':
   k=int(a[0]);require(k not in mats and (not a[2]) and all(num(s)==0 for s in a[4:]),'MAT1 extra');mats[k]=(num(a[1]),num(a[3]))
  elif name=='PSOLID':
   k=int(a[0]);require(k not in props and all(s in ('','0','SMECH') for s in a[2:]),'PSOLID extra');props[k]=int(a[1])
  elif name=='PARAM':
   require(len(a)==2 and a[0] not in params,'PARAM');params[a[0]]=a[1]
  else: raise ValueError('unknown card '+name)
 return dict(head=head,grids=grids,elems=elems,spc=spc,forces=forces,mats=mats,props=props,params=params,counts=counts)
def review(archive, case, stem):
 with tempfile.TemporaryDirectory() as tmp:
  p=Path(tmp)
  def sha(data): return hashlib.sha256(data).hexdigest()
  with zipfile.ZipFile(archive) as z:
   names=z.namelist(); require(len(names)==len(set(names)), 'duplicate ZIP paths')
   require(z.testzip() is None, 'CRC failure')
   roots={n.split('/')[0] for n in names}; require(len(roots)==1,'multiple ZIP roots')
   root=roots.pop()+'/'; manifest=json.loads(z.read(root+'RETURN-MANIFEST.json'))
   require(len(manifest['files'])==len({x['path'] for x in manifest['files']}),'duplicate manifest paths')
   require(set(names)=={root+x['path'] for x in manifest['files']}|{root+'RETURN-MANIFEST.json'},'manifest coverage')
   for x in manifest['files']:
    rel=x['path']; target=(p/rel).resolve(); require(target.is_relative_to(p),'unsafe path')
    data=z.read(root+rel); require(len(data)==x['bytes'] and sha(data)==x['sha256'],'manifest mismatch '+rel)
    target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(data)
  read=lambda rel:json.loads((p/rel).read_text(encoding='utf-8-sig'))
  filehash=lambda rel:sha((p/rel).read_bytes())
  record=read('job.json'); capture=read('capture.json'); inspection=read('inspection.json')
  require(record['job_id']==manifest['job_id']==root.rstrip('/') and record['case']==case and record['mesh']=='base','job identity')
  require(capture['actual_job_stem']==stem,'stem identity')
  for rel,h in record['frozen_sha256'].items(): require(filehash(rel)==h,'frozen mismatch')
  for x in capture['files']:
   require(filehash(x['path'])==x['sha256'] and (p/x['path']).stat().st_size==x['bytes'] and x['source_mtime_utc']>=record['created_utc'],'captured mismatch/stale')
  require(not inspection['frozen_input_errors'] and not inspection['captured_or_submitted_file_changes'] and not inspection['possible_stale_outputs'],'inspection mismatch')
  a=deck(p/record['input']); b=deck(p/f'solver/{stem}.dat')
  require(set(a['grids'])==set(b['grids']),'GRID identity')
  for k in ('elems','spc','forces','mats','props'): require(a[k]==b[k],'bulk data differs: '+k)
  require(a['params']=={'POST':'-1'},'unexpected input PARAM')
  expected={'OIBULK':'YES','OMACHPR':'YES','POST':'-1','POSTEXT':'YES','UNITSYS':'N-MM-C'}
  if case=='pit_h040': expected['PRGPST']='YES'
  require(b['params']==expected,'unexpected submitted PARAM')
  require('SOL 101' in b['head'] and 'SUBCASE 1' in b['head'] and 'SPC = 1' in b['head'] and 'LOAD = 10' in b['head'],'control mismatch')
  delta=[max(abs(x[j]-b['grids'][n][j]) for n,x in a['grids'].items()) for j in range(3)]
  changed=sum(a['grids'][n]!=b['grids'][n] for n in a['grids'])
  # Report observed rounding, do not silently equate the two decks.
  f=(p/f'solver/{stem}.f06').read_text(encoding='latin1').splitlines()
  require(sum('END OF JOB' in s for s in f)==1,'end marker')
  require(not any(re.search(r'(?:USER|SYSTEM)\s+FATAL\s+MESSAGE|FATAL\s+ERROR|\*{3}\s*FATAL',s,re.I) for s in f),'fatal diagnostic')
  require(any('VERSION -   11.0' in s for s in f),'version')
  subcases={int(m[1]) for s in f for m in [re.match(r'^0\s+SUBCASE\s+(\d+)\s+SUBCASE\s+\d+\s*$',s)] if m}
  require(subcases=={1},'subcase mismatch')
  log=(p/f'solver/{stem}.log').read_text(encoding='latin1')
  require('Linear static analysis completed.' in log and 'NX Nastran finished' in log,'native log completion')
  real=re.search(r'^Real:\s+([\d.]+) seconds',log,re.M);require(real is not None,'runtime')
  tables={k:{} for k in ('u','load','reaction')};current=None;stress={}; eid=None;loc=None;part=None;lines={};header=Counter();
  for n,s in enumerate(f,1):
   if 'D I S P L A C E M E N T   V E C T O R' in s: current='u';continue
   if 'L O A D   V E C T O R' in s: current='load';continue
   if 'F O R C E S   O F   S I N G L E - P O I N T   C O N S T R A I N T' in s: current='reaction';continue
   if 'S T R E S S E S   I N   H E X A H E D R O N' in s: current='stress';continue
   if current in tables:
    v=s.split()
    if len(v)==8 and v[0].isdigit() and v[1]=='G':
     k=int(v[0]);require(k not in tables[current],f'duplicate {current}/{k}');tables[current][k]=(tuple(float(x) for x in v[2:]),n)
   if current=='stress':
    m=re.fullmatch(r'0\s+(\d+)\s+(\d+)GRID CS\s+(\d+) GP\s*',s)
    if m:
     eid,cid,ng=map(int,m.groups());require(cid==0 and ng==8 and eid not in stress,'stress block');stress[eid]={};loc=None;continue
    m=re.match(r'^0\s+(CENTER|\d+)\s+X\s+(\S+)\s+XY\s+(\S+)\s+A\s+',s)
    if m:
     loc=m[1] if m[1]=='CENTER' else int(m[1]);require(eid is not None and loc not in stress[eid], 'stress duplicate location');stress[eid][loc]=[float(m[2]),float(m[3]),None,None,None,None,n];continue
    m=re.match(r'^\s+([YZ])\s+(\S+)\s+(YZ|ZX)\s+(\S+)\s+[BC]\s+',s)
    if m:
     require(loc is not None,'orphan stress component');j=2 if m[1]=='Y' else 4;require(stress[eid][loc][j] is None,'duplicate component');stress[eid][loc][j:j+2]=[float(m[2]),float(m[4])];continue
  require(all(all(math.isfinite(x) for x in row[0]) for table in tables.values() for row in table.values()),'nonfinite vector')
  print('vectors',[(k,len(v),min(v),max(v)) for k,v in tables.items()]);
  require(set(tables['u'])==set(b['grids']),'u coverage');require(set(tables['load'])==set(b['forces']),'load coverage');require(set(tables['reaction'])=={n for n,c in b['spc']},'reaction coverage');require(set(stress)==set(b['elems']),'stress element coverage');
  for e,vals in stress.items():
   require(set(vals)=={'CENTER',*b['elems'][e][1:]},f'corner coverage {e}');require(all(all(isinstance(x,float) and math.isfinite(x) for x in vals_) for vals_ in (v[:6] for v in vals.values())),f'nonfinite/missing stress {e}')
  print('stress elements',len(stress),'locations',sum(map(len,stress.values())))
  for k in ('load','reaction'):print(k,'sum', [math.fsum(v[0][j] for v in tables[k].values()) for j in range(6)])
  for k,(x,_) in tables['load'].items():require(max(abs(v-float(w)) for v,w in zip(x,b['forces'][k]))<1e-7,'load mismatch')
  print('rot max',max(abs(v) for x,_ in tables['u'].values() for v in x[3:]))
  print('fixed max',max(abs(tables['u'][n][0][c-1]) for n,c in b['spc']))
  rows=[(e,l,v) for e,ls in stress.items() for l,v in ls.items()]
  centres=[r for r in rows if r[1]=='CENTER']
  def vm(v):
   x,xy,y,yz,z,zx=v[:6]; return math.sqrt(((x-y)**2+(y-z)**2+(z-x)**2)/2+3*(xy**2+yz**2+zx**2))
  def extreme(rr,key,fun):
   e,l,v=fun(rr,key=lambda r:key(r[2])); ids=b['elems'][e][1:]
   xyz=[float(t) for t in b['grids'][l]] if l!='CENTER' else [sum(float(b['grids'][n][j]) for n in ids)/8 for j in range(3)]
   return {'value_MPa':key(v),'element':e,'location':l,'xyz_mm':xyz,'f06_line':v[6]}
  F=[math.fsum(v[0][j] for v in tables['load'].values()) for j in range(6)]
  R=[math.fsum(v[0][j] for v in tables['reaction'].values()) for j in range(6)]
  work=math.fsum(math.fsum(v[0][j]*tables['u'][n][0][j] for j in range(3)) for n,v in tables['load'].items())
  require(F[0]!=0,'zero load')
  # F dot u uses the printed fields; compliance normalized by resultant force squared.
  q=[]
  for e,conn in b['elems'].items():
   pts=[b['grids'][n] for n in conn[1:]]; cx=sum(t[0] for t in pts)/8; cy=sum(t[1] for t in pts)/8
   if -D('.2')<cx<D('.2') and -D('.2')<cy<D('.2'):
    # Structured vertical CHEXA: exact volume for bilinear top/bottom height.
    require(all(pts[j][:2]==pts[j+4][:2] for j in range(4)),'not structured vertical element')
    require(all(-D('.2')<=t[0]<=D('.2') and -D('.2')<=t[1]<=D('.2') for t in pts),'region cut element')
    vol=(max(t[0] for t in pts)-min(t[0] for t in pts))*(max(t[1] for t in pts)-min(t[1] for t in pts))*sum(pts[j+4][2]-pts[j][2] for j in range(4))/4
    require(vol>0,'nonpositive region volume'); q.append((e,float(vol),stress[e]['CENTER'][0],vm(stress[e]['CENTER'])))
  V=math.fsum(x[1] for x in q);require(V>0,'empty region')
  starts=[i for i,s in enumerate(f) if 'G R I D   P O I N T   S I N G U L A R I T Y' in s]
  sing=[(i+1,s.strip()) for i,s in enumerate(f) if 'SINGULARITIES FOUND' in s]
  autos=None
  if starts:
   stop=next(i for i,s in enumerate(f) if 'SINGULARITIES FOUND USING' in s)
   recs=[(int(m[1]),int(m[2])) for s in f[starts[0]:stop] for m in [re.fullmatch(r'\s*(\d+)\s+G\s+(\d+)\s+\S+\s+BF\s+F\s+SB\s+S\s+\*\s*',s)] if m]
   require(len(recs)==len(set(recs))==3*len(b['grids']) and set(recs)=={(n,j) for n in b['grids'] for j in (4,5,6)},'unexpected elimination records')
   autos={'records':len(recs),'by_DOF':{i:sum(j==i for n,j in recs) for i in range(1,7)},'table_lines':[starts[0]+1,stop],'rotations_only':True}
  require(case!='pit_h040' or autos is not None,'missing PRGPST table')
  geom=[(i+1,s.strip()) for i,s in enumerate(f) if 'PRODUCED LARGEST  ASPECT RATIO' in s or 'PRODUCED SMALLEST FACE WARP' in s or re.match(r'^ HEXA\s+N/A\s+\d+\s+N/A',s)]
  eps=next(({'line':i+2,'values':f[i+1].split()} for i,s in enumerate(f) if 'EXTERNAL WORK' in s and 'EPSILON' in s),None)
  return {'case':case,'job_id':record['job_id'],'archive_sha256':sha(Path(archive).read_bytes()),'checked_manifest_files':len(manifest['files']),'source_sha256':{rel:filehash(rel) for rel in [record['input'],f'solver/{stem}.dat',f'solver/{stem}.f06',f'solver/{stem}.log']},'native_log_complete':True,'runtime_seconds':float(real[1]),'physical_bulk_equal_except_coordinates':True,'changed_grid_coordinates':changed,'max_coordinate_delta_mm':[float(d) for d in delta],'source_and_submitted_params':[a['params'],b['params']],'coverage':{'GRID':len(tables['u']),'load_GRID':len(tables['load']),'reaction_GRID':len(tables['reaction']),'CHEXA':len(stress),'stress_locations':len(rows),'centres':len(centres),'constrained_translational_DOF':len(b['spc']),'stress_representation':'basic GRID CS 0; element centre and eight corner records per CHEXA; no additional nodal averaging'},'autospc':autos,'singularities':sing,'geometry_test_lines':geom,'epsilon_and_external_work_printed':eps,'applied_vector_sum':F,'reaction_vector_sum':R,'balance_x_N':F[0]+R[0],'work_Fdotu_Nmm':work,'compliance_mm_per_N':work/F[0]**2,'effective_displacement_mm':work/F[0],'strain_energy_derived_Nmm':work/2,'sigma_xx_max_all':extreme(rows,lambda v:v[0],max),'sigma_xx_min_all':extreme(rows,lambda v:v[0],min),'sigma_xx_max_centres':extreme(centres,lambda v:v[0],max),'von_mises_max_all':extreme(rows,vm,max),'von_mises_max_centres':extreme(centres,vm,max),'exploratory_region':{'definition':'material in fixed square footprint [-0.2,0.2] mm x [-0.2,0.2] mm, full remaining thickness; structured cells wholly inside; volume-weighted centre samples, not exact continuum average','elements':len(q),'volume_mm3':V,'sigma_xx_mean_MPa':math.fsum(x[1]*x[2] for x in q)/V,'von_mises_mean_MPa':math.fsum(x[1]*x[3] for x in q)/V}}

def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--flat',type=Path,required=True);parser.add_argument('--pit',type=Path,required=True);parser.add_argument('--out',type=Path,required=True);args=parser.parse_args()
 flat=review(args.flat,'flat','flat_s-flat'); pit=review(args.pit,'pit_h040','pit_h040_s-pit_h040')
 out={'kind':'NX_MECH_01_RESEARCH_REVIEW_NOT_CERTIFICATE','scope':'Actual returned ASCII fields from two base runs; no OP2 decode, solver binary qualification, certified mesh bound, physical or operational admission','flat':flat,'pit_h040':pit,'comparison':{'compliance_change_percent':100*(pit['compliance_mm_per_N']/flat['compliance_mm_per_N']-1),'sigma_xx_peak_ratio':pit['sigma_xx_max_all']['value_MPa']/flat['sigma_xx_max_all']['value_MPa']},'mesh_comparison_proposal':{'q':'volume-weighted centre sigma_xx in fixed footprint, as defined in exploratory_region; not a physically validated coupling quantity','relative_difference':'abs(base-refined)/abs(refined), undefined if refined is zero','compliance_threshold_relative':0.01,'q_threshold_relative':0.05,'scope':'candidate research thresholds previously proposed; spatial averaging rule specified after first base solve, before refined data; not a certificate or retroactive flat/pit acceptance'},'status':'BASE_PIT_EXECUTED_FIELDS_REVIEWED_MESH_AND_INSTALLATION_OPEN','open':['360 rounded GRID coordinates on pit import/export, no prior coordinate tolerance adopted','aspect ratio and warp exceed solver tolerance; investigate local mesh before accepting damaged mechanics','candidate q and network coupling law require agreement; refined mesh not run','no trust qualification of solver installation','independent 01 review, physical validation and operational admission open']}
 with args.out.open('x',encoding='utf-8') as s:json.dump(out,s,indent=2,ensure_ascii=False,allow_nan=False);s.write('\n')
 print(json.dumps({'status':out['status'],'comparison':out['comparison'],'out':str(args.out)},ensure_ascii=False))
if __name__=='__main__': main()
