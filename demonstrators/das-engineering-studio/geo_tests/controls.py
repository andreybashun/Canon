"""02 matrix, finite R input controls only, no full BUILD."""
from geo_core.recipe import ROWS, inventory, IDENTITY
from geo_core.basis import save, sha
from geo_core.inventory import membership


def run(out, source):
    cases = []
    def check(key, expected, actual, fixture):
        cases.append(dict(id=key,expected=expected,actual=actual,fixture=fixture,
                          status='PASS' if expected==actual else 'FAIL'))
    forward = sha(source/'recipe.json')
    reverse = save(out/'reversed.json',inventory(ROWS[::-1]))
    check('B01/order',forward,reverse,'reverse 12')
    for i,r in enumerate(ROWS,1):
        placement = [1,0,0,0, 0,1,0,0, 0,0,1,0]
        if i==9:
            placement = [1,0,0,80, 0,1,0,3, 0,0,1,90]
        if i==10:
            placement = [0,0,1,104, 0,1,0,3, -1,0,0,110]
        key = f'O{i:02}'
        sides = ['X-','X+','Y-','Y+','Z-','Z+']
        if i==7:
            sides = [p+'/'+s for p in ('F1','F2','BR') for s in sides if p=='BR' or s!='Y+']
        if i>=11:
            sides = ['X-','X+','CYL-OUT']+(['CYL-IN'] if i==12 else [])
        expected = [key,f'S{i:02}','P-AGG' if i in (9,10) else f'P{i:02}',
                    'g1',placement, sorted(key+'/'+s for s in sides)]
        actual = [r['id'],r['slot'],r['pn'],r['revision'],list(r['placement']),sorted(r['selectors'])]
        check('B01/'+key,expected,actual,'passport 2')
    check('B01/complete',[True,4095,False,'mm','CAD-REF-R1'],
          [inventory(ROWS)['complete']]+[inventory(ROWS)['frame'][field]
          for field in ('complete_mask','parent_material','unit','release')],'CAD-REF-R1')
    def query(key, ends, rows, expected, complete=None, qualified=True):
        if complete is None:
            complete = inventory(rows)['complete']
        q = tuple((l*32768,h*32768,False) for l,h in ends)
        actual = membership(q,rows,complete=complete,qualified=qualified)
        check('B03/'+key,dict(zip(('status','inner','outer'),expected)),actual,
              dict(q_mm=ends,complete=complete,qualified=qualified,order=[r['id'] for r in rows]))
    agg = [(85,86),(6,7),(95,96)]
    empty = [(-10,-9)]*3
    query('missing-O09',agg,ROWS[:8]+ROWS[9:],('UNKNOWN',[],[]))
    query('missing-disclosure',empty,ROWS,('UNKNOWN',[],[]),False)
    query('unqualified',empty,ROWS,('UNKNOWN',[],[f'O{i:02}' for i in range(1,13)]),True,False)
    query('singleton',[(10,11),(1,3),(10,11)],ROWS,('UNKNOWN',[],['O01']))
    # Negative mutation, O10 uses O09's placement and geometric support.
    twin = dict(ROWS[8],id='O10',slot='S10',source='negative/T2-to-T1',
                selectors={s.replace('O09','O10'):v for s,v in ROWS[8]['selectors'].items()})
    mutation = ROWS[:9]+(twin,)+ROWS[10:]
    query('coincident',agg,mutation,('CONFLICT',['O09','O10'],['O09','O10']),True)
    check('B03/indistinguishable', [True,True,True],
          [twin['boxes']==ROWS[8]['boxes'],twin['id']!=ROWS[8]['id'],
           twin['slot']!=ROWS[8]['slot']],'coincident exact covers, separation impossible')
    for case in cases:
        print(case['id'],case['status'])
    return dict(status='PASS' if all(c['status']=='PASS' for c in cases) else 'FAIL',
                cases=cases,source=forward,scope='finite R inputs only')
