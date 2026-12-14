"""Finite G1-R controls. This is not the independent direction 06."""
from collections import Counter
from geo_tests.oracle import fixtures, reference, analytic_expected, LIMITS
from geo_core.recipe import ROWS, inventory
from geo_core.predicates import classify, cell
from geo_core.metrics import metrics
from geo_core.basis import save


def run(out):
    manifest = save(out/'recipe.json',inventory(ROWS))
    m = metrics(ROWS)
    save(out/'metrics.json',m)
    rows = []
    errors = []
    counts = Counter()
    for path,q in fixtures():
        if path is not None and cell(path)!=q:
            errors.append(['address',path])
        expected = [reference(q,i) for i in range(1,13)]
        actual = [classify(q,row) for row in ROWS]
        counts.update(actual)
        rows.append(dict(path=path,q=q,expected=expected,actual=actual))
        if expected != actual:
            errors.append(['query',len(rows)-1])
    save(out/'queries.json',rows)
    props = analytic_expected()
    for row,box in zip(ROWS,LIMITS):
        key = row['id']
        if row['bounds'] != box:
            errors.append(['bounds',key])
        for field,(a,b,d) in zip(('volume','area'),props[key]):
            x,y,z = m['parts'][key][field]
            if (x*d,y*d)!=(a*z,b*z):
                errors.append([key,field])
    checks = dict(volume=m['volume']==[341696*16,34230,16], fill=m['range_8_15'],
                  patches=len(m['contact_patches'])==17, contact_area=m['A_IF_geometric']==5704,
                  feet=sorted(v['mm2'] for k,v in m['contact_patches'].items()
                              if 'O07/' in k)==[500,500],
                  gaps=sorted(m['gaps_mm'].values())==[0.25,1,1,4],
                  mount=m['zones']['J']['mount_union']==24000+11232+4800+3000+8424-2600)
    print('R',len(rows),counts,checks,errors[:10])
    return dict(status='FAIL' if errors or not all(checks.values()) else 'PASS',
                expected_parts=props, checks=checks, errors=errors, inventory=manifest,
                queries=len(rows), pairs=sum(counts.values()), counts=dict(counts))
