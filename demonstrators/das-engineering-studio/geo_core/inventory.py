"""Bounded material queries only. No tree construction or ownership priority."""
from geo_core.predicates import classify


def membership(q, rows, *, complete, qualified):
    ids = [r['id'] for r in rows]
    if len(ids)!=len(set(ids)):
        raise ValueError('duplicate occurrence')
    states = {r['id']:classify(q,r,qualified) for r in rows}
    inner = sorted(key for key,value in states.items() if value=='IN')
    outer = sorted(key for key,value in states.items() if value!='OUT')
    if len(inner)>1:
        status = 'CONFLICT'
    elif not complete or not qualified:
        status = 'UNKNOWN'
    elif not outer:
        status = 'EMPTY'
    elif not inner:
        status = 'UNKNOWN'
    else:
        status = 'IN'
    return dict(inner=inner,outer=outer,status=status)
