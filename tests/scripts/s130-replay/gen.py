"""Writes the re-entry matrix that m.py defines, for reentry.py to replay.

Run: python3 tests/scripts/s130-replay/gen.py       (3,351 rows, plain and with the
         method's binder in the default: tmp/s130-replay/cases0.json)
     python3 tests/scripts/s130-replay/gen.py rest  (the 255 rows left out, both ways: cases1.json)
"""
import itertools,json,os,sys,pathlib
import m
MISS=len(sys.argv)>1
m.ROOT=pathlib.Path(__file__).resolve().parent
ex=lambda c: c['where']=='trait-m-impl-user' and c['reentered'].startswith('trait') and c['then']=='begin' and c['observer']!='no-caller'
out=[]
for bd in (False,True):
    for vs in itertools.product(*m.DIMS.values()):
        c=dict(zip(m.DIMS,vs))
        if m.impossible(c): continue
        case,r=m.build(c,bd)
        if r or (ex(c) != MISS): continue
        case['id']=f'{"bd" if bd else "r"}{len(out):05d}'; case['shape']=''; out.append(case)
    print(bd,len(out))
T=os.path.abspath(__file__).rsplit('/tests/scripts/',1)[0]+'/tmp/s130-replay/'; os.makedirs(T,exist_ok=True)
json.dump(out,open(T+'cases%d.json'%MISS,'w'))
