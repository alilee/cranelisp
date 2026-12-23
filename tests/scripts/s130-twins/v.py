"""LV1 to LV5 as given, with forms of one length, and as twins, on seven builds.

Run: python3 tests/scripts/s130-twins/v.py
"""
from p import *
from b import P0,S,T,tw,last
from f import three
from concurrent.futures import ThreadPoolExecutor
sl=lambda s:s
SA='(defn sel ([:primitives/Int m a] (sel "s" a)) ([:primitives/String m a] (let [k (primitives/add-i64 (w1 a) 1)] a)))'
TA='(defn tot ([:primitives/Int m x] (tot "s" x)) ([:primitives/String m x] (let [k (w1 x)] 1)))'
SAt=['(defn sel2 [:primitives/String m a] (let [k (primitives/add-i64 (w1 a) 1)] a))','(defn sel [:primitives/Int m a] (sel2 "s" a))']
TAt=['(defn tot2 [:primitives/String m x] (let [k (w1 x)] 1))','(defn tot [:primitives/Int m x] (tot2 "s" x))']
c1=lambda s:s.replace('(sel ','(sel 1 ').replace('(tot ','(tot 1 ')
u2='(primitives/add-i64 (g 3) (g true))'
G={'LV1':([T],['(defn g [x] (tot x))'],u2),
'LV2':([T],['(defn mid [x] (tot x))','(defn g [:Z x] (primitives/add-i64 (zed x) (mid x)))'],u2),
'lead':([S],['(defn g [:Z y] (let [k (w1 y) m (sel y)] 1))'],'(g 3)'),
'rev':([S],['(defn g [:(P b) x] (sel x))'],'(primitives/add-i64 (g 3) 1)')}
def same(F):
    o=[]
    for l in F:
        l=l.replace('(id2 ','(id2 1 ').replace('(fp x)','(fp 1 x)')
        if '(defn id2' in l: l='(defn id2 ([:primitives/Int m x] x) ([:primitives/String m x] x))'
        if '(defn fp ' in l: l='(defn fp ([:primitives/Int m x] (Pr (id2 1 x) (w1 x))) ([:primitives/String m x] (Pr (id2 1 x) (w1 x))))'
        if '(defn f ' in l: continue
        o.append(l)
    return o
def samet(F):
    o=[]
    for l in same(F):
        if '(defn id2' in l: l='(defn id2 [:primitives/Int m x] x)'
        if '(defn fp ' in l: l='(defn fp [:primitives/Int m x] (Pr (id2 1 x) (w1 x)))'
        o+=[t.replace('(id2 ','(id2 1 ') for t in tw([l])] if '(defn sel' in l else [l]
    return o
C={}
for n,(a,g,e) in G.items():
    C[n]=(P0+a+g,tw(P0+a)+g,e)
    A=[SA] if a==[S] else [TA]; At=SAt if a==[S] else TAt
    C[n+' same-length']=(P0+A+[c1(x) for x in g],P0+At+[c1(x) for x in g],e)
C['g3']=(PRE+[G3],tw(PRE+[G3]),'(g3 3 4)'); C['g3 same-length']=(same(PRE+[G3]),samet(PRE+[G3]),'(g3 3 4)')
C['lead (as given)']=(PRE+[LEAD],tw(PRE+[LEAD]),'(g 3)')
bs=['before','build1','build2','step3','src-in1','step12-c','cur']
def one(n): F,Ft,e=C[n]; return n,[(b,three(b,F,e,'v'+re.sub(r'\W','_',n+b)),three(b,Ft,e,'w'+re.sub(r'\W','_',n+b))) for b in bs]
if __name__=='__main__':
    with ThreadPoolExecutor(8) as ex:
        for n,r in ex.map(one,C):
            print('##',n)
            for b,x,y in r: print(f'   {b:9} forms file/typed/restart {x}   twin {y}')
    print(file('cur',C['g3 same-length'][0],'(g3 3 4)','zz'),file('cur',C['g3 same-length'][1],'(g3 3 4)','zz'))
