"""672 generated programs, each beside its twin, in a file on `before` and `cur`.

Run: python3 tests/scripts/s130-twins/f.py  (verdicts go to tmp/s130-twins/fam.json)
"""
from p import *
from b import P0,S,T,tw,last
import collections,time
H='(defn h [:(P primitives/String) y] (g y))'
def verdict(o):  # last non-empty reply
    ls=[l for l in o.split('\n') if l!='user> ']
    v=[l for l in ls if l.startswith('user> :') and 'defn' not in l]
    if v: return v[-1][6:]
    if 'locked' in o: return 'LOCKED'
    return 'refused: '+re.sub(r'\d+\.\.\d+','',(([l for l in ls if 'rror' in l] or ['?'])[-1]).split('rror')[-1])[:70]
def three(b,F,e,tag):
    r=file(b,F,e,tag); o,rr=typed(b,F,[e],tag)
    f=str(r[0]) if not r[1] else 'refused'+(' internal' if 'internal' in r[1] else ' ambiguous' if 'ambiguous' in r[1] else ' 7.8' if '7.8' in r[1] else ' '+r[1][-40:])
    s=lambda x:'refused'+(' ambiguous' if 'ambig' in x else ' internal' if 'internal' in x else '') if x.startswith('refused') else x.replace(':primitives/Int ','')
    return f,s(verdict(o)),s(verdict(rr[0]))
def ff(b,F,e,t):
    r=file(b,F,e,t); return str(r[0]) if not r[1] else 'refused'+(' internal' if 'internal' in r[1] else ' ambiguous' if 'ambiguous' in r[1] else ' 7.8' if '7.8' in r[1] else ' '+r[1][-60:])
if __name__=='__main__':
    print('## accepted at the prompt, then locked, by OB1')
    for n,F in(('LB1 f',PRE[:5]+['(defn g [x] (f x))',H]),('rev',P0+[S,'(defn g [x] (sel x))',H]),('plain trait',P0+['(defn id2 ([x] x) ([x y] x))','(defn f ([x] (let [k (zed x)] (id2 x))) ([x y] x))','(defn g [x] (f x))','(defn h [:a y] (g y))','(defn h1 [:(P b) y] (g y))'])):
        for b in('before','build1','build2','step12-c','cur'):
            print(n,b,'forms',three(b,F,'7','h'),'twin',three(b,tw(F),'7','h'))
    t0=time.time()
    PG=[l for l in PRE if not l.startswith('(defn sel')]+[S,T,PRE[14].replace('(defn sel ','(defn selt '),'(defn qw ([a] (w1 a)) ([a b] a))']
    def tw2(F):
        out=[]
        for l in F:
            if l.startswith('(defn selt'): out.append('(defn selt [a :primitives/Int b] (let [k (primitives/add-i64 (w1 a) b)] (id2 a)))')
            elif l.startswith('(defn qw'): out.append('(defn qw [a] (w1 a))')
            else: out+=tw([l])
        return out
    K={'f':'(f x)','sel':'(sel x)','tot':'(tot x)','qw':'(qw x)','mid-f':'(mf x)','mid-tot':'(mt x)','fw':'(match (fw x) [(Pr l r) r])'}
    AN={'bare':'x',':a':':a x',':Z':':Z x',':P b':':(P b) x',}
    L={'-':'','w1 first':'(w1 x)','late sel':'(selt x (lk3 7))'}
    U={'3':'(let [z (g 3)] 3)','both':'(let [z (g 3) y (g true)] 3)','pin':'(primitives/add-i64 1 (g 3))','h':'3'}
    rows=[(k,a,l,u,two) for k in K for a in AN for l in L for u in U for two in(0,1)]
    def mk(k,a,l,u,two):
        body=K[k]
        if L[l]: body=f'(let [k0 {L[l]}] {body})'
        F=PG+['(defn mf [x] (f x))','(defn mt [x] (tot x))']
        G=f'(defn g [{AN[a]}] {body})' if not two else f'(defn g [{AN[a]} :Z y2] (let [s0 (same x y2)] {body}))'
        F=F+[G]+([ '(defn h [:(P primitives/String) y] (g y%s))'%(' y' if two else '')] if u=='h' else [])
        e=U[u].replace('(g 3)','(g 3 3)').replace('(g true)','(g true true)') if two else U[u]
        return F,e
    BS=['before','cur']
    def go(i):
        F,e=mk(*rows[i]); return rows[i],{b:(ff(b,F,e,f'z{i}{b}'),ff(b,tw2(F),e,f'z{i}{b}t')) for b in BS}
    import json
    with ThreadPoolExecutor(12) as ex: R=list(ex.map(go,range(len(rows))))
    json.dump(R,open(BASE+'fam.json','w')); print(len(rows),'programs',time.time()-t0)
