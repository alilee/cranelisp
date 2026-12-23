"""The twin of a program, with each form a function of its own, and LV3 to LV5.

Run: python3 tests/scripts/s130-twins/b.py
"""
from p import *
import time
P0=['(deftrait (P [a]) (w1 [self] a))','(impl P primitives/Int (defn w1 [x] 5))','(impl P primitives/Bool (defn w1 [x] "abcd"))','(deftrait Z (zed [self] primitives/Int))','(impl Z primitives/Int (defn zed [x] 1))','(impl Z primitives/Bool (defn zed [x] 1))','(deftype (Pair a b) (Pr [:a l :b r]))','(defn same [:a p :a q] 1)']
def tw(forms):  # twin: each form its own function, chosen by hand
    out=[]
    for f in forms:
        if '(defn id2' in f: out.append('(defn id2 [x] x)')
        elif '(defn f ' in f: out.append('(defn f [x] (let [k (w1 x)] (id2 x)))')
        elif '(defn fp ' in f: out.append('(defn fp [x] (Pr (id2 x) (w1 x)))')
        elif '(defn sel ([a :prim' in f: out.append('(defn sel [a :primitives/Int b] (let [k (primitives/add-i64 (w1 a) b)] (id2 a)))')
        elif '(defn sel3' in f: out.append('(defn sel3 [:primitives/Int a :primitives/Int b] b)')
        elif '(defn sel ([a] (sel a 10))' in f: out+=['(defn sel2 [a n] (let [k (primitives/add-i64 (w1 a) n)] a))','(defn sel [a] (sel2 a 10))']
        elif '(defn tot ' in f: out+=['(defn tot2 [x n] (let [k (w1 x)] n))','(defn tot [x] (tot2 x 1))']
        else: out.append(f)
    return out
S='(defn sel ([a] (sel a 10)) ([a n] (let [k (primitives/add-i64 (w1 a) n)] a)))'
T='(defn tot ([x] (tot x 1)) ([x n] (let [k (w1 x)] n)))'
C={'g3':(PRE+[G3],'(g3 3 4)'),'lead':(PRE+[LEAD],'(g 3)'),'lead-arity':(P0+[S,'(defn g [:Z y] (let [k (w1 y) m (sel y)] 1))'],'(g 3)'),
'rev':(P0+[S,'(defn g [:(P b) x] (sel x))'],'(primitives/add-i64 (g 3) 1)'),'rev bare':(P0+[S,'(defn g [x] (sel x))'],'(primitives/add-i64 (g 3) 1)'),'rev (P Int)':(P0+[S,'(defn g [:(P primitives/Int) x] (sel x))'],'(primitives/add-i64 (g 3) 1)'),
'rev noconstraint':(P0+['(defn sel ([a] (sel a 10)) ([a n] (let [k (w1 a)] a)))','(defn g [:(P b) x] (sel x))'],'(primitives/add-i64 (g 3) 1)')}
last=lambda o:' / '.join(l.strip()[:150] for l in o.split('\n') if 'rror' in l or l.startswith('user> :prim') or 'locked' in l or 'ambig' in l)[-330:]
def one(a):
    b,n,t=a; F,e=C[n]; F=tw(F) if t else F; tag=re.sub(r'\W','_',f'b{b}{n}{t}')
    r=file(b,F,e,tag); u=file(b,F,'1',tag); o,rr=typed(b,F,[e],tag); g=[l for l in o.split('\n') if l.endswith('defn') and re.search(r'user/g3? ;',l)]
    return f"{n:16} {'twin' if t else 'forms':5} {b:9} file {r[0]} {r[1][-95:]} | unused {u[0]} | typed {g[-1][6:] if g else '?'} => {last(o)} | restart {last(rr[0])} | {last(rr[1])}"
if __name__!="__main__": C={}
t0=time.time()
with ThreadPoolExecutor(6) as ex:
    for x in ex.map(one,[(b,n,t) for n in C for t in(0,1) for b in('before','build2','src-in1','step12-c','cur') if b in('before','step12-c','cur') or n.startswith('rev')]): print(x,flush=True)
if __name__=="__main__": print(time.time()-t0)
