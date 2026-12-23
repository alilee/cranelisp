"""Shared by b.py, f.py, fz.py and v.py: the programs, and how one is run.

Build `cur` is target/debug/cranelisp; every other name is `cranelisp-<name>` in
$S130_BUILDS, by default ~/.cache/s130/dev-tc. Projects are made and removed
under tmp/s130-twins.
"""
import subprocess,os,re,itertools,sys,shutil
from concurrent.futures import ThreadPoolExecutor
REPO=os.path.abspath(__file__).rsplit('/tests/scripts/',1)[0]
H=os.path.expanduser(os.environ.get('S130_BUILDS','~/.cache/s130/dev-tc'))+'/'; BASE=REPO+'/tmp/s130-twins/'; os.makedirs(BASE,exist_ok=True)
def B(n): return REPO+'/target/debug/cranelisp' if n=='cur' else H+'cranelisp-'+n
PRE='''(deftrait (P [a]) (w1 [self] a))
(impl P primitives/Int (defn w1 [x] 5))
(impl P primitives/Bool (defn w1 [x] "abcd"))
(defn id2 ([x] x) ([x y] x))
(defn f ([x] (let [k (w1 x)] (id2 x))) ([x y] x))
(deftrait Z (zed [self] primitives/Int))
(impl Z primitives/Int (defn zed [x] 1))
(impl Z primitives/Bool (defn zed [x] 1))
(defn lt [y] (id2 y))
(defn lt2 [y] (lt y))
(defn lt3 [y] (lt2 y))
(defn lk [y] (id2 (lt3 y)))
(defn lk2 [y] (id2 (lk y)))
(defn lk3 [y] (id2 (lk2 y)))
(defn sel ([a :primitives/Int b] (let [k (primitives/add-i64 (w1 a) b)] (id2 a))) ([a :primitives/String b] (let [k (w1 a)] (id2 a))))
(deftype (Pair a b) (Pr [:a l :b r]))
(defn fp ([x] (Pr (id2 x) (w1 x))) ([x y] (Pr x y)))
(defn fw [x] (fp x))
(defn sel3 ([:primitives/Int a :primitives/Int b] b) ([:primitives/Int a :primitives/String b] 1))
(defn same [:a p :a q] 1)
'''.strip().split('\n')
G3='(defn g3 [x :Z y] (match (fw x) [(Pr l r) (match (fw y) [(Pr l2 r2) (let [k (same r r2) m (sel y (lk3 7))] l)])]))'
LEAD='(defn g [:Z y] (let [k (w1 y) m (sel y (lt 7))] 1))'
def clean(o,d): return '\n'.join(re.sub(r'^\d+\+\d+ms; ','',l) for l in o.replace(d+'/','').split('\n') if l.strip() and 'TRACE' not in l and 'agent:' not in l and 'cranelisp REPL' not in l)
def call(b,args,d,inp=None):
    try: p=subprocess.run([B(b),*args],cwd=d,input=inp,capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return 'TIMEOUT',''
    return p.returncode,clean(p.stdout+p.stderr,d)
def fresh(n): d=BASE+n; shutil.rmtree(d,ignore_errors=True); os.mkdir(d); return d
def file(b,forms,main,tag,args=()):
    d=fresh(tag); open(d+'/user.cl','w').write('\n'.join(forms)+f'\n(defn main [] (primitives/pure {main}))\n'); r=call(b,[*args,'--run','user.cl'],d); shutil.rmtree(d); return r
def typed(b,forms,exprs,tag):
    d=fresh(tag); o=call(b,[],d,'\n'.join([*forms,*exprs,'/quit'])+'\n')[1]; r=[call(b,a,d,'\n'.join([*exprs,'/quit'])+'\n')[1] for a in([],['--no-cache'])]; shutil.rmtree(d); return o,r
