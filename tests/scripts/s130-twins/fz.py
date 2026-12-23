"""Random edits, typed definitions and kills over four modules: the cached answer must be the uncached one.

Run: python3 tests/scripts/s130-twins/fz.py cur 200   (build name as in p.py, number of histories)
"""
import os,random,re,shutil,signal,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from p import B,BASE
A=sys.argv[1:]; b=B(A[0]); N=int(A[1])
def v(o): return re.findall(r':(?:primitives/)?Int (-?\d+)',o)
def T(m,r):
    k=r.randint(1,9)
    pad='(defn z%d [] %d)\n'%(r.randint(0,3),k) if r.random()<.5 else ''
    if m=='a': return pad+f'(defn a [] {k})\n'+('(defn t [:primitives/Int x] x)\n' if r.random()<.3 else '')
    if m=='b': return pad+f'(import [a [a]])\n(defn b [] (primitives/add-i64 (a) {k}0))\n'
    if m=='c': return pad+f'(import [b [b]])\n(mod kid)\n(defn c [] (primitives/add-i64 (b) (c.kid/k)))\n'
    if m=='c/kid': return pad+f'(defn k [] {k}00)\n'
U='(import [c [c]])\n(defn main [] (primitives/pure (c)))\n'
def one(i):
    r=random.Random(i); d=f'{BASE}f{A[0]}{i}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+'/c')
    W=lambda f,s: open(f'{d}/{f}.cl','w').write(s)
    ms=['a','b','c','c/kid']; hist={m:[T(m,r)] for m in ms}; [W(m,hist[m][0]) for m in ms]; W('user',U); log=[]
    def ans(*fl):
        o=subprocess.run([b,*fl],cwd=d,input='(c)\n/quit\n',capture_output=True,text=True,timeout=60).stdout; x=v(o); return x[-1] if x else 'ERR '+[l for l in o.split('\n') if 'rror' in l][0][:120] if 'rror' in o else 'none'
    ans(); bad=None
    for step in range(4):
        p=subprocess.Popen([b],cwd=d,stdin=subprocess.PIPE,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,text=True)
        try:
            p.stdin.write('(c)\n'); p.stdin.flush(); time.sleep(r.uniform(.05,.5))
            for _ in range(r.randint(1,3)):
                m=r.choice(ms); s=r.choice(hist[m]) if r.random()<.4 else T(m,r); hist[m].append(s)
                if m!='c' and r.random()<.25: # typed
                    n={'a':'a','b':'b','c/kid':'k'}[m]; k=r.randint(1,9); body={'a':f'{k}','b':f'(primitives/add-i64 (a) {k}0)','c/kid':f'{k}00'}[m]
                    p.stdin.write(f'/mod {m.replace("/",".")}\n(defn {n} [] {body})\n/mod user\n(c)\n'); log.append(('typed',m,k))
                else: W(m,s); log.append(('save',m,s)); 
                p.stdin.flush(); time.sleep(r.choice([0,.02,.05,.1,.2,.3,.5,.8])*1); 
                if r.random()<.5: p.stdin.write('(c)\n'); p.stdin.flush(); time.sleep(r.uniform(0,.3))
        except BrokenPipeError: pass
        e=r.choice(['KILL','KILL','HUP','TERM','quit']); log.append(e)
        if e=='quit':
            try: p.communicate('/quit\n',timeout=30)
            except Exception: p.kill()
        else: p.send_signal(getattr(signal,'SIG'+e)); p.wait()
        # put back older texts between sessions
        for m in ms:
            if r.random()<.5: s=r.choice(hist[m]); W(m,s); log.append(('back',m,s))
        n=ans('--no-cache'); c1=ans(); c2=ans()
        if not(c1==c2==n): bad=(i,step,n,c1,c2,log[-9:]); break
    shutil.rmtree(d,ignore_errors=True); return bad
t=time.time()
with ThreadPoolExecutor(8) as ex: R=[x for x in ex.map(one,range(N))]
R=[x for x in R if x]; print(A[0],N,'histories of up to 4 sessions; disagree',len(R),round(time.time()-t)); [print(x) for x in R[:4]]
