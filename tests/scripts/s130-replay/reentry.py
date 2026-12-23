"""Plays each session and its restart on two compilers, and prints each difference.

Put the two compilers at tmp/s130-replay/before and tmp/s130-replay/after.
Run: python3 tests/scripts/s130-replay/reentry.py tmp/s130-replay/cases0.json [first last]
With no argument it plays the frozen sessions in cases.tar.xz.
"""
import re,json,os,tarfile,subprocess,tempfile,shutil,collections,sys
from concurrent.futures import ThreadPoolExecutor
T=os.path.abspath(__file__).rsplit('/tests/scripts/',1)[0]+'/tmp/s130-replay/'
cs=json.load(open(sys.argv[1])) if len(sys.argv)>1 else json.load(tarfile.open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cases.tar.xz')).extractfile('test-ci1-tk1-df8/cases.json'))
os.makedirs(T+'w',exist_ok=True)
def ann(c,t):
    if c['shape']=='open-default':
        return t.replace('(yy [self] (pk self))','(yy [self] :primitives/String (pk self))').replace('(pr [self] (yy 3))','(pr [self] :primitives/String (yy 3))').replace('(defn pr [x] 5)','(defn pr [x] "abcde")')
    return t.replace('(pr [self] ','(pr [self] :primitives/Int ')
rows=[(c['id'],c['files'],c['script'],c['restart']) for c in cs]
rows+=[(c['id']+'-annotated',{n:ann(c,t) for n,t in c['files'].items()},ann(c,c['script']),c['restart']) for c in cs if c['shape'] in('binding','narrowed-binding','open-default')]
def run(b,r):
    d=tempfile.mkdtemp(dir=T+'w'); out=[]
    try:
        for n,t in r[1].items(): open(d+'/'+n,'w').write(t)
        for s in (r[2],r[3]):
            try: p=subprocess.run([T+b],cwd=d,input=s,capture_output=True,text=True,timeout=90)
            except subprocess.TimeoutExpired: out.append('timeout'); continue
            out+= [p.returncode,p.stdout.replace(d,'@'),p.stderr.replace(d,'@')]
        out.append({f:open(d+'/'+f).read() for f in sorted(os.listdir(d)) if f.endswith(('.cl','fore.json','fter.json'))})
        return [re.sub(r' +[.]{3}',' ...',re.sub(r'\d+\+\d+ms','T',o)) if isinstance(o,str) else o for o in out]
    finally: shutil.rmtree(d,ignore_errors=True)
if len(sys.argv)>3: rows=rows[int(sys.argv[2]):int(sys.argv[3])]
n=collections.Counter()
with ThreadPoolExecutor(14) as ex:
    for r,a,b in ex.map(lambda r:(r,run('before',r),run('after',r)),rows):
        n['after.json seen']+='after.json' in str(b[-1].keys()); n['restart ok']+=b[-4]==0; n['same' if a==b else 'DIFF']+=1; n['error text in new']+='rror' in str(b); n['internal']+='internal:' in str(a)+str(b)
        if a!=b: print(r[0]); print(a); print(b)
print(len(rows),dict(n))
