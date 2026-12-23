"""Runs the frozen order or differential cases on two compilers; prints differences.

Compilers as for reentry.py. The frozen lists are read from
cases.tar.xz, beside this file.
Run: python3 tests/scripts/s130-replay/replay.py order 0 99999   (or `diff`)
"""
import json,os,tarfile,subprocess,sys,tempfile,shutil,collections,re
from concurrent.futures import ThreadPoolExecutor
C=tarfile.open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cases.tar.xz')); T=os.path.abspath(__file__).rsplit('/tests/scripts/',1)[0]+'/tmp/s130-replay/'
part=sys.argv[1]
rows=[]
if part=='order':
    for n in ('existing','extension','new','order-extension','supplement'):
        for l in C.extractfile(f'step1b-rep/{n}-cases.jsonl'):
            c=json.loads(l); rows.append((n+':'+c['id'],{'user.cl':c['forms']+'\n(defn main [] (primitives/pure '+c['expr']+'))\n'}))
else:
    for l in C.extractfile('diff-step1b/cases.jsonl'):
        c=json.loads(l); rows.append(('diff:'+c['id'],{'user.cl':c['forms']+'\n(defn main [] (primitives/pure '+c['expr']+'))\n'}))
    for l in C.extractfile('bn1/supplement-bn3.jsonl'):
        c=json.loads(l); rows.append(('bn:'+c['id'],c['files']))
lo,hi=int(sys.argv[2]),int(sys.argv[3]); rows=rows[lo:hi]
def run(b,files):
    d=tempfile.mkdtemp(dir=T+'w')
    try:
        for n,t in files.items(): open(d+'/'+n,'w').write(t)
        try: p=subprocess.run([T+b,'--run','user.cl'],cwd=d,capture_output=True,text=True,timeout=60,stdin=subprocess.DEVNULL)
        except subprocess.TimeoutExpired: return ['timeout','','']
        return [p.returncode]+[s.replace(d,'@') for s in (p.stdout,p.stderr)]
    finally: shutil.rmtree(d,ignore_errors=True)
os.makedirs(T+'w',exist_ok=True)
def one(r): return r[0],run('before',r[1]),run('after',r[1])
stats=collections.Counter()
with ThreadPoolExecutor(os.cpu_count()) as ex, open(T+f'res-{part}.jsonl','a') as f:
    for i,a,b in ex.map(one,rows):
        k='same' if a==b else 'DIFF'
        stats[k]+=1
        stats['before internal' ]+= 'internal' in a[2]
        stats['after internal']+= 'internal' in b[2]
        stats['before settled']+= 'settled type would change' in a[2]
        stats['after settled']+= 'settled type would change' in b[2]
        stats['ok' if 'error' not in b[2] else 'refused']+=1
        if a!=b: f.write(json.dumps([i,a,b])+'\n'); print(i,a[0],a[2][-150:],'->',b[0],b[2][-150:])
print(part,lo,hi,len(rows),dict(stats))
