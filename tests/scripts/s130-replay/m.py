"""S130 §13.41 diagnostic prompt-session generator; no suite or cargo use."""
import argparse, collections, hashlib, itertools, json, os, pathlib, re, subprocess, sys, time
ROOT = pathlib.Path(__file__).resolve().parent
DIMS = {
 'reentered':['defn','trait-written','trait-default','trait-hkt','impl-written','impl-inherited'],
 'target':['plain','generic-method','generic-target','bounded-target','impl-fixed'],
 'change':['body','inferred-result','written-result','parameter','binding','bound-added','bound-removed','exact-after-generic','generic-after-exact','rename','doc','hkt-default'],
 'where':['user','m-used-by-user','trait-m-impl-user'],
 'observer':['used','unused-type','value','bounded-caller','two-level','defined-after','no-caller'],
 'then':['same','begin'],
}
def dump(p,v): p.write_text(json.dumps(v,indent=2)+'\n')
def marker(x): return '"__MATRIX_'+x+'__"'
def norm(s):
 s=re.sub(r'\x1b\[[0-9;]*[A-Za-z]','',s)
 return re.sub(r'\d+\+\d+ms; [^\n>]*> ?','',s)
def section(s,a,b):
 s=norm(s); start=':primitives/String '+marker(a); end=':primitives/String '+marker(b)
 return s.split(start,1)[1].split(end,1)[0] if start in s and end in s else None
def values(s): return re.findall(r'^:primitives/Int (-?\d+)\s*$',s or '',re.M)
def error(s): return bool(re.search(r'(?i)error:|panicked|cannot evaluate|locked',s or ''))
def impossible(c):
 k,t,h,w,o=c['reentered'],c['target'],c['change'],c['where'],c['observer']
 if o=='unused-type' and t in ['plain','impl-fixed'] and k!='trait-hkt': return 'plain/fixed pair has no second admissible type; same-type repeat is not unused-type coverage'
 if k=='defn':
  if t not in ['plain','generic-method']: return 'defn has no impl target; plain/generic-method vary its parameter annotation'
  if w=='trait-m-impl-user': return 'ordinary function has no trait/impl split'
  if h not in ['body','rename','doc']: return 'matrix type-change refusal rule is allocated to traits/impls, not ordinary callable edits'
  if o=='bounded-caller': return 'bounded caller observes a trait method'
 elif k=='trait-hkt':
  if t!='generic-target': return 'higher-kinded target is a constructor'
  if h not in ['rename','doc','parameter','written-result','hkt-default']: return 'higher-kinded declaration has required methods, not conventional bodies/bindings'
  if o=='bounded-caller': return 'conventional bound is not an HKT bound'
 else:
  if k=='impl-written' and h=='doc': return 'method_def grammar has no docstring slot; declaration docs have separate rows'
  if h=='hkt-default': return 'default-addition case belongs to higher-kinded declaration'
  if h=='binding' and t!='impl-fixed': return 'no impl-fixed binder'
  if h.startswith('bound-') and (k!='impl-written' or t not in ['generic-target','bounded-target']): return 'bound transition needs a written impl on an applied target'
  if h=='bound-added' and t!='generic-target': return 'added-bound starts unbounded'
  if h=='bound-removed' and t!='bounded-target': return 'removed-bound starts bounded'
  if h in ['exact-after-generic','generic-after-exact'] and (k!='impl-written' or t!='generic-target'): return 'coexisting-target transition belongs to applied written implementations'
  if k=='trait-written' and h in ['body','inferred-result']: return 'required declaration has no default body'
  if k.startswith('trait') and h=='binding': return 'binding is fixed by implementation, not declaration re-entry'
  if k=='impl-inherited' and h not in ['body','rename','doc']: return 'omitted method supplies no written signature/body to change; interface edits are trait rows'
  if k=='impl-inherited' and o=='two-level': return 'two-level pair uses explicitly replaced sibling bodies'
  if k in ['trait-written','trait-default'] and o=='two-level': return 'two-level replacement pair is allocated to impl/function bodies'
 return None

def build(c,binder_default=False):
 k,t,h,w,o,then=(c[x] for x in DIMS)
 generic=t in ['generic-target','bounded-target']; gm=t=='generic-method'; fixed=t=='impl-fixed'
 box='(deftype (Box a) (Bx [:a v]))'
 support=[]
 if generic or k=='trait-hkt': support += [box]
 if t in ['generic-target','bounded-target']:
  support += ['(deftrait V (vv [self] primitives/Int))','(impl V primitives/Int (defn vv [x] 1))','(impl V primitives/String (defn vv [x] 2))']
 old_target='(Box :V a)' if t=='bounded-target' else '(Box a)' if generic else 'primitives/Int'
 if h=='generic-after-exact': old_target='(Box primitives/Int)'
 new_target={'bound-added':'(Box :V a)','bound-removed':'(Box a)','exact-after-generic':'(Box primitives/Int)','generic-after-exact':'(Box a)'}.get(h,old_target)
 # pp's second argument is independent of self. It makes method-genericness observable on Int.
 params='self :a y' if binder_default and fixed else 'self :b y' if gm else 'self :primitives/Int y'
 head='(P [a])' if fixed else 'P'
 def trait(body=False,n=11,change=False):
  ps=params; hd=head; tail=((':primitives/Int ' if h=='written-result' else '')+str(n)) if body else 'primitives/Int'; doc=' "DOC_NEW"' if change and h=='doc' else ''
  if change and h=='parameter': ps='self :primitives/String y' if binder_default and fixed else ps.replace(':primitives/Int',':primitives/String') if not gm else 'self :primitives/String y'
  if change and h in ['written-result','inferred-result']: tail=':primitives/String "abc"' if body and h=='written-result' else '"abc"' if body else 'primitives/String'
  if change and h=='rename': ps=ps.replace('self','receiver').replace(' y',' z'); hd='(P [b])' if fixed else hd; ps=ps.replace(':a ',':b ') if fixed else ps
  if change and h=='written-result' and not body: tail='primitives/String'
  return f'(deftrait {hd}{doc} (pp{doc} [{ps}] {tail})'+(' (anchor [:a y self] primitives/Int)' if fixed and not (change and h=='rename') else ' (anchor [:b y self] primitives/Int)' if fixed else '')+')'
 implps='x y' if not fixed else 'x :primitives/Int y'
 def impl(n,target,change=False,inherit=False):
  ps=implps; body=str(n); doc=' "DOC_NEW"' if change and h=='doc' else ''
  if change and h in ['inferred-result','written-result']: body='"abc"' if h=='inferred-result' else ':primitives/String "abc"'
  if change and h=='parameter': ps='x :primitives/String y'
  if change and h=='binding': ps=implps
  if change and h=='rename': ps=ps.replace('x','receiver').replace(' y',' z')
  methods='' if inherit else f' (defn pp{doc} [{ps}] {body})'
  if fixed: methods+=f' (defn anchor [:{"primitives/String" if change and h=="binding" else "primitives/Int"} y x] 1)'
  if o=='two-level': methods+=f' (defn qq [x y] (primitives/add-i64 {100 if n==11 else 200} (pp x y)))'
  return f'(impl P {target}{methods})'
 trait_line=trait(k in ['trait-default','impl-inherited'])
 if o=='two-level': trait_line=trait_line[:-1]+f' (qq [{params}] primitives/Int))'
 initial_impl=impl(11,old_target,inherit=k in ['trait-default','impl-inherited'])
 replacement=''
 if k=='defn':
  support=[]; ps=':primitives/Int x :primitives/Int y' if t=='plain' else 'x y'
  original=f'(defn pp [{ps}] (let [v x] 11))'
  n=23 if h=='body' else 11
  replacement=f'(defn pp'+(' "DOC_NEW"' if h=='doc' else '')+f' [{ps.replace("x","z") if h=="rename" else ps}] (let [v {"z" if h=="rename" else "x"}] {n}))'
  decl=[original]; impls=[]
 elif k=='trait-hkt':
  support=[box]; decl=['(deftrait (Fu f) (fm [:(Fn [a] b) g :(f a) x] (f b)))']
  impls=['(impl (Fu f) (Fu Box) (defn fm [g x] (match x [(Bx v) (Bx (g v))])))']
  replacement={'rename':'(deftrait (Fu h) (fm [:(Fn [a] b) g :(h a) x] (h b)))', 'doc':'(deftrait (Fu f) "DOC_NEW" (fm "DOC_NEW" [:(Fn [a] b) g :(f a) x] (f b)))','parameter':'(deftrait (Fu f) (fm [:(Fn [a] b) g :(f primitives/Int) x] (f b)))','written-result':'(deftrait (Fu f) (fm [:(Fn [a] b) g :(f a) x] (f a)))','hkt-default':'(deftrait (Fu f) (fm [:(Fn [a] b) g :(f a) x] x))'}[h]
 else:
  decl=[trait_line];impls=[initial_impl]
  if k.startswith('trait'): replacement=trait(k=='trait-default',23 if h=='body' else 11,True)
  elif k=='impl-inherited':
   replacement=trait(True,23 if h=='body' else 11,True)+'\n'+impl(23 if h=='body' else 11,new_target,inherit=True)
  else: replacement=impl(23 if h=='body' or h in ['exact-after-generic','generic-after-exact'] else 11,new_target,True)
 # Cross-module files contain only initial source. Interactive re-entry is always in the owning module.
 files={}; pre=[]
 if w=='user': pre=support+decl+impls
 elif w=='m-used-by-user': files['m.cl']='\n'.join(support+decl+impls)+'\n';pre=['(import [m [*]])']
 else: files['m.cl']='\n'.join(support+decl)+'\n';pre=['(import [m [*]])']+impls
 loc='m' if w!='user' and k.startswith('trait') else 'm' if w=='m-used-by-user' else 'user'
 if k=='impl-inherited' and w=='trait-m-impl-user':
  a,b=replacement.split('\n');replacement='/mod m\n'+a+'\n/mod user\n'+b;loc='user'
 old_arg='(Bx 3)' if generic else '3'; new_arg='(Bx "s")' if generic else '3'; old_y='4';new_y='"s"' if gm else '4'
 if h=='generic-after-exact': new_arg=old_arg
 def call(arg=old_arg,y=old_y,name='pp'): return f'({name} {arg} {y})'
 direct=call(); late=call(new_arg,new_y)
 if k=='trait-hkt':
  direct='(match (fm (fn [x] (primitives/add-i64 x 1)) (Bx 3)) [(Bx v) v])'
  late='(match (fm (fn [x] (primitives/str-len x)) (Bx "abcd")) [(Bx v) v])'
 base=4 if k=='trait-hkt' else 111 if o=='two-level' else 11
 new=base
 if h=='body' and k not in ['trait-default','trait-written','trait-hkt']: new=223 if o=='two-level' else 23
 restart_new=23 if h=='body' and k=='trait-default' else new
 obsdefs=[];preobs=[];postobs=[]
 if o=='value':
  if k=='trait-hkt': obsdefs=['(defn held [] fm)'];expr=direct.replace('(fm ','((held) ',1)
  else: obsdefs=['(defn held [] pp)'];expr=f'((held) {old_arg} {old_y})'
  expr=':primitives/Int '+expr
  preobs=[expr];postobs=[expr,direct]
 elif o=='bounded-caller':
  bound='(P primitives/Int)' if fixed else 'P'
  obsdefs=[f'(defn via [:{bound} x] :primitives/Int (pp x 4))'];preobs=[f'(via {old_arg})'];postobs=preobs+[direct]
 elif o=='two-level':
  if k=='defn': obsdefs=['(defn qq [x y] (primitives/add-i64 100 (pp x y)))']; base=111;new=123 if h=='body' else 111;restart_new=new
  if k=='trait-hkt':
   expr='(match (fm (fn [x] (primitives/add-i64 x 1)) (fm (fn [x] (primitives/add-i64 x 1)) (Bx 3))) [(Bx v) v])';base=5;new=5;restart_new=5
  else:expr=call(name='qq')
  preobs=[expr];postobs=[expr]
 elif o=='defined-after': postobs=['(defn later [] '+direct+')','(later)']
 elif o=='no-caller': postobs=[direct]
 elif o=='unused-type': preobs=[direct];postobs=[late,direct]
 else: preobs=[direct];postobs=[direct]
 pre+=obsdefs
 # no-caller means no impl/caller for a declaration row, as §13.40 requires both cases.
 if o=='no-caller' and k in ['trait-written','trait-default','trait-hkt']:
  if w=='user': pre=[x for x in pre if x not in impls]
  elif w=='m-used-by-user': files['m.cl']='\n'.join(support+decl)+'\n'
  else: pre=[x for x in pre if x not in impls]
  postobs=['/sig '+('fm' if k=='trait-hkt' else 'pp')];base=None;new=None;restart_new=None
 expected='refuse' if h in ['inferred-result','written-result','parameter','binding','bound-added','bound-removed','hkt-default','exact-after-generic','generic-after-exact'] else 'accept'
 # docs and binder renames do not change running values.
 restartobs=postobs[:]
 if o=='defined-after':restartobs=['(later)']
 def decorate(lines):return '\n'.join(lines)+'\n'
 enter=f'/mod {loc}\n' if loc!='user' else ''
 leave='/mod user\n' if loc!='user' else ''
 if then=='begin': replacement='(begin '+replacement+' '+('0' if o=='no-caller' and k.startswith('trait') else expr if o=='two-level' and not (k=='defn' and w=='m-used-by-user') else direct)+')' if not replacement.startswith('/mod') else replacement # split-module command cannot be a language begin
 if then=='begin' and k=='impl-inherited' and w=='trait-m-impl-user': return None,'split-module template and impl use prompt commands; cannot wrap commands in begin'
 docobs=[]
 if h=='doc' and k in ['defn','trait-written','trait-default','trait-hkt']:
  docobs=[marker('DOC'),'/doc '+('pp' if k=='defn' else 'Fu' if k=='trait-hkt' else 'P'),marker('DOC_END')]
 cxobs=[]
 if h in ['exact-after-generic','generic-after-exact']:
  cxobs=[marker('CX'),call('(Bx 3)'),call('(Bx \"s\")'),marker('CX_END')]
 snapshot=f'/sh {sys.executable} {ROOT}/snapshot.py'
 script=decorate(pre+[marker('PRE')]+preobs+[marker('PRE_END'),snapshot+' before.json',marker('CHANGE')])+enter+replacement+'\n'+leave+decorate([marker('POST'),snapshot+' after.json']+postobs+[marker('END')]+docobs+cxobs+['/quit'])
 restart=decorate([marker('RESTART')]+restartobs+[marker('END')]+docobs+cxobs+['/quit'])
 return {'dimensions':c,'files':files,'script':script,'restart':restart,'expected':expected,'old':base,'new':new,'restart_new':restart_new,'post_count':sum(not x.startswith(('(defn','/')) for x in postobs),'restart_count':sum(not x.startswith(('(defn','/')) for x in restartobs),'pre_count':len(preobs),'begin_expected':(23 if h=='body' else 11) if k=='defn' and o=='two-level' and w=='m-used-by-user' else new if new is not None else 0,'cell_family': {'defn':'XM1' if w!='user' else 'none','impl-written':'RG1','impl-inherited':'RG1','trait-default':'RT1','trait-hkt':'HK1','trait-written':'condition 93'}.get(k)},None

def runprocess(binary,p,script):
 env={k:v for k,v in os.environ.items() if not k.startswith('CRANELISP')};env['CRANELISP_NO_LENIENT']='1'
 try:
  r=subprocess.run([str(binary),'--no-agent','--no-color'],input=script,cwd=p,text=True,capture_output=True,env=env,timeout=12)
  return {'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
 except subprocess.TimeoutExpired as e: return {'status':'timeout','stdout':(e.stdout or b'').decode() if isinstance(e.stdout,bytes) else e.stdout or '', 'stderr':(e.stderr or b'').decode() if isinstance(e.stderr,bytes) else e.stderr or ''}

def observe(case,a,b,pre_files,post_files):
 pre=section(a['stdout'],'PRE','PRE_END'); change=section(a['stdout'],'CHANGE','POST');post=section(a['stdout'],'POST','END');restart=section(b['stdout'],'RESTART','END')
 reasons=[];setup=norm(a['stdout']).split(':primitives/String '+marker('PRE'))[0]
 if error(setup) or pre is None or len(values(pre))!=case['pre_count'] or (case['old'] is not None and values(pre)!=[str(case['old'])]*case['pre_count']):return 'invalid-setup',['initial declaration/caller did not establish expected live baseline']
 if a['status']!=0: reasons.append('first process '+str(a['status']))
 if b['status']!=0: reasons.append('restart process '+str(b['status']))
 if 'panicked' in a['stdout']+a['stderr']+b['stdout']+b['stderr']: reasons.append('panic')
 if change is None: reasons.append('missing change boundary')
 elif case['expected']=='refuse':
  if not error(change): reasons.append('accepted forbidden change')
  if pre_files!=post_files: reasons.append('refusal changed source')
 else:
  if error(change): reasons.append('permitted change refused')
  if case['dimensions']['then']=='begin':
   want=case.get('begin_expected',case['new'] if case['new'] is not None else 0)
   if values(change)!=[str(want)]:reasons.append('begin value '+str(values(change))+' expected '+str(want))
 if post is None or error(post): reasons.append('post observation error or locked')
 if restart is None or error(restart) or error(norm(b['stdout']).split(':primitives/String '+marker('RESTART'))[0]): reasons.append('restart error or locked')
 for label,text,key,count_key in [('live',post,'new','post_count'),('restart',restart,'restart_new','restart_count')]:
  expected=case[key]
  if expected is not None:
   ns=[str(expected)]*case[count_key]
   if values(text)!=ns: reasons.append(label+' values '+str(values(text))+' expected '+str(ns))
 # A begin's following definition is not a refusal-atomicity oracle; §13.41 observes prior definition/files.
 if case['dimensions']['change']=='hkt-default' and change is not None and 'cannot have a default body' not in change: reasons.append('missing clean higher-kinded refusal')
 if case['dimensions']['change']=='doc' and case['dimensions']['reentered'] in ['defn','trait-written','trait-default','trait-hkt']:
  for label,r in [('live',a),('restart',b)]:
   if 'DOC_NEW' not in (section(r['stdout'],'DOC','DOC_END') or ''):reasons.append(label+' documentation not updated')
 if case['dimensions']['change'] in ['exact-after-generic','generic-after-exact'] and change is not None and not error(change):
  want=['23','11'] if case['dimensions']['change']=='exact-after-generic' else ['11','23']
  source='\n'.join(bytes.fromhex(v).decode() for v in (post_files or {}).values())
  keeps_both=len(re.findall(r'\(impl\s+(?:[\w.]+/)?P\s+',source))>=2
  if keeps_both and all(values(section(r['stdout'],'CX','CX_END'))==want for r in [a,b]) and not any('panic' in x or 'process' in x for x in reasons):
   return 'allowed-CX2',[]
 return ('stop' if reasons else 'pass'),reasons

def execute(case,p,binary):
 p.mkdir(parents=True)
 for name,body in case['files'].items():(p/name).write_text(body)
 (p/'session.stdin').write_text(case['script']);(p/'restart.stdin').write_text(case['restart'])
 a=runprocess(binary,p,case['script']);b=runprocess(binary,p,case['restart'])
 dump(p/'first.json',a);dump(p/'restart.json',b)
 bf=json.loads((p/'before.json').read_text()) if (p/'before.json').exists() else None
 af=json.loads((p/'after.json').read_text()) if (p/'after.json').exists() else None
 outcome,reasons=observe(case,a,b,bf,af)
 r={'outcome':outcome,'reasons':reasons,'path':str(p),'before_files':bf,'after_files':af};dump(p/'observation.json',r);return r

def selftest():
 c={'pre_count':1,'old':11,'new':23,'restart_new':23,'post_count':1,'restart_count':1,'expected':'accept','dimensions':{'then':'same','change':'body','reentered':'defn'}}
 def out(s):return {'status':0,'stdout':s,'stderr':''}
 def mark(x):return ':primitives/String '+marker(x)+'\n'
 a=out(mark('PRE')+':primitives/Int 11\n'+mark('PRE_END')+mark('CHANGE')+mark('POST')+':primitives/Int 23\n'+mark('END'))
 b=out(mark('RESTART')+':primitives/Int 23\n'+mark('END'))
 assert observe(c,a,b,{}, {})[0]=='pass'
 for target in ['live','restart','panic','refusal-file']:
  aa=dict(a);bb=dict(b);cc=dict(c);before={};after={}
  if target=='live':aa['stdout']=aa['stdout'].replace(':primitives/Int 23',':primitives/Int 11')
  if target=='restart':bb['stdout']=bb['stdout'].replace(':primitives/Int 23',':primitives/Int 11')
  if target=='panic':aa['stderr']='thread panicked'
  if target=='refusal-file':cc['expected']='refuse';cc['new']=23;aa['stdout']=aa['stdout'].replace(mark('POST'),'Error: refused\n'+mark('POST'));after={'user.cl':'changed'}
  outcome,reasons=observe(cc,aa,bb,before,after)
  wanted={'live':'live values','restart':'restart values','panic':'panic','refusal-file':'refusal changed source'}[target]
  assert outcome=='stop' and any(wanted in r for r in reasons),(target,reasons)
 cc=dict(c);cc['dimensions']=dict(c['dimensions'],then='begin')
 aa=dict(a);aa['stdout']=aa['stdout'].replace(mark('POST'),':primitives/Int 23\n'+mark('POST'))
