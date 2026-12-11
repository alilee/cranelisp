#!/usr/bin/env python3
"""Classify the census dumps. Usage: analyse.py <runs-dir> [--detail]"""
import os, sys, json, re, glob, collections, itertools
RUNS = sys.argv[1]
DETAIL = '--detail' in sys.argv
CORP = os.environ['CENSUS_HOME'] + '/corp/'
VALUE = {'fn', 'fn-multi', 'ctor', 'ctor+type', 'accessor', 'trait-method'}
def classes(cat):
    s = set()
    if cat in VALUE: s.add('value')
    if cat in ('type', 'ctor+type'): s.add('type')
    if cat == 'trait': s.add('trait')
    if cat == 'macro': s.add('macro')
    if cat == 'special-form': s.add('special-form')
    return s

def modfile(mod, roots):
    for r in roots:
        p = os.path.join(r, *mod.split('.')) + '.cl'
        if mod and os.path.exists(p): return p
    return None
def corpus_of(path):
    if path is None: return 'builtin'
    if path.startswith(CORP): return path[len(CORP):].split('/')[0]
    if '/fixtures/' in path: return 'fixture'
    return 'probe'

# module key = file path (or builtin:<name>)
mods = {}       # key -> dict(name, corpus, fallback, specs[], expos{spelling:{term:vis}}, runs)
terms = {}      # (key-of-home-module, symbol) -> dict
uses_U = collections.defaultdict(set)   # (modkey, name) -> {(span, terms tuple)}
uses_Q = collections.defaultdict(set)   # (modkey) -> {(name, span, terms tuple)}
prelude_of = {} # modkey -> prelude modkey (per run; must agree)
loaded_in_run = collections.defaultdict(set)  # run -> module names
unassessed = []
incons = []
for meta_p in sorted(glob.glob(RUNS + '/*.meta')):
    meta = json.load(open(meta_p)); run = meta['run']
    if not meta['ok']:
        unassessed.append((run, meta['entry'], meta['stderr'].strip().splitlines()[-1][:200] if meta['stderr'].strip() else ''))
    dump = meta_p[:-5] + '.dump'
    if not os.path.exists(dump): continue
    roots = meta['roots']
    key = lambda m: (modfile(m, roots) or 'builtin:' + m)
    cur = {}
    for line in open(dump):
        f = line.rstrip('\n').split('\t')
        if f[0] == 'M':
            k = key(f[1]); loaded_in_run[run].add(f[1])
            cur[k] = dict(name=f[1], corpus=corpus_of(modfile(f[1], roots)), fallback=f[2] == '1',
                          specs=set(), expos=collections.defaultdict(dict))
        elif f[0] == 'I':
            cur[key(f[1])]['specs'].add((f[2], f[3], f[4], f[5]))
        elif f[0] == 'X':
            cur[key(f[1])]['expos'][f[2]][(key(f[3]), f[4])] = f[5]
        elif f[0] == 'T':
            tk = (key(f[1]), f[2])
            if len(f) < 10: terms.setdefault(tk, dict(cat=f[3], home=f[1])); continue
            terms[tk] = dict(home=f[1], cat=f[3], origin=f[4], vis=f[5], nvars=int(f[6]), cons=f[7], free=f[8] == '1', scheme=f[9])
    pk = key('prelude')
    for k, m in cur.items():
        if not meta['ok'] and k not in mods:
            continue  # a failed run contributes nothing new
        if k in mods:
            if not meta['ok']: continue
            a = {s: dict(v) for s, v in mods[k]['expos'].items() if not s.startswith('impl$')}; b = {s: dict(v) for s, v in m['expos'].items() if not s.startswith('impl$')}
            if a != b or mods[k]['fallback'] != m['fallback']:
                incons.append((k, run, sorted(set(a) ^ set(b))[:6]))
                # keep the union so nothing is lost
                for s, v in m['expos'].items(): mods[k]['expos'][s].update(v)
            mods[k]['runs'].append(run)
        else:
            m['runs'] = [run]; m['roots'] = roots; mods[k] = m
        if m['fallback']: prelude_of.setdefault(k, set()).add(pk)
    uses = meta_p[:-5] + '.uses'
    if os.path.exists(uses):
        for line in open(uses):
            f = line.rstrip('\n').split('\t')
            if len(f) < 5: continue
            ts = tuple(sorted((key(t.split('/', 1)[0]) if '/' in t else t, t.split('/', 1)[1] if '/' in t else '') for t in f[4].split(' ')))
            if f[0] == 'U': uses_U[(key(f[1]), f[2])].add((f[3], ts))
            else: uses_Q[key(f[1])].add((f[2], f[3], ts))

# private submodules, read from source
private_mods = {}  # child module file -> declaring module key
for k, m in mods.items():
    if k.startswith('builtin:'): continue
    src = re.sub(r';[^\n]*', '', open(k).read())
    for child in re.findall(r'\(mod-\s+([^\s()]+)', src):
        private_mods[k[:-3] + '/' + child + '.cl'] = k

def in_subtree(k, anc):  # is module file k the module anc or below it
    return k == anc or k.startswith(anc[:-3] + '/')

def candidates(k, spelling):
    """spelling's candidate set in module k as the resolver unions it: own table, then prelude public."""
    m = mods[k]; out = {}
    for t, vis in m['expos'].get(spelling, {}).items(): out[t] = ('own', vis)
    for pk in prelude_of.get(k, ()):
        if pk in mods and pk != k:
            for t, vis in mods[pk]['expos'].get(spelling, {}).items():
                if vis == 'Public':
                    if t in out: out[t] = ('own+prelude', out[t][1])
                    else: out[t] = ('prelude', vis)
    return out

def origin(k, spelling, t, where):
    m = mods[k]; src, vis = where
    if src == 'prelude': return 'prelude'
    pre = '+prelude' if src == 'own+prelude' else ''
    if t[0] == k:
        if t[1] == spelling: return 'definition' + pre
        if t[1].endswith('.' + spelling): return 'derived-member' + pre
        return 'own-other' + pre
    kind = 'export' if vis == 'Public' else 'import'
    shapes = set()
    for (skind, smod, alias, names) in m['specs']:
        if skind != kind: continue
        if names == 'Glob': shapes.add('glob')
        elif 'MemberGlob' in names: shapes.add('member-glob')
        if re.search(r'local: Symbol\("%s"\)' % re.escape(spelling), names): shapes.add('named')
    shape = 'named' if 'named' in shapes else ('glob' if shapes else '?')
    return f'{kind}:{shape}{pre}'

def _parse(text):
    toks = re.findall(r'[()\[\]]|[^\s()\[\]]+', text); pos = 0
    def rd():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t in '([':
            out = [t]
            while toks[pos] not in ')]': out.append(rd())
            pos += 1
            return tuple(out)
        return t
    return rd()
def _is_var(x): return isinstance(x, str) and '/' not in x and x != 'Fn' and x[0].islower()
def _rename(x, tag):
    if isinstance(x, tuple): return tuple([x[0]] + [_rename(e, tag) for e in x[1:]])
    return x + tag if _is_var(x) else x
def _walk(x, sub):
    while isinstance(x, str) and x in sub: x = sub[x]
    return x
def _occurs(v, x, sub):
    x = _walk(x, sub)
    if x == v: return True
    return isinstance(x, tuple) and any(_occurs(v, e, sub) for e in x[1:])
def _unify(a, b, sub):
    a, b = _walk(a, sub), _walk(b, sub)
    if a == b: return True
    for x, y in ((a, b), (b, a)):
        if _is_var(x):
            if _occurs(x, y, sub): return False
            sub[x] = y; return True
    if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0] and len(a) == len(b):
        return all(_unify(x, y, sub) for x, y in zip(a[1:], b[1:]))
    return False
def constituents(d):
    """A declaration's signatures: one, or each clause of a multi-signature definition."""
    if d['cat'] == 'fn-multi': return [c.split('|', 3)[3] for c in d['scheme'].split(' && ')]
    return [d['scheme']]
def ruled_overlap(da, db):
    """Spec 8.6.4 as ruled: any constituent pair unifies on structure, bounds disregarded."""
    if not da.get('scheme') or not db.get('scheme'): return 'unassessed'
    for sa in constituents(da):
        for sb in constituents(db):
            if _unify(_rename(_parse(sa), "'1"), _rename(_parse(sb), "'2"), {}): return 'refused'
    return 'kept'

def scheme_state(t):
    d = terms.get(t)
    if d is None or 'scheme' not in d: return 'unknown'
    if d['cat'] == 'fn-multi': return 'group'
    if d['cons']: return 'constrained'
    if d['free']: return 'unresolved'
    if d['cat'] not in VALUE: return 'n/a'
    return 'plain'

rows = []; controls = collections.Counter()
for k, m in sorted(mods.items()):
    if m['corpus'] in ('builtin', 'probe'): continue
    spellings = set(m['expos'])
    for pk in prelude_of.get(k, ()):
        if pk in mods: spellings |= {s for s, v in mods[pk]['expos'].items() if 'Public' in v.values()}
    for s in sorted(spellings):
        cs = candidates(k, s)
        controls[(m['corpus'], 'same-terminal own+prelude')] += sum(1 for w in cs.values() if w[0] == 'own+prelude')
        cs = {t: w for t, w in cs.items() if terms.get(t, {}).get('cat') != 'impl-shell'}
        if len(cs) < 2: continue
        bare = {sp for sp, ts in uses_U.get((k, s), ()) if len(ts) > 1}
        tset = set(cs)
        qual = {(n, sp) for n, sp, ts in uses_Q.get(k, ()) if set(ts) & tset}
        dotted = set()
        for (kk, n), v in uses_U.items():
            if kk == k and n != s and n.endswith('.' + s):
                dotted |= {sp for sp, ts in v if set(ts) & tset}
        usage = ('bare-selected' if bare else 'qualified-only' if (qual or dotted) else 'unused')
        for (ta, wa), (tb, wb) in itertools.combinations(sorted(cs.items()), 2):
            da, db = terms.get(ta, {}), terms.get(tb, {})
            ca, cb = classes(da.get('cat', '?')), classes(db.get('cat', '?'))
            shared = ca & cb
            oa, ob = origin(k, s, ta, wa), origin(k, s, tb, wb)
            # condition 48: the module defines s and exports a different terminal under s
            c48 = any(o.startswith('definition') for o in (oa, ob)) and any(o.startswith('export') for o in (oa, ob))
            c48_member = (not c48) and any(o.startswith(('derived-member', 'own-other')) for o in (oa, ob)) and any(o.startswith('export') for o in (oa, ob))
            sa, sb = scheme_state(ta), scheme_state(tb)
            if 'value' in shared:
                if sa == 'plain' and sb == 'plain': b = 'refused' if da['scheme'] == db['scheme'] else 'kept'
                else: b = 'unassessed'
            else: b = 'kept'
            rows.append(dict(corpus=m['corpus'], file=k.replace(CORP, ''), module=m['name'], spelling=s,
                             a=f"{da.get('home','?')}/{ta[1]}", b=f"{db.get('home','?')}/{tb[1]}",
                             cat_a=da.get('cat', '?'), cat_b=db.get('cat', '?'), origin_a=oa, origin_b=ob,
                             scheme_a=da.get('scheme', ''), scheme_b=db.get('scheme', ''), cons_a=bool(da.get('cons')), cons_b=bool(db.get('cons')),
                             state_a=sa, state_b=sb, shared=sorted(shared), A=c48, A_member=c48_member, B=b, C=bool(shared),
                             R=(ruled_overlap(da, db) if 'value' in shared else 'kept'),
                             usage=usage, n_bare=len(bare), n_qual=len(qual) + len(dotted)))

def summarize(pred, label):
    print(f'\n== {label} ==')
    tot_m, tot_p = set(), 0
    for corpus in ('stdlib', 'examples', 'exemplar', 'fixture'):
        rs = [r for r in rows if r['corpus'] == corpus and pred(r)]
        if corpus == 'fixture' and not rs: continue
        ms = {r['file'] for r in rs}
        u = collections.Counter(r['usage'] for r in rs)
        print(f'  {corpus:9} modules={len(ms):3} pairs={len(rs):4} spellings={len({(r["file"], r["spelling"]) for r in rs}):4}  usage={dict(u)}')
        if corpus != 'fixture': tot_m |= ms; tot_p += len(rs)
    print(f'  combined  modules={len(tot_m):3} pairs={tot_p:4}')

n_mod = collections.Counter(m['corpus'] for m in mods.values())
print('modules assessed by corpus:', dict(n_mod))
print('unassessed runs:', unassessed)
print('cross-run inconsistencies:', len(incons), incons[:5])
print('overlapping pairs in total:', len(rows))
summarize(lambda r: True, 'all distinct-terminal overlaps (any category)')
summarize(lambda r: r['A'], 'A: definition beside an export of a different terminal (condition 48)')
summarize(lambda r: r['A_member'], 'A?: derived member beside an export (not clearly "defines f")')
summarize(lambda r: r['B'] == 'refused', 'B additional: identical unconstrained schemes')
summarize(lambda r: r['B'] == 'refused' and not r['A'], 'B additional beyond A')
summarize(lambda r: r['B'] == 'unassessed', 'B unassessed: constraint-bearing, group or unresolved scheme in a value pair')
summarize(lambda r: r['R'] == 'refused', 'R: the rule as ruled (inferred schemes unify, bounds disregarded, any constituent pair)')
summarize(lambda r: r['R'] == 'refused' and not r['A'], 'R additional beyond A')
summarize(lambda r: r['R'] == 'unassessed', 'R unassessed: a value pair with no scheme in the dump')
summarize(lambda r: r['C'], 'C: share a syntactic category')
summarize(lambda r: r['C'] and not r['A'], 'C additional beyond A')
summarize(lambda r: not r['C'], 'cross-category only (not refused by C as stated)')
print('\ncategory pairs:', dict(collections.Counter((r['corpus'], '×'.join(sorted([r['cat_a'], r['cat_b']]))) for r in rows)))
print('\norigin pairs:', dict(collections.Counter((r['corpus'], ' | '.join(sorted([re.sub(r"\+prelude", "", r['origin_a']), r['origin_b']]))) for r in rows)))
print('\ncontrols (same terminal reached twice, deduplicated, never a pair):', dict(controls))
json.dump(dict(rows=rows, unassessed=unassessed, incons=incons), open(RUNS + '/../census-pairs.json', 'w'), indent=1)

# ---------- access questions ----------
print('\n== access routes ==')
def spec_names(names):
    return re.findall(r'Name \{ source: Symbol\("([^"]*)"\), local: Symbol\("([^"]*)"\)', names)
q1 = []; q2 = []; q3 = []; q4 = []
for k, m in sorted(mods.items()):
    if m['corpus'] in ('builtin', 'probe'): continue
    for (kind, smod, alias, names) in sorted(m['specs']):
        for sk in [modfile(smod, m['roots']) or 'builtin:' + smod]:
            if sk not in mods: continue
            sm = mods[sk]
            anc = in_subtree(k, sk) and k != sk
            # Q1: a child names something its ancestor only imported
            if anc:
                for src, local in spec_names(names):
                    ex = sm['expos'].get(src, {})
                    if ex and all(v == 'Private' and t[0] != sk for t, v in ex.items()):
                        q1.append((m['corpus'], m['name'], kind, smod, src))
            # Q2/Q3: source is a private submodule reached from outside its declarer's subtree
            if sk in private_mods:
                decl = private_mods[sk]
                if not in_subtree(k, decl):
                    q2.append((m['corpus'], m['name'], kind, smod, names[:60]))
            # Q4: glob membership
            if names == 'Glob':
                pub = sum(1 for s, ex in sm['expos'].items() if 'Public' in ex.values())
                priv_def = sum(1 for s, ex in sm['expos'].items() if 'Public' not in ex.values() and any(t[0] == sk for t in ex)) if in_subtree(k, sk) else 0
                priv_imp = sum(1 for s, ex in sm['expos'].items() if 'Public' not in ex.values() and all(t[0] != sk for t in ex)) if in_subtree(k, sk) else 0
                q4.append((m['corpus'], m['name'], kind, smod, pub, priv_def, priv_imp))
# qualified references through a private submodule from outside (D3's face)
q2q = []
for k, m in sorted(mods.items()):
    if m['corpus'] in ('builtin', 'probe'): continue
    for n, sp, ts in uses_Q.get(k, ()):
        for t in ts:
            if t[0] in private_mods and not in_subtree(k, private_mods[t[0]]):
                q2q.append((m['corpus'], m['name'], n))
print('Q1 child imports/exports a name its ancestor only imported:', len(q1), sorted(set(q1))[:20])
print('Q2 import/export naming a private submodule from outside its declarer subtree:', len(q2), collections.Counter((c, kind) for c, _, kind, _, _ in q2), sorted(set(q2))[:10])
print('Q2 qualified references reaching a private submodule terminal from outside:', len(set(q2q)), sorted(set(q2q))[:10])
print('private submodules declared:', len(private_mods), 'of which loaded:', sum(1 for p in private_mods if p in mods))
unl = [(p, d) for p, d in private_mods.items() if p in mods and d not in mods]
print('Q3 private submodule loaded while its declaring parent is not:', len(unl))
print('Q4 glob specs (corpus, module, kind, source, public members now, private definitions added if broadened, ancestor import-exposures added if Q1 also allowed):')
tot = collections.Counter()
for r in sorted(set(q4)):
    tot[(r[0], r[2], 'specs')] += 1; tot[(r[0], r[2], 'public')] += r[4]; tot[(r[0], r[2], 'priv_def')] += r[5]; tot[(r[0], r[2], 'priv_imp')] += r[6]
    if r[5] or r[6] or DETAIL: print('   ', r)
print('  totals:', dict(tot))
if DETAIL:
    for r in rows:
        print(f"{r['corpus']}\t{r['module']}\t{r['spelling']}\t{r['a']} [{r['cat_a']};{r['origin_a']};{r['state_a']}] {r['scheme_a']}\t{r['b']} [{r['cat_b']};{r['origin_b']};{r['state_b']}] {r['scheme_b']}\tA={r['A']} B={r['B']} C={r['C']} R={r['R']} {r['usage']} bare={r['n_bare']} qual={r['n_qual']}")
