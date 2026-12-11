#!/usr/bin/env python3
"""Classify the suite census. Usage: suite_census.py <dump-dir> <nextest-log> <out-tsv>

Each dump is one distinct state of one compiler session, written by the
instrumented build (instrument.patch plus the suite hook, suite-hook.patch)
while a test ran. A row is one pair of distinct value declarations exposed
under one spelling in one module scope, with the spec 8.6.4 verdict."""
import os, sys, re, glob, collections, itertools
DUMPS, LOG, OUT = sys.argv[1:4]
VALUE = {'fn', 'fn-multi', 'ctor', 'ctor+type', 'accessor', 'trait-method'}
BUILTIN = {'primitives', 'macros'}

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
    if d['cat'] == 'fn-multi': return [c.split('|', 3)[3] for c in d['scheme'].split(' && ')]
    return [d['scheme']]
def ruled_overlap(da, db):
    if not da.get('scheme') or not db.get('scheme'): return 'unassessed'
    try:
        for sa in constituents(da):
            for sb in constituents(db):
                if _unify(_rename(_parse(sa), "'1"), _rename(_parse(sb), "'2"), {}): return 'refused'
    except Exception:
        return 'unassessed'
    return 'kept'

status = {}
for line in open(LOG, errors='replace'):
    m = re.match(r'\s+(PASS|FAIL|SIGSEGV|SIGABRT|TIMEOUT|LEAK|FLAKY)\b.*?\]\s+\(\s*\d+/\d+\)\s+(\S+)\s+(\S+)', line)
    if m: status.setdefault((m.group(2), m.group(3)), m.group(1))

rows = set(); tests_seen = set(); ndumps = 0; noid = 0
for p in glob.glob(DUMPS + '/*.dump'):
    ndumps += 1
    mods = {}; terms = {}; test = None
    for line in open(p, errors='replace'):
        f = line.rstrip('\n').split('\t')
        if f[0] == 'H':
            test = (f[3], f[4]) if f[4] else None
        elif f[0] == 'M':
            mods[f[1]] = dict(fallback=f[2] == '1', expos=collections.defaultdict(dict))
        elif f[0] == 'X' and len(f) >= 6:
            mods.setdefault(f[1], dict(fallback=False, expos=collections.defaultdict(dict)))['expos'][f[2]][(f[3], f[4])] = f[5]
        elif f[0] == 'T':
            if len(f) < 10: terms[(f[1], f[2])] = dict(cat=f[3] if len(f) > 3 else '?', scheme='')
            else: terms[(f[1], f[2])] = dict(cat=f[3], origin=f[4], cons=f[7], free=f[8] == '1', scheme=f[9])
    if test is None: noid += 1; test = ('?', os.path.basename(p))
    tests_seen.add(test)
    for name, m in mods.items():
        if name in BUILTIN: continue
        spellings = set(m['expos'])
        pre = mods.get('prelude') if (m['fallback'] and name != 'prelude') else None
        if pre: spellings |= {s for s, v in pre['expos'].items() if 'Public' in v.values()}
        for s in spellings:
            if s.startswith('impl$') or s.startswith('('): continue  # impl shells; instance keys, not written spellings
            cs = {t: 'own' for t in m['expos'].get(s, {})}
            if pre:
                for t, vis in pre['expos'].get(s, {}).items():
                    if vis == 'Public': cs[t] = 'own+prelude' if t in cs else 'prelude'
            cs = {t: w for t, w in cs.items() if terms.get(t, {}).get('cat') in VALUE}
            if len(cs) < 2: continue
            for (ta, wa), (tb, wb) in itertools.combinations(sorted(cs.items()), 2):
                da, db = terms[ta], terms[tb]
                rows.add((test[0], test[1], name, s, '/'.join(ta), da['cat'], da['scheme'], wa,
                          '/'.join(tb), db['cat'], db['scheme'], wb, ruled_overlap(da, db)))
with open(OUT, 'w') as o:
    for r in sorted(rows):
        o.write('\t'.join(r + (status.get((r[0], r[1]), '?'),)) + '\n')
by = collections.defaultdict(set)
for r in rows: by[r[-1]].add((r[0], r[1]))
print(f'dumps {ndumps}; without a test name {noid}; tests with a dump {len(tests_seen)}; tests in the log {len(status)}')
print(f'pair rows {len(rows)}')
for v in ('refused', 'kept', 'unassessed'):
    ts = by.get(v, set())
    c = collections.Counter(status.get(t, '?') for t in ts)
    print(f'{v}: tests {len(ts)}; by outcome today {dict(c)}')
refused = by.get('refused', set())
perbin = collections.Counter(t[0] for t in refused)
for b, n in sorted(perbin.items()): print(f'  refused  {b}  {n}')
