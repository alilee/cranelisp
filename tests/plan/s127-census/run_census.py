#!/usr/bin/env python3
"""Drive the patched compiler (instrument.patch) over the three corpora; one dump+uses pair per run.
Each module is compiled with --run --no-cache and the process exits before the program runs."""
import os, subprocess, sys, json, shutil, time
C = os.environ['CENSUS_HOME']  # holds target/ (patched build), corp/{stdlib,examples,exemplar}, out/
B = f'{C}/target/debug/cranelisp'
PLAT = os.environ['CENSUS_PLATFORMS']  # directory of the built platform DLLs
OUT = f'{C}/out/runs'
shutil.rmtree(OUT, ignore_errors=True); os.makedirs(OUT)

def run(run_id, cwd, entry, lib=None, roots=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith('CRANELISP_')}
    env['CENSUS_DUMP'] = f'{OUT}/{run_id}.dump'
    env['CENSUS_USES'] = f'{OUT}/{run_id}.uses'
    env['CRANELISP_PLATFORM_PATH'] = PLAT
    if lib: env['CRANELISP_LIB'] = lib
    t = time.time()
    try:
        p = subprocess.run([B, '--no-cache', '--run', entry], cwd=cwd, env=env,
                           capture_output=True, text=True, timeout=300, stdin=subprocess.DEVNULL)
        rc, err = p.returncode, p.stderr
    except subprocess.TimeoutExpired:
        rc, err = -9, 'TIMEOUT'
    meta = dict(run=run_id, cwd=cwd, entry=entry, lib=lib, rc=rc,
                ok='CENSUS-OK' in err, stderr=err[-1500:], secs=round(time.time() - t, 1),
                roots=roots)
    json.dump(meta, open(f'{OUT}/{run_id}.meta', 'w'))
    print(run_id, rc, meta['ok'], meta['secs'], flush=True)

def stdlib_modules(root):
    mods = []
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.cl'):
                rel = os.path.relpath(os.path.join(d, f), root)[:-3]
                mods.append(rel.replace('/', '.'))
    return sorted(mods)

which = sys.argv[1:] or ['stdlib', 'examples', 'exemplar']
if 'stdlib' in which:
    lib = f'{C}/corp/stdlib'
    # the prelude itself, as an ordinary program receives it
    d = f'{C}/probe/stdlib/_prelude'; os.makedirs(d, exist_ok=True)
    open(f'{d}/main.cl', 'w').write('(defn main [] (pure 0))\n')
    run('stdlib__prelude', d, 'main.cl', lib, roots=[d, lib])
    for m in stdlib_modules(lib):
        if m == 'prelude' or m.endswith('.test'):
            continue
        d = f'{C}/probe/stdlib/{m}'; os.makedirs(d, exist_ok=True)
        open(f'{d}/main.cl', 'w').write(
            f'(import [{m} [*]])\n(import [primitives [pure]])\n(defn main [] (primitives/pure 0))\n')
        run(f'stdlib_{m}', d, 'main.cl', lib, roots=[d, lib])
if 'examples' in which:
    ex = f'{C}/corp/examples'
    entries = sorted(f for f in os.listdir(ex) if f.endswith('.cl'))
    entries += ['16-modules/main.cl', '37-method-import/main.cl']
    for e in entries:
        roots = [os.path.dirname(f'{ex}/{e}'), ex, f'{ex}/lib']
        run('examples_' + e.replace('/', '_')[:-3], ex, e, None, roots=roots)
if 'exemplar' in which:
    xm = f'{C}/corp/exemplar'
    for e in ['main.cl', 'smoke.cl', 'tests.cl', 'user.cl', 'form.cl', 'grid.cl', 'html.cl', 'serve.cl', 'solver.cl', 'web.cl']:
        run('exemplar_' + e[:-3], xm, e, f'{C}/corp/stdlib', roots=[xm, f'{C}/corp/stdlib'])
