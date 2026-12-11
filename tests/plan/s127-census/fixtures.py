#!/usr/bin/env python3
"""Planted cases for each census classifier, with their silent controls.
Writes $CENSUS_HOME/fixtures/<case>/ and runs the patched compiler into $CENSUS_HOME/out/fx;
classify with: analyse.py $CENSUS_HOME/out/fx --detail"""
import os, subprocess, json
C = os.environ['CENSUS_HOME']; PLAT = os.environ['CENSUS_PLATFORMS']
FIXTURES = {'F01-two-globs-identical-unused': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                    'main.cl': '(import [m [*] n [*]])\n'
                                               '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                               '(defn main [] (primitives/pure 0))\n',
                                    'n.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int (add-i64 x 1))\n'},
 'F02-named-disjoint-bare-use': {'m.cl': '(import [primitives [Int add-i64]])\n(defn plus [:Int a :Int b] :Int (add-i64 a b))\n',
                                 'main.cl': '(import [m [plus] n [plus]])\n'
                                            '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                            '(defn main [] (primitives/pure (plus 1 2)))\n',
                                 'n.cl': '(import [primitives [Float add-f64]])\n(defn plus [:Float a :Float b] :Float (add-f64 a b))\n'},
 'F03-same-terminal-two-paths': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                 'main.cl': '(import [m [f] x [f]])\n'
                                            '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                            '(defn main [] (primitives/pure (f 0)))\n',
                                 'x.cl': '(export [m [f]])\n'},
 'F04-definition-beside-export': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                  'main.cl': '(export [m [f]])\n'
                                             '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                             '(defn f [:Float x] :Float x)\n'
                                             '(defn main [] (primitives/pure 0))\n'},
 'F05-definition-beside-import-qualified-only': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                                 'main.cl': '(import [m [f]])\n'
                                                            '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                                            '(defn f [:Int x] :Int x)\n'
                                                            '(defn main [] (primitives/pure (add-i64 (m/f 0) (main/f 0))))\n'},
 'F06-accessor-beside-trait-method': {'main.cl': '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                                 '(deftype Box [:Int v])\n'
                                                 '(deftrait HasV (v [self] Int))\n'
                                                 '(defn main [] (primitives/pure 0))\n'},
 'F07-ctor-beside-type': {'main.cl': '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                     '(deftype Color Red Green)\n'
                                     '(deftype Red (MkRed [:Int x]))\n'
                                     '(defn main [] (primitives/pure 0))\n'},
 'F08-child-imports-ancestor-import': {'main.cl': '(import [p.c [run]])\n'
                                                  '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                                  '(defn main [] (primitives/pure (run)))\n',
                                       'p.cl': '(mod c)\n(import [q [x]])\n(defn y [] (x))\n',
                                       'p/c.cl': '(import [p [x]])\n(defn run [] (x))\n',
                                       'q.cl': '(defn x [] 42)\n'},
 'F09-private-submodule-from-outside': {'main.cl': '(import [p [pub]])\n'
                                                   '(import [x [leaf]])\n'
                                                   '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                                   '(defn main [] (primitives/pure (add-i64 (p.internal/leaf) (leaf))))\n',
                                        'p.cl': '(mod- internal)\n(defn pub [] 1)\n',
                                        'p/internal.cl': '(defn leaf [] 42)\n',
                                        'x.cl': '(export [p.internal [leaf]])\n'},
 'F09c-public-submodule-control': {'main.cl': '(import [p [pub]])\n'
                                              '(import [x [leaf]])\n'
                                              '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                              '(defn main [] (primitives/pure (add-i64 (p.internal/leaf) (leaf))))\n',
                                   'p.cl': '(mod internal)\n(defn pub [] 1)\n',
                                   'p/internal.cl': '(defn leaf [] 42)\n',
                                   'x.cl': '(export [p.internal [leaf]])\n'},
 'F10-child-glob-export-of-ancestor': {'main.cl': '(import [p.c [vis]])\n'
                                                  '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                                  '(defn main [] (primitives/pure (vis)))\n',
                                       'p.cl': '(mod c)\n(defn- hid [] 42)\n(defn vis [] 1)\n',
                                       'p/c.cl': '(export [p [*]])\n'},
 'F11-definition-beside-prelude': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                   'main.cl': '(defn f [:Int x] :Int x)\n(defn main [] (pure (main/f 0)))\n',
                                   'prelude.cl': '(export [primitives [Int pure add-i64]])\n(export [m [f]])\n'},
 'F12-macro-beside-function': {'m.cl': '(import [primitives [add-i64]])\n(defmacro twice [x] `(add-i64 ~x ~x))\n',
                               'main.cl': '(import [m [twice] n [twice]])\n'
                                          '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                          '(defn main [] (primitives/pure 0))\n',
                               'n.cl': '(import [primitives [Int]])\n(defn twice [:Int x] :Int x)\n'},
 'F13-single-import-control': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                               'main.cl': '(import [m [f]])\n'
                                          '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                          '(defn main [] (primitives/pure (f 0)))\n'},
 'F14-ambiguous-bare-use-fails': {'m.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int x)\n',
                                  'main.cl': '(import [m [*] n [*]])\n'
                                             '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                             '(defn main [] (primitives/pure (f 0)))\n',
                                  'n.cl': '(import [primitives [Int add-i64]])\n(defn f [:Int x] :Int (add-i64 x 1))\n'},
 'F15-polymorphic-alpha-equal': {'m.cl': '(defn idf [x] x)\n',
                                 'main.cl': '(import [m [idf] n [idf]])\n'
                                            '(import [primitives [Int Float pure add-i64 add-f64]])\n'
                                            '(defn main [] (primitives/pure 0))\n',
                                 'n.cl': '(defn idf [y] y)\n'},
 # The rule as ruled (spec 8.6.4, 2026-12-06): inferred schemes, bounds disregarded, any constituent pair.
 'F16-bounds-differ': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(deftrait Sh (sh [x] Int))\n(defn f [:Sh a x] 1)\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(deftrait Ot (ot [x] Int))\n(defn f [:Ot a x] 2)\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F17-polymorphic-beside-concrete': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [x] x)\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [:Int x] 5)\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F18-one-overlapping-constituent': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f ([:Int x] 1) ([:Int x :Int y] 2))\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f ([:Bool x] 3) ([:Int x :Int y] 4))\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F18c-disjoint-constituents-control': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f ([:Int x] 1) ([:Int x :Int y] 2))\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f ([:Bool x] 3) ([:Bool x :Bool y] 4))\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F19-inferred-disjoint-control': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [x] (add-i64 x 1))\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [x] (if x 1 0))\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F20-two-trait-methods': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(deftrait A (f [x] Int))\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(deftrait B (f [x] Int))\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F21-constructor-variable-beside-concrete': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(deftype (Box a) (Bx [:a v]))\n(deftrait (Fun g) (f [:(Fn [a] b) h :(g a) x] (g b)))\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [:(Fn [Int] Int) h :(m/Box Int) x] x)\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'},
 'F22-arity-disjoint-control': {'m.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [] 1)\n',
          'n.cl': '(import [primitives [Int Bool pure add-i64]])\n(defn f [:Int x] x)\n',
          'main.cl': '(import [m [f] n [f]])\n(defn main [] (primitives/pure 0))\n'}}
os.makedirs(f'{C}/out/fx', exist_ok=True)
for name, files in FIXTURES.items():
    d = f'{C}/fixtures/{name}'
    for f, src in files.items():
        os.makedirs(os.path.dirname(f'{d}/{f}'), exist_ok=True); open(f'{d}/{f}', 'w').write(src)
    env = {k: v for k, v in os.environ.items() if not k.startswith('CRANELISP_')}
    env.update(CENSUS_DUMP=f'{C}/out/fx/{name}.dump', CENSUS_USES=f'{C}/out/fx/{name}.uses', CRANELISP_PLATFORM_PATH=PLAT)
    p = subprocess.run([f'{C}/target/debug/cranelisp', '--no-cache', '--run', 'main.cl'], cwd=d, env=env,
                       capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL)
    ok = 'CENSUS-OK' in p.stderr
    json.dump(dict(run=name, cwd=d, entry='main.cl', lib=None, rc=p.returncode, ok=ok, stderr=p.stderr[-1500:], secs=0, roots=[d]),
              open(f'{C}/out/fx/{name}.meta', 'w'))
    print(name, p.returncode, ok)
