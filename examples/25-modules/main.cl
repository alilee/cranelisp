;; 25-modules -- Multi-file programs with modules
;;
;; Cranelisp organizes code into modules. Each source file is a module.
;; The main file declares its submodules with (mod name), which tells
;; the compiler to look for the nested child file main/name.cl (per
;; spec/08-modules.md §8.2.5: a bare (mod name) resolves the NESTED
;; child {stem}/{name}.cl, never a sibling file).
;;
;; Because the children live under main/, their module identities are
;; nested: main/math.cl is module "main.math", main/shapes.cl is module
;; "main.shapes". Functions, types, and constructors from another module
;; are accessed using the fully-qualified module path: module-path/name.
;; Declaring (mod math) does not create a short alias: math/double would
;; address a separate top-level math module. Use main.math/double here.
;; An explicit alias, `(import [(main.math arithmetic) []])`, would permit
;; arithmetic/double and arithmetic.bridge/offset (spec §8.11.2.1).
;; Module names and aliases are binders; reserved words such as trace are
;; refused there just as they are for the local names in lesson 03.
;;
;; Declaring a child establishes its place in the module tree. Importing
;; names establishes a dependency and brings those names into scope; it is
;; not a child declaration. An empty import, such as (import [unused []]),
;; loads and resolves nothing (spec/08-modules.md §8.3.7).
;; Interactive declaration in a later REPL turn is a separate boundary;
;; this lesson teaches a file whose declarations are present at load time.

;; (mod math) loads nested child main/math.cl
;;   (main.math/double 21)            ;; calls main.math module's double
;;   (main.shapes/Point 3 4)          ;; constructs main.shapes' Point type
;;
;; A project can have multiple modules. Each module is compiled
;; independently and can define its own types and functions.
;;
;; This example has two helper modules, both nested under main/:
;;   main/math.cl   -- arithmetic utility functions  (module main.math)
;;   main/shapes.cl -- geometric types and operations (module main.shapes)

(mod math)
(mod shapes)
(mod- internal)

;; The entry module imports the primitives it uses directly. (A project
;; entry in a subdirectory is its own project root, so it does not pick up
;; an ancestor lib-dir prelude — every module names the primitives it uses,
;; keeping the example free-standing per spec/08-modules.md §8.3.)
(import [primitives [pure add-i64 sub-i64 eq-i64 Int]])

;; --- Using functions from the main.math module ---

;; Qualified calls: module-path/function-name
(defn check-double []
  (main.math/double 21))                                ;; -> 42

(defn check-triple []
  (main.math/triple 10))                                ;; -> 30

(defn check-square []
  (main.math/square 7))                                 ;; -> 49

(defn check-abs []
  (main.math/abs (sub-i64 0 7)))                        ;; -> 7

(defn check-sum-of-sq []
  (main.math/sum-of-squares 3 4))                       ;; -> 25

;; --- Using types and constructors from the main.shapes module ---

;; Constructors are qualified just like functions
(defn check-point []
  (let [p (main.shapes/make-point 3 4)]
    (main.shapes/distance-sq p)))                       ;; -> 25

;; Constructors can be called directly with qualified names
(defn check-circle []
  (main.shapes/area-approx (main.shapes/Circle 0 0 5))) ;; -> 75

;; --- Combining modules ---

;; Use math functions on values from shapes
(defn check-combined []
  (main.math/double
    (main.shapes/distance-sq (main.shapes/Point 3 4)))) ;; -> 50

;; Importing grants a local spelling; it does not expose that spelling to
;; another module. Export is explicit. main.math/offset is private, but its
;; child main.math.bridge imports it and deliberately re-exports it. Outsiders
;; can reach main.math.bridge/offset, never main.math/offset directly.
(import [main.math.bridge [offset]])

;; main.internal is private to this subtree. Its exports do not make the
;; module reachable from outside. A parent can use mod- to contain a child's
;; re-exports. Try importing main.internal/secret from an unrelated root:
;; it is refused, even though secret itself is public in that module.
(defn check-visibility []
  (if (eq-i64 (add-i64 (offset 40) (main.internal/secret)) 49) 1 0))

;; Expected exit: 9, one per passing check.
(defn main []
  (pure
    (add-i64
      (add-i64 (if (eq-i64 (check-double) 42) 1 0)
        (add-i64 (if (eq-i64 (check-triple) 30) 1 0)
                 (if (eq-i64 (check-square) 49) 1 0)))
      (add-i64
        (add-i64 (if (eq-i64 (check-abs) 7) 1 0)
                 (if (eq-i64 (check-sum-of-sq) 25) 1 0))
        (add-i64
          (add-i64 (if (eq-i64 (check-point) 25) 1 0)
                   (if (eq-i64 (check-circle) 75) 1 0))
          (add-i64 (if (eq-i64 (check-combined) 50) 1 0)
                   (check-visibility)))))))
