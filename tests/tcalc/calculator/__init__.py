"""Independent textbook reference calculator and differential fuzzers for GSLT -> Transform.

All modules in this package are implemented directly in pure Python from the
operational and equational definitions, sharing no parser, compiler, or internal
term representation with CeTTa.

Modules:
  language.py         Pure-Python GSLT language, sort, pattern, term, and rule AST.
  printer.py          .module source printer and .tcalc S-expression serializer/parser.
  calculator.py       Textbook reference calculator: de Bruijn alpha-equivalence,
                      HashBag/HashSet/Vec algebras, type-first declaration-scoped
                      literal owners, bounded equational closure, 1-step/reachability,
                      inductive/functional judgments with `fresh ... with ...`,
                      modal `dia`/`box`, and strict sort inference.
  compare.py          Differential harness comparing CeTTa against the calculator,
                      9 calculator-free laws (budget monotonicity, step-is-path,
                      equality-is-path, target/source equality closure, path
                      composition, NO-UNDECIDED, rule-order invariance, and
                      unrelated-rule invariance), big-term stress (13/57-element
                      collections, depth-50 nesting), short-proof fairness
                      (MISSED@200k), and 18 hand-crafted self-tests.
  random_languages.py Random full-feature language generator, differential fuzzer,
                      delta-minimizer, and planted-fault calibration.
  random_layers.py    Extended ergonomic-layer fuzzer covering indexed Inductives
                      with SortParams (including strict ill-indexed refusal),
                      theory joins (\\/), Exports and Replacements, and full stacks.
  random_maps.py      Independent random theory-map generator and ground-term
                      semantic judge (14 families, steps and paths, carried modal
                      transport, and growth survival).
  random_families.py  Independent random Ind(GSLT) family fuzzer (chains and
                      forks with joins, fixed/open families with two unseen future
                      extensions, forged receipt rejection, cofinality invariance,
                      exact strong bisimulation behavior, and family maps).
  fixtures/           Minimal shrunk .module reproducers for previously discovered
                      fairness, literal-owner, judgment, binder, and undecided bugs.

Honest scope boundaries:
  - Bounded equational and reachability caps return `unknown` rather than guessing
    on infinite or deep classes; those cases are still governed by the 9
    calculator-free laws and replay checks.
  - Finite-budget search cannot refute infinite equivalence classes (such as
    `F(D) = C = D`), where `(not-yet ...)` is accepted as sound.
  - Random generators cover finite structured theories rather than large proof
    libraries or external host effects.

Tracked under-a-minute regression gate (from repository root):
  python3 tests/tcalc/check_calculator.py ./cetta <work-dir>

Long developer runs (use temporary directories unless --work is supplied):
  python3 tests/tcalc/calculator/compare.py
  python3 tests/tcalc/calculator/random_languages.py --mode fuzz --count 400 --seed 2030 --jobs 4
  python3 tests/tcalc/calculator/random_languages.py --mode calibrate --count 100 --seed 20261216 --jobs 4
  python3 tests/tcalc/calculator/random_layers.py --ind 50 --join 50 --er 50 --comb 50 --seed 2030 --jobs 4
  python3 tests/tcalc/calculator/random_maps.py --mode fuzz --count 280 --seed 2030 --jobs 4
  python3 tests/tcalc/calculator/random_families.py --chains 20 --forks 20 --seed 2030 --jobs 4
"""
