#!/usr/bin/env python3
"""Check ordinary equation boundaries and report machine admission by dialect."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests/support"))
from compare_answers import answers_equal, compare_he_source, is_collapse, top_level_forms


PROFILES = {"he": ["he"], "he-dtt": ["he", "--profile", "he-dtt"], "petta": ["petta"]}
CANONICAL = dict(CETTA_HE_SHARED_EXECUTION="0", CETTA_OPEN_EQUATIONS_REFERENCE="1",
                 CETTA_PREPARED_PURE_REFERENCE="1")
WALK = """(= (weight $tree)
   (if (== (get-metatype $tree) Expression)
       (if (== $tree ()) 0
           (let ($first $rest) (decons-atom $tree)
             (+ (weight $first) (weight $rest))))
       1))
"""
COUNTERS = ("prepared-pure-call-compile-attempt", "prepared-pure-call-commit",
            "prepared-pure-call-decline", "prepared-pure-answer-producer-commit",
            "open-equation-activation",
            "open-equation-declined", "bindings-version-fork", "bindings-lookup",
            "he-metatype-constant", "he-metatype-slot", "he-projection-tree",
            "he-projection-refused", "petta-result-reuse", "he-canonical-frame-peak",
            "he-dtt-scalar-head", "he-dtt-scalar-operand-refused",
            "prepared-pure-call-compile-decline", "prepared-pure-call-execution-decline",
            "prepared-pure-precheck-admitted", "prepared-pure-precheck-open",
            "prepared-pure-precheck-resource", "prepared-pure-precheck-effect",
            "prepared-pure-precheck-observer", "prepared-pure-precheck-shape",
            "prepared-pure-precheck-dispatch", "prepared-pure-type-service-fallback",
            "prepared-pure-undefined-type-operand", "prepared-pure-call-program-cache-hit",
            "prepared-pure-call-negative-cache-hit", "loop-view-calls", "loop-view-eligible",
            "loop-view-prepared-tail", "open-equation-host-transfer",
            "open-equation-entry-guard-refuted", "he-canonical-last-call",
            "he-case-summary-rigid", "he-case-summary-unknown", "he-query-closure-reuse",
            "eval-arena-alloc-bytes", "eval-arena-live-bytes-peak",
            "scratch-arena-alloc-bytes", "scratch-arena-live-bytes-peak")


def cases(depth, visits):
    # The accumulator makes every returned weight observable.
    expr = "(node " * depth + "leaf" + ")" * depth
    yield "walk", WALK + f"!(weight {expr})", str(depth + 1)
    yield "repeat", WALK + f"""
(= (total $tree $n $acc)
   (if (== $n 0) $acc
       (let $one (weight $tree) (total $tree (- $n 1) (+ $acc $one)))))
!(total {expr} {visits} 0)
""", str((depth + 1) * visits)
    yield "siblings", WALK + "!(weight (root (left alpha) (right beta (gamma)) ()))", "6"
    yield "typed-operand", "(: left Label)\n" + WALK + "!(weight (root left))", "2"
    yield "head-slot", """(= (inspect $x)
   (let ($h $r) (decons-atom $x) (get-metatype $h)))
!(inspect (name item))""", "Symbol"
    yield "relayed", WALK + """(= (measure $x) (weight $x))
(= (visit $x) (let ($h $r) (decons-atom $x) (+ (measure $h) (measure $r))))
!(visit (tag (node a) (node b)))""", "5"
    yield "head-remainder", """(= (pair $x)
   (let ($h $r) (decons-atom $x) (Pair $h $r)))
!(pair (red yellow blue))""", "(Pair red (yellow blue))"
    for label, rhs in (("plus", "(+ 1 2)"), ("equality", "(== a b)"),
                       ("kind", "(get-metatype a)"), ("construct", "(cons-atom a ())"),
                       ("destructure", "(decons-atom (a b))")):
        yield label, f"""(= (loop $n)
   (if (== $n 0) done (let $unused {rhs} (loop (- $n 1)))))
!(loop {visits})""", "done"
    yield "conditional", """(= (eligible $x) (> $x 2))
(= (increment $v) (if (eligible $v) (+ $v 1) 0))
!(increment 4)""", "5"
    yield "declared-conditional", """(: eligible (-> Number Bool))
(= (eligible $x) (> $x 2))
(= (increment $v) (if (eligible $v) (+ $v 1) 0))
!(increment 4)""", "5"
    yield "computed-operand", """(: successor (-> Number Number))
(= (successor $v) (+ $v 1))
(= (run $v) (successor (+ $v 2)))
!(run 3)""", "6"
    yield "duplicate-signature", """(: eligible (-> Number Bool))
(: eligible (-> Number Bool))
(= (eligible $x) (> $x 2))
!(eligible 3)""", {"he": "True", "he-dtt": "True", "petta": "true"}
    for label, condition in (("named-loop", "(eligible $n)"), ("inline-loop", "(> $n 2)"),
                             ("declared-loop", "(eligible $n)")):
        signature = "(: eligible (-> Number Bool))\n" if label == "declared-loop" else ""
        yield label, f"""{signature}(= (eligible $x) (> $x 2))
(= (run $n $acc)
  (if (== $n 0) $acc
    (let* (($next (- $n 1)) ($hit {condition}))
      (if $hit (run $next (+ $acc 1)) (run $next $acc)))))
!(run {visits} 0)""", str(max(visits - 2, 0))
    yield "lexical", """(= (shape $x) (let* (($y $x) ($z (get-metatype $y)))
  (case $z ((Expression object) ($other leaf)))))
!(shape (pair x y))""", "object"
    yield "higher-order", """(= (reflect $x) (get-metatype $x))
(= (use $f $x) ($f $x))
!(use reflect (pair a b))""", "Expression"
    yield "sequence", """(= (run $x)
   (let* (($y (+ $x 2)) ($test (> $y 4))) (if $test (+ $y 1) 0)))
!(run 3)""", "6"
    yield "row-helper", """(row 1)
(row 3)
(row 3)
(row 4)
(= (eligible $x) (> $x 2))
(= (collect) (match &self (row $v) (case (eligible $v) ((True (+ $v 1))))))
!(collapse (collect))""", "(4 4 5)"
    yield "computed-head", """(= (apply $op $v) ($op $v))
(= (shift $x) (+ $x 2))
(= (choose $x) (if (> $x 0) shift unused))
!(let $op (choose 3) (apply $op 4))""", "6"
    yield "alternatives", """(= (value) 4)
(= (value) 4)
(= (value) 9)
(= (ordered) (let $x (value) (if (> $x 3) (+ $x 1) 0)))
!(collapse (ordered))""", "(5 5 10)"
    yield "match-empty", """(row a)
(= (no-row) (match &self (row nope) (bad)))
!(collapse (no-row))""", "()"
    yield "choice", """(= (source) (node a))
(= (source) (node a))
(= (source) leaf)
(= (inspect) (let $v (source) (get-metatype $v)))
!(collapse (inspect))""", "(Expression Expression Symbol)"
    yield "unit-left", """(= (empty-tree $x) (== () $x))
!(empty-tree (node leaf))""", {"he": "False", "he-dtt": "False", "petta": "false"}
    yield "unit-right", """(= (empty-tree $x) (== $x ()))
!(empty-tree (node leaf))""", {"he": "False", "he-dtt": "False", "petta": "false"}
    yield "unit-both", """(= (empty-tree $x) (== $x ()))
!(empty-tree ())""", {"he": "True", "he-dtt": "True", "petta": "true"}


def execute(binary, profile, source, flags, stats, fuel=None):
    cmd = [binary, "--lang", *PROFILES[profile]]
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    if stats:
        cmd.append("--emit-runtime-stats")
    path = source if isinstance(source, Path) else "/dev/stdin"
    content = None if isinstance(source, Path) else source
    result = subprocess.run(cmd + [path], text=True, input=content, capture_output=True,
                            env=dict(os.environ, **flags))
    counts = dict(re.findall(r"^runtime-counter (\S+) (\d+)$", result.stderr, re.M))
    errors = re.sub(r"^runtime-counter .*\n", "", result.stderr, flags=re.M)
    return (result.returncode, result.stdout, errors), {k: int(v) for k, v in counts.items()}


def agrees(dialect, source, expected, actual):
    if actual == expected:
        return True
    if actual[0] != expected[0] or actual[2] != expected[2]:
        return False
    code = source.read_text() if isinstance(source, Path) else source
    if dialect != "petta":
        return compare_he_source(code, expected[1], actual[1])[0]
    # The PeTTa fixtures publish one line per query. Compare a collapse
    # as a bag while keeping the sequence of distinct observations.
    queries = [form for _, form, query in top_level_forms(code) if query]
    want, got = expected[1].splitlines(), actual[1].splitlines()
    return len(queries) == len(want) == len(got) and all(
        answers_equal([a], [b], collapse=is_collapse(q))
        for q, a, b in zip(queries, want, got))


def guard_cases():
    # A bad later argument prevents the first argument's write in HE.
    # PeTTa's strict argument evaluation has already published that write.
    yield "typed-before-effects", """!(bind! &events (new-space))
(: take-two (-> Number Number Number))
(= (take-two $x $y) (+ $x $y))
(: note (-> Number Number))
(= (note $x) (let $_ (add-atom &events (seen $x)) $x))
!(case (take-two (note 7) "bad") (((Error $a $r) rejected) ($other accepted)))
!(collapse (match &events (seen $x) $x))
!(take-two (note 4) 1)
!(collapse (match &events (seen $x) $x))""", (
        "[()]\n[rejected]\n[()]\n[5]\n[(4)]\n", "(7)\n5\n(7 4)\n")
    yield "held-effect", """!(bind! &events (new-space))
(= (emit $x) (let $_ (add-atom &events (ran $x)) leaf))
(= (peek $x) (get-metatype (emit $x)))
(= (look $x) (get-metatype $x))
!(peek a)
!(look (emit b))
!(collapse (match &events (ran $v) $v))""", (
        "[()]\n[Expression]\n[Symbol]\n[(b)]\n", "Symbol\nSymbol\n(a b)\n")
    for label, fn, initial, changed in (
        ("recur", WALK, "3", "2"),
        ("return", "(= (weight $x) (let ($h $r) (decons-atom $x) $r))", "(f a)", "new"),
    ):
        for pattern in ("a", "$any"):
            yield f"{label}-edit-{pattern}", fn + f"""
!(weight (box f a))
!(add-atom &self (= (f {pattern}) new))
!(weight (box f a))
!(remove-atom &self (= (f {pattern}) new))
!(weight (box f a))""", (
                f"[{initial}]\n[()]\n[{changed}]\n[()]\n[{initial}]\n",
                f"{initial}\ntrue\n{initial}\ntrue\n{initial}\n")


def he_controls():
    # A Boolean on either side fixes the type of the other operand.
    # Preserve the helper's alternative results across edits.
    yield "boolean-peer", """!(bind! &rows (new-space))
!(add-atom &rows (col 1))
!(add-atom &rows (col 3))
(= (threshold $x) (> $x 2))
(= (eligible $x) (threshold $x))
(= (accept) (match &rows (col $x) (case (== (eligible $x) True) ((True $x)))))
(= (reject) (match &rows (col $x) (case (== False (eligible $x)) ((True $x)))))
!(accept)
!(reject)
!(add-atom &self (= (threshold 3) True))
!(accept)
!(remove-atom &self (= (threshold 3) True))
!(add-atom &self (= (threshold 3) False))
!(accept)
!(reject)
!(remove-atom &self (= (threshold 3) False))
!(add-atom &self (: eligible (-> Number Atom)))
!(collapse (accept))
!(collapse (reject))
!(remove-atom &self (: eligible (-> Number Atom)))
!(accept)
!(reject)""", {}, (
        "[()]\n" * 3 + "[3]\n[1]\n[()]\n[3, 3]\n[()]\n[()]\n[3]\n[1, 3]\n" +
        "[()]\n" * 5 + "[3]\n[1]\n")

    # Two equal rows are two occurrences. A second successful equation
    # doubles their contribution. An Atom range keeps the payload as data.
    rows = "[4, 4, 6]\n"
    doubled = "[4, 4, 4, 4, 6]\n"
    yield "returned-row-comparison", """!(bind! &rows (new-space))
!(add-atom &rows (col 1))
!(add-atom &rows (col 3))
!(add-atom &rows (col 3))
!(add-atom &rows (col 5))
(= (eligible $x) (function (return (> $x 2))))
(= (proxy $v) (eligible $v))
(= (visit) (match &rows (col $v) (case (eligible $v) ((True (+ $v 1))))))
(= (nested) (match &rows (col $v) (case (proxy $v) ((True (+ $v 1))))))
!(visit)
!(visit)
!(nested)
!(add-atom &self (= (eligible 3) True))
!(visit)
!(nested)
!(remove-atom &self (= (eligible 3) True))
!(visit)
!(add-atom &self (: eligible (-> Number Atom)))
!(collapse (visit))
!(eligible 3)
!(remove-atom &self (: eligible (-> Number Atom)))
!(visit)
!(eligible 3)
!(function (return (> 3 2)))""", {}, (
        "[()]\n" * 5 + rows * 3 + "[()]\n" + doubled * 2 + "[()]\n" + rows +
        "[()]\n[()]\n[(> 3 2)]\n[()]\n" + rows + "[True]\n[(> 3 2)]\n")

    yield "return-demands", """(= (eligible $x) (function (return (> $x 2))))
!(eligible 3)
!(function (return (> 3 2)))
(: held (-> Number Atom))
(= (held $x) (function (return (> $x 2))))
!(held 3)
(= (arithmetic $x) (function (return (+ $x 2))))
!(arithmetic 3)
!(function (return (+ 3 2)))
(= (choose $x) (function (return (if (> $x 2) (arithmetic $x) 0))))
!(choose 3)
!(choose 0)
(= (dup $x) (function (return (superpose ($x $x)))))
!(dup 9)
(= (deliver $x) (function (return (function (return (+ $x 2))))))
!(deliver 3)
(= (touch $x) (function (return (add-atom &self (hit $x)))))
!(touch 3)
!(match &self (hit $k) $k)""", {}, (
        "[True]\n[(> 3 2)]\n[(> 3 2)]\n[5]\n[(+ 3 2)]\n"
        "[5]\n[0]\n[9, 9]\n[(+ 3 2)]\n[()]\n[3]\n")

    yield "return-control-edits", """(= (inc $x) (function (return (+ $x 2))))
!(inc 3)
!(add-atom &self (= (return $x) 15))
!(inc 3)
!(remove-atom &self (= (return $x) 15))
!(inc 3)
!(add-atom &self (= (function $x) 17))
!(inc 3)
!(remove-atom &self (= (function $x) 17))
!(inc 3)""", {}, (
        "[5]\n" + "[()]\n[5]\n" * 4)

    # An equation delivers the returned syntax to the enclosing demand.
    # A second equation invalidates a single-definition comparison plan.
    for name, body in (("return", "(function (return (> $x 2)))"),
                       ("seq", "(let* (($y $x) ($z 2)) (> $y $z))"),
                       ("binding", "(let $y $x (> $y 2))")):
        yield "predicate-" + name, f"""(= (threshold $x) {body})
(= (eligible $x) (threshold $x))
(= (visit $x) (if (eligible $x) (+ $x 1) 0))
!(visit 1)
!(visit 3)
!(add-atom &self (= (threshold 3) True))
!(visit 3)
!(remove-atom &self (= (threshold 3) True))
!(visit 3)""", {}, "[0]\n[4]\n[()]\n[4, 4]\n[()]\n[4]\n"

    # The first three producers have no value. A held kind observation
    # and a held constructor still receive their literal operands.
    yield "empty-vs-held", """(= (pass $x) (let $y $x 42))
(= (ignored $x) (let $kind (get-metatype $x) (let $y Empty 42)))
(= (skip $x) (let* (($z (get-metatype $x)) ($y (if (== $x 1) Empty 2))) 42))
(= (peek $x) (get-metatype Empty))
!(pass Empty)
!(ignored a)
!(skip 1)
!(skip 0)
!(peek 1)
!(get-metatype Empty)
!(cons-atom Empty ())""", {"he": "", "he-dtt": "[]\n" * 3}, "[42]\n[Symbol]\n[Symbol]\n[(Empty)]\n"
    yield "scalar-classes", """(: keep-text (-> String String))
(= (keep-text $s) $s)
(: keep-flag (-> Bool Bool))
(= (keep-flag $b) $b)
!(keep-text "abc")
!(keep-flag True)
!(case (keep-text 3) (((Error $a $r) rejected) ($other accepted)))
!(keep-text "later")""", {}, '["abc"]\n[True]\n[rejected]\n["later"]\n'
    yield "signature-edits", """(: increment (-> Number Number))
(= (increment $x) (+ $x 1))
!(increment 4)
!(add-atom &self (: increment (-> String String)))
!(increment 4)
!(remove-atom &self (: increment (-> String String)))
!(increment 4)
!(remove-atom &self (: increment (-> Number Number)))
!(add-atom &self (: increment (-> String String)))
!(case (increment 4) (((Error $a $r) rejected) ($other accepted)))
!(remove-atom &self (: increment (-> String String)))
!(add-atom &self (: increment (-> Number Number)))
!(increment 4)""", {}, "[5]\n[()]\n[5]\n[()]\n[5]\n[()]\n[()]\n[rejected]\n[()]\n[()]\n[5]\n"
    yield "new-comparison-rule", """(= (eligible $x) (> $x 2))
(= (proxy $v) (eligible $v))
(= (run $v) (let* (($x (+ $v 1)) ($hit (proxy $x))) (if $hit yes no)))
!(run 2)
!(run 1)
!(add-atom &self (= (eligible 3) False))
!(run 2)
!(remove-atom &self (= (eligible 3) False))
!(run 2)""", {}, "[yes]\n[no]\n[()]\n[yes, no]\n[()]\n[yes]\n"


def check_conflicts(binary):
    # A missing second value cannot erase an earlier type error. An
    # equation edit can remove the conflict while the caller stays live.
    cases = (
        ("""(= (positive $x) (if (> $x 0) $x (empty)))
(= (visit $x) (+ (positive $x) 1))
!(visit 1)
!(visit 2)
!(collapse (visit 0))
!(visit 3)
!(remove-atom &self (= (positive $x) (if (> $x 0) $x (empty))))
!(add-atom &self (= (positive $x) (+ $x 40)))
!(visit 0)
!(visit 2)""", ["2", "3", "()", "4", "()", "()", "41", "43"]),
        ("""(= (positive $x) (if (> $x 0) $x (empty)))
(= (first $x) (if (== $x 0) "invalid" 1))
(= (visit $x) (+ (first $x) (positive $x)))
!(visit 1)
!(case (visit 0) (((Error $a $r) rejected) ($ok success)))
!(visit 3)
!(case (visit 0) (((Error $a $r) rejected) ($ok success)))""",
         ["2", "rejected", "4", "rejected"]),
    )
    count = 0
    for source, answers in cases:
        exact = (0, "".join(f"[{a}]\n" for a in answers), "")
        for dialect in ("he", "he-dtt"):
            direct, _ = execute(binary, dialect, source, {}, False)
            replay, _ = execute(binary, dialect, source, {"CETTA_HE_RECHECK_CONFLICTS": "1"}, False)
            reference, _ = execute(binary, dialect, source, CANONICAL, False)
            if not all(agrees(dialect, source, exact, x) for x in (direct, replay, reference)):
                raise AssertionError((dialect, "typed conflict", exact, direct, replay, reference))
            count += 3
    return count


def check_refusal_heads(binary):
    # More cold heads than filter bits. Refusing compilation of one helper
    # cannot suppress another helper, even when both hit the same bit.
    forms = ["(= (positive $x) (if (> $x 0) $x (empty)))"]
    for i in range(65):
        forms.append(f"(= (visit-{i} $x) (+ (positive $x) {i}))")
    forms.extend(f"(= (ordinary-{i} $x) (+ $x {i}))" for i in range(65))
    answers = []
    for arg in (1, 2):
        for i in range(65):
            forms.extend((f"!(visit-{i} {arg})", f"!(ordinary-{i} {arg})"))
            answers.extend([f"[{i + arg}]"] * 2)
    source = "\n".join(forms)
    exact = (0, "\n".join(answers) + "\n", "")
    for dialect in ("he", "he-dtt"):
        direct, _ = execute(binary, dialect, source, {}, False)
        reference, _ = execute(binary, dialect, source, CANONICAL, False)
        if not all(agrees(dialect, source, exact, x) for x in (direct, reference)):
            raise AssertionError((dialect, "refusal heads", direct, reference))
    return 4


def check_literal_entry(binary):
    # The same reusable entry must accept different tuple lengths and
    # arguments. Once either the whole tuple or a tail becomes a call,
    # its result must go through the ordinary argument computation again.
    fixed = """(= (walk-values $xs)
   (if (== $xs ()) 0
       (let ($x $rest) (decons-atom $xs) (+ $x (walk-values $rest)))))
!(walk-values ())
!(walk-values (1 2))
!(walk-values (10 20 30))
!(walk-values (2 3))"""
    edited = fixed + """
!(add-atom &self (= (1 2) (8 9)))
!(walk-values (1 2))
!(walk-values (10 20 30))
!(remove-atom &self (= (1 2) (8 9)))
!(walk-values (1 2))
!(walk-values (10 20 30))
!(add-atom &self (= (2) (42)))
!(walk-values (1 2))
!(remove-atom &self (= (2) (42)))
!(walk-values (1 2))"""
    retained = """(= (hold-pass $v) $v)
(= (at-rest $v) (let $one (println! forced) (1 2)))
!(hold-pass (1 2))
!(hold-pass (9 4))
!(hold-pass (at-rest go))
!(let $old (hold-pass (1 2)) (let $u (add-atom &self (= (1 2) (8 9))) (Pair $old (hold-pass (1 2)))))
!(remove-atom &self (= (1 2) (8 9)))
!(hold-pass (1 2))
!(hold-pass (9 4))"""
    recheck = {"CETTA_HE_LITERAL_ENTRY_REFERENCE": "1"}
    total = 0
    for name, program, output in (
            ("literal-entry", fixed, "[0]\n[3]\n[60]\n[5]\n"),
            ("numeric-edit", edited,
             "[0]\n[3]\n[60]\n[5]\n[()]\n[17]\n[60]\n[()]\n[3]\n[60]\n[()]\n[43]\n[()]\n[3]\n"),
            ("captured-tuple", retained,
             "forced\n[(1 2)]\n[(9 4)]\n[(1 2)]\n[(Pair (1 2) (8 9))]\n[()]\n[(1 2)]\n[(9 4)]\n")):
        for flags in ({}, CANONICAL, recheck, {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}):
            result, _ = execute(binary, "he-dtt", program, flags, False)
            if result != (0, output, ""):
                raise AssertionError((name, flags, result))
            total += 1
    return total


def check_guards(binary):
    total = check_conflicts(binary) + check_refusal_heads(binary) + check_literal_entry(binary)
    for name, source, expected in guard_cases():
        for dialect in PROFILES:
            exact = (0, expected[dialect == "petta"], "")
            for flags in ({}, CANONICAL, {"CETTA_HE_SCALAR_REFERENCE": "1"},
                          {"CETTA_HE_STRUCTURAL_REFERENCE": "1"},
                          {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}):
                result, _ = execute(binary, dialect, source, flags, False)
                if not agrees(dialect, source, exact, result):
                    raise AssertionError((name, dialect, flags, exact, result))
                total += 1
    for name, source, prefix, suffix in he_controls():
        for dialect in ("he", "he-dtt"):
            exact = (0, prefix.get(dialect, "") + suffix, "")
            for flags in ({}, CANONICAL, {"CETTA_HE_SCALAR_REFERENCE": "1"},
                          {"CETTA_OPEN_EQUATIONS_REFERENCE": "1",
                           "CETTA_PREPARED_PURE_REFERENCE": "1"},
                          {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}):
                result, _ = execute(binary, dialect, source, flags, False)
                if not agrees(dialect, source, exact, result):
                    raise AssertionError((name, dialect, flags, exact, result))
                total += 1
    # The importer retains the prepared plan while the provider changes.
    # A new declaration must cause revalidation even on a head-cache hit.
    module = Path(__file__).resolve().parents[2] / "tests/he/module_import_v1/scalar_client.metta"
    expected = (0, module.with_suffix(".expected").read_text(), "")
    for dialect in ("he", "he-dtt"):
        for flags in ({}, CANONICAL, {"CETTA_HE_SCALAR_REFERENCE": "1"},
                      {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}):
            result, _ = execute(binary, dialect, module, flags, False)
            if result != expected:
                raise AssertionError(("live typed provider", dialect, flags, expected, result))
            total += 1
    # Compare both sides of the completion boundary. Resource exhaustion
    # has its own exit status and diagnostic, even with no answers yet.
    for name, source, _ in cases(1, 1):
        if name not in ("walk", "head-slot", "head-remainder", "kind", "construct", "destructure",
                        "sequence", "conditional", "declared-conditional", "declared-loop",
                        "computed-operand"):
            continue
        for dialect in ("he", "he-dtt"):
            statuses = set()
            for fuel in (1, 13, 14, 19, 20, 33, 34, 37, 38, 96, 128, 512):
                ref, _ = execute(binary, dialect, source, CANONICAL, False, fuel)
                result, _ = execute(binary, dialect, source, {}, False, fuel)
                if ref != result or (ref[0] and "fuel-exhausted" not in ref[2]):
                    raise AssertionError((name, dialect, fuel, ref, result))
                statuses.add(ref[0] == 0)
                total += 1
            if len(statuses) != 2:
                raise AssertionError((name, dialect, "missing exhausted or complete run"))
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--stats", action="store_true")
    parser.add_argument("--baseline-stats", action="store_true",
                        help="also report counters from a statistics baseline")
    parser.add_argument("--program", action="append", type=Path,
                        help="check a deterministic file in place, repeatable")
    parser.add_argument("--dialect", choices=PROFILES, help="dialect of the supplied files")
    parser.add_argument("--summary", action="store_true", help="omit per-case counter records")
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--visits", type=int, default=8)
    parser.add_argument("--emit", type=Path, help="only write the generated MeTTa inputs for profiling")
    args = parser.parse_args()
    if args.depth < 1 or args.visits < 1:
        parser.error("depth and visits must be positive")
    if args.baseline_stats and not (args.stats and args.baseline):
        parser.error("--baseline-stats requires --stats and --baseline")
    if bool(args.program) != bool(args.dialect) or (args.emit and args.program):
        parser.error("use --program and --dialect together, without --emit")
    binary = args.binary.resolve(strict=True)
    total = 0
    inputs = cases(args.depth, args.visits)
    if args.program:
        inputs = ((str(p), p.resolve(strict=True), None) for p in args.program)
    for name, source, expected in inputs:
        if args.emit:
            args.emit.mkdir(exist_ok=True, parents=True)
            (args.emit / (name + ".metta")).write_text(source + "\n")
            continue
        for dialect in ([args.dialect] if args.program else PROFILES):
            ref, _ = execute(binary, dialect, source, CANONICAL, False)
            if args.program:
                if ref[0]:
                    raise AssertionError((name, dialect, "reference failed", ref))
            else:
                value = expected[dialect] if isinstance(expected, dict) else expected
                exact = (0, (value if dialect == "petta" else f"[{value}]") + "\n", "")
                if not agrees(dialect, source, exact, ref):
                    raise AssertionError((name, dialect, "oracle", exact, ref))
            if args.baseline:
                old, previous = execute(args.baseline.resolve(strict=True), dialect, source,
                                        {}, args.baseline_stats)
                if not agrees(dialect, source, ref, old):
                    raise AssertionError((name, dialect, "baseline", old, ref))
            actual, counts = execute(binary, dialect, source, {}, args.stats)
            if not agrees(dialect, source, ref, actual):
                raise AssertionError((name, dialect, "default", actual, ref))
            if not args.program and name in {
                    "walk", "repeat", "head-remainder", "choice", "typed-operand", "named-loop",
                    "declared-conditional", "declared-loop", "computed-operand", "duplicate-signature"}:
                for flag in ("CETTA_HE_STRUCTURAL_REFERENCE", "CETTA_HE_SCALAR_REFERENCE",
                             "CETTA_PREPARED_PURE_CODE_REFERENCE"):
                    other, _ = execute(binary, dialect, source, {flag: "1"}, False)
                    if not agrees(dialect, source, ref, other):
                        raise AssertionError((name, dialect, flag, other, ref))
            if args.stats:
                if not counts:
                    raise AssertionError((name, "missing runtime counters"))
                metrics = {k: counts[k] for k in COUNTERS}
                record = dict(case=name, dialect=dialect, counts=metrics)
                if args.baseline_stats:
                    if not previous:
                        raise AssertionError((name, "missing baseline counters"))
                    record["baseline"] = {k: previous[k] for k in COUNTERS if k in previous}
                if not args.summary:
                    print(json.dumps(record))
            total += 1
    if args.emit:
        return
    controls = 0 if args.program else check_guards(binary)
    if args.summary or not args.stats:
        print(f"PASS: compared {total} programs and checked {controls} guards")


if __name__ == "__main__":
    main()
