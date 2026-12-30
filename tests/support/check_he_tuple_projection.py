#!/usr/bin/env python3
"""Exercise HE return provenance for evaluated tuple arguments and fresh tails."""
import os
from pathlib import Path
import random
import subprocess
import sys

from compare_answers import compare_he_source


DEFINITIONS = """
(= (scan $key $xs)
   (if (== $xs ()) False
       (let ($x $rest) (decons-atom $xs)
          (if (== $x $key) True (scan $key $rest)))))
(= (sum-list $xs)
   (if (== $xs ()) 0
       (let ($x $rest) (decons-atom $xs) (+ $x (sum-list $rest)))))
(= (late $x) (9))
(= (project $xs) (let ($x $rest) (decons-atom $xs) $rest))
(: keep (-> Atom Atom))
(= (keep $x) $x)
(= (hold-rest $xs) (let ($x $rest) (decons-atom $xs) (keep $rest)))
(= (take-one $xs) (let ($x $rest) (decons-atom $xs) $x))
"""


def run(binary, profile, source, reference=False, fuel=None, shared=None):
    env = dict(os.environ, CETTA_PREPARED_PURE_REFERENCE=str(int(reference)),
               CETTA_PREPARED_PURE_DEBUG=str(int(not reference)))
    if shared is not None:
        env["CETTA_HE_SHARED_EXECUTION"] = str(int(shared))
    args = [binary, "--lang", "he", *profile]
    if fuel is not None:
        args += ["--fuel", str(fuel)]
    r = subprocess.run([*args, "-e", DEFINITIONS + source], text=True,
                       capture_output=True, timeout=30, env=env)
    if r.returncode and fuel is None:
        raise AssertionError((profile, r.returncode, r.stdout[-120:], r.stderr[-300:]))
    return (r.returncode, r.stdout.splitlines()), r.stderr


def same_answers(source, expected, actual):
    return (expected[0] == actual[0] and
            compare_he_source(source, "\n".join(expected[1]), "\n".join(actual[1]))[0])


def check_literal_rows(binary, profile):
    # A deconstruction leaves an unmarked suffix. A real constructor
    # already evaluated by HE must survive a later change to the program.
    root = Path(__file__).resolve().parents[2]
    fixture = root / "benchmarks/inference_cost_axes/literal_tails.metta"
    rows = fixture.read_text().replace("countdown 2000", "countdown 32").replace(
        "countdown 60", "countdown 9")
    definitions = rows.split("\n!", 1)[0]
    edits = definitions + """
!(let $ys (backwards (1 2))
   (let $one (backwards (1))
     (let $raw (keep (1 2))
       (let $change (add-atom &self (= (1) (9)))
         (Values $ys $one $raw (1))))))
!(backwards (1))
!(remove-atom &self (= (1) (9)))
!(backwards (1))
"""
    dangers = definitions + """
!(prepend-all (0 late 2) (4))
!(backwards (1 late 2))
!(prepend-all (quote ((+ 1 2))) (3))
!(let $x (keep (0 + 1 2)) (project $x))
!(let $x (keep (0 + 1 2)) (hold-rest $x))
!(backwards ((1 2) (3)))
!(prepend-all (1) (a b))
!(prepend-all (1) (quote (a b)))
(: raw (-> Atom Atom))
(= (raw $x) $x)
!(raw (backwards (1 2)))
!(add-atom &self (held-row (9 late 2)))
!(match &self (held-row $t) (prepend-all $t (3)))
!(match &self (held-row $t) (let $r (project $t) $r))
!(match &self (held-row $t) (hold-rest $t))
"""
    for i, source in enumerate((rows, edits, dangers)):
        reference, _ = run(binary, profile, source, reference=True)
        actual, trace = run(binary, profile, source)
        if not same_answers(source, reference, actual):
            raise AssertionError((profile, "literal suffix", reference, actual))
        if i == 0 and not profile:
            if actual != (0, ["[34]", "[9]", "[(4 3 2 1)]", "[(3 4)]", "[(3 4)]"]):
                raise AssertionError(("literal list results", actual))
            if ("bodies lowered to register code" not in trace or
                    "the HE marks of its answers are not decided call=(countdown " in trace or
                    "the HE marks of its answers are not decided call=(backwards " in trace):
                raise AssertionError(("literal list admission", trace[:500]))

    # The answer collector asks before there is a compiled program.
    # An empty branch can overlap the equation for the base case. The
    # entry can decline once on source syntax, then the recursive calls
    # have value arguments and should carry their own tuple evidence.
    alternatives = definitions + """
(= (glue () $ys) $ys)
(= (glue $xs $ys)
   (if (== $xs ()) (empty)
       (let ($x $tail) (decons-atom $xs)
         (let $more (glue $tail $ys) (cons-atom $x $more)))))
!(let $xs (countdown 32)
   (let $all (glue $xs (8 9)) (size-atom $all)))
"""
    reference, _ = run(binary, profile, alternatives, reference=True)
    actual, trace = run(binary, profile, alternatives)
    if not same_answers(alternatives, reference, actual):
        raise AssertionError((profile, "overlapping clauses", reference, actual))
    if not profile:
        refused = "the HE marks of its answers are not decided call=(glue "
        if actual != (0, ["[34]"]) or trace.count(refused) > 1:
            raise AssertionError(("recursive tuple evidence", actual, trace[:500]))


def check_fuel(binary, profile, source, answer):
    # Both implementations must finish with the right result when given
    # enough fuel. A shorter run may finish or explicitly exhaust its budget.
    for shared in (False, True):
        statuses = set()
        for fuel in (1, 8, 16, 32, 128, 1024):
            actual, trace = run(binary, profile, source, fuel=fuel, shared=shared)
            if actual[0] == 1 and not actual[1] and "fuel-exhausted" in trace:
                statuses.add("exhausted")
            elif same_answers(source, (0, [answer]), actual) and "fuel-exhausted" not in trace:
                statuses.add("complete")
            else:
                raise AssertionError((profile, shared, fuel, actual, trace[-300:]))
        if statuses != {"exhausted", "complete"}:
            raise AssertionError((profile, shared, statuses))


def check_tuple_types(binary, profile):
    def compare(source, expected):
        for shared in (False, True):
            actual, _ = run(binary, profile, source, shared=shared)
            if not same_answers(source, expected, actual):
                raise AssertionError((profile, source, shared, actual, expected))

    item = """(: item (-> Atom P))
(: item (-> Atom Q))
"""
    row = "((item a) (item a))"
    errors = " ".join(
        f"(Error (absent {row}) (BadArgType 1 (Z Z) ({x} {y})))"
        for x in "PQ" for y in "PQ"
    )
    # The first type fails. A later one runs the body exactly once.
    # A total miss reports every rejected occurrence.
    compare(item + f"""(: later (-> (Q P) Symbol))
(= (later $x) (let $_ (add-atom &self touched) ok))
!(collapse (later {row}))
!(collapse (match &self touched seen))
(: absent (-> (Z Z) Symbol))
(= (absent $x) (let $_ (add-atom &self raised) no))
!(collapse (absent {row}))
!(collapse (match &self raised seen))
!(collapse (get-type {row}))
!(remove-atom &self (: item (-> Atom P)))
!(collapse (get-type {row}))
!(add-atom &self (: item (-> Atom P)))
!(collapse (get-type {row}))
!(collapse (later {row}))""",
            (0, ["[(ok)]", "[(seen)]", f"[({errors})]", "[()]",
                 "[((P P) (P Q) (Q P) (Q Q))]", "[()]", "[((Q Q))]", "[()]",
                 "[((Q Q) (Q P) (P Q) (P P))]", "[(ok)]"]))

    # Duplicate field types produce separate tuple derivations.
    rows = " ".join(f"({x} {y})" for x in "PQP" for y in "PQP")
    compare(f"""(: (item a) P)
(: (item a) Q)
(: (item a) P)
!(collapse (get-type {row}))
!(== {row} ())
!(== () {row})""", (0, [f"[({rows})]", "[False]", "[False]"]))

    # Round-trip one value. The first two occurrences must still alias
    # and the third must remain independent, whatever their fresh names.
    observed = f"""(: marker (-> Atom))
(= (marker) (symbol $v $v $u))
!(== {row} ())
!(let $w (marker) (let $s (repr $w) (parse $s)))"""
    result = ["[False]", "[(symbol $a $a $b)]"]
    compare(item + observed, (0, result))
    compare(item + f"""(: pick (-> $t Bool))
(= (pick $v) True)
!(pick {row})
""" + observed, (0, ["[True]", *result]))

    # A late empty coordinate cancels even a very wide partial product.
    fields = " ".join(["(item a)"] * 48)
    if "he-dtt" not in profile:
        compare(item + f"!(collapse (get-type ({fields} (missing a))))", (0, ["[(%Undefined%)]"]))
        check_fuel(binary, profile, item + f"""(: wide (-> $t Bool Bool))
(= (wide $x $y) $y)
!(wide ({fields}) True)""", "[True]")

    call = item + f"""(: trial (-> (P P) Bool))
(= (trial $x) True)
!(trial {row})"""
    check_fuel(binary, profile, call, "[True]")
    print("PASS HE tuple typings", *profile, "including rejection, edits, effects and fuel")


def check(binary, profile):
    def compare(source, expected=None):
        actual, trace = run(binary, profile, source)
        reference, _ = run(binary, profile, source, True)
        if (not same_answers(source, reference, actual) or
                (expected is not None and not same_answers(source, (0, expected), actual))):
            raise AssertionError((profile, source[:180], actual, reference, expected))
        return trace

    # A tuple of literals and a tuple containing a callable tail must never
    # collide in the cache, regardless of which one populated it first.
    for reverse in [False, True]:
        calls = [("(scan 9 (0 1 2))", "[False]"), ("(scan 9 (0 late 20))", "[True]")]
        calls = (calls[::-1] if reverse else calls) * 2
        trace = compare("".join("!" + q + "\n" for q, _ in calls), [a for _, a in calls])
        if "bodies lowered to register code" not in trace:
            raise AssertionError("no prepared computation")
        decline = "the HE marks of its answers are not decided call="
        if decline + "(scan 9 (0 late 20))" not in trace or decline + "(scan 9 (0 1 2))" in trace:
            raise AssertionError("lost distinction between executable and inert tails")

    compare("""!(project (0 late 20))
               !(hold-rest (0 late 20))
               !(project (1 2 3))
               !(scan "a" ("x" "a"))
               !(scan 3.5 (1 2 3.5))
               !(scan False (True False))
               !(take-one (3 4))""",
            ["[(9)]", "[(late 20)]", "[(2 3)]", "[True]", "[True]", "[True]", "[3]"])
    compare("!(take-one ())")
    compare("!(scan 9 (0 (late 20) 5))")
    compare("!(scan 2 ($x 2))")
    compare("!(sum-list (2 bad))")
    compare("""(= (same $xs) (let ($x $x) (decons-atom $xs) $x))
               !(same (1 1))""")
    compare("""(= (outer $x $xs) (let ($x $t) (decons-atom $xs) $t))
               !(outer 3 (2 3))""")
    compare("""!(scan 9 (0 1 2))
               !(add-atom &self (= (scan 9 (0 1 2)) extra))
               !(scan 9 (0 1 2))""")
    # A new equation can make the very same numeric tail executable.
    # An already evaluated tuple and a held argument retain their values.
    compare("""!(scan 9 (0 1 2))
               !(let $old (1 2)
                   (let $edit (add-atom &self (= (1 2) (9)))
                     (Pair $old (1 2))))
               !(scan 9 (0 1 2))
               !(project (0 1 2))
               !(hold-rest (0 1 2))
               !(collapse (1 2))
               !(remove-atom &self (= (1 2) (9)))
               !(scan 9 (0 1 2))
               !(1 2)""",
            ["[False]", "[(Pair (1 2) (9))]", "[True]", "[(9)]", "[(1 2)]",
             "[((9))]", "[()]", "[False]", "[(1 2)]"])
    check_fuel(binary, profile, "!(sum-list (1 2 3 4))", "[10]")

    rng = random.Random(20261216)
    queries, answers = [], []
    for _ in range(48):
        data = [rng.randrange(-5, 6) for _ in range(rng.randrange(17))]
        key = rng.randrange(-6, 7)
        xs = "(" + " ".join(map(str, data)) + ")"
        queries.extend([f"!(scan {key} {xs})", f"!(sum-list {xs})"])
        answers.extend([f"[{key in data}]", f"[{sum(data)}]"])
    compare("\n".join(queries), answers)
    print("PASS HE tuple projection", *profile, "including live edits, aliases, fuel and 96 generated calls")


if __name__ == "__main__":
    for lane in [[], ["--profile", "extended"], ["--profile", "he-dtt"]]:
        check_literal_rows(str(Path(sys.argv[1]).absolute()), lane)
        check(str(Path(sys.argv[1]).absolute()), lane)
        check_tuple_types(str(Path(sys.argv[1]).absolute()), lane)
    check_literal_rows(str(Path(sys.argv[1]).absolute()), ["--profile", "he-compat"])
    check_tuple_types(str(Path(sys.argv[1]).absolute()), ["--profile", "he-compat"])
