"""Firing laws on Relay. --cross additionally requires PeTTa and HE agreement."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess

from check_views import parse
from conformance import Relay, bag

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/firing_observations.metta"
EDGES = (("a", "b"), ("a", "c"), ("b", "d"), ("c", "e"))


def alpha(t, scope=()):
    """Compare native single binders in these ground Transform outputs."""
    if not isinstance(t, tuple):
        return ("bound", scope.index(t)) if t in scope else t
    if len(t) == 2 and isinstance(t[0], str) and t[0].endswith("."):
        return ("binder", alpha(t[1], (t[0][:-1], *scope)))
    return tuple(alpha(x, scope) for x in t)


def store(rows):
    return frozenset(Counter(map(alpha, rows)).items())


def outcomes(line):
    if not line.startswith("[(") or not line.endswith(")]"):
        raise AssertionError(line)
    profile, *states, stats = parse(line[1:-1])
    if (profile[0] != "interpretation" or ("solver", "scoped-pattern") not in profile
            or stats[0] != "explored" or ("finished", "true") not in stats
            or ("cycle", "false") not in stats or not states
            or any(s[0] != "outcome" for s in states)):
        raise AssertionError(line)
    # Distinct terminal stores outside, occurrences inside. Detect repeated
    # stores as well as a lost or duplicated row within one store.
    return Counter(store(s[1:]) for s in states)


def paths(edges):
    return [(via, end) for a, via in edges if a == "a"
            for b, end in edges if via == b]


def graphs():
    for mask in range(1 << len(EDGES)):
        yield f"graph-{mask}", [e for i, e in enumerate(EDGES) if mask & (1 << i)]
    yield "parallel", EDGES + EDGES[:1]


def joins(edges):
    facts = "".join(f"(Edge {x} {y})" for x, y in edges)
    query = facts + "(Find a (u. (v. (Path u v))))"
    answers = [facts + f"(Path {b} {c})" for b, c in sorted(set(paths(edges)))]
    return query, answers or [query]


def edited(value, left, right):
    return (f"(Old (Pair {left} {right})) (New (Pair b {value})) "
            "(Source (p. (q. (Pair q p))))")


def examples():
    yield "revision", [edited("y", "y", "b")]
    yield "first", ["(Answer ok)"]
    yield "later", ["(Answer red) (Wrote red)"]
    yield "arity", ["(ArityError)"]
    yield "two calls", ["(Accept f general) (Accept f specific)" +
                        "(Answer two) (Wrote two)" * 2]
    yield "answers", ["(Answer true) (Answer false) (Answer false)"]
    yield "paths", joins(EDGES)[1]


def experiments():
    for x, y in product("uv", repeat=2):
        # z is free as the captured value, but also spelled z by the save rule.
        env = {"u": "z", "v": "b"}
        key = {"u": "a", "v": "b"}
        source = f"(Source (u. (v. (Pair {x} {y}))))"
        for other in (x, "v" if x == "u" else "u"):
            name = f"capture {x}{y} vs {other}{y}"
            removal = f"(a. (b. (Pair {key[other]} {key[y]})))"
            facts = f"{source} (Capture z {removal})"
            if other == x:
                want = edited("z", env[x], env[y])
            else:
                saved = {"u": "z", "v": "w"}
                want = (f"{source} (Withdraw {removal} z) "
                        f"(Saved (w. (Pair {saved[x]} {saved[y]})))")
            yield name, facts, [want]
    yield "shadow", "(Source (x. (x. (Pair x x)))) (Capture a (u. (v. (Pair v v))))", [
        edited("a", "b", "b")]

    for pattern, n in product(("red", "blue"), (1, 2)):
        later = f"(i. (Direct {n} 1 i (j. (Emit j))))"
        want = "(Answer ok)" if pattern == "red" else (
            "(ArityError)" if n > 1 else "(Wrote red) (Answer red)")
        yield f"case {pattern}/{n}", f"(Case red {pattern} {later})", [want]

    for proofs, calls in product(range(4), repeat=2):
        evidence = "".join(f"(Accept f proof{i})" for i in range(proofs))
        work = "(Call f two (x. (Emit x)))" * calls
        effects = "(Wrote two) (Answer two)" * calls
        yield f"{proofs} witnesses/{calls} calls", evidence + work, [
            evidence + (effects if proofs else work)]

    for n in range(4):
        for values in product("ab", repeat=n):
            facts = "".join(f"(Compare {v} a)" for v in values)
            want = "".join(f"(Answer {str(v == 'a').lower()})" for v in values)
            yield f"compare {values}", facts, [want]

    for name, edges in graphs():
        yield name, *joins(edges)


def relay(binary):
    cases = list(experiments())
    queries = "\n".join(f"!(experiment (quote ({facts})))" for _, facts, _ in cases)
    run = Relay(binary).execute(EXAMPLE.read_text() + "\n" + queries, "--quiet")
    if run.returncode or run.stderr:
        raise AssertionError((run.returncode, run.stderr[:500]))
    lines = run.stdout.splitlines()
    native = ["[(Pair y b)]", "[(Pair y b)]", "[(wrap y)]", "[(Pair y b)]", "[(Pair b y)]"]
    if lines[:len(native)] != native:
        raise AssertionError(("saved and live calls", lines[:len(native)]))
    expected = [*examples(), *((name, stores) for name, _, stores in cases)]
    for line, (name, stores) in zip(lines[len(native):], expected, strict=True):
        want = Counter(store(parse(f"({rows})")) for rows in stores)
        got = outcomes(line)
        if got != want:
            raise AssertionError((name, "missing", want - got, "unexpected", got - want))
    print(f"PASS Relay: {len(native)} live observations, {len(expected)} Transform experiments")


def petta():
    # A successful source read has two distinct slots; the body uses
    # the enclosing slot first. Check sharing, not printed variable IDs.
    equation = "(= (wrap $v) (|-> ($i) (Pair $v $i)))"
    for route in ("loaded", "live"):
        start = equation if route == "loaded" else f"!(add-atom &self {equation})"
        yield f"B3/{route}", f"""
{start}
!(collapse (match &self (= (wrap $x) $body) (Source $x $body)))
!(collapse ((wrap 2) 5))
!(remove-atom &self {equation})
!(collapse ((wrap 2) 5))""", (
            (["true"] if route == "live" else []) +
            ["source", "((Pair 2 5))", "true", "(((wrap 2) 5))"])

    for p in ("red", "blue"):
        yield f"B2/{p}", f"""
(= (touch) (let $_ (add-atom &self (wrote red)) red))
!(collapse (case red (({p} ok) ((touch) red))))
!(collapse (match &self (wrote $v) $v))""", (
            ["(ok)", "()"] if p == "red" else ["(red)", "(red)"])
    yield "B2/empty", "!(collapse (case red ((red ok) ((empty) dead))))", ["(ok)"]

    for label, call, answer, writes in (
        ("direct", "(catch (one 1 (add-atom &self surprise)))", "error", "()"),
        ("empty", "(catch (one 1 (empty)))", "error", "()"),
        ("exact", "(one (add-atom &self surprise))", "(true)", "(surprise)"),
        ("unreached", "(case red ((red ok) (blue (one 1 (add-atom &self surprise)))))",
         "(ok)", "()"),
    ):
        if answer == "error":
            call = f"(let (Error (domain_error (function_input_arities one (1)) 2) $c) {call} rejected)"
            answer = "(rejected)"
        yield f"A1/{label}", f"""
(= (one $x) $x)
!(collapse {call})
!(collapse (match &self surprise surprise))""", [answer, writes]

    yield "B1/inverse", """
!(collapse (let $f (+ 40) (= ($f $y) 42)))
!(collapse (let $f (+ 40) (progn (= ($f $y) 42) $y)))
!(collapse (let $f (#+ 40) (progn (= ($f $y) 42) $y)))
!(collapse (= a b))""", ["()", "()", "(2)", "(false)"]
    for values in ("", "b", "a", "ba", "baa"):
        facts = "".join(f"(edge start {v})" for v in values)
        expr = "(= (match &self (edge start $v) $v) a)"
        answers = "(" + " ".join(str(v == "a").lower() for v in values) + ")"
        yield f"B1/{values or 'empty'}", f"""
{facts}
!(collapse {expr})
!(collapse (if {expr} true false))""", [answers, answers]

    yield "B4/result", """
(: m (-> Number (-> Number Number)))
(: n (-> Number (-> Number Number)))
(= (m $x) (n $x))
!(collapse (n 4))
!(collapse (m 4))""", ["((n 4))", "((n 4))"]
    yield "B5/returned", """
(: compose (-> (-> $b $c) (-> $a $b) (-> $a $c)))
(= (compose $f $g) (|-> ($x) ($f ($g $x))))
(: inc (-> Number Number))
(= (inc $x) (+ $x 1))
!(collapse ((compose inc inc) 1))
(: mk (-> Number (-> Number Number)))
(: mk (-> String (-> String String)))
(= (mk $x) (|-> ($y) $y))
!(collapse ((mk 1) 2))""", ["(3)", "(2)"]
    yield "B6/demand", """
(: f (-> Atom Atom %Undefined%))
(= (f $x $y) (got $x $y))
!(collapse ((f) (+ 1 2) (+ 3 4)))
!(collapse (f (+ 1 2) (+ 3 4)))""", ["((got (+ 1 2) (+ 3 4)))"] * 2
    yield "S1/konst", """
(: konst (-> $a (-> $b $a)))
(= (konst $x) (|-> ($y) $x))
!(collapse ((konst 1) 2))
!(collapse (let $f (konst 1) ($f "s")))""", ["(1)", "(1)"]
    for count in (1, 2):
        inputs = " ".join(["2"] * count)
        answers = " ".join(["3"] * count)
        yield f"S2/{count}", f"""
(: mk (-> Number (-> Number Number)))
(: mk (-> Number (-> %Undefined% %Undefined%)))
(= (mk $x) (|-> ($y) (let $_ (add-atom &self (ran $y)) (+ $x $y))))
!(collapse (let $y (superpose ({inputs})) ((mk 1) $y)))
!(collapse (match &self (ran $y) $y))""", [f"({answers})", f"({inputs})"]


def he():
    rows = "".join(f"(edge {x} {y})" for x, y in EDGES)
    found = [f"(Found {b})" for a, b in EDGES if a == "a"]
    joined = [f"(Path {b} {c})" for b, c in paths(EDGES)]
    for name, expr, want in [
        ("left", "(unify &self (edge a $v) (Found $v) Miss)", found),
        ("right", "(unify (edge a $v) &self (Found $v) Miss)", found),
        ("match", "(match &self (, (edge a $b) (edge $b $c)) (Path $b $c))", joined),
        # Collapse makes successful empty continuations observable even
        # on the default HE printer, which suppresses empty answer lines.
        ("discard", "(collapse (unify &self (edge a $v) (empty) Miss))", ["()"]),
        ("control", "(collapse (unify (A a) (A $v) (empty) Miss))", ["()"]),
        ("none", "(unify &self (edge z $v) (Found $v) Miss)", ["Miss"]),
        ("one", "(unify &self (edge b $v) (Found $v) Miss)", ["(Found d)"]),
        ("let", "(let (edge a $v) &self (Found $v))", found),
    ]:
        yield f"H1/{name}", f"{rows}\n!{expr}", [Counter(want)]

    # Unlike final stores, HE observes an answer per successful binding,
    # even when the answer continuation forgets both bindings.
    for name, edges in graphs():
        rows = "".join(f"(edge {x} {y})" for x, y in edges)
        bindings = paths(edges)
        returned = [f"(Path {b} {c})" for b, c in bindings]
        yield f"H1/{name}", f"""
{rows}
!(unify (Pair &self &self) (Pair (edge a $b) (edge $b $c)) (Path $b $c) Miss)
!(unify (Pair &self &self) (Pair (edge a $b) (edge $b $c)) ok Miss)""", [
            Counter(returned or ["Miss"]), Counter(["ok"] * len(bindings) or ["Miss"])]


def agrees(actual, expected):
    if isinstance(expected, Counter):
        return bag(actual) == expected
    if expected == "source":
        match parse(actual):
            case (("Source", x, ("|->", (y,), ("Pair", a, b))),):
                return (x != y and x == a and y == b and
                        all(isinstance(v, str) and v.startswith("$") for v in (x, y)))
        return False
    if expected.startswith("("):
        values = parse(actual)
        return isinstance(values, tuple) and Counter(values) == Counter(parse(expected))
    return actual == expected


def replay(binary, options, cases):
    failed = []
    for name, program, expected in cases:
        run = subprocess.run([binary, "--lang", *options, "-e", program], text=True,
                             capture_output=True, timeout=20)
        lines = run.stdout.splitlines()
        if run.returncode or run.stderr or len(lines) != len(expected):
            failed.append((name, run.returncode, lines, run.stderr[:200]))
            continue
        for i, (line, want) in enumerate(zip(lines, expected), 1):
            if not agrees(line, want):
                failed.append((name, f"observation {i}", want, line))
                break
    print(f"{' '.join(options)}: {len(cases)-len(failed)}/{len(cases)} programs agree")
    for error in failed:
        print("  FAIL", *error)
    return len(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--cross", action="store_true",
                        help="also require native PeTTa, HE and he-compat observations")
    args = parser.parse_args()
    binary = args.binary.resolve()
    relay(binary)
    if args.cross:
        failures = replay(binary, ["petta"], list(petta()))
        failures += replay(binary, ["he"], list(he()))
        failures += replay(binary, ["he", "--profile", "he-compat"], list(he()))
        if failures:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
