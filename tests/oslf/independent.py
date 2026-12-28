"""Small independent models for native decisions on suspended corpus rows.

Each observation below uses only the relevant fragment of its example.
In particular, folding an infinite tail to one state preserves tests of
branching and termination but would be unsuitable for exact term equality.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tcalc"))
from guest_derivations import forms


def finite(edges, query, start, normalize=lambda x: x):
    """Satisfaction by iterating sets, independently of the native cycle test."""
    states = {start, *edges, *(s for targets in edges.values() for s in targets)}

    def holds(q, env):
        if q == "top":
            return states
        if q == "bot":
            return set()
        if isinstance(q, str):
            return env[q]
        op, *args = q
        if op == "reach":
            reached = {normalize(t) for t in args} & states
            while True:
                before = {x for x, targets in edges.items() if targets & reached}
                if before <= reached:
                    return reached
                reached.update(before)
        if op == "not":
            return states - holds(args[0], env)
        if op in ("is", "isNot"):
            hits = {normalize(args[0])} & states
            return hits if op == "is" else states - hits
        if op in ("and", "or"):
            a, b = [holds(p, env) for p in args]
            return a & b if op == "and" else a | b
        if op in ("mu", "nu"):
            value = set() if op == "mu" else states
            while (new := holds(args[1], {**env, args[0]: value})) != value:
                value = new
            return value
        assert op in ("dia", "box", "atLeast", "allButFewer")
        body = holds(args[-1], env)
        bound = 1 if len(args) == 1 else int(args[0])
        if op in ("dia", "atLeast"):
            return {x for x in states if len(edges.get(x, set()) & body) >= bound}
        return {x for x in states if len(edges.get(x, set()) - body) < bound}

    return start in holds(query, {})


def unwrap(t):
    if isinstance(t, str):
        return t
    if t[0] == "Wrap":
        return unwrap(t[1])
    return tuple(map(unwrap, t))


def independent(lang, formula, subject):
    name = lang.split(".")[0]
    [q], [x] = forms(formula), forms(subject)
    if name == "Aliased":
        alias = lambda a: "A" if a == "B" else a
        return finite({"A": {"C"}}, q, alias(x), alias)
    if name == "Wrapped":
        x = unwrap(x)
        assert x == "Ok" or x == ("Pair", "Ok", "Err")
        return finite({("Pair", "Ok", "Err"): {"Ok"}}, q, x, unwrap)
    if name == "FullLambda":
        var = ("bvar", "0")
        identity = ("Lam", ("lam", var))
        if x == ("App", ("Lam", ("lam", ("App", identity, var))), "Ok"):
            # Root beta and beta under the binder give the very same reduct.
            mid = ("App", identity, "Ok")
            return finite({x: {mid}, mid: {"Ok"}}, q, x)
        grow = ("Lam", ("lam", ("App", ("App", var, var), var)))
        assert x == ("App", grow, grow)
        # Its only redex is the leftmost self-application. Each step
        # adds one more normal argument and no subtree can introduce Ok.
        return finite({x: {x}}, q, x)
    if q in (("before", "top"), ("alwaysBefore", "bot")):
        if name == "Halting":
            pred = x == "Halted" or (x[0] == "Counter" and x[1] != "Zero")
        elif name == "Coins":
            pred = x in {"H", "T"}
        elif name == "Levels":
            pred = x in {"Mid", "High"}
        elif name == "Courier":
            pred = isinstance(x, tuple) and x[0] == "Send" and isinstance(x[1], tuple) and x[1][0] == "Next"
        elif name == "Petri":
            # C can be replaced by A, and the pair A,B by C,D.
            pred = "A" in x[1:] or {"C", "D"} <= set(x[1:])
        else:
            # Inject(Thunk x), plus x zero and the identity applied to x all step to x.
            assert name in {"TinyML", "Peano", "Lambda"}
            pred = True
        return pred == (q[0] == "before")
    if name == "Halting":
        n, tail = 0, x[1]
        while tail != "Zero":
            assert tail[0] == "Succ"
            n, tail = n + 1, tail[1]
        # All values beyond three have a single advancing step forever.
        return finite({0: {1}, 1: {2}, 2: {3}, 3: {4, "Halted"}, 4: {4}}, q, min(n, 4))
    if name == "Spinner" and q[0] not in {"someOf", "everyOf"}:
        return finite({"Loop": {"Back", "Growing"}, "Back": {"Loop"}, "Growing": {"Growing"}},
                      q, "Growing" if isinstance(x, tuple) else x)
    if name == "Petri" and q[0] in {"typed", "untyped", "single", "everySingle", "built", "everyBuilt"}:
        assert x[0] == "bag" and len(x) == 3
        if q[0] in {"typed", "untyped"}:
            return (q[1] == "Marking") == (q[0] == "typed")
        if q[0] in {"built", "everyBuilt"}:
            assert q[1] in {"A", "B", "C", "D", "MarkingBag"}
        # A two-element bag has neither a place head nor a singleton decomposition.
        return q[0] in {"everySingle", "everyBuilt"}
    if q[0] in {"someOf", "everyOf"}:
        assert q[2] == (("box", "bot") if q[0] == "someOf" else ("dia", "top"))
        # Identity and the empty marking are stuck. LFIndex has no constructor.
        # Toss and both Show forms have a step. Loop, Back and every Grow
        # state also have one, independent of the value of the counter.
        witness = {("Lambda", "Term"): ("Lam", ("lam", ("bvar", "0"))),
                   ("Coins", "Coin"): None, ("Spinner", "State"): None,
                   ("Petri", "Marking"): ("bag",), ("Peano", "LFIndex"): None}[name, q[1]]
        return (witness is not None) == (q[0] == "someOf")
    raise AssertionError((name, q, x))
