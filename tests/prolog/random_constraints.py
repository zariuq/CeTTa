#!/usr/bin/env python3
"""Random programs of integer constraints, on ENGINE, on SWI-Prolog and by trying all values.

  random_constraints.py ENGINE [--seed N] [--count N] [--batch N] [--jobs N] [--only KIND] [--show N] [--keep DIR]

KIND is the name of a post_ method below, or wide for arithmetic on larger domains, or late for arithmetic
before any variable has a domain.
A program posts a few constraints on a few variables with small domains, sometimes binds or unifies
variables in between, or posts something that a failure undoes. Then it enumerates the solutions.
Reported are, each with a program that can be pasted:

  WRONG    the solutions of ENGINE are not those that trying all values finds, in the order in which
           the labeling must give them
  AGAIN    the goals that copy_term/3 gives do not mean the same as the constraints they describe
  WIDER    after posting, a domain of ENGINE has a value that the one of SWI-Prolog lacks
  ORDER    the solutions come in another order than in SWI-Prolog although the labeling fixes it
  REFERENCE  SWI-Prolog itself does not find the right solutions, and no fault is known that explains it
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile
import time

# ---- Expressions and formulas. Each knows its text and its value for an assignment ----

COMPARE = {"#=": lambda a, b: a == b, "#\\=": lambda a, b: a != b, "#<": lambda a, b: a < b,
           "#>": lambda a, b: a > b, "#=<": lambda a, b: a <= b, "#>=": lambda a, b: a >= b}


def quotient(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def power(a, b):
    if b >= 0:
        return a ** b
    return {1: 1, -1: -1 if b % 2 else 1}.get(a)


def shift(a, b):
    return a << b if b >= 0 else a >> -b


# The value of an operation, or None where it has none.
BINARY = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b, "^": power,
          "min": min, "max": max,
          "//": lambda a, b: quotient(a, b) if b else None, "div": lambda a, b: a // b if b else None,
          "mod": lambda a, b: a % b if b else None, "rem": lambda a, b: a - b * quotient(a, b) if b else None,
          "/\\": lambda a, b: a & b, "\\/": lambda a, b: a | b, "xor": lambda a, b: a ^ b,
          "<<": shift, ">>": lambda a, b: shift(a, -b)}
UNARY = {"-": lambda a: -a, "abs": abs, "\\": lambda a: ~a,
         "msb": lambda a: a.bit_length() - 1 if a > 0 else None,
         "lsb": lambda a: (a & -a).bit_length() - 1 if a > 0 else None,
         "popcount": lambda a: bin(a).count("1") if a >= 0 else None}
CONNECTIVES = {"#/\\": lambda p, q: p and q, "#\\/": lambda p, q: p or q, "#\\": lambda p, q: p != q,
               "#<==>": lambda p, q: p == q, "#==>": lambda p, q: not p or q, "#<==": lambda p, q: p or not q}


def text(e):
    kind = e[0]
    if kind == "var":
        return e[1]
    if kind == "int":
        return str(e[1]) if e[1] >= 0 else f"({e[1]})"
    if kind == "op":
        _, op, *args = e
        if op in ("min", "max", "abs", "msb", "lsb", "popcount"):
            return f"{op}({', '.join(map(text, args))})"
        if len(args) == 1:
            return f"({op} {text(args[0])})"
        return f"({text(args[0])} {op} {text(args[1])})"
    if kind == "relation":
        return f"{text(e[2])} {e[1]} {text(e[3])}"
    if kind == "in":
        return f"{e[1]} in {domain_text(e[2])}"
    if kind == "not":
        return f"(#\\ ({text(e[1])}))"
    return f"({text(e[2])}) {e[1]} ({text(e[3])})"  # a connective


def value(e, at):
    kind = e[0]
    if kind == "var":
        return at[e[1]]
    if kind == "int":
        return e[1]
    args = [value(a, at) for a in e[2:]]
    if None in args:
        return None
    return (BINARY if len(args) == 2 else UNARY)[e[1]](*args)


def truth(f, at):
    """A relation is false where one of its terms has no value."""
    kind = f[0]
    if kind in ("var", "int"):
        return value(f, at) == 1
    if kind == "relation":
        a, b = value(f[2], at), value(f[3], at)
        return a is not None and b is not None and COMPARE[f[1]](a, b)
    if kind == "in":
        return at[f[1]] in f[2]
    if kind == "not":
        return not truth(f[1], at)
    return CONNECTIVES[f[1]](truth(f[2], at), truth(f[3], at))


def booleans(f):
    """The variables that a formula uses as truth values."""
    if f[0] == "var":
        return {f[1]}
    if f[0] == "not":
        return booleans(f[1])
    return booleans(f[2]) | booleans(f[3]) if f[0] == "connective" else set()


def operations(e):
    """All operations in an expression or formula, with their arguments."""
    if not isinstance(e, tuple):
        return
    if e and e[0] == "op":
        yield e
    for part in e:
        yield from operations(part)


def ranges(values):
    out, values = [], sorted(values)
    for v in values:
        if out and out[-1][1] == v - 1:
            out[-1][1] = v
        else:
            out.append([v, v])
    return out


def domain_text(values):
    return "\\/".join(str(a) if a == b else f"{a}..{b}" for a, b in ranges(values)).replace("..-", ".. -").replace("/-", "/ -")


class Constraint:
    def __init__(self, goal, holds, kind, tree=None, data=None):
        self.goal, self.holds, self.kind, self.tree, self.data = goal, holds, kind, tree, data


# ---- Generators ----

class Generator:
    def __init__(self, seed, only=None):
        self.r = random.Random(seed)
        self.only = only
        self.wide = False

    def variable(self):
        return self.r.choice(self.vars)

    def term(self):
        """A variable, or now and then an integer."""
        return self.variable() if self.r.random() < 0.85 else str(self.r.randint(-1, 4))

    def terms(self, low, high):
        return [self.term() for _ in range(self.r.randint(low, high))]

    def expression(self, depth):
        r = self.r
        c = r.random()
        if depth == 0 or c < 0.3:
            return ("var", self.variable()) if r.random() < 0.75 else ("int", r.randint(-12, 15) if self.wide else r.randint(-3, 5))
        if c < 0.62:
            return ("op", r.choice("++-*"), self.expression(depth - 1), self.expression(depth - 1))
        if c < 0.72:
            return ("op", r.choice(["-", "abs", "abs"]), self.expression(depth - 1))
        if c < 0.93:
            return ("op", r.choice(["min", "max", "//", "div", "mod", "rem"]), self.expression(depth - 1), self.expression(depth - 1))
        if c < 0.97:
            return ("op", "^", self.expression(0), ("int", r.randint(0, 3)) if self.wide or r.random() < 0.7 else ("var", self.variable()))
        op = r.choice(["/\\", "\\/", "xor", "<<", ">>", "msb", "lsb", "popcount", "\\"])
        return ("op", op, *(self.expression(0) for _ in range(2 if op in BINARY else 1)))

    def relation(self, depth=2):
        r = self.r
        return ("relation", r.choice(["#=", "#=", "#\\=", "#<", "#>", "#=<", "#>="]),
                self.expression(r.randint(0, depth)), self.expression(r.randint(0, depth)))

    def domain(self, size=6):
        r = self.r
        low = r.choice([0, 0, 1, 1, -3, -2])
        values = set(range(low, low + r.randint(1, size)))
        if len(values) > 2 and r.random() < 0.3:
            values -= set(r.sample(sorted(values), 1))
        return values

    def formula(self, depth):
        r = self.r
        c = r.random()
        if depth == 0 or c < 0.25:
            c = r.random()
            if c < 0.3:
                return ("var", r.choice(self.vars))
            if c < 0.45:
                return ("in", self.variable(), self.domain())
            if c < 0.5:
                return ("int", r.randint(0, 1))
            return self.relation(1)
        if c < 0.35:
            return ("not", self.formula(depth - 1))
        return ("connective", r.choice(list(CONNECTIVES)), self.formula(depth - 1), self.formula(depth - 1))

    def get(self, at, t):
        return at[t] if t in at else int(t)

    # Each method named post_KIND makes one constraint.
    def post_arithmetic(self):
        f = self.relation(self.r.choice([1, 2, 2, 3]))
        return Constraint(text(f), lambda at: truth(f, at), "arithmetic", f)

    def post_formula(self):
        f = self.formula(self.r.choice([1, 1, 2, 3]))
        while f[0] != "connective" and f[0] != "not":
            f = self.formula(2)
        used = booleans(f)
        return Constraint(text(f), lambda at: all(at[b] in (0, 1) for b in used) and truth(f, at), "formula", f)

    def post_distinct(self):
        xs = self.terms(0, 5)
        name = self.r.choice(["all_distinct", "all_different"])
        return Constraint(f"{name}([{', '.join(xs)}])", lambda at: len({self.get(at, x) for x in xs}) == len(xs), "distinct")

    def some(self, low, high, start=-1, end=4):
        return [self.r.randint(start, end) for _ in range(self.r.randint(low, high))]

    def post_sum(self):
        xs, rel, e = self.terms(0, 4), self.r.choice(list(COMPARE)), self.expression(self.r.choice([0, 0, 1]))
        if self.r.random() < 0.5:
            cs, goal = [1] * len(xs), f"sum([{', '.join(xs)}], {rel}, {text(e)})"
        else:
            cs = [self.r.randint(-3, 3) for _ in xs]
            goal = f"scalar_product({cs}, [{', '.join(xs)}], {rel}, {text(e)})"

        def holds(at):
            v = value(e, at)
            return v is not None and COMPARE[rel](sum(c * self.get(at, x) for c, x in zip(cs, xs)), v)
        return Constraint(goal, holds, "sum", e)

    def post_chain(self):
        xs, rel = self.terms(0, 4), self.r.choice(["#=", "#<", "#=<", "#>", "#>="])
        return Constraint(f"chain([{', '.join(xs)}], {rel})", lambda at: all(
            COMPARE[rel](self.get(at, a), self.get(at, b)) for a, b in zip(xs, xs[1:])), "chain")

    def post_lex_chain(self):
        size = self.r.randint(0, 3)
        lists = [self.terms(size, size) if self.r.random() < 0.95 else self.terms(0, 3) for _ in range(self.r.randint(0, 3))]

        def ordered(a, b):  # lists of different length have no order if one begins with the other
            return next((x < y for x, y in zip(a, b) if x != y), len(a) == len(b))

        def holds(at):
            values = [[self.get(at, x) for x in xs] for xs in lists]
            return all(ordered(a, b) for a, b in zip(values, values[1:]))
        return Constraint(f"lex_chain([{', '.join('[' + ', '.join(xs) + ']' for xs in lists)}])", holds, "lex_chain")

    def post_element(self):
        n, xs, x = self.term(), self.terms(0, 4), self.term()

        def holds(at):
            i = self.get(at, n)
            return 1 <= i <= len(xs) and self.get(at, xs[i - 1]) == self.get(at, x)
        return Constraint(f"element({n}, [{', '.join(xs)}], {x})", holds, "element")

    def post_zcompare(self):
        """The order becomes a number, given at once or when it is known."""
        x, y, v = self.term(), self.term(), self.variable()
        self.fresh += 1
        o = f"O{self.fresh}"
        steps = [f"zcompare({o}, {x}, {y})", f"freeze({o}, nth0({v}, [<, =, >], {o}))"]
        if self.r.random() < 0.3:
            order = self.r.choice("<=>")
            return Constraint(f"zcompare({order}, {x}, {y})", lambda at: COMPARE["#" + order](self.get(at, x), self.get(at, y)), "zcompare")
        self.r.shuffle(steps)
        return Constraint(", ".join(steps), lambda at: at[v] == 1 + (self.get(at, x) > self.get(at, y)) - (self.get(at, x) < self.get(at, y)), "zcompare")

    def post_tuples_in(self):
        size = self.r.randint(1, 3)
        rows = [self.some(size, size) if self.r.random() < 0.97 else self.some(0, 4) for _ in range(self.r.randint(0, 8))]
        tuples = [self.terms(size, size) for _ in range(self.r.choice([0, 1, 1, 1, 2]))]
        return Constraint(f"tuples_in([{', '.join('[' + ', '.join(xs) + ']' for xs in tuples)}], {rows})",
                          lambda at: all([self.get(at, x) for x in xs] in rows for xs in tuples), "tuples_in", data=tuples)

    def automaton(self, deterministic):
        r = self.r
        states = ["a", "b", "f(1)", '"c"'][:r.randint(1, 4)]
        arcs = [(r.choice(states), r.randint(-1, 3), r.choice(states)) for _ in range(r.randint(0, 9))]
        if deterministic:
            arcs = [(p, x, q) for (p, x), q in {(p, x): q for p, x, q in arcs}.items()]
        sources = [r.choice(states)] if deterministic else r.sample(states, r.randint(1, len(states)))
        sinks = r.sample(states, r.randint(1, len(states)))
        nodes = [f"source({p})" for p in sources] + [f"sink({p})" for p in sinks]
        r.shuffle(nodes)
        return arcs, sources, sinks, nodes

    def post_automaton(self):
        arcs, sources, sinks, nodes = self.automaton(False)
        xs = self.terms(0, 4)

        def holds(at):
            now = set(sources)
            for x in xs:
                now = {q for p, label, q in arcs if p in now and label == self.get(at, x)}
            return bool(now & set(sinks))
        arcs_text = ", ".join(f"arc({p}, {x}, {q})" for p, x, q in arcs)
        return Constraint(f"automaton([{', '.join(xs)}], [{', '.join(nodes)}], [{arcs_text}])", holds, "automaton", data=[xs])

    def post_counters(self):
        """An automaton with counters. It is deterministic, for else its own variables could stay open."""
        r = self.r
        arcs, sources, sinks, nodes = self.automaton(True)
        xs = self.terms(0, 3)
        names = ["C", "D"][:r.randint(1, 2)]
        finals, initials = [self.term() for _ in names], [r.randint(-1, 2) for _ in names]
        old, self.vars = self.vars, names + ["T"]
        updates = [[self.expression(1) for _ in names] if r.random() < 0.7 else None for _ in arcs]
        updates = [None if u and any(op[1] in ("^", "msb", "lsb", "popcount") for op in operations(tuple(u))) else u for u in updates]
        self.vars = old

        def holds(at):
            state, counters = sources[0], initials
            for x in xs:
                v = self.get(at, x)
                k = next((k for k, (p, label, _) in enumerate(arcs) if p == state and label == v), None)
                if k is None:
                    return False
                state = arcs[k][2]
                if updates[k]:
                    now = dict(zip(names, counters), T=v)
                    counters = [value(e, now) for e in updates[k]]
                    if None in counters:
                        return False
            return state in sinks and counters == [self.get(at, f) for f in finals]
        arcs_text = ", ".join(f"arc({p}, {x}, {q}{', [' + ', '.join(map(text, u)) + ']' if u else ''})" for (p, x, q), u in zip(arcs, updates))
        sequence = f"[{', '.join(xs)}]"
        goal = f"automaton({sequence}, T, {sequence}, [{', '.join(nodes)}], [{arcs_text}], [{', '.join(names)}], {initials}, [{', '.join(finals)}])"
        partial = any(op[1] in ("//", "div", "mod", "rem") for u in updates if u for op in operations(tuple(u)))
        c = Constraint(goal, holds, "partial counters" if partial else "counters", data=[xs])
        c.places = xs + finals
        return c

    def post_cardinality(self):
        r = self.r
        xs = self.terms(0, 5)
        keys = r.sample(range(-1, 5), r.randint(0, 4))
        numbers = [self.term() if r.random() < 0.6 else str(r.randint(0, 2)) for _ in keys]
        pairs = ", ".join(f"({k})-({n})" for k, n in zip(keys, numbers))
        options, cost, matrix = [], None, None
        if r.random() < 0.3:
            options.append("consistency(value)")
        if r.random() < 0.3:
            cost, matrix = self.term(), [[r.randint(-1, 3) for _ in keys] for _ in xs]
            options.append(f"cost({cost}, {matrix})")

        def holds(at):
            values = [self.get(at, x) for x in xs]
            if not all(v in keys for v in values) or any(values.count(k) != self.get(at, n) for k, n in zip(keys, numbers)):
                return False
            return cost is None or sum(row[keys.index(v)] for v, row in zip(values, matrix)) == self.get(at, cost)
        extra = f", [{', '.join(options)}]" if options or r.random() < 0.1 else ""
        return Constraint(f"global_cardinality([{', '.join(xs)}], [{pairs}]{extra})", holds, "cardinality", data=(xs, keys))

    def post_circuit(self):
        xs = self.terms(0, 5)

        def holds(at):
            values, node, seen = [self.get(at, x) for x in xs], 1, 0
            if not all(1 <= v <= len(xs) for v in values):
                return False
            while xs and (node != 1 or not seen) and seen < len(xs):
                node, seen = values[node - 1], seen + 1
            return node == 1 and seen == len(xs)
        return Constraint(f"circuit([{', '.join(xs)}])", holds, "circuit")

    def post_serialized(self):
        xs = self.terms(0, 4)
        ds = [self.r.choice([0, 1, 1, 2, 2, 3]) for _ in xs]

        def holds(at):
            tasks = [(self.get(at, x), d) for x, d in zip(xs, ds)]
            return all(s + d <= t or t + e <= s for (s, d), (t, e) in itertools.combinations(tasks, 2))
        return Constraint(f"serialized([{', '.join(xs)}], {ds})", holds, "serialized")

    def post_cumulative(self):
        r = self.r
        tasks, named = [], []
        for k in range(r.randint(0, 4)):
            start, length = self.term(), self.variable() if r.random() < 0.15 else str(r.randint(1, 3))
            end = self.variable() if r.random() < 0.1 else "_"
            use = self.variable() if r.random() < 0.15 else str(r.randint(0, 2))
            tasks.append((start, length, end, use))
        limit = r.choice([None, 1, 1, 2, 2, 3])

        def holds(at):
            known = []
            for start, length, end, use in tasks:
                s, d, c = self.get(at, start), self.get(at, length), self.get(at, use)
                if d < 1 or c < 0 or end != "_" and at[end] != s + d:
                    return False
                known.append((s, s + d, c))
            return all(sum(c for s, e, c in known if s <= t < e) <= (limit or 1) for t, _, _ in known)
        text_ = ", ".join(f"task({s}, {d}, {e}, {c}, _)" for s, d, e, c in tasks)
        options = "" if limit is None else f", [limit({limit})]"
        return Constraint(f"cumulative([{text_}]{options})", holds, "cumulative")

    def post_disjoint2(self):
        r = self.r
        boxes = [(self.term(), self.variable() if r.random() < 0.15 else str(r.choice([0, 1, 1, 2, 2, 3])),
                  self.term(), self.variable() if r.random() < 0.15 else str(r.choice([0, 1, 1, 2, 2, 3])))
                 for _ in range(r.randint(0, 4))]

        def overlap(x, w, y, v):  # a size of 0 is a point, which can lie in the other range
            return x <= y < x + w or y <= x < y + v

        def beside(x, w, y, v):
            return x + w <= y or y + v <= x

        def holds(at):
            values = [[self.get(at, t) for t in box] for box in boxes]
            return all((not overlap(x, w, x1, w1) or beside(y, h, y1, h1)) and (not overlap(y, h, y1, h1) or beside(x, w, x1, w1))
                       for (x, w, y, h), (x1, w1, y1, h1) in itertools.combinations(values, 2))
        return Constraint(f"disjoint2([{', '.join(f'{r.choice(chr(102) + chr(103))}({x}, {w}, {y}, {h})' for x, w, y, h in boxes)}])", holds, "disjoint2")

    def wide_domain(self, size):
        """With values for which only the ends of the domains can be calculated."""
        low = self.r.choice([0, 1, -5, -60, -20, self.r.randint(-60, 30)])
        values = set(range(low, low + self.r.randint(1, size)))
        return values - {self.r.choice(sorted(values)) for _ in range(self.r.randint(0, 2))} or {low}

    def program(self):
        r = self.r
        self.wide = self.only == ["wide"] or not self.only and r.random() < 0.05
        late = self.only == ["late"] or not self.only and r.random() < 0.05
        self.vars, self.fresh = ["X", "Y", "Z", "V", "W"][:r.randint(2, 3) if self.wide else r.randint(1, 4)], 0
        kinds = ["arithmetic", "arithmetic", "sum"] if self.wide or late else self.only
        makers = [getattr(self, m) for m in dir(self) if m.startswith("post_") and (not kinds or m[5:] in kinds)]
        domains = {x: self.wide_domain(40 if len(self.vars) == 2 else 13) if self.wide else self.domain() for x in self.vars}
        steps, checks = [], []
        for x in self.vars:
            steps.append(f"{x} in {domain_text(domains[x])}")
        for _ in range(r.randint(1, 5 if late else 3)):
            c = r.choice(makers)()
            checks.append(c)
            steps.append(c.goal)
        c = r.random()
        if c < 0.12:
            x, y = self.variable(), self.variable()
            steps.append(f"{x} = {y}")
            checks.append(Constraint("", lambda at: at[x] == at[y], "unify"))
        elif c < 0.25:
            u, n = self.variable(), r.randint(0, 3)
            steps.append(f"{u} = {n}")
            checks.append(Constraint("", lambda at: at[u] == n, "bind"))
        elif c < 0.35:
            undone = r.choice(makers)()
            if undone.kind != "formula" and not any(op[1] in ("msb", "lsb", "popcount") for op in operations(undone.tree)):
                steps.append(f"( {undone.goal}, fail ; true )")
        elif c < 0.38:
            steps.append("garbage_collect")
        r.shuffle(steps)
        if late:
            steps.sort(key=lambda step: re.match(r"\w+ in ", step) is not None)
        if any("cumulative" in step for step in steps):  # it needs all domains at once
            steps.sort(key=lambda step: " in " not in step.split("(")[0])
        select = r.choice(["leftmost"] * 6 + ["ff", "ffc", "min", "max"])
        order = r.choice(["up", "up", "down"])
        how = r.choice(["step", "enum", "bisect"])
        options = [o for o in (select, order, how) if r.random() < 0.8 or o in ("ff", "ffc", "min", "max", "down")]
        r.shuffle(options)
        self.make_goals(options)
        return Program(self.vars, domains, steps, checks, options, self.goals)

    def make_goals(self, options):
        """Now and then the solutions are ordered by expressions, if there are not too many."""
        self.goals = []
        while not self.wide and self.r.random() < 0.12 and len(self.goals) < 2:
            e = self.expression(1)
            if any(op[1] in ("//", "div", "mod", "rem", "^", "msb", "lsb", "popcount") for op in operations(e)):
                continue
            g = self.r.choice(["min", "max"])
            self.goals.append((g, e))
            options.insert(self.r.randint(0, len(options)), f"{g}({text(e)})")
        found = [o for o in options if o[:3] in ("min", "max") and "(" in o]
        self.goals.sort(key=lambda g: found.index(f"{g[0]}({text(g[1])})"))


class Program:
    def __init__(self, names, domains, steps, checks, options, goals):
        self.names, self.domains, self.steps, self.checks, self.options, self.goals = names, domains, steps, checks, options, goals
        self.kinds = {c.kind for c in checks}

    def solutions(self):
        out = []
        for values in itertools.product(*(sorted(self.domains[x]) for x in self.names)):
            at = dict(zip(self.names, values))
            if all(c.holds(at) for c in self.checks):
                out.append(values)
        if "down" in self.options:
            out.reverse()
        for goal, e in reversed(self.goals):
            out.sort(key=lambda s: value(e, dict(zip(self.names, s))) * (1 if goal == "min" else -1))
        return out

    def unified(self):
        """Two variables of a table become one."""
        return "unify" in self.kinds and self.kinds & {"tuples_in", "automaton", "counters"}

    def ordered(self):
        return not {"ff", "ffc", "min", "max"} & set(self.options)

    def text(self):
        names = ", ".join(self.names)
        return f"{', '.join(self.steps)}, labeling([{', '.join(self.options)}], [{names}])"


# ---- Where SWI-Prolog does not give the right solutions ----

def negative_exponent(program):
    """0^ -1 has no value, and 2^ -1 is no integer. SWI-Prolog answers 0 for the first, and a relation
    with the second fails where it should only be false."""
    return any(op[1] == "^" and any(value(op[3], at) is None or value(op[3], at) < 0 for at in assignments(program))
               for op in all_operations(program))


def bits_of_negative(program):
    """msb(0) and the like raise an error in SWI-Prolog where other values of the domain remain."""
    return any(op[1] in ("msb", "lsb", "popcount") for op in all_operations(program))


def all_operations(program):
    for c in program.checks:
        if c.tree:
            yield from operations(c.tree)


def assignments(program):
    for values in itertools.product(*(sorted(program.domains[x]) for x in program.names)):
        yield dict(zip(program.names, values))


def repeated_in_table(program):
    """If a variable occurs more than once in some tuples, or in the sequence and the counters of an automaton,
    SWI-Prolog can answer values that no row allows."""
    for c in program.checks:
        if c.kind in ("tuples_in", "automaton", "counters", "partial counters"):
            names = [x for x in getattr(c, "places", None) or [x for part in c.data for x in part] if x.isalpha()]
            if len(set(names)) < len(names):
                return True
    return bool(program.unified())


def undefined_update(program):
    """SWI-Prolog lets all expressions of an automaton hold, not only those of the arcs that it takes. One
    without a value then excludes solutions."""
    return "partial counters" in program.kinds


def no_keys(program):
    """SWI-Prolog refuses global_cardinality([], []), of which nothing is wrong."""
    return any(c.kind == "cardinality" and c.data == ([], []) for c in program.checks)


def power_of_negative(program):
    """Y in 1..2, Z in 1..3, Y #= (-1)^Z, label([Z]) never ends in SWI-Prolog, and no signal stops it."""
    return any(op[1] == "^" and op[3][0] != "int" and any((value(op[2], at) or 0) < 0 for at in assignments(program))
               for op in all_operations(program))


def negative_divisor(program):
    """X in -3..3, Z #= X // (-2), Z #\\= 0, label([X]) has four solutions, and SWI-Prolog finds none."""
    return any(op[1] in ("//", "div", "mod", "rem") and any((value(op[3], at) or 0) < 0 for at in assignments(program))
               for op in all_operations(program))


FAULTS = [power_of_negative, negative_divisor, negative_exponent, bits_of_negative, repeated_in_table, undefined_update, no_keys]


# ---- Running programs ----

PRELUDE = r"""
:- use_module(library(clpfd)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(time)).
:- set_prolog_flag(toplevel_print_anon, false).
:- style_check(-singleton).
:- initialization((run, halt)).
run :- forall(program(I, _, _, _), one(I)).
one(I) :-
    limited(domains(I, Ds), Ds, D), show(I, domains, D),
    limited(solutions(I, Ss), Ss, S), show(I, solutions, S),
    ( S = raised(_) -> true ; limited(again(I, Rs), Rs, R), ( R == S -> true ; show(I, again, R) ) ).
show(I, What, T) :- format("~w ~w ~q~n", [I, What, T]).
limited(G, T, R) :- catch(( call_with_time_limit(20, G) -> R = T ; R = none ), E, ( E = error(F, _) -> R = raised(F) ; R = raised(E) )).
domains(I, Ds) :- program(I, Vs, G, _), ( call(G) -> maplist(fd_dom, Vs, Ds) ; Ds = none ).
solutions(I, Ss) :- program(I, Vs, G, L), findall(Vs, ( call(G), call(L) ), Ss).
again(I, Ss) :-
    program(I, Vs, G, _), program(I, Us, _, L), Vs = Vs,
    findall(Us, ( call(G), copy_term(Vs, Ws, Gs), maplist(call, Gs), Us = Ws, call(L) ), Ss).
"""


# Where a program can assign the arguments of terms, the system keeps variables in another way.
ASSIGNS = "assigns(T) :- setarg(1, T, b)."


def source(batch):
    """Every second batch is such a program."""
    lines = [PRELUDE] + [ASSIGNS] * (batch[0][0] // len(batch) % 2)
    for i, p in batch:
        names = ", ".join(p.names)
        lines.append(f"program({i}, [{names}], ({', '.join(p.steps)}), labeling([{', '.join(p.options)}], [{names}])).")
    return "\n".join(lines) + "\n"


def run(command, path):
    r = subprocess.run(command + [path], stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace")
    out = {}
    for line in r.stdout.splitlines():
        m = re.match(r"(\d+) (domains|solutions|again) (.*)", line)
        if m:
            out.setdefault(int(m[1]), {})[m[2]] = m[3]
    return out, (f"exit {r.returncode}: " if r.returncode else "") + r.stderr.strip()[-600:]


def read_solutions(t):
    if t is None or not t.startswith("["):
        return t
    return [tuple(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r"\[([^\[\]]*)\]", t[1:-1])]


def read_domains(t):
    """A set of numbers for each variable."""
    if t is None or not t.startswith("["):
        return t
    out = []
    for d in t[1:-1].split(","):
        values = set()
        for part in d.split("\\/"):
            ends = part.replace(" ", "").split("..")
            if ends[0] == "inf" or ends[-1] == "sup":
                values = None
                break
            values |= set(range(int(ends[0]), int(ends[-1]) + 1))
        out.append(values)
    return out


def looser(program):
    """In some automata with counters SWI-Prolog excludes more values before the search: if a variable occurs at several
    places, or if an expression has no value for some arguments. The solutions are the same."""
    return any(c.kind == "partial counters" or any(xs.count(x) > 1 for x in xs if x.isalpha())
               for c in program.checks for xs in [getattr(c, "places", [])])


def compare(p, ours, swi):
    """What is wrong, as pairs of a class and a description."""
    right = p.solutions()
    found, reference = read_solutions(ours.get("solutions")), read_solutions(swi.get("solutions"))
    if str(found).startswith("raised(domain_error(clpfd_reifiable_expression") and (
            not right or str(reference).startswith("raised")):
        return  # an integer other than 0 and 1 as a truth value; stronger propagation can meet one earlier
    if not isinstance(found, list) or (found != right if p.ordered() else sorted(found) != sorted(right)):
        yield "WRONG", f"{found} instead of {right}"
    again = read_solutions(ours.get("again"))
    if again is not None and (p.ordered() or not isinstance(again, list) or sorted(again) != sorted(right)):
        yield "AGAIN", f"{ours['again']} instead of {ours.get('solutions')}"
    if not swi or (not right and str(reference).startswith("raised")):
        return
    if not isinstance(reference, list) or sorted(reference) != sorted(right):
        if not any(f(p) for f in FAULTS):
            yield "REFERENCE", f"SWI-Prolog gives {reference} instead of {right}"
        return
    if p.ordered() and isinstance(found, list) and reference != found:
        yield "ORDER", f"{found}, in SWI-Prolog {reference}"
    a, b = read_domains(ours.get("domains")), read_domains(swi.get("domains"))
    if a != "none" and not looser(p) and not no_keys(p) and (b == "none" or not isinstance(a, list) or any(
            s is not None and (d is None or not d <= s) for d, s in zip(a, b))):
        yield "WIDER", f"{ours.get('domains')}, in SWI-Prolog {swi.get('domains')}"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("engine")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--batch", type=int, default=250)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--only", action="append")
    ap.add_argument("--show", type=int, default=10)
    ap.add_argument("--keep")
    a = ap.parse_args()
    engine = [os.path.abspath(a.engine), "--lang", "prolog", "--profile", "swi"]
    limits = ["timeout", "-k", "5", "600"]
    totals, shown, start = {}, {}, time.monotonic()

    def one(k):
        g = Generator(f"{a.seed}/{k}", a.only)
        batch = [(i, g.program()) for i in range(k * a.batch, min(a.count, (k + 1) * a.batch))]
        path = os.path.join(directory, f"constraints{k}.pl")
        with open(path, "w") as f:
            f.write(source(batch))
        ours, problem = run(limits + engine, path)
        with open(path, "w") as f:
            f.write(source([(i, p) for i, p in batch if not power_of_negative(p)]))
        swi, _ = run(["timeout", "-k", "5", "200", "swipl", "-q", "-f", "none"], path)
        findings = []
        for i, p in batch:
            if i not in ours:
                findings.append(("STOPPED", p, problem))
                break
            findings += [(what, p, why) for what, why in compare(p, ours[i], swi.get(i, {}))]
        if any(i not in swi for i, p in batch if not power_of_negative(p)):
            i, p = next((i, p) for i, p in batch if "again" not in swi.get(i, {}) and "solutions" not in swi.get(i, {}) and not power_of_negative(p))
            findings.append(("REFERENCE", p, "SWI-Prolog stopped here, and this batch was not compared any further"))
        return len(batch), findings

    with tempfile.TemporaryDirectory(prefix="constraints-") as temporary:
        directory = a.keep or temporary
        with ThreadPoolExecutor(a.jobs) as pool:
            done = 0
            for size, findings in pool.map(one, range((a.count + a.batch - 1) // a.batch)):
                done += size
                for what, p, why in findings:
                    totals[what] = totals.get(what, 0) + 1
                    if totals[what] <= a.show:
                        print(f"{what}: ?- {p.text()}.\n    {why}", flush=True)
    seconds = time.monotonic() - start
    verdict = ", ".join(f"{n} {what}" for what, n in sorted(totals.items())) or "no differences"
    print(f"seed {a.seed}: {done} programs in {seconds:.0f} s, {verdict}")
    sys.exit(1 if totals else 0)


if __name__ == "__main__":
    main()
