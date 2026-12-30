#!/usr/bin/env python3
"""Random programs of Boolean constraints on ENGINE, on SWI-Prolog and by truth tables.

  random_boolean_formulas.py ENGINE [--seed N] [--count N] [--batch N] [--jobs N] [--show N] [--keep DIR]

A program posts formulas over a few variables and the atoms a and b, sometimes binds or unifies variables in
between, or posts something that a failure undoes. An atom stands for both truth values: a program holds if
for all values of the atoms there are values of the variables. Then the program asks for

  state     which variables have a value, are the same or are equal to an atom: all that follow
  labeling  the solutions, in the order in which the variables occurred first
  again     the solutions of the goals that copy_term/3 gives
  taut      whether another formula is always or never true
  count     the number of its solutions
  maximum   the greatest sum of some weights, with all assignments that reach it
  random    a random solution

Reported are, with a program that can be pasted: WRONG answers of ENGINE, and as REFERENCE those of SWI-Prolog
that no known fault explains.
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

ATOMS = ["a", "b"]
BINARY = {"+": lambda p, q: p | q, "*": lambda p, q: p & q, "#": lambda p, q: p ^ q, "=:=": lambda p, q: 1 - (p ^ q),
          "=\\=": lambda p, q: p ^ q, "=<": lambda p, q: (1 - p) | q, ">=": lambda p, q: p | (1 - q),
          "<": lambda p, q: (1 - p) & q, ">": lambda p, q: p & (1 - q)}


def text(e, wrapped=False):
    kind = e[0]
    if kind == "var":
        return f"v({e[1]})" if wrapped else e[1]
    if kind in ("atom", "number"):
        return str(e[1])
    if kind == "not":
        return f"~({text(e[1], wrapped)})"
    if kind == "some":
        return f"{e[1]}^({text(e[2], wrapped)})"
    if kind == "list":
        return f"{e[1]}([{', '.join(text(x, wrapped) for x in e[2])}])"
    if kind == "card":
        numbers = ", ".join(str(a) if a == b else f"{a}-{b}" for a, b in e[1])
        return f"card([{numbers}], [{', '.join(text(x, wrapped) for x in e[2])}])"
    return f"({text(e[2], wrapped)} {e[1]} {text(e[3], wrapped)})"


def value(e, at):
    kind = e[0]
    if kind in ("var", "atom"):
        return at[e[1]]
    if kind == "number":
        return e[1]
    if kind == "not":
        return 1 - value(e[1], at)
    if kind == "some":
        return max(value(e[2], {**at, e[1]: b}) for b in (0, 1))
    if kind == "list":
        values = [value(x, at) for x in e[2]]
        return max(values, default=0) if e[1] == "+" else min(values, default=1)
    if kind == "card":
        n = sum(value(x, at) for x in e[2])
        return int(any(a <= n <= b for a, b in e[1]))
    return BINARY[e[1]](value(e[2], at), value(e[3], at))


def variables(e):
    """In the order in which they get their numbers."""
    kind = e[0]
    if kind == "var":
        return [e[1]]
    if kind in ("atom", "number"):
        return []
    parts = {"not": lambda: [e[1]], "some": lambda: [("var", e[1]), e[2]], "list": lambda: e[2], "card": lambda: e[2]}.get(
        kind, lambda: [e[3], e[2]] if e[1] in (">=", ">") else [e[2], e[3]])()
    return list(dict.fromkeys(x for part in parts for x in variables(part)))


class Program:
    def __init__(self, r):
        self.r, self.names = r, ["X", "Y", "Z", "V", "W"][:r.randint(1, 5)]
        self.wrapped, self.atoms = r.random() < 0.15, ATOMS if r.random() < 0.25 else []
        self.quantified, self.steps, self.holding, self.unified, self.formulas = 0, [], [], False, False
        self.numbers, self.bound = [], []  # the variables in the order of their numbers, and those with a value
        for _ in range(r.randint(1, 4)):
            self.step()
        self.asked = self.formula(r.choice([1, 2, 2]))
        self.weights = [r.randint(-2, 3) for _ in self.names]
        self.order = r.sample(self.names, len(self.names))

    def leaf(self):
        c = self.r.random()
        if c < 0.08:
            return ("number", self.r.randint(0, 1))
        return ("atom", self.r.choice(self.atoms)) if self.atoms and c < 0.3 else ("var", self.r.choice(self.names))

    def formula(self, depth):
        r = self.r
        c = r.random()
        if depth == 0 or c < 0.1:
            return self.leaf()
        if c < 0.22:
            return ("not", self.formula(depth - 1))
        if c < 0.3:
            return ("list", r.choice("+*"), [self.formula(r.randint(0, depth - 1)) for _ in range(r.randint(0, 4))])
        if c < 0.42:
            es = [self.formula(0 if r.random() < 0.8 else depth - 1) for _ in range(r.randint(0, 5))]
            low = r.randint(0, 3)
            return ("card", [(low, low + r.choice([0, 0, 1])) for low in {low, r.randint(0, 5)}], es)
        if c < 0.47:
            self.quantified += 1
            q = f"Q{self.quantified}"
            e = self.formula(depth - 1)
            return ("some", q, ("op", r.choice(list(BINARY)), ("var", q), e) if r.random() < 0.5 else ("op", "+", ("op", "*", ("var", q), e), ("op", "#", self.formula(0), ("var", q))))
        return ("op", r.choice(list(BINARY)), self.formula(depth - 1), self.formula(depth - 1))

    def step(self):
        r = self.r
        c = r.random()
        if c < 0.75 or not self.steps:
            e = self.formula(r.choice([1, 2, 2, 3]))
            goal = f"sat({text(e, self.wrapped)})"
            if self.steps and r.random() < 0.12:
                self.steps.append(f"( {goal}, fail ; true )")
                return
            self.steps.append(goal)
            self.holding.append(e)
            self.numbers += [x for x in variables(e) if x not in self.numbers + self.bound]
        elif c < 0.83:
            x, y = r.choice(self.names), r.choice(self.names)
            self.steps.append(f"sat({x} =:= {y})" if self.formulas else f"{x} = {y}")
            self.holding.append(("op", "=:=", ("var", x), ("var", y)))
            self.unified = True
        elif c < 0.93 or self.wrapped:
            x, v = r.choice(self.names), ("atom", r.choice(self.atoms)) if self.atoms and not self.wrapped and r.random() < 0.4 else ("number", r.randint(0, 1))
            self.steps.append(f"sat({x} =:= {v[1]})" if self.formulas else f"{x} = {v[1]}")
            self.bound.append(x)
            self.holding.append(("op", "=:=", ("var", x), v))
        else:
            x, e = r.choice(self.names), ("op", r.choice(list(BINARY)), self.leaf(), ("not", self.leaf()))
            self.steps.append(f"becomes({x}, {text(e)})")
            self.holding.append(("op", "=:=", ("var", x), e))
            self.unified = self.formulas = True

    def solve(self):
        """The assignments of the variables for each choice of values for the atoms."""
        self.table = {}
        for atoms in itertools.product((0, 1), repeat=len(self.atoms)):
            given = dict(zip(self.atoms, atoms))
            self.table[atoms] = {values for values in itertools.product((0, 1), repeat=len(self.names))
                                 if all(value(e, {**given, **dict(zip(self.names, values))}) for e in self.holding)}
        self.possible = all(self.table.values())
        rows = [(atoms, values) for atoms, some in self.table.items() for values in some]
        columns = {("value", 0): [0] * len(rows), ("value", 1): [1] * len(rows)}
        columns.update({("value", a): [atoms[i] for atoms, _ in rows] for i, a in enumerate(self.atoms)})
        self.state = []
        for i, x in enumerate(self.names):
            column = [values[i] for _, values in rows]
            same = next((k for k, c in columns.items() if c == column), None)
            if same is None:
                columns[("class", x)] = column
                same = ("class", x)
            self.state.append(same)
        self.same = len({s for s in self.state if s[0] == "class"}) < sum(s[0] == "class" for s in self.state)

    def allowed(self, names):
        """The assignments of these variables that are possible for all values of the atoms, the others may depend on them."""
        index = [self.names.index(x) for x in names]
        sets = [{tuple(values[i] for i in index) for values in some} for some in self.table.values()]
        return set.intersection(*sets)

    def in_order(self, names):
        """The variables without a constraint have the number 0, like the first one of all others."""
        return sorted(names, key=lambda x: self.numbers.index(x) if x in self.numbers else 0)

    def answers(self):
        self.solve()
        if not self.possible:
            return {"state": "none"}
        out = {}
        classes = {}
        out["state"] = "[" + ",".join(str(k) if kind == "value" else classes.setdefault(k, f"{chr(65 + len(classes))}") for kind, k in self.state) + "]"
        found = self.allowed(self.names)
        ordered = self.in_order(self.order)
        out["labeling"] = sorted(found, key=lambda v: [v[self.names.index(x)] for x in ordered])
        out["again"] = sorted(found)
        asked = [all(value(self.asked, {**dict(zip(self.atoms, atoms)), **dict(zip(self.names, values))}) == b
                     for atoms, some in self.table.items() for values in some) for b in (1, 0)]
        rows = {atoms: {v for v in some if value(self.asked, {**dict(zip(self.atoms, atoms)), **dict(zip(self.names, v))})} for atoms, some in self.table.items()}
        out["taut"] = "1" if asked[0] else "0" if not all(rows.values()) else "none"
        free = [k for kind, k in dict.fromkeys(self.state) if kind == "class" and any(self.state[self.names.index(x)] == ("class", k) for x in variables(self.asked) if x in self.names)]
        quantified = sum(x not in self.names for x in variables(self.asked))
        index = [self.names.index(k) for k in free]
        out["count"] = str(len(set.intersection(*({tuple(v[i] for i in index) for v in some} for some in rows.values()))) << quantified)
        open_ = [k for kind, k in dict.fromkeys(self.state) if kind == "class"]
        weight = [sum(w for w, s in zip(self.weights, self.state) if s == ("class", k)) for k in open_]
        plans = self.allowed(open_) if open_ else set()
        best = max((sum(w * v for w, v in zip(weight, plan)) for plan in plans), default=None)
        out["maximum"] = sorted(((*plan, best) for plan in plans if sum(w * v for w, v in zip(weight, plan)) == best),
                                key=lambda p: [p[open_.index(x)] for x in sorted(open_, key=lambda x: self.numbers.index(x) if x in self.numbers else len(self.names))])
        out["random"] = found
        return out

    def text(self):
        flag = "set_prolog_flag(clpb_monotonic, true), " if self.wrapped else ""
        return f"{flag}{', '.join(self.steps)}, Vs = [{', '.join(self.names)}], formula: {text(self.asked, self.wrapped)}, weights: {self.weights}, order: {self.order}"

    def clause(self, i):
        flag = "true" if self.wrapped else "false"
        return (f"program({i}, {flag}, [{', '.join(self.names)}], [{', '.join(self.order)}], ({', '.join(self.steps)}), "
                f"{text(self.asked, self.wrapped)}, {self.weights}).\n")


PRELUDE = r"""
:- use_module(library(clp/clpb)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(time)).
:- style_check(-singleton).
:- initialization((run, halt)).
run :- forall(program(I, _, _, _, _, _, _), one(I)).
one(I) :-
    forall(member(What, [state, labeling, again, taut, count, maximum, random]), (
        catch(( call_with_time_limit(20, answer(What, I, R)) -> true ; R = none ), E, ( E = error(F, _) -> R = raised(F) ; R = raised(E) )),
        format("~w ~w ~q~n", [I, What, R]) )).
becomes(X, E) :- ( var(X), term_variables(E, Vs), \+ ( member(V, Vs), V == X ) -> X = E ; sat(X =:= E) ).
posted(I, Vs, Us, E, Ws) :- program(I, Flag, Vs, Us, G, E, Ws), set_prolog_flag(clpb_monotonic, Flag), call(G).
% A variable that has become a formula has the value of the formula, if that is the same for all atoms.
values(Vs, Bs) :- set_prolog_flag(clpb_monotonic, false), maplist(value, Vs, Bs).
value(V, B) :- ( integer(V) -> B = V ; taut(V, 1) -> B = 1 ; taut(~V, 1) -> B = 0 ).
labeled(Vs) :- term_variables(Vs, Us), labeling(Us).
answer(state, I, R) :- posted(I, Vs, _, _, _), copy_term_nat(Vs, R), numbervars(R, 0, _).
answer(labeling, I, R) :- findall(Bs, ( posted(I, Vs, Us, _, _), labeled(Us), values(Vs, Bs) ), R).
answer(again, I, R) :- findall(Bs, ( posted(I, Vs, _, _, _), copy_term(Vs, Ws, Gs), maplist(call, Gs), labeled(Ws), values(Ws, Bs) ), R).
answer(taut, I, R) :- posted(I, _, _, E, _), taut(E, R).
answer(count, I, R) :- posted(I, _, _, E, _), sat_count(E, R).
answer(maximum, I, R) :- findall(Rs, ( posted(I, Vs, _, _, Ws), open_ones(Vs, Ws, Us, Ns), Us = [_|_], weighted_maximum(Ns, Us, M), append(Us, [M], Rs) ), R).
answer(random, I, R) :- posted(I, Vs, _, _, _), term_variables(Vs, Us), random_labeling(I, Us), values(Vs, R).
% The free variables, each once, with the sums of their weights.
open_ones([], [], [], []).
open_ones([V|Vs], [W|Ws], Us, Ns) :-
    (   nonvar(V) -> open_ones(Vs, Ws, Us, Ns)
    ;   sum_of(Vs, Ws, V, W, N, Vs1, Ws1), Us = [V|Us1], Ns = [N|Ns1], open_ones(Vs1, Ws1, Us1, Ns1)
    ).
sum_of([], [], _, N, N, [], []).
sum_of([V|Vs], [W|Ws], U, N0, N, Vs1, Ws1) :-
    ( V == U -> N1 is N0+W, sum_of(Vs, Ws, U, N1, N, Vs1, Ws1) ; Vs1 = [V|Vs2], Ws1 = [W|Ws2], sum_of(Vs, Ws, U, N0, N, Vs2, Ws2) ).
"""


def read(what, t):
    if what in ("labeling", "again", "maximum") and t.startswith("["):
        return [tuple(map(int, re.findall(r"-?\d+", s))) for s in re.findall(r"\[([^\[\]]*)\]", t[1:-1])]
    return t


def differences(p, right, found):
    """The answers that are wrong. The state does not tell if a variable has become a formula."""
    formula = any("becomes" in s for s in p.steps)
    for what in ["state"] if right["state"] == "none" else right:
        got = read(what, found.get(what, "missing"))
        good = right[what]
        if what == "state" and formula and good != "none" and got[0] == "[":
            continue
        if what == "random" and not (formula and p.atoms):
            values = tuple(map(int, re.findall(r"\d+", got))) if got[0] == "[" else None
            if (values not in good) if good else got != "none":
                yield what, got, sorted(good)
        elif formula and what in ("count", "maximum") or formula and what == "random" and p.atoms:
            continue
        elif isinstance(good, list):
            loose = what == "again" or p.same or p.unified or formula
            if not isinstance(got, list) or (sorted(got) != sorted(good) if loose else got != good):
                yield what, got, good
        elif got != good:
            yield what, got, good


# ---- Where SWI-Prolog does not give the right answers ----

def monotonic_mode(p, what):
    """There the residual goal sat(X=:=X) raises an error, and so does a variable that must equal an atom."""
    return p.wrapped and (what == "again" or p.atoms)


def atoms(p, what):
    """sat(X#b#Y), sat_count(X, N) gives 0 instead of 1. sat(X >= b), weighted_maximum([-2], [X], M) has no answer.
    The goals that copy_term/3 gives after sat(a =< X) have no solutions with labeling/1. The order of solutions
    can be another one, for atoms have numbers like variables."""
    return p.atoms and what in ("count", "maximum", "again", "random", "labeling")


def variable_without_constraint(p, what):
    """Such a variable comes before the first one of a constraint if a formula without variables was posted earlier."""
    return what == "labeling" and any(x not in p.numbers for x in p.names) and any(not variables(e) for e in p.holding)


def weight_of_free_variable(p, what):
    """sat(Y+1), sat(X=<Z), weighted_maximum([0,3,1], [X,Y,Z], M) gives 1 instead of 4. A weight is not counted if a
    constraint mentions its variable but does not depend on it."""
    def free(state):
        return all(tuple(b ^ (s == state) for b, s in zip(v, p.state)) in some for some in p.table.values() for v in some)
    return what == "maximum" and any(x in p.numbers and free(s) for x, s in zip(p.names, p.state))


def random_labeling_fails(p, what):
    """sat((X*Z >= Y#V) =\\= X), random_labeling(2, [X,Y,Z,V]) fails, although there are solutions."""
    return what == "random"


def variable_becomes_formula(p, what):
    """sat(X =< b), X = 1+0 succeeds, although sat(X =< b), sat(X =:= 1+0) fails."""
    return p.formulas


FAULTS = [monotonic_mode, atoms, variable_without_constraint, weight_of_free_variable, random_labeling_fails, variable_becomes_formula]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("engine")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--batch", type=int, default=200)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--show", type=int, default=10)
    ap.add_argument("--keep")
    a = ap.parse_args()
    engine = [os.path.abspath(a.engine), "--lang", "prolog", "--profile", "swi"]
    totals, possible, start = {}, 0, time.monotonic()

    def run(command, path):
        r = subprocess.run(["timeout", "-k", "5", "600", *command, path], stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace")
        out = {}
        for m in re.finditer(r"^(\d+) (\w+) (.*)$", r.stdout, re.M):
            out.setdefault(int(m[1]), {})[m[2]] = m[3]
        return out, f"exit {r.returncode}: {r.stderr.strip()[-400:]}"

    def one(k):
        r = random.Random(f"{a.seed}/{k}")
        batch = [(i, Program(r)) for i in range(k * a.batch, min(a.count, (k + 1) * a.batch))]
        path = os.path.join(directory, f"formulas{k}.pl")
        with open(path, "w") as f:
            f.write(PRELUDE + "".join(p.clause(i) for i, p in batch))
        ours, problem = run(engine, path)
        swi, _ = run(["swipl", "-q", "-f", "none"], path)
        found, good = [], 0
        for i, p in batch:
            right = p.answers()
            good += p.possible
            if "random" not in ours.get(i, {}):
                found.append(("STOPPED", p, problem))
                break
            found += [("WRONG", p, f"{what}: {got} instead of {right_}") for what, got, right_ in differences(p, right, ours[i])]
            found += [("REFERENCE", p, f"{what}: {got} instead of {right_}") for what, got, right_ in differences(p, right, swi.get(i, {}))
                      if not any(f(p, what) for f in FAULTS)]
        return len(batch), good, found

    with tempfile.TemporaryDirectory(prefix="formulas-") as temporary:
        directory = a.keep or temporary
        with ThreadPoolExecutor(a.jobs) as pool:
            done = 0
            for size, good, found in pool.map(one, range((a.count + a.batch - 1) // a.batch)):
                done, possible = done + size, possible + good
                for what, p, why in found:
                    totals[what] = totals.get(what, 0) + 1
                    if totals[what] <= a.show:
                        print(f"{what}: {p.text()}\n    {why}", flush=True)
    verdict = ", ".join(f"{n} {what}" for what, n in sorted(totals.items())) or "no differences"
    print(f"seed {a.seed}: {done} programs, {possible} with a solution, in {time.monotonic() - start:.0f} s, {verdict}")
    sys.exit(1 if totals else 0)


if __name__ == "__main__":
    main()
