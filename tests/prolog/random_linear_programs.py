#!/usr/bin/env python3
"""Random linear programs, transportations and assignments on ENGINE, against an exact computation.

  random_linear_programs.py ENGINE [--seed N] [--count N] [--batch N] [--jobs N] [--only KIND] [--show N]

ENGINE can also be swipl. The kinds are linear, integers, open_integers (without bounds), transportation and
assignment. The optimum is computed independently: all variables are eliminated from the inequalities (Fourier
and Motzkin), and integer variables take each of their values. A solution must reach the optimum and satisfy all
constraints. The prices must prove it: at these prices all limits together are worth as much as the solution, and
no variable is worth more than what it uses.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import lru_cache
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile
import time

UNBOUNDED = "unbounded"


def eliminated(rows, k, limit):
    """The rows (coefficients, limit, history) without variable k. One that comes from more than `limit` original
    rows follows from the others."""
    above, below, out = [r for r in rows if r[0][k] > 0], [r for r in rows if r[0][k] < 0], [r for r in rows if r[0][k] == 0]
    for (cs, b, h), (ds, c, i) in itertools.product(above, below):
        if len(h | i) <= limit:
            out.append(([x * -ds[k] + y * cs[k] for x, y in zip(cs, ds)], b * -ds[k] + c * cs[k], h | i))
    return out


def optimum(n, constraints, worth):
    """The greatest value of the objective, None without a solution."""
    rows = []
    for cs, op, b in constraints:
        rows += [([*cs, 0], b)] if op != ">=" else []
        rows += [([-c for c in cs] + [0], -b)] if op != "=<" else []
    rows += [([-(i == j) for j in range(n + 1)], 0) for i in range(n)]
    rows += [([*worth, -1], 0), ([-c for c in worth] + [1], 0)]
    whole = [([Fraction(c) for c in cs], Fraction(b), frozenset([i])) for i, (cs, b) in enumerate(rows)]
    for k in range(n):
        whole = eliminated(whole, k, k + 2)
    if any(not any(cs) and b < 0 for cs, b, _ in whole):
        return None
    low = max((b / cs[n] for cs, b, _ in whole if cs[n] < 0), default=None)
    high = min((b / cs[n] for cs, b, _ in whole if cs[n] > 0), default=None)
    if low is not None and high is not None and low > high:
        return None
    return UNBOUNDED if high is None else high


def number(q):
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}r{q.denominator}"


class Linear:
    """Constraints (coefficients, relation, limit) on the variables x, y, z, u."""

    def __init__(self, r, kind):
        self.kind, self.names = kind, ["x", "y", "z", "u"][:r.randint(1, 4 if kind == "linear" else 3)]
        n = len(self.names)
        size = [0, 0, 1, 1, 1, 2, 2, 3, 5, -1, -1, -2, -3] + [Fraction(1, 2), Fraction(-2, 3)] * (r.random() < 0.3)
        self.direction = r.choice(["maximize", "minimize"])
        self.worth = [r.choice(size) for _ in range(n)]
        low = -4 if r.random() < 0.3 else 0
        self.constraints = [([r.choice(size) for _ in range(n)], r.choice(["=<", "=<", ">=", "="]), r.choice([r.randint(low, 12), r.randint(low, 12), Fraction(5, 2)]))
                            for _ in range(r.randint(0, 4 if kind == "linear" else 3))]
        self.whole = [] if kind == "linear" else r.sample(range(n), r.randint(1, n))
        self.bounds = {}
        if kind == "integers":
            for i in self.whole:
                self.bounds[i] = r.randint(1, 6)
                self.constraints.append(([int(i == j) for j in range(n)], "=<", self.bounds[i]))
        r.shuffle(self.constraints)
        self.split = r.random() < 0.2
        self.r = random.Random(r.random())

    def terms(self, cs):
        """A variable with a factor of 0 may be missing, one with 1 may stand alone, and one may occur twice."""
        out = []
        for c, x in zip(cs, self.names):
            if self.split and self.r.random() < 0.3:
                d = self.r.randint(-2, 2)
                out += [f"{number(d)}*{x}", f"{number(c - d)}*{x}"]
            elif c == 1 and self.r.random() < 0.5:
                out.append(x)
            elif c or self.r.random() < 0.5:
                out.append(f"{number(c)}*{x}")
        self.r.shuffle(out)
        return f"[{', '.join(out)}]"

    def goal(self):
        steps = [f"{i}-({self.terms(cs)} {op} {number(b)})" for i, (cs, op, b) in enumerate(self.constraints)]
        steps += [f"integral({self.names[i]})" for i in self.whole]
        return f"linear({self.direction}, [{', '.join(steps)}], {self.terms(self.worth)}, [{', '.join(self.names)}])"

    def best(self):
        """The optimum. Without bounds only values up to 12 are tried, and the result is a limit."""
        sign, best = 1 if self.direction == "maximize" else -1, None
        n, worth = len(self.names), [sign * c for c in self.worth]
        rest = [i for i in range(n) if i not in self.whole]
        for values in itertools.product(*(range(self.bounds.get(i, 12) + 1) for i in self.whole)):
            at = dict(zip(self.whole, values))
            given = [([cs[i] for i in rest], op, b - sum(cs[i] * v for i, v in at.items())) for cs, op, b in self.constraints]
            v = optimum(len(rest), given, [worth[i] for i in rest])
            if v == UNBOUNDED:
                return v
            if v is not None:
                v += sum(worth[i] * k for i, k in at.items())
                best = v if best is None or v > best else best
        return best

    def wrong(self, answer):
        best, sign = self.best(), 1 if self.direction == "maximize" else -1
        if answer == "none":
            if best in (None, UNBOUNDED):
                return None
            if self.kind == "open_integers" and optimum(len(self.names), self.constraints, [sign * c for c in self.worth]) == UNBOUNDED:
                return None
            return f"no answer instead of {number(sign * best)}"
        if answer[0] != "[":
            return answer
        value, *rest = [Fraction(t.replace("r", "/")) for t in re.findall(r"-?\d+(?:r\d+)?", answer)]
        at, prices = rest[:len(self.names)], rest[len(self.names):]
        if best in (None, UNBOUNDED) and self.kind != "open_integers" or best == UNBOUNDED:
            return f"an answer although {'nothing satisfies it' if best is None else 'nothing limits it'}"
        if best is not None and (sign * value < best if self.kind == "open_integers" else sign * value != best):
            return f"{number(value)} instead of {number(sign * best)}"
        relations = {"=<": lambda a, b: a <= b, ">=": lambda a, b: a >= b, "=": lambda a, b: a == b}
        if sum(c * v for c, v in zip(self.worth, at)) != value or min(at, default=0) < 0 or any(at[i].denominator > 1 for i in self.whole) or any(
                not relations[op](sum(c * v for c, v in zip(cs, at)), b) for cs, op, b in self.constraints):
            return "the values are no solution"
        if self.whole:
            return None
        if any(sign * p * {"=<": 1, ">=": -1, "=": 0}[op] < 0 for p, (_, op, _) in zip(prices, self.constraints)) or sum(
                p * b for p, (_, _, b) in zip(prices, self.constraints)) != value or any(
                sign * sum(p * cs[i] for p, (cs, _, _) in zip(prices, self.constraints)) < sign * self.worth[i] for i in range(len(self.names))):
            return "the prices do not prove it"
        return None


class Transportation:
    def __init__(self, r, kind):
        size = r.randint(1, 5)
        m, n = (size, size) if kind == "assignment" else (r.randint(1, 4), r.randint(1, 4))
        self.kind, self.costs = kind, [[r.randint(-1, 6) for _ in range(n)] for _ in range(m)]
        self.demands = [1] * n if kind == "assignment" else [r.choice([0, 1, 1, 2, 3, 4]) for _ in range(n)]
        self.supplies = [1] * m if kind == "assignment" else [0] * m
        if kind != "assignment":
            for _ in range(sum(self.demands)):
                self.supplies[r.randrange(m)] += 1

    def goal(self):
        return f"assigned({self.costs})" if self.kind == "assignment" else f"shipped({self.supplies}, {self.demands}, {self.costs})"

    def best(self):
        @lru_cache(None)
        def cost(i, open_):
            if i == len(self.supplies):
                return 0
            return min(sum(c * q for c, q in zip(self.costs[i], part)) + cost(i + 1, tuple(o - q for o, q in zip(open_, part)))
                       for part in parts(self.supplies[i], open_))

        def parts(total, open_):
            if not open_:
                return [()] if total == 0 else []
            return [(q, *rest) for q in range(min(total, open_[0]) + 1) if total - q <= sum(open_[1:]) for rest in parts(total - q, open_[1:])]
        return cost(0, tuple(self.demands))

    def wrong(self, answer):
        if answer[0] != "[":
            return answer
        rows = [list(map(int, re.findall(r"-?\d+", row))) for row in re.findall(r"\[([^\[\]]*)\]", answer)]
        if [sum(row) for row in rows] != self.supplies or [sum(column) for column in zip(*rows)] != self.demands or min(map(min, rows)) < 0:
            return "this is no plan"
        cost, best = sum(c * q for cs, row in zip(self.costs, rows) for c, q in zip(cs, row)), self.best()
        return None if cost == best else f"costs {cost} instead of {best}"


KINDS = {"linear": Linear, "integers": Linear, "open_integers": Linear, "transportation": Transportation, "assignment": Transportation}
PRELUDE = r"""
:- use_module(library(clp/simplex)).
:- use_module(library(apply)).
:- use_module(library(time)).
:- initialization((run, halt)).
run :- forall(program(I, G), ( catch(( call_with_time_limit(20, call(G, R)) -> true ; R = none ), E, ( E = error(F, _) -> R = raised(F) ; R = raised(E) )), format("~w ~q~n", [I, R]) )).
post([]) --> [].
post([C|Cs]) --> ( { C = N-D } -> constraint(N, D) ; constraint(C) ), post(Cs).
linear(Direction, Cs, Objective, Xs, [V, Vs, Ps]) :-
    gen_state(S0), post(Cs, S0, S1), call(Direction, Objective, S1, S), objective(S, V), maplist(variable_value(S), Xs, Vs),
    findall(P, ( member(N-_, Cs), shadow_price(S, N, P) ), Ps).
shipped(Supplies, Demands, Costs, Plan) :- transportation(Supplies, Demands, Costs, Plan).
assigned(Costs, Plan) :- assignment(Costs, Plan).
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("engine")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--batch", type=int, default=250)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--only", action="append", choices=list(KINDS))
    ap.add_argument("--show", type=int, default=10)
    a = ap.parse_args()
    swi = os.path.basename(a.engine).startswith("swipl")
    engine = [a.engine, "-q", "-f", "none"] if swi else [os.path.abspath(a.engine), "--lang", "prolog", "--profile", "swi"]
    wrong, solved, start = 0, 0, time.monotonic()

    def one(k):
        r = random.Random(f"{a.seed}/{k}")
        batch = []
        for i in range(k * a.batch, min(a.count, (k + 1) * a.batch)):
            kind = r.choice(a.only or ["linear", "linear", "linear", *KINDS])
            batch.append((i, KINDS[kind](r, kind)))
        path, goals = os.path.join(directory, f"linear{k}.pl"), {i: p.goal() for i, p in batch}
        with open(path, "w") as f:
            f.write(PRELUDE + "".join(f"program({i}, {g}).\n" for i, g in goals.items()))
        run = subprocess.run(["timeout", "-k", "5", "600", *engine, path], stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace")
        answers = {int(m[1]): m[2] for m in re.finditer(r"^(\d+) (.*)$", run.stdout, re.M)}
        found = []
        for i, p in batch:
            if i not in answers:
                found.append((goals[i], f"stopped here, exit {run.returncode}: {run.stderr.strip()[-300:]}", False))
                break
            found.append((goals[i], p.wrong(answers[i]), answers[i][0] == "["))
        return found

    with tempfile.TemporaryDirectory(prefix="linear-") as directory:
        with ThreadPoolExecutor(a.jobs) as pool:
            done = 0
            for found in pool.map(one, range((a.count + a.batch - 1) // a.batch)):
                done += len(found)
                solved += sum(s for _, _, s in found)
                for goal, why, _ in found:
                    if why:
                        wrong += 1
                        if wrong <= a.show:
                            print(f"WRONG: {goal}\n    {why}", flush=True)
    print(f"seed {a.seed}: {done} programs, {solved} with a solution, in {time.monotonic() - start:.0f} s, {f'{wrong} wrong' if wrong else 'none wrong'}")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
