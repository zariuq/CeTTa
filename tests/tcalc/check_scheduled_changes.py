#!/usr/bin/env python3
"""Exercise canonical runs with and without independent firings.

The small oracle enumerates each successor as a whole bag, with one
substitution shared by all premises. It has no notion of delta order.
"""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import random
import subprocess
import sys


def word(row):
    return "(" + " ".join(row) + ")"


def show_rule(i, rule):
    return f"(transform r{i}" + "".join(
        f" ({port} {word(row)})" for port, group in zip(("take", "read", "make"), rule)
        for row in group) + ")"


def render(state):
    return "(state" + "".join(" " + v for v in sorted(map(word, state))) + ")"


def reference(rows, rules, budget):
    # Exhaustive valuation over the finite vocabulary, independent of
    # port order and indexing. Distinct rules may have the same effect.
    values = {atom for row in rows for atom in row}
    for rule in rules:
        values.update(a for group in rule for row in group for a in row if not a.startswith("$"))
    options = []
    for rule in rules:
        variables = sorted({a for group in rule for row in group for a in row if a.startswith("$")})
        for vs in product(values, repeat=len(variables)):
            bindings = dict(zip(variables, vs))
            options.append([Counter(tuple(bindings.get(a, a) for a in row)
                                    for row in group) for group in rule])
    state = Counter(rows)
    states, visited = [], set()
    cycle = False
    while True:
        states.append(render(state.elements()))
        visited.add(tuple(sorted(state.elements())))
        later = []
        for takes, reads, makes in options:
            # All reads may share, but none may share with a take.
            if takes <= state and all(takes[a] < state[a] for a in reads):
                later.append(tuple(sorted((state - takes + makes).elements())))
        if not later or len(states) >= budget:
            break
        chosen = min(later)
        if chosen in visited:
            cycle = True
            break
        state = Counter(chosen)
    done = "true" if not later or cycle else "false"
    return states + [f"(explored (states {len(states)}) (work {len(states)+int(cycle)}) "
                     f"(finished {done}) (cycle {str(cycle).lower()}))"]


def check(exe, work):
    work.mkdir(parents=True, exist_ok=True)
    file = work / "run.tcalc"
    trials = 0

    def trace(src, expected=None, invalid=False):
        nonlocal trials
        file.write_text(src, encoding="utf-8")
        outputs = []
        for mode in ("reference", "checked", "fast"):
            p = subprocess.run([exe, "--lang", "tcalc", str(file)],
                               env={**os.environ, "CETTA_CHECK": "tcalc.shortcuts=" + mode},
                               capture_output=True, text=True)
            if (p.returncode != (2 if invalid else 0)
                    or "disagreed" in p.stdout or (not invalid and p.stderr)):
                raise AssertionError((src, mode, p.returncode, p.stdout, p.stderr))
            outputs.append((p.stdout, p.stderr))
        if not outputs[0] == outputs[1] == outputs[2]:
            raise AssertionError((src, outputs))
        if expected is not None and outputs[0][0].splitlines()[1:] != expected:
            raise AssertionError((src, outputs[0][0], expected))
        trials += 1

    def exercise(rows, rules, budget=100):
        body = [f"(budget {budget})", "(step one)", "(observe run)", "(space multiset)"]
        body += [show_rule(i, rule) for i, rule in enumerate(rules)]
        body += list(map(word, rows))
        trace("\n".join(body) + "\n", reference(rows, rules, budget))

    rand = random.Random(672)
    for i in range(48):
        rows = [("guard", "on"), ("unchanged",), ("result", "dup")]
        rules = []
        # Vary arity, argument positions, net size and whether outputs
        # of *different* firings coincide. All reads share one copy.
        net = i % 4 - 1
        for j in range(1 + i % 3):
            take = [(f"u{j}", "$x")]
            if (i + j) % 2:
                take.append((f"v{j}", *("mark",) * (i % 3), "$x"))
            make = [(("result", "dup") if (k + i) % 3 else ("a", "$x"))
                    for k in range(net + len(take))]
            rules.append((take, [("guard", "on")], make))
            for n in range(1 + rand.randrange(4)):
                for t in take:
                    rows.append(tuple(f"k{n}" if a == "$x" else a for a in t))
        rand.shuffle(rows)
        rand.shuffle(rules)
        exercise(rows, rules)
        if i < 10:
            for budget in (1, 2, 4):
                exercise(rows, rules, budget)

    a, b, d = ("a", "$x"), ("b", "$x"), ("d", "$x")
    # Same copy can enable another step, or a take can disable a read.
    exercise([("a", "s")] * 3, [([a], [], [b])])
    exercise([("a", "s")] * 4, [([a, a], [], [b])])
    exercise([("a", "k"), ("b", "k")], [([a], [b], [d]), ([b], [], [d])])
    # Either choice consumes the same resource. A fresh output enables
    # a new step. With unequal sizes a proper prefix beats its extension.
    exercise([("a", "k"), ("b", "k")], [([a], [], [d]), ([a], [], [b])])
    exercise([("a", "k"), ("a", "p")], [([a], [], [b]), ([b], [], [d])])
    exercise([("a", "k"), ("b", "k")], [([a], [], []), ([b], [], [a])])
    exercise([("a", "k")], [([a], [], []), ([a], [], [b])])
    # A rise in multiplicity without a new key enables a two-copy
    # request. Two reads share a copy that the take may not use.
    exercise([("a", "s"), ("b", "s")], [([a], [], [b]), ([b, b], [], [d])])
    exercise([("a", "s"), ("b", "s")], [([a], [], [b]), ([b], [b, b], [d])])
    exercise([("a", "s")], [([a], [a], [a])])
    exercise([("a", "s")], [([a], [], [a])])
    exercise([("a", "s")], [([], [a], [d])], 6)
    exercise([], [([], [], [("made",)])], 6)
    # Both outputs meet the same join, with substitutions in both
    # directions. One more edge can also wake a previously spent tuple.
    exercise([("go", "a", "b"), ("go", "b", "a")],
             [([("go", "$x", "$y")], [], [("edge", "$x", "$y"), ("flag", "$y")]),
              ([("flag", "$x"), ("edge", "$y", "$x")], [], [("done", "$x", "$y")])])
    exercise([("a", "s"), ("a", "s"), ("fuel", "s")],
             [([a], [], [b]), ([b, ("fuel", "$x")], [], [a])])
    for n in range(1, 7):
        exercise([("a", "w")], [([a], [], [b]), ([b], [], [a])], n)
    # Incomparable and pointwise-comparable changes, across several
    # net sizes. The shorter side wins only if it is a proper prefix.
    for extra in ([], [("c",)], [("z",)]):
        exercise([("a", "k")] + extra, [([a], [], []), ([a], [], [b])])
    for _ in range(90):
        rows = [(rand.choice("abcd"), rand.choice("uv")) for _ in range(rand.randrange(1, 9))]
        rules = []
        for _ in range(rand.randrange(1, 6)):
            def arm():
                return (rand.choice("abcd"), rand.choice(("$x", "$x", "u", "v")))
            take = [arm() for _ in range(rand.randrange(1, 4))]
            read = [arm() for _ in range(rand.randrange(3))]
            bound = any(row[1] == "$x" for row in take + read)
            make = [arm() if bound else (rand.choice("abcd"), rand.choice("uv"))
                    for _ in range(rand.randrange(4))]
            rules.append((take, read, make))
        exercise(rows, rules, rand.randrange(1, 14))
    for extra in ("", "(c)\n", "(z)\n"):
        trace("(observe run)\n(transform back (take (a)) (make (b)))\n"
              "(transform forth (take (b)) (make (a)))\n(a)\n" + extra)
    trace("(observe run)\n(budget 0)\n(a)\n", invalid=True)
    trace("(observe run)\n(transform dynamic (take ($h $x)) (make (z $x)))\n(a k)\n")
    trace("(observe run)\n(space set)\n(transform s (take (a $x)) (make (b $x)))\n(a k)\n(b k)\n")
    # A vertex takes a private token and the tokens of its incident edges.
    # It reads a common gate. Every maximal independent set of this graph
    # leaves a quiescent store. Count *all* feasible nonempty subsets for
    # the charge, even the ones whose answers may never be published.
    for n in range(1, 9):
        labels = [f"v{i}" for i in range(n)]
        for rate in (0, 0.18, 0.5, 1):
            edges = [(i, j) for i in labels for j in labels if i < j and rand.random() < rate]
            rows = {("gate", "open")} | {("ticket", i) for i in labels}
            rows.update(("edge", *e) for e in edges)
            consumed = {i: {("ticket", i)} | {("edge", *e) for e in edges if i in e}
                        for i in labels}
            rules = [(sorted(consumed[i]), [("gate", "open")], [("hit", i)]) for i in labels]
            body = [show_rule(i, r) for i, r in enumerate(rules)] + list(map(word, sorted(rows)))
            feasible = []
            for flags in product((False, True), repeat=n):
                vertex = {i for i, chosen in zip(labels, flags) if chosen}
                if vertex and all(i not in vertex or j not in vertex for i, j in edges):
                    feasible.append(vertex)
            answers = []
            for vertex in feasible:
                if any(vertex < other for other in feasible):
                    continue
                chosen = set.union(*(consumed[i] for i in vertex))
                answers.append((rows - chosen) | {("hit", i) for i in vertex})
            for observe in ("run", "outcomes"):
                count = 2 if observe == "run" else 1 + len(answers)
                work_used = len(feasible) + count
                output = ([render(rows), min(map(render, answers))] if observe == "run" else
                          sorted(render(a).replace("(state", "(outcome", 1) for a in answers))
                def graph(budget):
                    return "\n".join([f"(budget {budget})", "(step maximal)", f"(observe {observe})",
                                      "(space multiset)", *body]) + "\n"
                trace(graph(work_used), output + [
                    f"(explored (states {count}) (work {work_used}) (finished true) (cycle false))"])
                if observe == "run" and n % 2 == 0:
                    cut = len(feasible) + 1
                    trace(graph(cut), [render(rows),
                        f"(explored (states 1) (work {cut}) (finished false) (cycle false))"])
    # A long path of conflicts has exponentially many nonempty feasible
    # subfamilies. The available work is small. A cut must not enumerate
    # them, nor publish the first maximal subfamily it happens to find.
    for n in (10, 64):
        rows = [("at", f"s{i}") for i in range(n + 1)]
        rules = [([rows[i], rows[i+1]], [], [("hit", f"k{i}")]) for i in range(n)]
        for budget in (1, 100):
            body = [f"(budget {budget})", "(step maximal)", "(observe run)", "(space multiset)"]
            body += [show_rule(i, r) for i, r in enumerate(rules)]
            body += list(map(word, rows))
            trace("\n".join(body) + "\n", [render(rows),
                  f"(explored (states 1) (work {budget}) (finished false) (cycle false))"])
    print(f"PASS: {trials} canonical and joint runs agree on every state, work, completion and cycles")


if __name__ == "__main__":
    check(sys.argv[1], Path(sys.argv[2]))
