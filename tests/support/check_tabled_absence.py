"""Compare tabling in PeTTa and Prolog with alternating reducts of finite signed graphs."""
from itertools import permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def bounds(facts, positive, negative):
    def reduct(assumed):
        found = facts | {x for x, y in negative if y not in assumed}
        while True:
            new = {x for x, y in positive if y in found} - found
            if not new:
                return found
            found.update(new)

    certain = set()
    while True:
        possible = reduct(certain)
        new = reduct(possible)
        if new == certain:
            return certain, possible
        certain = new


def cases():
    # Every signed graph with facts on two vertices, and every three-vertex
    # game with edges meaning "a move to a losing position". Include loops.
    for n in (2, 3):
        pairs = [(x, y) for x in range(n) for y in range(n)]
        for mask in range(1 << (10 if n == 2 else 9)):
            negative = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            positive = [e for i, e in enumerate(pairs) if mask & (16 << i)] if n == 2 else []
            facts = {x for x in range(n) if mask & (256 << x)} if n == 2 else set()
            certain, possible = bounds(facts, positive, negative)
            for order in permutations(range(n)):
                yield facts, positive, negative, order, certain, possible


def check(exe, profile, source, batch):
    data = ["!(import! &self (library lib_tabling))"]
    calls = []
    for i, (facts, positive, negative, order, certain, possible) in enumerate(batch):
        data.extend(f"(seed g{i} v{x})" for x in sorted(facts))
        for kind, pairs in (("plus", positive), ("minus", negative)):
            data.extend(f"({kind} g{i} v{x} v{y})" for x, y in pairs)
        for x in order:
            query = f"(win g{i} v{x})"
            answer = "(yes)" if x in certain else "()" if x not in possible else None
            calls.append((i, query, answer))
    data.extend([
        "!(tabled (win $g $x))",
        "(= (win $g $x) (match &self (seed $g $x) yes))",
        "(= (win $g $x) (let $y (match &self (plus $g $x $y) $y) (win $g $y)))",
        "(= (win $g $x) (let $y (match &self (minus $g $x $y) $y) (case (win $g $y) ((Empty yes)))))",
    ])
    data.extend(f"!(catch (collapse {q}))" for _, q, _ in calls)
    source.write_text("\n".join(data) + "\n", encoding="utf-8")
    run = subprocess.run([exe, "--lang", "petta", *profile, source],
                         capture_output=True, text=True, timeout=30, check=True)
    lines = run.stdout.splitlines()
    if run.stderr or lines[:2] != ["true", "true"] or len(lines) != len(calls) + 2:
        raise AssertionError((profile, run.stderr, lines[:3], len(lines), len(calls)))
    for (i, query, answer), actual in zip(calls, lines[2:]):
        if answer is None and actual.startswith(f"(Error {query} (undecided (win "):
            continue
        if actual != answer:
            raise AssertionError((profile, batch[i], query, answer, actual))
    return len(calls)


def prolog_lines(exe, source, data, count):
    source.write_text("\n".join(data) + "\n", encoding="utf-8")
    run = subprocess.run([exe, "--lang", "prolog", "--profile", "swi", "--query", "main.", source],
                         capture_output=True, text=True, timeout=30, check=True)
    lines = run.stdout.splitlines()
    if run.stderr or len(lines) != count:
        raise AssertionError((run.stderr, lines[:3], len(lines), count))
    return lines


def check_prolog(exe, source, batch):
    data = [
        ":- use_module(library(wfs)).",
        ":- table win/2.",
        "win(G,X) :- seed(G,X).",
        "win(G,X) :- plus(G,X,Y), win(G,Y).",
        "win(G,X) :- minus(G,X,Y), tnot(win(G,Y)).",
        "ask(G,X) :- (call_delays(win(G,X),D) -> state(D,win(G,X)) ; writeln(false)),",
        "            (call_delays(tnot(win(G,X)),N) -> state(N,tnot(win(G,X))) ; writeln(false)).",
        "state(D,H) :- (D == true -> writeln(true) ; D == H -> writeln(open) ; writeln(unexpected(D))).",
    ]
    facts = {"seed": [], "plus": [], "minus": []}
    calls, expected = [], []
    for i, (seeds, positive, negative, order, certain, possible) in enumerate(batch):
        facts["seed"].extend(f"seed({i},{x})." for x in sorted(seeds))
        for kind, pairs in (("plus", positive), ("minus", negative)):
            facts[kind].extend(f"{kind}({i},{x},{y})." for x, y in pairs)
        for x in order:
            calls.append((i, f"ask({i},{x})"))
            expected.extend(("true", "false") if x in certain else
                            ("false", "true") if x not in possible else ("open", "open"))
    data.extend(facts["seed"] or ["seed(_,_) :- fail."])
    for kind in ("plus", "minus"):
        data.extend(facts[kind] or [f"{kind}(_,_,_) :- fail."])
    data.append("main :- " + ", ".join(goal for _, goal in calls) + ", halt.")
    lines = prolog_lines(exe, source, data, len(expected))
    for i, (actual, wanted) in enumerate(zip(lines, expected)):
        if actual != wanted:
            k, goal = calls[i // 2]
            raise AssertionError((batch[k], goal, i % 2, wanted, actual))
    return len(expected)


def check_selection(exe, source):
    """Enumerate completions independently of the table's choice of algorithm."""
    data = [":- use_module(library(wfs)).",
            ":- table open_value/1, low(+,min), high(+,max), initial(+,first).",
            "open_value(X) :- tnot(open_value(X)).",
            "low(K,V) :- offer(K,V). high(K,V) :- offer(K,V). initial(K,V) :- offer(K,V).",
            "observe(G,V) :- findall(V-B,(call_delays(G,D),"
            "    (D == true -> B = certain ; D == G -> B = open ; B = unexpected)),Rows),",
            "    msort(Rows,S), writeq(S),",
            "    (call_delays(tnot(G),N) -> (N == true -> writeln(empty) ; writeln(open))"
            "                          ; writeln(present))."]
    expected = []
    states = ((False,), (False, True), (True,))
    trials = list(product(permutations(range(3)), product(range(3), repeat=3)))
    for k, (order, status) in enumerate(trials):
        for v in order:
            if status[v]:
                body = f" :- open_value({v})" if status[v] == 1 else ""
                data.append(f"offer({k},{v}){body}.")
        worlds = [[v for v in order if actual[v]]
                  for actual in product(*(states[s] for s in status))]
        existence = "present" if all(worlds) else "open" if any(worlds) else "empty"
        for select in (min, max, next):
            winners = {select(iter(w)) if w else None for w in worlds}
            truth = "certain" if len(winners) == 1 else "open"
            rows = ",".join(f"{v}-{truth}" for v in sorted(winners - {None}))
            expected.append(f"[{rows}]{existence}")
    data.append(f"main :- forall(between(0,{len(trials)-1},K),"
                " (observe(low(K,V),V),observe(high(K,V),V),observe(initial(K,V),V))),halt.")
    lines = prolog_lines(exe, source, data, len(expected))
    for i, (actual, wanted) in enumerate(zip(lines, expected)):
        if actual != wanted:
            raise AssertionError((trials[i // 3], ("min", "max", "first")[i % 3], wanted, actual))
    return len(expected)


def ordered_trials():
    # Repeated values, subtraction of preferred answers, shared premises
    # and disjoint alternatives. The second key makes position observable.
    for conditions in product((0, 1, -1, 2, -2), repeat=3):
        for values in ((4, 2, 3), (2, 4, 3), (4, 2, 4), (4, 2, 2), (1, 1, 1), (2, 2, 4)):
            items = [(1, n, c) for n, c in zip(values, conditions)]
            yield items
            yield [items[0], (2, 6, 3), items[1], (3, 5, 0), items[2], (2, 3, -3)]
    for order in permutations([(1, 2, 4), (1, 5, 1), (2, 7, -2), (1, 2, -1)]):
        yield order


def resolved(items, world, join):
    """Run the ordinary ordered insertion rule after resolving the premises."""
    def enabled(test):
        if test == 0:
            return True
        if test == 4:
            return enabled(1) and enabled(2)
        if test < 0:
            return not enabled(-test)
        return bool(world & (1 << (test - 1)))

    answers = {}
    for key, value, test in items:
        if not enabled(test):
            continue
        if key in answers:
            old = answers[key]
            # A user operation need not be idempotent. Only equality
            # after combining the two occurrences preserves the position.
            value = join(old, value)
            if old == value:
                continue
            del answers[key]
        answers[key] = value
    return list(answers.items())


def check_ordered(exe, source, trials):
    """Read residual programs as data. Each bit denotes one of eight worlds."""
    modes = [
        ("low", "min", min), ("high", "max", max),
        ("initial", "first", lambda a, b: a),
        ("cheapest", "lattice(least/3)", min),
        ("total", "lattice(plus/3)", lambda a, b: a + b),
        ("digits", "lattice(digit/3)", lambda a, b: 10 * a + b),
    ]
    data = [
        ":- use_module(library(wfs)).",
        ":- table open_value/1.",
        "open_value(X) :- tnot(open_value(X)).",
        "least(A,B,C) :- C is min(A,B).",
        "digit(A,B,C) :- C is 10*A+B.",
        "bits(true,255) :- !.",
        "bits(open_value(1),170) :- !.",
        "bits(open_value(2),204) :- !.",
        "bits(open_value(3),240) :- !.",
        "bits(tnot(Q),N) :- !, bits(Q,B), N is 255-B.",
        r"bits((Q,R),N) :- !, bits(Q,A), bits(R,B), N is A /\ B.",
        r"bits((Q;R),N) :- !, bits(Q,A), bits(R,B), N is A \/ B.",
        "bits(Q,B) :- answer_residual(Q,R), bits(R,B).",
        "observe(G,K,V) :- findall([K,V,B],(call_delays(G,D),bits(D,B)),Rows),writeln(Rows)."
    ]
    for name, mode, _ in modes:
        data.extend([f":- table {name}(+,+,{mode}).", f"{name}(I,K,V) :- offer(I,K,V)."])
    for i, items in enumerate(trials):
        for k, v, test in items:
            goal = ("true" if not test else "open_value(1),open_value(2)" if test == 4 else
                    f"open_value({test})" if test > 0 else f"tnot(open_value({-test}))")
            data.append(f"offer({i},{k},{v}) :- {goal}.")
    calls = ",".join(f"observe({name}(I,K,V),K,V)" for name, _, _ in modes)
    data.append(f"main :- forall(between(0,{len(trials)-1},I),({calls})), halt.")
    lines = prolog_lines(exe, source, data, len(trials) * len(modes))
    for index, line in enumerate(lines):
        i, mode = divmod(index, len(modes))
        name, _, join = modes[mode]
        rows = json.loads(line)
        for world in range(8):
            expected = resolved(trials[i], world, join)
            observed = [(k, v) for k, v, mask in rows if (1 << world) & mask]
            if observed != expected:
                raise AssertionError((name, trials[i], world, rows, expected, observed))
    return len(lines) * 8


def main():
    graph_cases = list(cases())
    with tempfile.TemporaryDirectory() as folder:
        if "--prolog" in sys.argv:
            source = Path(folder) / "game.pl"
            count = sum(check_prolog(sys.argv[1], source, graph_cases[i:i + 64])
                        for i in range(0, len(graph_cases), 64))
            print(f"PASS: {count} positive and negative Prolog table observations in every query order")
            print(f"PASS: {check_selection(sys.argv[1], source)} selections under open conditions")
            trials = list(ordered_trials())
            count = sum(check_ordered(sys.argv[1], source, trials[i:i + 64])
                        for i in range(0, len(trials), 64))
            print(f"PASS: {count} ordered folds after resolving signed conditions")
            return
        source = Path(folder) / "game.metta"
        for profile in ([], ["--profile", "extended"]):
            count = sum(check(sys.argv[1], profile, source, graph_cases[i:i + 64])
                        for i in range(0, len(graph_cases), 64))
            print(f"PASS: {count} signed table observations in every query order "
                  f"({profile[-1] if profile else 'ordinary'} PeTTa)")


if __name__ == "__main__":
    main()
