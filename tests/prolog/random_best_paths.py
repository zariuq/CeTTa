"""Random graphs, whose best paths tables compute, checked against a direct computation.

Tables with the modes min, max and first, with a relation as the mode po and with a
program's own selection keep one value for each pair of nodes. The clauses of the
shortest and the widest path have the recursion on the left, on the right or on
both sides, or go through a second table. In some programs an edge disappears
between two questions, and all tables are abolished.
"""
import argparse
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

parser = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("engine")
parser.add_argument("--seed", type=int, default=1)
parser.add_argument("--count", type=int, default=300)
parser.add_argument("--jobs", type=int, default=4)
args = parser.parse_args()
swi = "swipl" in args.engine

PRELUDE = """
:- use_module(library(lists)).
less(New, Old) :- New < Old.
least(A, B, C) :- C is min(A, B).
ask(M, G, Vs) :- findall(Vs, M:G, L0), sort(L0, L), write(L), nl.
"""
MODES = {"near": ["min", "po(user:less/2)", "lattice(user:least/3)"], "wide": ["max"], "some": ["first"]}
# How two parts of a path are joined, and how a path starts.
STEP = {"near": ("{0} is {1}+{2}", "{0}"), "wide": ("{0} is min({1},{2})", "{0}"), "some": ("{0} = {1}+{2}", "{0}")}


def edges(rng):
    nodes = rng.randint(3, 6)
    return {(rng.randint(1, nodes), rng.randint(1, nodes)): rng.randint(1, 9)
            for _ in range(rng.randint(nodes, 3 * nodes))}


def closure(graph, better, join):
    best = dict(graph)
    changed = True
    while changed:
        changed = False
        for (a, b), x in list(best.items()):
            for (c, d), y in graph.items():
                if b == c:
                    value = join(x, y)
                    if (a, d) not in best or better(value, best[a, d]):
                        best[a, d] = value
                        changed = True
    return best


def clauses(rng, name):
    step, start = STEP[name]
    other = name + "2"
    mode = rng.choice(MODES[name])
    form = rng.choice(["left", "right", "both", "mutual"])
    lines = [f":- table {name}(_,_,{mode}), {other}(_,_,{mode})."]
    base = f"{name}(X, Y, C) :- e(X, Y, C)."
    body = {"left": f"{name}(X, Z, A), e(Z, Y, B)", "right": f"e(X, Z, A), {name}(Z, Y, B)",
            "both": f"{name}(X, Z, A), {name}(Z, Y, B)", "mutual": f"{other}(X, Z, A), e(Z, Y, B)"}[form]
    rule = f"{name}(X, Y, C) :- {body}, {step.format('C', 'A', 'B')}."
    lines += rng.sample([base, rule], 2)
    lines.append(f"{other}(X, Y, C) :- {name}(X, Y, C).")
    return "\n".join(lines)


def program(number):
    rng = random.Random(f"{args.seed}/{number}")
    graph = edges(rng)
    text = [f":- module(m{number}, []).", ":- dynamic e/3."]
    text += [f"e({a},{b},{c})." for (a, b), c in graph.items()]
    text += [clauses(rng, name) for name in STEP]
    questions, want = [], []
    for turn in range(2):
        near = closure(graph, lambda x, y: x < y, lambda x, y: x + y)
        wide = closure(graph, lambda x, y: x > y, min)
        for name, best in rng.sample([("near", near), ("wide", wide), ("some", None)], 3):
            node = rng.choice([None, rng.choice(list(graph))[0]])
            call = f"{node or 'X'},Y,C"
            shown = "[X,Y]" if name == "some" else "[X,Y,C]"
            questions.append(f"X = {node or 'X'}, ask(m{number}, {name}({call}), {shown})")
            rows = sorted([a, b] + ([] if best is None else [v]) for (a, b), v in (best or near).items()
                          if node in (None, a))
            want.append(str(rows).replace(" ", ""))
        if turn or rng.random() < 0.5:
            break
        gone = rng.choice(list(graph))
        if len(graph) > 1:
            del graph[gone]
            questions.append(f"retract(m{number}:e({gone[0]},{gone[1]},_)), abolish_all_tables")
    return "\n".join(text) + "\n", questions, want


def batch(numbers):
    source, wants = [PRELUDE], []
    for number in numbers:
        text, questions, want = program(number)
        quoted = text.replace("\\", "\\\\").replace('"', '\\"')
        source.append(f':- open_string("{quoted}", S), load_files(m{number}, [stream(S)]).')
        source.append(f":- write(at({number})), nl.")
        source += [f":- {q}." for q in questions]
        wants.append((number, want, text, questions))
    command = ([args.engine, "-q", "-f", "none", "-g", "load_files(user, [stream(user_input)])"] if swi else
               [args.engine, "--lang", "prolog", "--profile", "swi", "/dev/stdin"])
    result = subprocess.run(command, input="\n".join([*source, ":- halt.\n"]), capture_output=True, text=True, timeout=300)
    got, now = {}, None
    for line in result.stdout.splitlines():
        if line.startswith("at("):
            now = got.setdefault(int(line[3:-1]), [])
        elif now is not None:
            now.append(line.replace(" ", ""))
    return [(n, want, got.get(n), text, questions, result.stderr[-300:]) for n, want, text, questions in wants
            if got.get(n) != want]


numbers = range(args.count)
with ThreadPoolExecutor(args.jobs) as pool:
    wrong = [w for part in pool.map(batch, [numbers[i:i + 25] for i in range(0, args.count, 25)]) for w in part]
if wrong:
    print(f"FAIL: {len(wrong)} of {args.count} programs, seed {args.seed}")
    number, want, got, text, questions, note = wrong[0]
    print(text, *questions, f"expected {want}", f"got      {got}", note, sep="\n")
    sys.exit(1)
print(f"PASS: the best paths of {args.count} random graphs, seed {args.seed}")
