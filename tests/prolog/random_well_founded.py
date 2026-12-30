"""Random programs with negation, checked against the well-founded model.

Each program has facts and tabled predicates whose clauses call each other, also
through tnot/1, or not_exists/1 if an argument is open. The model is computed here
from the ground instances of the clauses by the alternating fixpoint: an atom is
true, false or undefined. The engine is
asked for all answers of each predicate, with arguments given and open, and for
the truth of each answer. The order of the questions is random, too, because the
answers must not depend on what was asked before.
"""
import argparse
import itertools
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

parser = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("engine")
parser.add_argument("--seed", type=int, default=1)
parser.add_argument("--count", type=int, default=400)
parser.add_argument("--jobs", type=int, default=4)
parser.add_argument("--show", action="store_true", help="print the first program that differs")
args = parser.parse_args()
swi = "swipl" in args.engine
CONSTANTS = (1, 2, 3)


def program(rng):
    """Facts e/2, and clauses (head, body): a literal is (positive, name, arguments)."""
    arity = {name: rng.choice((0, 1, 1, 2)) for name in rng.sample("pqrst", rng.randint(2, 5))}
    facts = {(rng.choice(CONSTANTS), rng.choice(CONSTANTS)) for _ in range(rng.randint(2, 6))}
    clauses = []
    for name in arity:
        for _ in range(rng.randint(1, 3)):
            body, known = [], []
            for _ in range(rng.randint(1, 4)):
                other = rng.choice(["e", *arity, *arity])
                size = 2 if other == "e" else arity[other]
                positive = other == "e" or rng.random() < 0.5
                pool = list(CONSTANTS) + known * 4 + (["X", "Y", "Z"] * 2 if positive else ["_"])
                terms = [rng.choice(pool) for _ in range(size)]
                known += [t for t in terms if isinstance(t, str) and t != "_" and t not in known]
                body.append((positive, other, tuple(terms)))
            head = tuple(rng.choice(known * 3 + list(CONSTANTS)) for _ in range(arity[name]))
            clauses.append(((name, head), body))
    return arity, facts, clauses


def ground(facts, clauses):
    """The instances as (head, positive atoms, negative atoms)."""
    result = set()
    for (name, head), body in clauses:
        names = sorted({t for _, _, terms in body for t in terms if isinstance(t, str)} - {"_"})
        for values in itertools.product(CONSTANTS, repeat=len(names)):
            env = dict(zip(names, values))
            fill = lambda terms: tuple(env.get(t, t) for t in terms)
            atoms = [(positive, other, fill(terms)) for positive, other, terms in body]
            # That nothing has such a property says that each thing does not have it.
            atoms = [(positive, other, some) for positive, other, terms in atoms for some in
                     itertools.product(*(CONSTANTS if t == "_" else (t,) for t in terms))]
            if any(other == "e" and terms not in facts for _, other, terms in atoms):
                continue
            result.add(((name, fill(head)),
                        frozenset((o, t) for p, o, t in atoms if p and o != "e"),
                        frozenset((o, t) for p, o, t in atoms if not p)))
    return result


def model(rules):
    """The true atoms, and those that are not false."""
    def least(assumed_false):
        found, grown = set(), True
        while grown:
            new = {h for h, pos, neg in rules if pos <= found and assumed_false(neg)} - found
            found |= new
            grown = bool(new)
        return found
    true = set()
    while True:
        possible = least(lambda neg: not neg & true)
        more = least(lambda neg: not neg & possible)
        if more == true:
            return true, possible
        true = more


def text(term):
    return f"({','.join(map(str, term))})" if term else ""


def questions(arity, rng):
    asked = []
    for name, size in arity.items():
        for given in itertools.product((None, *CONSTANTS), repeat=size):
            if None in given or not size or rng.random() < 0.4:
                asked.append((name, given))
    rng.shuffle(asked)
    return asked


def script(number, arity, facts, clauses, asked):
    lines = [f":- module(m{number}, []).", ":- dynamic e/2."]
    lines += [f":- table {name}/{size}." for name, size in arity.items()]
    lines += [f"e({a},{b})." for a, b in sorted(facts)]
    for (name, head), body in clauses:
        goals = [f"{o}{text(t)}" if p else f"{'not_exists' if '_' in t else 'tnot'}({o}{text(t)})"
                 for p, o, t in body]
        lines.append(f"{name}{text(head)} :- {', '.join(goals)}.")
    for k, (name, given) in enumerate(asked):
        shown = [g if g is not None else f"V{i}" for i, g in enumerate(given)]
        lines.append(f"ask({k}, {name}{text(shown)}, [{','.join(map(str, shown))}]).")
    return "\n".join(lines) + "\n"


ASK = """
answers(M, K) :-
    M:ask(K, G, Vs),
    findall(Vs-T, ( call_delays(M:G, D), ( D == true -> T = t ; T = u ) ), L0),
    sort(L0, L), write(M-K-L), nl, stored(M:G, Vs, L).
/* The table of the question says the same. */
stored(G, Vs, L) :-
    get_call(G, Table, Return),
    findall(Vs-T, get_returns_and_tvs(Table, Return, T), L0), sort(L0, L), !.
stored(G, _, L) :- write(differs(G, L)), nl.
asks(M) :- forall(M:ask(K, _, _), catch(answers(M, K), E, ( write(M-K-E), nl ))).
"""


def expected(true, possible, name, given):
    rows = []
    for atom in possible:
        if atom[0] == name and all(g is None or g == v for g, v in zip(given, atom[1])):
            rows.append((list(atom[1]), "t" if atom in true else "u"))
    return "[" + ",".join(f"[{','.join(map(str, v))}]-{t}" for v, t in sorted(rows)) + "]"


def batch(numbers):
    goals, want, texts = [":- use_module(library(wfs)).", ":- use_module(library(tables)).", ASK], {}, {}
    for number in numbers:
        rng = random.Random(f"{args.seed}/{number}")
        arity, facts, clauses = program(rng)
        true, possible = model(ground(facts, clauses))
        asked = questions(arity, rng)
        texts[number] = script(number, arity, facts, clauses, asked)
        want.update({f"m{number}-{k}": expected(true, possible, *q) for k, q in enumerate(asked)})
        quoted = texts[number].replace("\\", "\\\\").replace('"', '\\"')
        goals.append(f':- open_string("{quoted}", S), load_files(m{number}, [stream(S)]), asks(m{number}).')
    source = "\n".join([*goals, ":- halt.\n"])
    command = ([args.engine, "-q", "-f", "none", "-g", "load_files(user, [stream(user_input)])"] if swi else
               [args.engine, "--lang", "prolog", "--profile", "swi", "/dev/stdin"])
    try:
        result = subprocess.run(command, input=source, capture_output=True, text=True, timeout=300)
        output, note = result.stdout, result.stderr[-300:]
    except subprocess.TimeoutExpired as late:
        output, note = (late.stdout or b"").decode(), "no end after 300 s"
    got = {}
    for line in output.splitlines():
        if line.startswith("differs"):
            got[next(reversed(got))] += "\n             but its table has other truth values: " + line
        parts = line.split("-", 2)
        if len(parts) == 3 and parts[0].startswith("m"):
            got["-".join(parts[:2])] = parts[2]
    wrong = [(key, value, got.get(key, "nothing. " + note)) for key, value in want.items() if got.get(key) != value]
    return len(want), wrong, texts


numbers = range(args.count)
size = 25
total, failures = 0, []
with ThreadPoolExecutor(args.jobs) as pool:
    for asked, wrong, texts in pool.map(batch, [numbers[i:i + size] for i in range(0, args.count, size)]):
        total += asked
        failures += [(key, value, got, texts[int(key[1:].split("-")[0])]) for key, value, got in wrong]
if failures:
    programs = {key.split("-")[0] for key, *_ in failures}
    print(f"FAIL: {len(failures)} of {total} questions, in {len(programs)} of {args.count} programs, seed {args.seed}")
    for key, value, got, source in failures[:1 if args.show else 5]:
        question = next(line for line in source.splitlines() if line.startswith(f"ask({key.split('-')[1]},"))
        print(f"  {key} {question}\n    expected {value}\n    got      {got}")
        if args.show:
            print(source)
    sys.exit(1)
print(f"PASS: {total} questions about {args.count} programs agree with the well-founded model, seed {args.seed}")
