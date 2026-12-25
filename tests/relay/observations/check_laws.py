"""Random laws: do lawful? and respects? agree with the values themselves?

A Breaks verdict must show two values that are equal by one use of a law,
possibly inside a larger value, and that really look different (or whose
program results do). An Always verdict is checked on all
assignments of small values to the variables of every law.

usage: python3 -B check_laws.py [WORLDS] [SEED]
"""
import itertools
import random
import re
import sys

import check_library as lib
from normal_check import parse



def random_term(w, rng, depth, variables):
    if rng.random() < .5 or not depth:
        return ("$" + rng.choice(variables),) if rng.random() < .75 else \
            (rng.choice([c for c, n in w.cons.items() if n == 0]),)
    c = rng.choice([c for c, n in w.cons.items() if n])
    return (c,) + tuple(random_term(w, rng, depth - 1, variables) for _ in range(w.cons[c]))


def names(t):
    return {t[0]} if t[0].startswith("$") else set().union(set(), *map(names, t[1:]))


def fill(t, env):
    return env[t[0]] if t[0].startswith("$") else (t[0],) + tuple(fill(x, env) for x in t[1:])


def match(p, t, env):
    if p[0].startswith("$"):
        return env.setdefault(p[0], t) == t
    return p[0] == t[0] and len(p) == len(t) and all(match(x, y, env) for x, y in zip(p[1:], t[1:]))


def one_step(l, r, laws):
    """Do l and r differ by one law instance inside a common surrounding value?"""
    if any(match(a, l, env) and match(b, r, env) for a, b in laws for env in [{}]):
        return True
    if l[0] != r[0] or len(l) != len(r):
        return False
    differ = [(x, y) for x, y in zip(l[1:], r[1:]) if x != y]
    return len(differ) == 1 and one_step(*differ[0], laws)


def tree(x):
    return (x,) if isinstance(x, str) else (x[0],) + tuple(map(tree, x[1:]))


if __name__ == "__main__":
    worlds = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 9)
    lib.random_source = rng
    counts = {}
    for k in range(worlds):
        w = lib.World(k, rng)
        laws = [(random_term(w, rng, 2, "xy"), random_term(w, rng, 2, "xy"))
                for _ in range(rng.randrange(1, 3))]
        text = w.source().replace(f"see{k} ()))", "see%d (quote (%s))))" % (k, " ".join(
            f"((Pos (eq {lib.show(l)} {lib.show(r)})))" for l, r in laws)))
        source = f"""!(import! &self clauses (eq))
!(import! &self observed-types (is? lawful? respects?))
{text}
!(lawful? (w{k}))
!(respects? (w{k}) f{k})
"""
        lines = [x[1:-1] for x in lib.run(source, 2, 15, label=f"world {k}", incomplete=True)]
        small = [x for xs in lib.values(w.cons, 5).values() for x in xs][:40]
        for f, line in zip([None, f"f{k}"], lines):
            look = (lambda t: w.look(t)) if f is None else (lambda t: (w.look(t), w.look(w.run(f, t))))
            wrong = [(l, r) for l, r in laws for xs in itertools.product(small, repeat=len(names(l) | names(r)))
                     for env in [dict(zip(sorted(names(l) | names(r)), xs))]
                     if look(fill(l, env)) != look(fill(r, env))]
            if re.fullmatch(r"\(Always \d+\)", line):
                if wrong:
                    sys.exit(f"world {k}: WRONG {line}, {wrong[0]}")
                kind = "Always, confirmed on small values"
            elif line.startswith("(Breaks"):
                got = parse(line)
                l, r = tree(got[1]), tree(got[2])
                if not one_step(l, r, laws) or look(l) == look(r):
                    sys.exit(f"world {k}: WRONG {line}")
                if f and (tree(got[4]), tree(got[5])) != (w.run(f, l), w.run(f, r)):
                    sys.exit(f"world {k}: WRONG results in {line}")
                kind = "Breaks, a real pair of equal values that differ"
            else:
                sys.exit(f"world {k}: unexpected {line}")
            kind = ("respects? " if f else "lawful?   ") + kind
            counts[kind] = counts.get(kind, 0) + 1
        if len(lines) < 2:
            counts["not answered in time"] = counts.get("not answered in time", 0) + 2 - len(lines)
    print(f"{worlds} random worlds with random laws, no disagreement:")
    for kind, n in sorted(counts.items()):
        print(f"{n:5} {kind}")
