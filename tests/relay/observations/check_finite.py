"""Finite structures only: is every derived equation true in all small ones?

Random equations, about half of the shape F[G] = x, and a random question
about two ground terms. The reference below shares no code with the library:
it lists every algebra on at most three points and evaluates the terms.

  * a rotated equation must hold wherever its source holds, both for the steps
    the library finds and for steps with random places, most of them wrong;
  * a step whose places are read off a composite F[G] must be accepted;
  * a question refuted by the library must have no small model, and the
    receiver must accept the refutation;
  * a small model of the question must be accepted as a witness.

usage: python3 -B check_finite.py [WORLDS] [SEED]
"""
from concurrent.futures import ThreadPoolExecutor
import itertools
import random
import sys

from normal_check import parse
from runner import run

ROUNDS = 6


def show(t):
    return t if isinstance(t, str) else "(" + " ".join(map(show, t)) + ")"


def shape(rng):
    """Function symbols with their arities; one constant."""
    return rng.choice([{"f": 1, "g": 1, "c": 0}, {"f": 1, "g": 1, "h": 1, "c": 0},
                       {"m": 2, "c": 0}, {"m": 2, "f": 1, "c": 0}])


def term(rng, sig, depth, leaves):
    ops = [f for f, n in sig.items() if n]
    if not depth or rng.random() < .25:
        return rng.choice(leaves)
    f = rng.choice(ops)
    return (f, *(term(rng, sig, depth - 1, leaves) for _ in range(sig[f])))


def polynomial(rng, sig, depth, hole, others):
    """A term in which the hole occurs, below at least one operation."""
    f = rng.choice([f for f, n in sig.items() if n])
    place = rng.randrange(sig[f])
    return (f, *((hole if depth == 1 or rng.random() < .4 else
                  polynomial(rng, sig, depth - 1, hole, others)) if i == place else
                 term(rng, sig, depth - 1, others + [hole]) for i in range(sig[f])))


def put(t, x, s):
    return s if t == x else t if isinstance(t, str) else (t[0], *(put(a, x, s) for a in t[1:]))


def places(t, s, here=()):
    """The argument paths at which s stands in t."""
    if t == s:
        return [here]
    return [] if isinstance(t, str) else [p for i, a in enumerate(t[1:], 1) for p in places(a, s, (*here, i))]


def paths(t, here=()):
    return [here] + ([] if isinstance(t, str) else [p for i, a in enumerate(t[1:], 1) for p in paths(a, (*here, i))])


def equation(rng, sig):
    """An equation, with the places of G when it is a composite F[G] = x."""
    if rng.random() < .6:
        outer = polynomial(rng, sig, 2, "$z", ["$y", "c"])
        inner = polynomial(rng, sig, 2, "$x", ["$y", "c"])
        whole = put(outer, "$z", inner)
        found = places(whole, inner)
        return ((whole, "$x"), found) if rng.random() < .7 else (("$x", whole), found)
    return (term(rng, sig, 2, ["$x", "$y", "c"]), term(rng, sig, 1, ["$x", "$y", "c"])), []


def leaves(t):
    if isinstance(t, str):
        return {t} if t.startswith("$") else set()
    if t[0] == "idx":
        return {t}
    return set().union(set(), *map(leaves, t[1:]))


def value(t, model, env):
    if t in env:
        return env[t]
    f, args = (t, ()) if isinstance(t, str) else (t[0], t[1:])
    return model[f][tuple(value(a, model, env) for a in args)]


def holds(equation, model, size):
    names = sorted(leaves(equation[0]) | leaves(equation[1]))
    return all(value(equation[0], model, env) == value(equation[1], model, env)
               for xs in itertools.product(range(size), repeat=len(names))
               for env in [dict(zip(names, xs))])


def models(sig):
    """Every algebra on one and two points, and on three for unary symbols."""
    for size in (1, 2, 3) if max(sig.values()) == 1 else (1, 2):
        cells = {f: list(itertools.product(range(size), repeat=n)) for f, n in sig.items()}
        for tables in itertools.product(*(itertools.product(range(size), repeat=len(cells[f]))
                                          for f in sig)):
            yield size, {f: dict(zip(cells[f], t)) for f, t in zip(sig, tables)}


def body(claim):
    """The equation of a closed positive unit clause (Contextual n ...)."""
    assert claim[0] == "Contextual", claim
    x = claim[2]
    for _ in range(int(claim[1])):
        assert x[0] == "lam", claim
        x = x[1]
    (sign, (eq, l, r)), = x
    assert (sign, eq) == ("Pos", "clauses::eq"), claim
    return l, r


def witness(sig, size, model):
    order = lambda n: itertools.product(range(size), repeat=n)
    return "(Model %d (%s) ())" % (size, " ".join(
        "(%s (%s))" % (f, " ".join(str(model[f][k]) for k in order(n))) for f, n in sig.items()))


# Each of these steps breaks one condition of the rule: no place at all, x
# also outside the places, two different subterms, one place inside another.
WRONG = [({"f": 1, "c": 0}, ("$x", "$x"), []),
         ({"m": 2, "f": 1, "c": 0}, (("m", ("f", "$x"), "$x"), "$x"), [(1,)]),
         ({"m": 2, "f": 1, "c": 0}, (("m", ("f", "$x"), ("m", "$x", "c")), "$x"), [(1,), (2,)]),
         ({"f": 1, "c": 0}, (("f", ("f", "$x")), "$x"), [(1, 1), (1,)])]


class World:
    def __init__(self, rng, sig=None, law=None, wrong=None):
        self.sig = sig or shape(rng)
        made = [(law, [])] if law else [equation(rng, self.sig) for _ in range(rng.randint(1, 2))]
        self.laws = [law for law, _ in made]
        # Steps to replay: the law, its direction, the places, and whether
        # they are the places of a composite.
        self.steps = [(i, "forward" if law[1] == "$x" else "backward", found, True)
                      for i, (law, found) in enumerate(made) if found]
        if law:
            self.steps.append((0, "forward", wrong, False))
        for i, law in enumerate(self.laws):
            for _ in range(4):
                side = rng.randrange(2)
                some = paths(law[side])
                self.steps.append((i, ("forward", "backward")[side],
                                   [rng.choice(some) for _ in range(rng.choice([0, 1, 2, 2, 3]))], False))
        self.ask = tuple(term(rng, self.sig, 3, ["c"]) for _ in range(2))
        lawful = [(n, m) for n, m in models(self.sig) if all(holds(e, m, n) for e in self.laws)]
        self.apart = next(((n, m) for n, m in lawful
                           if value(self.ask[0], m, {}) != value(self.ask[1], m, {})), None)

    def source(self):
        sig = "(quote (Signature (%s) ()))" % " ".join(f"({f} {n})" for f, n in self.sig.items())
        rows = " ".join("((Pos (eq %s %s)))" % tuple(map(show, e)) for e in self.laws)
        ask = "(Neg (eq %s %s))" % tuple(map(show, self.ask))
        q = f"(observe:ask r {sig} (quote ({rows})) () SomeFinite (quote {ask}))"
        out = [f"!(let $law (scope:generalize (quote ((Pos (eq {show(l)} {show(r)}))))) (Turned (answers:values"
               f" (reify (let $clause (scope:fresh $law) (gc:rotate (Finite {sig}) 0 $clause))))))"
               for l, r in self.laws]
        out += [f"!(Turned (answers:values (reify (scope:generalize (check:read (Finite {sig}) (cl:pack (quote ({rows})))"
                f" (Rotate {i} {way} ({' '.join('(' + ' '.join(map(str, p)) + ')' for p in ps)})))))))"
                for i, way, ps, _ in self.steps]
        out.append(f"!(let $p (observe:refute {q} {ROUNDS}) (case $p (((Undetermined $q) open)"
                   f" ($found (observe:replay {q} $p 0)))))")
        if self.apart:
            out.append(f"!(observe:replay {q} (Evidence {q} (quote (Witness {witness(self.sig, *self.apart)}))) 0)")
        return out


def check(world, lines, counts):
    def seen(kind):
        counts[kind] = counts.get(kind, 0) + 1
    small = list(models(world.sig))
    where = [[(n, m) for n, m in small if holds(law, m, n)] for law in world.laws]

    def sound(i, claim, kind):
        turned = body(claim)
        bad = [m for n, m in where[i] if not holds(turned, m, n)]
        if bad:
            sys.exit(f"WRONG {kind}: {world.laws[i]} gives {turned}, false in {bad[0]}")
        seen(f"{kind} true in all small models" if any(n > 1 for n, _ in where[i]) else
             f"{kind} with one-point models only")

    found, lines = lines[:len(world.laws)], lines[len(world.laws):]
    for i, line in enumerate(found):
        for row in parse(line[1:-1])[1]:
            assert row[0] == "Line", row
            sound(i, row[2], "rotations found")
    replayed, lines = lines[:len(world.steps)], lines[len(world.steps):]
    for (i, way, ps, composite), line in zip(world.steps, replayed):
        claims = parse(line[1:-1])[1]
        for claim in claims:
            sound(i, claim, "rotations of a composite" if composite else "rotations at random places")
        if composite and not claims:
            sys.exit(f"WRONG: refused {way} {ps} for {world.laws[i]}")
        if not claims:
            seen("random places refused")
    verdict = lines[0]
    if verdict == "[(Checked (SomeFinite False))]":
        if world.apart:
            sys.exit(f"WRONG: refuted {world.ask} under {world.laws}, but {world.apart[1]}")
        seen("questions refuted, no small model")
    elif verdict == "[open]":
        seen("questions left open, a small model exists" if world.apart else
             "questions left open, no small model")
    else:
        sys.exit(f"unexpected {verdict}")
    if world.apart and lines[-1] != "[(Checked (SomeFinite True))]":
        sys.exit(f"WRONG: a model was refused: {lines[-1]}")


def ask(world):
    text = world.source()
    return run("""!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)
!(import! &self observe)
""" + "\n".join(text) + "\n", len(text), 120, label=repr(world.laws))


if __name__ == "__main__":
    worlds = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    asked, counts = [World(rng, *step) for step in WRONG] + [World(rng) for _ in range(worlds)], {}
    with ThreadPoolExecutor(4) as pool:
        for world, lines in zip(asked, pool.map(ask, asked)):
            check(world, lines, counts)
    print(f"{worlds} random sets of equations, no disagreement:")
    for kind, n in sorted(counts.items(), key=lambda x: -x[1]):
        print(f"{n:5} {kind}")
