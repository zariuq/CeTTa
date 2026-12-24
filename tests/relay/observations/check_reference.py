"""An algebraic reference for the three seeded campaigns.

Use --csv for one row per question. A positive final column means a
counterexample size (seeds 7, 8), or a law violation (seed 9). The states
column is -1 only for an explicit bounded witness after a capped closure.
Never read the proposed Relay table or use its result to choose a branch.
"""
from functools import lru_cache
from itertools import product
import argparse
import random

import check_library as lib
import check_laws as laws
from check_evidence import Single
from runner import exact


def depth(t):
    return int(t[0] == "Before") + max(
        (depth(child) for child in t[1:] if isinstance(child, tuple)), default=0)


class Algebra:
    def __init__(self, world):
        self.w = world
        self.slot = {g: i + 1 for i, g in enumerate(world.progs)}
        self.used = {1: set(world.progs)}

    def base(self, d, x):
        for _ in range(d):
            x = x[0]
        return x

    def restrict(self, d, *types):
        """Close the programs needed at each depth under calls to helpers."""
        self.used = {i: set() for i in range(1, d + 1)}

        def code(level, f):
            if f in self.used[level]:
                return
            self.used[level].add(f)

            def visit(b):
                if b[0] == "call":
                    code(level, b[1])
                elif b[0] == "test":
                    visit(b[3])
                    visit(b[4])
                elif b[0] == "make":
                    for kid in b[2]:
                        visit(kid)
            for b in self.w.progs[f].values():
                visit(b)

        def walk(t, level):
            if t[0] == "Before":
                code(level, t[1])
                walk(t[2], level - 1)
            else:
                for a in t[1:]:
                    if isinstance(a, tuple):
                        walk(a, level)

        for t in types:
            walk(t, d)
        self.transition.cache_clear()
        return tuple(tuple(sorted(v)) for v in self.used.values())

    def program(self, d, b, kids):
        kind = b[0]
        if kind == "part":
            return kids[b[1]][0]
        if kind == "call":
            return kids[b[2]][self.slot[b[1]]]
        if kind == "test":
            ok = self.base(d, kids[b[2]]) in self.w.tests[b[1]]
            return self.program(d, b[3] if ok else b[4], kids)
        if kind != "make":
            raise ValueError(b)
        return self.transition(d-1, b[1], tuple(self.program(d, v, kids) for v in b[2]))

    @lru_cache(maxsize=16384)
    def transition(self, d, c, kids):
        if not d:
            return self.w.see[c, kids]
        # Retain the previous observation of the original input and of
        # each program result. Nested Before consumes successive levels.
        original = self.transition(d-1, c, tuple(x[0] for x in kids))
        return (original, *(self.program(d, body[c], kids) if g in self.used[d] else None
                            for g, body in self.w.progs.items()))

    def close(self, d, cap=1024):
        """Relax all constructor arcs to the least cost of a derivation."""
        dist, term = {}, {}
        changed = True
        while changed:
            prev, changed = list(dist), False
            for c, n in self.w.cons.items():
                for xs in product(prev, repeat=n):
                    y = self.transition(d, c, xs)
                    k = 1 + sum(dist[x] for x in xs)
                    if y not in dist or k < dist[y]:
                        changed = True
                        dist[y] = k
                        term[y] = (c, *(term[x] for x in xs))
                        if len(dist) > cap:
                            return None
        return dist, term

    def member(self, d, t, x):
        match t:
            case ("Test", a):
                return self.base(d, x) in self.w.tests[a]
            case ("Before", f, b):
                return self.member(d-1, b, x[self.slot[f]])
            case ("Not", b):
                return not self.member(d, b, x)
            case ("And", s, b):
                return self.member(d, s, x) and self.member(d, b, x)
            case ("Or", s, b):
                return self.member(d, s, x) or self.member(d, b, x)
            case _:
                raise ValueError(t)

    def test(self, signature, d, s, t):
        dist, term = signature
        bad = [x for x in dist if self.member(d, s, x) and not self.member(d, t, x)]
        if not bad:
            return 0
        y = min(bad, key=dist.__getitem__)
        if not self.w.member(s, term[y]) or self.w.member(t, term[y]):
            raise ValueError(term[y])
        return dist[y]

    def word(self, t, env):
        if t[0].startswith("$"):
            return env[t[0]]
        return self.transition(1, t[0], tuple(self.word(a, env) for a in t[1:]))

    def fails(self, signature, equations, name):
        dist, _ = signature

        def see(x):
            return (x[0], x[self.slot[name]]) if name else x[0]

        @lru_cache(maxsize=None)
        def distinguish(x, y):
            # Compare at every surrounding context, not only the root.
            todo, seen = [(x, y)], set()
            while todo:
                u, v = todo.pop()
                if u == v or (u, v) in seen:
                    continue
                seen.add((u, v))
                if see(u) != see(v):
                    return True
                for c, n in self.w.cons.items():
                    for i in range(n):
                        for rest in product(dist, repeat=n-1):
                            def wrap(w):
                                return self.transition(1, c, rest[:i] + (w,) + rest[i:])
                            todo.append((wrap(u), wrap(v)))
            return False

        for left, right in equations:
            vs = sorted(laws.names(left) | laws.names(right))
            for xs in product(dist, repeat=len(vs)):
                env = dict(zip(vs, xs))
                if distinguish(self.word(left, env), self.word(right, env)):
                    return True
        return False


def explicit(w, j, s, t, replay):
    """A cap only permits falling back to positive evidence of failure."""
    for size, xs in lib.values(w.cons, 12).items():
        bad = next((x for x in xs if w.member(s, x) and not w.member(t, x)), None)
        if bad:
            if replay:
                src = f"""!(import! &self relay_observed_types)
{w.source()}
!(is? (w{w.k}) {lib.show(bad)} {lib.type_text(s)})
!(is? (w{w.k}) {lib.show(bad)} {lib.type_text(t)})
"""
                exact(f"world {w.k}, case {j}, witness size {size}", src, ["[True]", "[False]"])
            return size
    raise ValueError(f"unresolved: world {w.k}, case {j}")


def generate(seed, count, replay):
    rng = lib.random_source = random.Random(seed)
    for k in range(count):
        w = (Single if seed == 8 else lib.World)(k, rng)
        a = Algebra(w)
        a.transition.cache_clear()
        if seed == 9:
            equations = [(laws.random_term(w, rng, 2, "xy"), laws.random_term(w, rng, 2, "xy"))
                         for _ in range(rng.randrange(1, 3))]
            sig = a.close(1)
            if not sig:
                raise ValueError(f"unresolved laws: world {k}")
            for i, f in enumerate((None, f"f{k}")):
                yield seed, k, i, 1, len(sig[0]), int(a.fails(sig, equations, f))
            continue
        cache = {}
        for j in range(3 if seed == 8 else 4):
            s, t = w.random_type(2, seed == 7), w.random_type(2, seed == 7)
            if seed == 8:
                f = f"f{k}" if rng.random() < .75 else None
            else:
                f = rng.choice([*w.progs, None])
            goal = ("Before", f, t) if f else t
            d = max(depth(s), depth(goal))
            key = a.restrict(d, s, goal)
            if key not in cache:
                cache[key] = a.close(d)
            sig = cache[key]
            if sig:
                yield seed, k, j, d, len(sig[0]), a.test(sig, d, s, goal)
            else:
                yield seed, k, j, d, -1, explicit(w, j, s, goal, replay)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--csv", action="store_true", help="print the ledger without invoking Relay")
    args = cli.parse_args()
    if args.csv:
        print("seed,world,index,depth,states,least_size_or_breaks")
    for seed, count in [(7, 100), (9, 80), (8, 150)]:
        rows = list(generate(seed, count, not args.csv))
        if args.csv:
            for row in rows:
                print(",".join(map(str, row)))
        else:
            print(f"seed {seed}: {len(rows)} reference questions, "
                  f"{sum(bool(row[-1]) for row in rows)} counterexamples")
