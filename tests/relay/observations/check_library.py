"""Compare relay_observed_types.metta with an independent reference on random worlds.

Each world has random constructors, a random finite observer, random programs
(with calls, copied parts and type tests) and random types. The reference
below shares no code with the library: it enumerates every value up to a size
bound and runs the observer and the programs on the values themselves.

usage: python3 -B check_library.py [WORLDS] [SEED]
"""
import itertools
import random
import re
import sys

from runner import run


class World:
    def __init__(self, k, rng):
        self.k, r = k, rng
        self.states = [f"q{i}" for i in range(r.randint(2, 4))]
        self.cons = {f"c{k}{i}": 0 for i in range(r.randint(1, 2))}
        self.cons.update({f"u{k}{i}": 1 for i in range(r.randint(0, 1))})
        self.cons.update({f"b{k}{i}": 2 for i in range(r.randint(1, 1))})
        self.see = {(c, a): r.choice(self.states) for c, n in self.cons.items()
                    for a in itertools.product(self.states, repeat=n)}
        self.tests = {f"T{k}{i}": {q for q in self.states if r.random() < .5} for i in range(2)}
        self.progs = {}
        names = [f"f{k}", f"g{k}"]
        for f in names:
            self.progs[f] = {c: self.body(n, names, 2) for c, n in self.cons.items()}

    def body(self, n, names, depth):
        r = random_source
        pick = r.random()
        if n and pick < .30:
            return ("part", r.randrange(n))
        if n and pick < .65:
            return ("call", r.choice(names), r.randrange(n))
        if n and pick < .75 and depth:
            return ("test", r.choice(list(self.tests)), r.randrange(n),
                    self.body(n, names, depth - 1), self.body(n, names, depth - 1))
        c = r.choice([c for c, m in self.cons.items() if m == 0 or depth])
        return ("make", c, [self.body(n, names, depth - 1) for _ in range(self.cons[c])])

    # ---- reference semantics on values (nested tuples)
    def look(self, t):
        return self.see[t[0], tuple(self.look(x) for x in t[1:])]

    def run(self, f, t):
        return self.do(self.progs[f][t[0]], t[1:])

    def do(self, b, parts):
        if b[0] == "part":
            return parts[b[1]]
        if b[0] == "call":
            return self.run(b[1], parts[b[2]])
        if b[0] == "test":
            return self.do(b[3] if self.look(parts[b[2]]) in self.tests[b[1]] else b[4], parts)
        return (b[1],) + tuple(self.do(x, parts) for x in b[2])

    def member(self, ty, t):
        if ty[0] == "Test":
            return self.look(t) in self.tests[ty[1]]
        if ty[0] == "And":
            return self.member(ty[1], t) and self.member(ty[2], t)
        if ty[0] == "Or":
            return self.member(ty[1], t) or self.member(ty[2], t)
        if ty[0] == "Not":
            return not self.member(ty[1], t)
        if ty[0] == "Before":
            return self.member(ty[2], self.run(ty[1], t))
        return ty[0] == "Any"

    def random_type(self, depth, before):
        r = random_source
        pick = r.random()
        if depth == 0 or pick < .35:
            return ("Test", r.choice(list(self.tests)))
        if pick < .55:
            return ("And", self.random_type(depth - 1, before), self.random_type(depth - 1, before))
        if pick < .7:
            return ("Or", self.random_type(depth - 1, before), self.random_type(depth - 1, before))
        if pick < .85 or not before:
            return ("Not", self.random_type(depth - 1, before))
        return ("Before", r.choice(list(self.progs)), self.random_type(depth - 1, True))

    # ---- the same world as Relay text
    def source(self):
        out = []
        for (c, a), q in self.see.items():
            out.append(f"(= (see{self.k} {node(c, a)}) {q})")
        for name, qs in self.tests.items():
            for q in self.states:
                out.append(f"(= ({name} {q}) {q in qs})")
        for f, clauses in self.progs.items():
            for c, b in clauses.items():
                xs = [f"$x{i}" for i in range(self.cons[c])]
                out.append(f"(= ({f} {node(c, xs)}) {self.text(b)})")
        fs = " ".join(f"({c} {n})" for c, n in self.cons.items())
        ts = " ".join(f"({t} 1)" for t in self.tests)
        out.append(f"(= (w{self.k}) (World (quote (Signature ({fs}) ({ts}))) see{self.k} ()))")
        return "\n".join(out)

    def text(self, b):
        if b[0] == "part":
            return f"$x{b[1]}"
        if b[0] == "call":
            return f"({b[1]} $x{b[2]})"
        if b[0] == "test":
            return f"(if (is? (w{self.k}) $x{b[2]} {b[1]}) {self.text(b[3])} {self.text(b[4])})"
        return node(b[1], [self.text(x) for x in b[2]])


def node(c, kids):
    return f"({c} {' '.join(kids)})" if kids else c


def show(t):
    return node(t[0], [show(x) for x in t[1:]])


def type_text(ty):
    if ty[0] == "Test":
        return ty[1]
    if ty[0] == "Before":
        return f"(Before {ty[1]} {type_text(ty[2])})"
    return node(ty[0], [type_text(x) for x in ty[1:]])


def values(cons, size):
    """All values of exactly this size, smaller ones already listed."""
    out = {}
    for n in range(1, size + 1):
        out[n] = [(c,) for c, k in cons.items() if k == 0] if n == 1 else []
        for c, k in cons.items():
            if k == 1 and n > 1:
                out[n] += [(c, x) for x in out[n - 1]]
            if k == 2:
                for i in range(1, n - 1):
                    out[n] += [(c, x, y) for x in out[i] for y in out[n - 1 - i]]
    return out


def verdict_ok(line, w, f, s, t):
    """Compare one printed answer with the values themselves."""
    goal = ("Before", f, t) if f else t
    bound = 9 if len(w.cons) < 4 else 7
    smallest = None
    for n, xs in values(w.cons, bound).items():
        bad = [x for x in xs if w.member(s, x) and not w.member(goal, x)]
        if bad:
            smallest = bad
            break
    if re.fullmatch(r"\[\(TooMany \d+\)\]", line):
        return "too many rows"
    if re.fullmatch(r"\[\(Always \d+\)\]", line):
        if smallest:
            sys.exit(f"WRONG Always: {type_text(s)} {type_text(goal)} fails at {show(smallest[0])}")
        return "Always, confirmed on all values up to the bound"
    body = re.match(r"\[\(Except (.*)\)\]$", line).group(1)
    if smallest is None:
        from normal_check import parse
        from check_laws import tree
        x = tree(parse(body.split(" gives ")[0]))
        if not w.member(s, x) or w.member(goal, x) or (f and body.split(" gives ")[1] != show(w.run(f, x))):
            sys.exit(f"WRONG large witness: {line}")
        return "exception confirmed; minimality beyond bound untested"
    got = body.split(" gives ")[0]
    hits = [x for x in smallest if show(x) == got]
    if not hits:
        sys.exit(f"WRONG or not smallest: {line}, expected one of {[show(x) for x in smallest[:5]]}")
    if f and body.split(" gives ")[1] != show(w.run(f, hits[0])):
        sys.exit(f"WRONG result shown: {line}")
    return "smallest exception, confirmed"


if __name__ == "__main__":
    worlds = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    seconds = 20
    random_source = random.Random(seed)
    counts = {}
    for k in range(worlds):
        w = World(k, random_source)
        text, asked = ['!(import! &self observed-types (is? subtype? typed?))', w.source()], []
        for _ in range(4):
            s, t = w.random_type(2, True), w.random_type(2, True)
            f = random_source.choice(list(w.progs) + [None])
            head = f"typed? (w{k}) {f}" if f else f"subtype? (w{k})"
            text.append(f"!({head} {type_text(s)} {type_text(t)})")
            asked.append((f, s, t))
        lines = run("\n".join(text) + "\n", len(asked), seconds,
                    label=f"world {k}", incomplete=True)
        for line, (f, s, t) in zip(lines, asked):
            kind = verdict_ok(line, w, f, s, t)
            counts[kind] = counts.get(kind, 0) + 1
        if not lines:
            late = f"not answered within {seconds} s per world"
            counts[late] = counts.get(late, 0) + len(asked) - len(lines)
    print(f"{worlds} random worlds, seed {seed}, no disagreement:")
    for kind, n in sorted(counts.items(), key=lambda x: -x[1]):
        print(f"{n:5} {kind}")
