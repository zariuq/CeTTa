"""Memories with gaps, compared with a second completion.

For random rules and situations the reference below computes the reduced
rewrite system for the same ordering. That system is unique, so the library
must give exactly the same equations, states and gaps. The reference shares
no code with it.

  * a closed memory adds choices and keeps the states apart; a gap called
    forced merges two states whatever it is given;
  * a memory without gaps must satisfy the rules when they are evaluated;
  * as a program, a memory answers every closed call once, with the normal
    form of the reference, also where several laws fit;
  * the least number of gaps is never above the number of a memory at hand,
    and it is 0 when some algebra on at most three points keeps the states
    apart;
  * "impossible" must agree with every algebra on at most three points;
  * an altered memory is refused, or it is right about what it says.

usage: python3 -B check_gaps.py [WORLDS] [SEED]
"""
from concurrent.futures import ThreadPoolExecutor
import itertools
import random
import sys

from check_finite import equation, holds, leaves, show, term, value
from normal_check import parse
from runner import run

ROUNDS, FEW = 16, 5  # FEW when the reference does not finish either
MANY, LARGE = 12, 10  # gaps of a memory, symbols of a rule
READS = 6


# ------------------------------------------------- completion, once more
def variable(t):
    return isinstance(t, str) and t.startswith("$")


def size(t):
    return 1 if isinstance(t, str) else 1 + sum(map(size, t[1:]))


def count(x, t):
    return int(t == x) if isinstance(t, str) else sum(count(x, a) for a in t[1:])


def greater(s, t, rank):
    if variable(s) or any(count(x, s) < count(x, t) for x in leaves(t)):
        return False
    if size(s) != size(t):
        return size(s) > size(t)
    if variable(t):
        return False
    f, g = (u if isinstance(u, str) else u[0] for u in (s, t))
    if f != g:
        return rank[f] < rank[g]
    first = next(((a, b) for a, b in zip(s[1:], t[1:]) if a != b), None) if not isinstance(s, str) else None
    return first is not None and greater(*first, rank)


def match(pattern, t, env):
    if variable(pattern):
        return env.setdefault(pattern, t) == t
    if isinstance(pattern, str) or isinstance(t, str):
        return pattern == t
    return pattern[0] == t[0] and len(pattern) == len(t) and all(
        match(p, a, env) for p, a in zip(pattern[1:], t[1:]))


def fill(t, env):
    if isinstance(t, str):
        return env.get(t, t)
    return (t[0], *(fill(a, env) for a in t[1:]))


def normal(t, rules):
    if not isinstance(t, str):
        t = (t[0], *(normal(a, rules) for a in t[1:]))
    for l, r in rules:
        env = {}
        if match(l, t, env):
            return normal(fill(r, env), rules)
    return t


def unify(s, t, env):
    def look(u):
        while u in env:
            u = env[u]
        return u

    def inside(x, u):
        u = look(u)
        return u == x if isinstance(u, str) else any(inside(x, a) for a in u[1:])
    s, t = look(s), look(t)
    if s == t:
        return True
    if variable(s) or variable(t):
        x, u = (s, t) if variable(s) else (t, s)
        if inside(x, u):
            return False
        env[x] = u
        return True
    if isinstance(s, str) or isinstance(t, str) or s[0] != t[0] or len(s) != len(t):
        return False
    return all(unify(a, b, env) for a, b in zip(s[1:], t[1:]))


def solved(t, env):
    while t in env:
        t = env[t]
    return t if isinstance(t, str) else (t[0], *(solved(a, env) for a in t[1:]))


def rename(rule, mark):
    names = leaves(rule[0]) | leaves(rule[1])
    return tuple(fill(t, {x: x + mark for x in names}) for t in rule)


def tidy(rule):
    """Variables numbered in the order in which they occur."""
    seen = {}

    def go(t):
        if variable(t):
            return seen.setdefault(t, "$%d" % len(seen))
        return t if isinstance(t, str) else (t[0], *map(go, t[1:]))
    return tuple(go(t) for t in rule)


def meets(first, second):
    """Both results where the first rule applies inside the second's left side."""
    (l, r), (s, t) = rename(first, "'"), rename(second, '"')

    def go(u, wrap):
        if variable(u):
            return
        env = {}
        if unify(l, u, env):
            yield solved(wrap(r), env), solved(t, env)
        if not isinstance(u, str):
            for i, a in enumerate(u[1:], 1):
                yield from go(a, lambda x, i=i, u=u, wrap=wrap: wrap(u[:i] + (x,) + u[i + 1:]))
    return list(go(s, lambda x: x))


def complete(equations, order, limit=150):
    """The reduced system, or None when it does not finish."""
    rank = {f: i for i, f in enumerate(order)}
    rules, todo = [], [tidy(e) for e in equations]
    while todo:
        if not limit:
            return None
        limit -= 1
        todo.sort(key=lambda e: size(e[0]) + size(e[1]))
        l, r = (normal(t, rules) for t in todo.pop(0))
        if l == r:
            continue
        if not greater(l, r, rank):
            l, r = r, l
            if not greater(l, r, rank):
                return None
        new = tidy((l, r))
        kept = []
        for s, t in rules:
            if normal(s, [new]) != s:
                todo.append((s, t))
            else:
                kept.append((s, normal(t, rules + [new])))
        rules = kept + [new]
        for rule in rules:
            todo += [tidy(e) for e in meets(new, rule) + meets(rule, new)]
        if len(todo) > 400:
            return None
    return sorted((tidy(rule) for rule in rules), key=repr)


# ------------------------------------------------------- the same theory
def operations(terms):
    """Each operation with its arity, in the order of first occurrence."""
    found = {}

    def go(t):
        if not variable(t):
            found.setdefault(t if isinstance(t, str) else t[0], 0 if isinstance(t, str) else len(t) - 1)
            for a in () if isinstance(t, str) else t[1:]:
                go(a)
    for t in terms:
        go(t)
    return found


class Theory:
    """What the rules, the definitions of the names and the choices say."""

    def __init__(self, rules, defined, chosen=(), extra=()):
        self.names = [n for _, n in defined]
        every = [*rules, *defined, *chosen, *extra]
        ops = operations(t for e in every for t in e)
        self.ops = {f: n for f, n in ops.items() if f not in self.names}
        self.system = complete(every, [*self.ops, *self.names])
        if self.system is not None:
            self.states = [n for n in self.names if normal(n, self.system) == n]
            calls = [(f, *xs) if n else f for f, n in self.ops.items()
                     for xs in itertools.product(self.states, repeat=n)]
            self.gaps = [c for c in calls if normal(c, self.system) not in self.states]

    def table(self):
        """A memory without gaps as an algebra on numbers."""
        at = {n: i for i, n in enumerate(self.states)}
        return len(at), {f: {xs: at[normal((f, *(self.states[i] for i in xs)) if n else f, self.system)]
                             for xs in itertools.product(range(len(at)), repeat=n)}
                         for f, n in self.ops.items()}


def place(t, defined):
    """Name a term, its parts first."""
    if not isinstance(t, str):
        t = (t[0], *(place(a, defined) for a in t[1:]))
    if t not in defined:
        defined[t] = f"s{len(defined)}"
    return defined[t]


def data(t):
    """A printed term: constants of a program are written (c)."""
    return t if isinstance(t, str) else data(t[0]) if len(t) == 1 else (t[0], *map(data, t[1:]))


def pairs(rows):
    return [(data(l), data(r)) for _, l, r in rows]


def called(t):
    """A constant as a call, as in a program."""
    if variable(t):
        return t
    return f"({t})" if isinstance(t, str) else "(" + " ".join([t[0], *map(called, t[1:])]) + ")"


SHAPES = [{"a": 1, "b": 1, "c": 0}, {"a": 1, "b": 1, "c": 0, "d": 0},
          {"f": 1, "g": 1, "a": 1, "b": 1, "c": 0}, {"m": 2, "c": 0, "d": 0}, {"m": 2, "a": 1, "c": 0}]
UNDO = (("a", ("b", "$x")), "$x")
KNOWN = [  # rules, situations, and the least number of gaps
    ([UNDO, (("a", "c"), "c")], [("b", ("b", "c"))], 1),
    ([UNDO, (("a", "c"), "c"), (("a", "d"), "d")], [("b", ("b", "c")), ("b", "d")], 2),
    ([UNDO, (("b", ("a", "$x")), "$x")], [("b", ("b", "c"))], 0),
    ([(("g", ("f", "$x")), "$x"), (("a", ("b", ("f", "$x"))), ("f", "$x"))], [("b", ("a", "c"))], None),
    # Pairs with both components: three states give nine pairs, at most three
    # of them are states.
    ([(("p", ("m", "$x", "$y")), "$x"), (("q", ("m", "$x", "$y")), "$y")], [("m", "c", "d")], 6),
    # Both laws fit the call (m c c), and they agree on it.
    ([(("m", "$x", "c"), "$x"), (("m", "c", "$x"), "$x")], ["c", ("m", "d", "d")], 0),
    # From the middle state, a and b lead to one place outside: two gaps.
    ([(("u", ("a", "$x")), "$x"), (("u", "c"), "c"), (("u", "d"), "c"),
      (("v", ("b", "$x")), "$x"), (("v", "c"), "c"), (("v", "d"), "c"),
      (("b", "c"), ("a", "c")), (("b", ("a", "c")), ("a", ("a", "c")))], [("a", "c"), "d"], 4),
    # Only the first component comes back, and d is never a pair.
    ([(("p", ("m", "$x", "$y")), "$x"), (("h", ("m", "$x", "$y")), "c"), (("h", "d"), "d")],
     [("m", "c", "d")], None)]


class World:
    def __init__(self, rng, known=None):
        self.least = None
        if known:
            self.rules, self.asked, self.least = known
        else:
            sig = rng.choice(SHAPES)
            consts = [f for f, n in sig.items() if not n]
            self.rules = []
            for _ in range(rng.randint(1, 3)):
                kind = rng.random()
                if kind < .3:
                    self.rules.append((term(rng, sig, 2, consts), rng.choice(consts)))
                elif kind < .5 and sig.get("b"):
                    self.rules.append(UNDO)
                else:
                    self.rules.append(equation(rng, {f: n for f, n in sig.items() if f != "d"})[0])
            self.asked = [term(rng, sig, 3, consts) for _ in range(rng.randint(1, 2))]
        sig = operations([t for e in self.rules for t in e] + self.asked)
        consts = [f for f, n in sig.items() if not n]
        self.sig = sig
        deep = (lambda: term(rng, sig, 3, consts)) if any(sig.values()) else (lambda: rng.choice(consts))
        self.reads = [deep() for _ in range(READS)]
        self.pair = (self.asked[0], rng.choice(consts)) if rng.random() < .5 else (deep(), deep())
        self.other = (deep(), deep())
        self.seed = rng.random()
        self.defined, both = {}, {}
        for terms, names in (self.asked, self.defined), (self.pair, both):
            for t in terms:
                place(t, names)
        self.defined = list(self.defined.items())
        self.free = Theory(self.rules, self.defined)
        both = Theory(self.rules, list(both.items()))
        self.rounds = FEW if self.free.system is None or both.system is None else ROUNDS
        self.many = any(t.system is not None and len(t.gaps) > MANY for t in (self.free, both)) or \
            any(size(l) + size(r) > LARGE for l, r in self.rules)

    def head(self):
        rules = " ".join(f"(= {called(l)} {called(r)})" for l, r in self.rules)
        return ["!(import! &self memory)", f"(= (rules) (quote ({rules})))"]

    def source(self):
        """Statements, and the questions with one answer each."""
        asked = " ".join(map(called, self.asked))
        s, t, u, v = map(called, self.pair + self.other)
        ask = lambda x: (f"!(case (let $h (car-atom &m) $h)"
                         f" ((memory:Memory (let $answer {x} (Got $answer))) ($none (Got &m))))")
        first = self.rounds if self.rounds == FEW else 2 * ROUNDS
        out = [f"!(bind! &m (memory:keep (rules) (quote ({asked})) s {first}))",
               f"!(bind! &k (memory:close &m {self.rounds}))"]
        for m in ("&m", "&k"):
            out += [ask(m), ask(f"(memory:equations {m})"), ask(f"(memory:states {m})"),
                    ask(f"(memory:gaps {m})"), ask(f"(memory:check (rules) {m})")]
        return out + [
            ask(f"(map-atom (quote ({' '.join(map(called, self.reads))})) $t (memory:read &m $t))"),
            f"!(bind! &e (memory:forced &m {self.rounds}))", f"!(bind! &f (memory:forced &k {self.rounds}))",
            ask("(memory:check-forced (rules) &m &e)"),
            ask("(map-atom &e $x (let $h (car-atom $x) (== $h memory:Forced)))"),
            ask("(memory:check-forced (rules) &k &f)"),
            ask("(map-atom &f $x (let $h (car-atom $x) (== $h memory:Forced)))"),
            f"!(bind! &l (memory:least &k {self.rounds}))", ask("(memory:check-least (rules) &k &l)"),
            ask("(let (memory:AtLeast $n $lines) &l $n)"),
            f"!(bind! &q (memory:apart? (rules) (quote {s}) (quote {t}) s {self.rounds}))",
            ask("(case &q (((memory:Total $m) (Total (memory:equations $m) (memory:states $m)))"
                " ((memory:Impossible $p $m) Impossible) ((memory:Same $p) Same) ($open Open)))"),
            ask(f"(memory:check-apart (rules) (quote {s}) (quote {t}) &q)"),
            ask(f"(memory:check-apart (rules) (quote {u}) (quote {v}) &q)"),
            "!(bind! &p (new-space))",
            ask("(foldl-atom (memory:program &m) loaded $so $e (let $_ (add-atom &p $e) $so))"),
            *(ask(f"(let $all (reify (in &p {called(t)})) ((count $all) (answers:values $all)))")
              for t in self.reads)]


def sample(rng):
    while True:
        world = World(rng)
        if not world.many:
            return world


def small(world):
    """The algebras on one, two and three points that obey the rules, as far
    as there are not too many tables to try."""
    found = []
    for n in (1, 2, 3):
        cells = {f: list(itertools.product(range(n), repeat=k)) for f, k in world.sig.items()}
        if n ** sum(map(len, cells.values())) > 6000:
            break
        for tables in itertools.product(*(itertools.product(range(n), repeat=len(cells[f])) for f in world.sig)):
            model = {f: dict(zip(cells[f], t)) for f, t in zip(world.sig, tables)}
            if all(holds(e, model, n) for e in world.rules):
                found.append((n, model))
    return found


def meaning(names, defined, model):
    env = {}
    for call, name in defined:
        env[name] = value(call, model, env)
    return [env[n] for n in names]


class Wrong(Exception):
    pass


def need(ok, *why):
    if not ok:
        raise Wrong(why)


def check(world, lines, seen):
    """Compare every answer; the printed memories go to the second round."""
    lines = [parse(x[1:-1])[1] for x in lines]
    kept, equations, states, gaps, verdict = lines[:5]
    if kept[0] != "memory::Memory":
        need(kept == ("memory::Undetermined", "rounds") or world.free.system is None, "no memory", kept)
        seen("no memory within the rounds, reference finishes" if world.free.system else "no memory, no reference")
        return None
    _, rules, prefix, defined, chosen, _, live = kept
    need(pairs(rules) == world.rules or [tidy(e) for e in pairs(rules)] == [tidy(e) for e in world.rules], rules)
    defined, free = [(data(l), r) for _, l, r in defined], world.free
    need(defined == world.defined, "definitions", defined, world.defined)
    if free.system is None:
        seen("memory complete, reference not")
        return None

    def same(theory, equations, states, gaps, verdict, chosen):
        got = sorted((tidy(e) for e in pairs(equations)), key=repr)
        need(got == theory.system, "equations", got, theory.system)
        need(list(states) == theory.states, "states", states, theory.states)
        need([data(g) for g in gaps] == theory.gaps, "gaps", gaps, theory.gaps)
        need(verdict == ("memory::Keeps", states, gaps, chosen), "check", verdict)
    same(free, equations, states, gaps, verdict, chosen)
    seen("memories equal to the reference")

    # Every situation has a state; other terms are read as the reference does.
    for t in world.asked:
        need(normal(t, free.system) in free.states, "situation without state", t)
    need([data(t) for t in lines[10]] == [normal(t, free.system) for t in world.reads], "read", lines[10])
    for t, got in zip(world.reads, lines[21:], strict=True):
        need(got == ("1", got[1]) and [data(v) for v in got[1]] == [normal(t, free.system)], "run", t, got)
    seen("memories run as programs")

    kept2, equations, states2, gaps2, verdict = lines[5:10]
    need(kept2[0] == "memory::Memory" and kept2[3] == kept[3], "closed", kept2)
    choices = [(data(l), r) for _, l, r in kept2[4]]
    full = Theory(world.rules, defined, choices)
    if full.system is None:
        seen("closed memory complete, reference not")
        return None
    same(full, equations, states2, gaps2, verdict, kept2[4])
    need(states2 == states, "closing merged states", states, states2)
    seen(f"gaps closed by choices" if choices else "nothing to choose")
    if not full.gaps:
        n, table = full.table()
        need(all(holds(e, table, n) for e in world.rules), "a memory without gaps breaks a rule", table)
        seen("memories without gaps satisfy the rules")

    for theory, chosen, checked, shown in ((free, [], *lines[11:13]), (full, choices, *lines[13:15])):
        need(checked == "True" and len(shown) == len(theory.gaps), "forced", checked, shown)
        for gap, ok in zip(theory.gaps, shown):
            merges = [Theory(world.rules, defined, chosen, [(gap, v)]) for v in theory.states]
            if any(m.system is not None and all(normal(s, m.system) == s for s in theory.states) for m in merges):
                need(ok == "False", "a gap called forced can be closed", gap)
                seen("gaps that can be closed")
            else:
                seen("gaps that are forced" if ok == "True" else "gaps, reason not shown")
    verified, least = lines[15], int(lines[16])
    need(verified == "True", "least", verified)
    need(least <= len(full.gaps), "more gaps demanded than there are", least, full.gaps)
    lawful = small(world)
    if any(len(set(meaning(full.states, defined, m))) == len(full.states) for n, m in lawful):
        need(least == 0, "gaps demanded though an algebra has none", least)
        seen("least number 0, an algebra without gaps exists")
    elif least:
        seen("gaps demanded, no small algebra without gaps")
    if world.least is not None:
        need(least == world.least == len(full.gaps), "known number of gaps", least, world.least)

    # Evidence is right for a question when no algebra and no other
    # calculation contradicts it; the receiver may accept nothing else.
    answer, right, wrong = lines[17:20]
    kind = answer if isinstance(answer, str) else answer[0]
    need(right == ("False" if kind == "Open" else "True"), "the receiver refuses", kind)
    if kind == "Total":
        total = Theory.__new__(Theory)
        total.system, total.states = [tidy(e) for e in pairs(answer[1])], list(answer[2])
        total.ops = operations([t for e in world.rules for t in e] + list(world.pair))
        n, table = total.table()
        need(all(holds(e, table, n) for e in world.rules), "not a model", table)
    for told, (s, t) in ((right, world.pair), (wrong, world.other)):
        if told == "False":
            continue
        apart = [m for n, m in lawful if value(s, m, {}) != value(t, m, {})]
        both = Theory(world.rules + [(s, s), (t, t)], []).system
        equal = both and normal(s, both) == normal(t, both)
        known = kind == "Total" and set(operations((s, t))) <= set(total.ops)
        need({"Same": equal is not False and not apart, "Impossible": not apart,
              "Total": known and value(s, table, {}) != value(t, table, {})}[kind],
             "wrong evidence accepted", kind, (s, t), apart[:1])
        if kind == "Impossible" and told is right and equal:
            seen("question: Impossible, and in fact the same")
    apart = kind == "Open" and any(value(world.pair[0], m, {}) != value(world.pair[1], m, {}) for n, m in lawful)
    seen("question: " + kind + (" (a small algebra separates)" if apart else ""))
    return kept, kept2


# ------------------------------------------------------- altered memories
def alter(rng, memory):
    """One change somewhere in the definitions, choices, lines or addresses."""
    m = [list(x) if isinstance(x, tuple) else x for x in memory]
    names = [d[2] for d in memory[3]]
    numbers = [str(i) for i in range(6)]
    place = rng.choice([i for i in (3, 4, 5, 6) if memory[i]])
    kind, i = rng.choice(["drop", "twice", "swap", "change", "change"]), rng.randrange(len(memory[place]))
    if kind == "drop":
        del m[place][i]
    elif kind == "twice":
        m[place].insert(rng.randrange(len(m[place]) + 1), m[place][i])
    elif kind == "swap":
        j = rng.randrange(len(memory[place]))
        m[place][i], m[place][j] = m[place][j], m[place][i]
    else:
        def go(x):
            if isinstance(x, str):
                return rng.choice([y for y in (numbers if x.isdigit() else names + ["c", "a", "b"]) if y != x])
            j = rng.randrange(1, len(x)) if len(x) > 1 else 0
            return x[:j] + (go(x[j]),) + x[j + 1:]
        m[place][i] = go(m[place][i])
    return tuple(tuple(x) if isinstance(x, list) else x for x in m)


def scoped(t, depth=0):
    """The evaluator itself refuses an index without its binder."""
    if isinstance(t, str) or not t:
        return True
    if t[0] == "idx" and len(t) == 2:
        return t[1].isdigit() and int(t[1]) < depth
    return all(scoped(a, depth + (t[0] == "lam")) for a in t)


def altered(world, memories):
    rng = random.Random(world.seed)
    changed = [alter(rng, rng.choice(memories)) for _ in range(12)]
    changed = [m for m in changed if m not in memories and scoped(m)]
    lines = run("\n".join(world.head() + [f"!(memory:check (rules) (quote {show(m)}))" for m in changed]) + "\n",
                len(changed), 120, label="altered memories")
    return changed, lines


def check_altered(world, changed, lines, seen):
    for m, line in zip(changed, lines):
        got = parse(line[1:-1])
        if got[0] == "memory::Rejected":
            seen("altered memories refused")
            continue
        need(got[0] == "memory::Keeps", got)
        theory = Theory(world.rules, pairs(m[3]), pairs(m[4]))
        need(theory.system is None or
             (list(got[1]) == theory.states and [data(g) for g in got[2]] == theory.gaps), "accepted", m, got)
        seen("altered memories accepted, and right")


# The same equations with some of them passed off as definitions or choices.
# Every derivation and every law is right, so only the form can be wrong.
FORGED = [  # rules, definitions, choices, and the verdict
    ("", "(= c s0) (= (b s0) s1)", "", "(memory::Keeps (s0 s1) ((a s0) (b s1)) ())"),
    ("", "(= c s0) (= (b s0) s1)", "(= (a s0) s1)", "(memory::Keeps (s0 s1) ((b s1)) ((= (a s0) s1)))"),
    ("(= (a d) d)", "(= c d)", "", "(memory::Rejected definitions)"),
    ("", "(= c s0) (= (b s0) s0)", "", "(memory::Rejected definitions)"),
    ("", "(= (b c) s0)", "", "(memory::Rejected definitions)"),
    ("(= (a d) d)", "(= c s0)", "(= (b s0) d)", "(memory::Rejected choices)"),
    ("", "(= c s0)", "(= (b (b s0)) s0)", "(memory::Rejected choices)")]


def check_forged():
    lines = run("""!(import! &self memory)
(= (forge $rules $defined $chosen $all)
   (let (memory:Memory $same $s $none $no $lines $live) (memory:keep $all () s 20)
     (memory:check $rules (memory:Memory $rules $s $defined $chosen $lines $live))))
""" + "\n".join(f"!(forge (quote ((= (a (b $x)) $x) {r})) (quote ({d})) (quote ({c})) (quote ((= (a (b $x)) $x) {r} {d} {c})))"
                for r, d, c, _ in FORGED) + "\n", len(FORGED), 60, label="forged memories")
    for (*parts, verdict), line in zip(FORGED, lines):
        if line != f"[{verdict}]":
            sys.exit(f"WRONG for {parts}:\n  {line} for {verdict}")


def ask(world):
    text = world.source()
    lines = run("\n".join(world.head() + text) + "\n", 21 + READS, 120, label=repr(world.rules))
    counts = {}

    def seen(kind):
        counts[kind] = counts.get(kind, 0) + 1
    try:
        memories = check(world, lines, seen)
        if memories:
            check_altered(world, *altered(world, memories), seen)
    except Wrong as e:
        return counts, f"WRONG for {world.rules} and {world.asked}, {world.pair}:\n  {e.args[0]}"
    return counts, None


if __name__ == "__main__":
    check_forged()
    worlds = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    asked, total = [World(rng, known) for known in KNOWN] + [sample(rng) for _ in range(worlds)], {}
    with ThreadPoolExecutor(3) as pool:
        for counts, wrong in pool.map(ask, asked):
            if wrong:
                sys.exit(wrong)
            for kind, n in counts.items():
                total[kind] = total.get(kind, 0) + n
    print(f"{worlds} random sets of rules, no disagreement:")
    for kind, n in sorted(total.items(), key=lambda x: -x[1]):
        print(f"{n:5} {kind}")
