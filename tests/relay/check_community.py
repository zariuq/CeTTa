#!/usr/bin/env python3
"""Sources that see something, what groups can bring about, and kept proofs: judged by independent models.

Every play is played again here, and every certificate about an arena has to be accepted exactly if it is valid.  The
service that keeps proofs gets a map that can only be asked: the looks are logged by its owner, and the log is compared
with a simulation of its own.  What the service keeps is forged between two processes, and the answers have to stay right.
"""
import argparse
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_minds import grown, judge, plain, reachable, read, same, write

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_views


class Relay:
    def __init__(self, binary, **files):
        self.binary, self.asked, self.files = Path(binary).resolve(), 0, files
        self.head = "".join(f'!(import-as! &self "{Path(f).resolve()}" {m})\n' if f else f"!(import! &self {m})\n"
                            for m, f in files.items())
        self.modules = len(files)

    def ask(self, definitions, questions, timeout=100):
        program = self.head + definitions + "\n" + "\n".join("!" + question for question in questions)
        done = subprocess.run([self.binary, "--lang", "relay", "-e", program], text=True, capture_output=True, timeout=timeout)
        lines, before = done.stdout.splitlines(), self.modules + definitions.count("!(bind! ")
        if done.returncode or done.stderr or len(lines) != len(questions) + before:
            raise AssertionError((done.returncode, done.stderr[:400], lines[-2:], questions[:1]))
        self.asked += len(questions)
        return [read(line[1:-1]) for line in lines[before:]]


# Sources that see ------------------------------------------------------------------

def harmonic(n):
    return sum((Fraction(1, i) for i in range(1, n + 1)), Fraction(0))


TABLES = """
(= (look $table $key) (foldl-atom $table none $found $pair (let ($k $x) $pair (if (== $k $key) $x $found))))
(= (by $table) (fn view (look $table view)))
(= (all-orders $xs)
   (if (== $xs ()) (())
     (foldl-atom $xs () $all $x
       (let $rest (filter-atom $xs $y (not (== $y $x)))
         (union-atom $all (map-atom (all-orders $rest) $o (cons-atom $x $o)))))))
(= (cost $views $source $glance $rounds)
   (foldl-atom (all-orders $views) 0 $sum $order
     (let (Account (Views $n) $each $verdict)
          (minds:account (minds:watched (minds:holding $order) $source $glance $rounds))
       (+ $sum $n))))
"""


def pictures(rng, m, n):
    return rng.sample(list(product(("False", "True"), repeat=m)), n)


def play(order, views, label, late, rounds):
    """The same play here: the agent holds the first view that is left, the source hunts for what it has seen."""
    left, held, steps = list(views), order[0], []
    record = [held]
    for n in range(rounds):
        seen = label[record[n - late]] if n - late >= 0 else "Nothing"
        suspects = [v for v in left if label[v] == seen] if len(left) > 1 else []
        if suspects:
            left.remove(suspects[0])
            steps.append(("Tell", ("Never", tuple(enumerate(suspects[0])))))
        else:
            steps.append("Quiet")
        held = next(v for v in order if v in left)
        record.append(held)
    return tuple(steps), tuple(record)


def watched(lib, seeds):
    for seed in seeds:
        rng = random.Random(seed)
        views = pictures(rng, rng.choice([2, 3]), rng.randrange(2, 5))
        label = {v: rng.choice("abc") for v in views}
        order, late, rounds = rng.sample(views, len(views)), rng.randrange(3), rng.randrange(1, 9)
        table = write(tuple((v, label[v]) for v in views))
        glance = f"(minds:late {late} (minds:glance (by {table})))"
        fits = f"(minds:same-label (by {table}))"
        game = f"(minds:watched (minds:holding {write(tuple(order))}) (minds:hunter {write(tuple(views))} {fits}) {glance} {rounds})"
        steps, record = play(order, views, label, late, rounds)
        n = rng.randrange(rounds)
        got, why = lib.ask(TABLES, [game, f"(minds:why {game} {glance} {fits} {write(tuple(views))} {n})"])
        same(game, got, ("Play", steps, record))
        left = [v for v in views if ("Tell", ("Never", tuple(enumerate(v)))) not in steps[:n]]
        seen = label[record[n - late]] if n - late >= 0 else "Nothing"
        same((game, n), why, ("Kept", record[n]) if record[n] == record[n + 1] else
             ("Gave-up", record[n], ("Because", steps[n]), ("Shown", seen),
              ("One-of", sum(label[v] == seen for v in left)), ("If-sealed-one-of", len(left))))
    # a view that is given up although it is still lawful was not given up because of the law
    views, held = "((True True) (True False) (False True) (False False))", "(True True)"
    record = lambda law: f"(minds:why (Play ({law}) ({held} (False True))) (fn views {held}) (fn seen (fn v True)) {views} 0)"
    for law, why in (("(Tell (Never ((0 False) (1 False))))", "Nothing"), ("Quiet", "Nothing"), ("(Tell (Never ((0 True))))", ("Tell", ("Never", ((0, "True"),))))):
        answer, = lib.ask("", [record(law)])
        same((law, "why"), answer[:3], ("Gave-up", ("True", "True"), ("Because", why)))


def prices(lib):
    """The least price is the sum of the harmonic numbers of the visible classes, minus one, however late the look."""
    views = list(product(("False", "True"), repeat=2))
    for sizes in ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)):
        labels = [c for c, size in enumerate(sizes) for _ in range(size)]
        table = write(tuple(zip(views, labels)))
        hunter = f"(minds:hunter {write(tuple(views))} (minds:same-label (by {table})))"
        least = sum(map(harmonic, sizes)) - 1
        # whoever goes through one class after the other, in a hidden order within each, pays exactly that
        orders = [sum(parts, ()) for parts in product(*[[tuple(p) for p in permutations([v for v, l in zip(views, labels) if l == c])]
                                                       for c in range(len(sizes))])]
        for late in (0, 1, 2):
            glance, rounds = f"(minds:late {late} (minds:glance (by {table})))", 3 * (late + 1)
            source = f"(minds:patient {late} {hunter})"
            accounts = lib.ask(TABLES, [f"(minds:account (minds:watched (minds:holding {write(o)}) {source} {glance} {rounds}))"
                                        for o in orders])
            same((sizes, late), Fraction(sum(a[1][1] for a in accounts), len(orders)), least)
            # an order hidden as a whole pays at least that
            total, hasty = lib.ask(TABLES, [f"(cost {write(tuple(views))} {source} {glance} {rounds})",
                                            f"(cost {write(tuple(views))} {hunter} {glance} {rounds})"])
            if total < 24 * least or (len(sizes) in (1, 4) and total != 24 * least):
                raise AssertionError((sizes, late, total, least))
            # who speaks on an old look excludes views that nobody holds any more
            if hasty > total or (late and sizes == (3, 1) and hasty == total):
                raise AssertionError((sizes, late, hasty, total))


def redrawn(lib):
    """Fresh draws instead of a hidden order: all ways to draw from the sets that can be left of three views."""
    views = [("False", "False"), ("False", "True"), ("True", "False")]
    sets = [tuple(views)] + [tuple(c) for c in combinations(views, 2)] + [(v,) for v in views]
    total = Fraction(0)
    ways = list(product(*[range(len(s)) for s in sets]))
    asked = []
    for way in ways:
        table = write(tuple((s, s[i]) for s, i in zip(sets, way)))
        asked.append(f"(minds:account (minds:watched (minds:redraw {write(tuple(views))} (by {table})) "
                     f"(minds:hunter {write(tuple(views))} (minds:any-view)) (minds:sealed) 2))")
    for account in lib.ask(TABLES, asked):
        same("redraw", account[3], "Lawful")
        total += account[1][1]
    same("redraw", total / len(ways), harmonic(3) - 1)


def refilled(lib):
    """One refill: what is still possible stays where it is, and an emptied slot gets the first possible view that stands nowhere."""
    rng, cases, wanted = random.Random(5), [], []
    show = lambda view: "Free" if view is None else ("Slot", view)
    for _ in range(12):
        names = [f"v{i}" for i in range(rng.randrange(2, 7))]
        possible = [v for v in names if rng.random() < .6]
        slots = [v if rng.random() < .8 else None for v in rng.sample(names, rng.randrange(1, len(names) + 1))]
        now = [v if v in possible else None for v in slots]
        for i, view in enumerate(now):
            if view is None:
                now[i] = next((w for w in possible if w not in now), None)
        cases.append(f"(minds:refill {write(tuple(names))} (fn v (minds:member v {write(tuple(possible))})) {write(tuple(map(show, slots)))})")
        wanted.append(tuple(map(show, now)))
    for case, got, want in zip(cases, lib.ask("", cases), wanted):
        same(case, got, want)


def slotted(lib):
    """N views and n public slots: 1/2 + ... + 1/n + (N - n)/n changes on average, for every order of exclusions."""
    views = list(product(("False", "True"), repeat=3))
    for total in (3, 4, 5):
        shown = views[:total]
        for n in range(1, total + 1):
            orders = list(permutations(range(n)))
            least = sum(Fraction(1, min(k, n)) for k in range(2, total + 1))
            schedules = random.Random(total * 10 + n).sample(list(permutations(shown)), 3)
            sources = [f"(minds:at-slots {write(tuple(shown))} {n})"] + [
                f"(fn steps (fn seen (minds:excluding {write(order)} steps)))" for order in schedules]
            for i, source in enumerate(sources):
                accounts = lib.ask(TABLES + """
(= (minds:excluding $order $steps)
   (let $n (size-atom $steps) (if (< $n (- (size-atom $order) 1)) (Tell (minds:not-this (index-atom $order $n))) Quiet)))
""", [f"(minds:account (minds:watched (minds:behind {write(tuple(shown))} {n} {write(o)}) {source} (minds:sealed) {total}))"
                      for o in orders])
                for account in accounts:
                    same("slots", account[3], "Lawful")
                average = Fraction(sum(a[1][1] for a in accounts), len(orders))
                if average > least or (i == 0 and average != least):
                    raise AssertionError((total, n, source, average, least))


def standing_openly(lib, seeds):
    """Members whose places everybody knows: ceil(B/2) + ... + ceil(B/N) moves against the most crowded view."""
    for seed in seeds:
        rng = random.Random(seed)
        views, members = tuple(f"v{i}" for i in range(rng.randrange(2, 6))), rng.randrange(1, 7)
        left, places, moves, asked = list(views), None, 0, "(map-atom (range-atom 0 %d) $i Nowhere)" % members
        while True:
            now, = lib.ask("", [f"(minds:spread {write(views)} (fn v (minds:member v {write(tuple(left))})) {asked})"])
            stand = [p[1] for p in now]
            if not set(stand) <= set(left) or places and any(p != q for p, q in zip(places, stand) if p in left):
                raise AssertionError((seed, left, places, stand))
            moves += places is not None and sum(p != q for p, q in zip(places, stand))
            places, asked = stand, write(now)
            if len(left) == 1:
                break
            left.remove(max(left, key=stand.count))
        same((seed, len(views), members), moves, sum(-(-members // k) for k in range(2, len(views) + 1)))


# Arenas ------------------------------------------------------------------------------

class Arena:
    def __init__(self, rng):
        self.people = tuple(f"p{i}" for i in range(rng.choice([1, 2, 2, 3])))
        self.states = tuple(f"s{i}" for i in range(rng.randrange(2, 6)))
        self.acts = {(p, s): tuple(rng.sample(("x", "y"), rng.choice([1, 2, 2]))) for p in self.people for s in self.states}
        self.next = {(s, a): rng.choice(self.states) for s in self.states for a in self.joint(s)}
        if rng.random() < 0.15:
            # where somebody has no act nothing comes about
            self.acts[rng.choice(self.people), rng.choice(self.states)] = ()

    def joint(self, s):
        return list(product(*[self.acts[p, s] for p in self.people]))

    def outcomes(self, group, s, a):
        return {self.next[s, b] for b in self.joint(s)
                if all(x == y for p, x, y in zip(self.people, a, b) if p in group)}

    def can(self, group, region):
        return {s for s in self.states if any(self.outcomes(group, s, a) <= region for a in self.joint(s))}

    def forces(self, group, goal):
        region = set(goal)
        while not self.can(group, region) <= region:
            region |= self.can(group, region)
        return region

    def again(self, group, goal):
        region = set(self.states)
        while True:
            smaller = self.forces(group, goal & self.can(group, region))
            if smaller >= region:
                return region
            region &= smaller

    def text(self):
        acts = write(tuple(((p, s), a) for (p, s), a in self.acts.items()))
        step = write(tuple(self.next.items()))
        return (f"(Arena {write(self.people)} {write(self.states)} (fn p (fn s (look {acts} (p s)))) "
                f"(fn s (fn a (look {step} (s a)))))")


def forged(rng, arena, report):
    kind, *body = report
    if body:
        i = rng.randrange(len(body))
        yield (kind, *body[:i], *body[i + 1:])
        yield (kind, *body, body[i])
    yield (rng.choice(["Forced", "Kept", "Again"]), *body)
    yield ("Kept", *rng.sample(arena.states, rng.randrange(1, len(arena.states) + 1)))
    entries = [e for e in body if isinstance(e, tuple) and e[0] == "At"]
    if entries:
        i = rng.randrange(len(entries))
        at, s, rank, a = entries[i]
        yield (kind, *entries[:i], (at, s, rng.randrange(3), a), *entries[i + 1:])
        yield (kind, *entries[:i], (at, s, rank, rng.choice(arena.joint(s) or [("nothing",)])), *entries[i + 1:])
        yield (kind, *entries[:i], (at, rng.choice(arena.states), rank, a), *entries[i + 1:])
        yield (kind, *entries[:i], (at, s, rank), *entries[i + 1:])


def arenas(lib, seeds):
    verdicts = {}
    for seed in seeds:
        rng = random.Random(seed)
        arena = Arena(rng)
        group = tuple(rng.sample(arena.people, rng.randrange(len(arena.people) + 1)))
        goal, start = set(rng.sample(arena.states, rng.randrange(1, len(arena.states)))), rng.choice(arena.states)
        definitions = TABLES + (f"(= (arena) {arena.text()})\n(= (goal) (fn s (look "
                                f"{write(tuple((s, str(s in goal)) for s in arena.states))} s)))\n")
        judged(lib, rng, seed, definitions, f"(arena) {write(group)} (goal) {write(start)}", arena, group, goal, start, verdicts)
    return verdicts


def judged(lib, rng, seed, definitions, head, arena, group, goal, start, verdicts):
    """What can be forced, once and again, against this arena, and which reports are believed: the own ones and forged ones."""
    once, again = lib.ask(definitions, [f"(bonds:forces {head})", f"(bonds:again {head})"])
    can, can_again = start in arena.forces(group, goal), start in arena.again(group, goal)
    same((seed, "forces"), once[0], "Forced" if can else "Kept")
    same((seed, "again"), again[0], "Again" if can_again else "Not-again")
    reports = [once, again, *forged(rng, arena, once)] + (list(forged(rng, arena, again)) if can_again else [])
    shown = lib.ask(definitions, [f"(bonds:check {head} (quote {write(r)}))" for r in reports])
    same((seed, "own report"), shown[0], "Can" if can else "Cannot")
    same((seed, "own report"), shown[1], "CanAgain" if can_again else ("Rejected", "NoReport"))
    for report, verdict in zip(reports, shown):
        kind = verdict if isinstance(verdict, str) else verdict[0]
        verdicts[kind] = verdicts.get(kind, 0) + 1
        # accepted exactly if it is valid, and then the claim is true
        if (kind != "Rejected") != valid(arena, group, goal, start, report):
            raise AssertionError((seed, report, verdict))
        if kind != "Rejected" and not {"Can": can, "Cannot": not can, "CanAgain": can_again}[kind]:
            raise AssertionError((seed, report, verdict, "is not true"))
    return once


class Dim:
    """An arena in which the members of the group do not see the state, but what it shows to all of them and to each."""

    def __init__(self, rng):
        self.arena = arena = Arena(rng)
        self.group = tuple(p for p in arena.people if rng.random() < 0.7) or arena.people[:1]
        self.shows = {s: rng.choice("abb") for s in arena.states}
        self.own = {(p, s): rng.choice("uuv") for p in arena.people for s in arena.states}
        alike = [s for s in arena.states if self.shows[s] == self.shows[rng.choice(arena.states)]] or [arena.states[0]]
        look = self.shows[alike[0]]
        alike = [s for s in arena.states if self.shows[s] == look]
        self.start = tuple(s for s in alike if rng.random() < 0.8) or tuple(alike[:1])
        # most goals can be seen when they are reached
        self.visible = rng.random() < 0.7
        shown = rng.choice("ab")
        self.goal = {s for s in arena.states if (self.shows[s] == shown if self.visible else rng.random() < 0.4)}
        if rng.random() < 0.4:
            # two states that look the same, and in each another act is right; whoever is wrong stays where that leads
            arena.states, self.visible = ("s0", "s1", "in", "lost"), True
            self.shows, self.goal, self.start = dict(zip(arena.states, "aabc")), {"in"}, ("s0", "s1")
            p, tells = self.group[0], rng.random() < 0.3
            self.own = {(q, s): rng.choice("uv") if q not in self.group else "uv"[tells and s == "s1"] for q in arena.people for s in arena.states}
            arena.acts = {(q, s): ("x", "y") if q == p or rng.random() < 0.5 else ("x",) for q in arena.people for s in ("in", "lost", "s0")}
            arena.acts.update({(q, "s1"): arena.acts[q, "s0"] for q in arena.people})
            at = arena.people.index(p)
            arena.next = {(s, a): s if s in ("in", "lost") else "in" if (a[at] == "x") == (s == "s0") else "lost" for s in arena.states for a in arena.joint(s)}
        if rng.random() < 0.25:
            # somebody has no act somewhere, and then nothing comes about there
            arena.acts[rng.choice(arena.people), rng.choice(arena.states)] = ()

    def sight(self, p, s):
        return "Sees", self.own[p, s], self.arena.acts[p, s]

    def rest(self, s):
        return list(product(*[self.arena.acts[p, s] for p in self.arena.people if p not in self.group]))

    def after(self, s, acts, others):
        """The next state if each member does what ACTS says and the others do this."""
        others = iter(others)
        return self.arena.next[s, tuple(acts[p] if p in self.group else next(others) for p in self.arena.people)]

    def sets(self):
        """The arena of all sets that are possible by then, spelled as the library spells it."""
        spelled = lambda states: ("Maybe", *(s for s in self.arena.states if s in states))
        whole = Arena.__new__(Arena)
        whole.people, whole.acts, whole.next, todo, whole.states = (*self.group, "Others"), {}, {}, [spelled(self.start)], []
        while todo:
            b = todo.pop()
            if b in whole.states:
                continue
            whole.states.append(b)
            for p in self.group:
                sights = list(dict.fromkeys(self.sight(p, s) for s in b[1:]))
                whole.acts[p, b] = [("Plan", *(("If", sight, act) for sight, act in zip(sights, acts))) for acts in product(*[sight[2] for sight in sights])]
            whole.acts["Others", b] = [("Really", s, o) for s in b[1:] for o in self.rest(s)] if all(self.rest(s) for s in b[1:]) else []
            for joint in whole.joint(b):
                does = lambda s: {p: dict((i, a) for _, i, a in plan[1:])[self.sight(p, s)] for p, plan in zip(self.group, joint)}
                _, real, others = joint[-1]
                seen = self.shows[self.after(real, does(real), others)]
                could = {t for s in b[1:] for o in self.rest(s) if self.shows[t := self.after(s, does(s), o)] == seen}
                whole.next[b, joint] = spelled(could)
                todo.append(spelled(could))
        return whole

    def by_trying(self, rounds, most=3000):
        """Whether some way to act, of all that there are, brings the goal about within so many rounds, whatever is the case and
        whatever the others do.  A way to act is a table from what has been seen together, and what one sees now, to an act."""
        asked = {}
        reachable, histories = {((self.shows[s],), s) for s in self.start}, []
        for _ in range(rounds):
            histories.append(reachable)
            for h, s in reachable:
                for p in self.group:
                    asked[p, h, self.sight(p, s)] = self.arena.acts[p, s] or (None,)
            reachable = {((*h, self.shows[t]), t) for h, s in reachable for a in self.arena.joint(s) for t in [self.arena.next[s, a]]}
        ways = 1
        for acts in asked.values():
            ways *= len(acts)
        if ways > most:
            return None

        def brings(way, h, s, left):
            if s in self.goal:
                return True
            if not left:
                return False
            does = {p: way[p, h, self.sight(p, s)] for p in self.group}
            return None not in does.values() and self.rest(s) != [] and all(brings(way, (*h, self.shows[t]), t, left - 1) for o in self.rest(s) for t in [self.after(s, does, o)])
        return any(all(brings(dict(zip(asked, acts)), (self.shows[s],), s, rounds) for s in self.start) for acts in product(*asked.values()))


def unseen(lib, seeds):
    """People who do not see everything: the arena of possible states against one made here, and what is forced in it against all
    ways to act, one by one."""
    verdicts, tried, fictitious = {}, 0, 0
    for seed in seeds:
        rng = random.Random(f"dim {seed}")
        dim = Dim(rng)
        arena, whole = dim.arena, dim.sets()
        if sum(len(whole.joint(b)) for b in whole.states) > 100:
            continue
        table = lambda pairs: write(tuple(pairs))
        definitions = TABLES + (f"(= (dim) {arena.text()})\n(= (goal) (bonds:surely (fn s (look {table((s, str(s in dim.goal)) for s in arena.states)} s))))\n"
                                f"(= (together) (fn s (look {table(dim.shows.items())} s)))\n(= (own) (fn p (fn s (look {table(dim.own.items())} (p s)))))\n"
                                f"!(bind! &arena (bonds:unseen (dim) {write(dim.group)} (together) (own) {write(dim.start)}))\n")
        same((seed, "sets"), set(lib.ask(definitions, ["(let (Arena $p $s $a $n) &arena $s)"])[0]), set(whole.states))
        start, goal = whole.states[0], {b for b in whole.states if set(b[1:]) <= dim.goal}
        report = judged(lib, rng, seed, definitions, f"&arena {write(dim.group)} (goal) {write(start)}", whole, dim.group, goal, start, verdicts)
        rank = next(e[2] for e in report[1:] if e[1] == start) if report[0] == "Forced" else None
        for rounds in range(3) if dim.visible else ():
            found = dim.by_trying(rounds)
            if found is not None:
                same((seed, "by trying", rounds), found, rank is not None and int(rank) <= rounds)
                tried += 1
        # a right act for each state, and still no guarantee
        fictitious += report[0] == "Kept" and set(dim.start) <= arena.forces(dim.group, dim.goal)
    if not tried or not fictitious or len(verdicts) < 3:
        raise AssertionError(("the arenas do not try anything", tried, fictitious, verdicts))
    # states that the group can tell apart, or that are none
    text = "(= (a) (Arena (p) (s t) (fn p (fn s (wait))) (fn s (fn a s))))\n(= (u $see $from) (bonds:unseen (a) (p) $see (fn p (fn s Nothing)) $from))\n(= (see) (fn s s))\n(= (dark) (fn s Nothing))"
    text += "\n(= (named) (bonds:unseen (Arena (Others) (s) (fn p (fn s (wait))) (fn s (fn a s))) (Others) (dark) (fn p (dark)) (s)))"
    same("refusals", lib.ask(text, ["(u (see) (s t))", "(u (dark) (s u))", "(let (Arena $p $s $a $n) (u (dark) (t s)) $s)", "(named)", "(bonds:forces (named) (Others) (fn b True) (Maybe s))",
                                    "(bonds:again (named) (Others) (fn b True) (Maybe s))", "(bonds:check (named) (Others) (fn b True) (Maybe s) (Kept (Maybe s)))"]),
         [("Refused", ("NotAlike", ("s", "t"))), ("Refused", ("NoStates", ("s", "u"))), (("Maybe", "s", "t"),), *[taken := ("Refused", ("Taken", "Others"))] * 3, ("Rejected", ("NoArena", taken))])
    # where somebody has no act nothing comes about: whoever may be there cannot be sure, also if the goal comes by itself elsewhere
    text += """
(= (stuck) (Arena (ann bo) (s1 s2 goal) (fn p (fn s (if (== p bo) (if (== s s1) () (wait)) (wait)))) (fn s (fn a goal))))
(= (there) (fn s (== s goal)))
(= (from $states $set) (car-atom (bonds:forces (bonds:unseen (stuck) (ann) (there) (fn p (dark)) $states) (ann) (bonds:surely (there)) $set)))"""
    same("nobody acts", lib.ask(text, ["(from (s1 s2) (Maybe s1 s2))", "(from (s1) (Maybe s1))", "(from (s2) (Maybe s2))"]), ["Kept", "Kept", "Forced"])
    return tried, fictitious


def related(lib, seeds):
    """Questions whose answers have to be related, whatever they are: no model is asked here.  Other names and another order of the
    states change nothing.  A wider goal, one more member, fewer possible states and sharper eyes never take anything away, and
    whoever sees the state can do what others can do with less."""
    changed = 0
    for seed in seeds:
        rng = random.Random(f"related {seed}")
        dim = Dim(rng)
        arena = dim.arena
        if len(arena.states) > 4 or len(dim.start) > 3:
            continue
        table = lambda pairs: write(tuple(pairs))
        new = {x: f"{x}-{rng.randrange(1000)}" for x in (*arena.people, *arena.states, "x", "y")}
        ways, definitions = {}, [TABLES]

        def way(name, people=arena.people, group=dim.group, goal=dim.goal, start=dim.start, shows=dim.shows, own=dim.own, to=lambda x: x, order=arena.states):
            called = {p: to(p) for p in people}
            acts = tuple(((to(p), to(s)), tuple(map(to, a))) for (p, s), a in arena.acts.items())
            step = tuple(((to(s), tuple(map(to, a))), to(t)) for (s, a), t in arena.next.items())
            i = len(ways)
            definitions.append(
                f"(= (arena{i}) (Arena {write(tuple(called.values()))} {write(tuple(map(to, order)))} (fn p (fn s (look {write(acts)} (p s)))) (fn s (fn a (look {write(step)} (s a))))))\n"
                f"(= (goal{i}) (fn s (look {table((to(s), str(s in goal)) for s in arena.states)} s)))\n"
                f"(= (together{i}) (fn s (look {table((to(s), v) for s, v in shows.items())} s)))\n(= (own{i}) (fn p (fn s (look {table(((to(p), to(s)), v) for (p, s), v in own.items())} (p s)))))\n")
            members, begin = write(tuple(map(to, group))), write(("Maybe", *(to(s) for s in order if s in start)))
            ways[name] = [f"(let $a (bonds:unseen (arena{i}) {members} (together{i}) (own{i}) {write(tuple(map(to, start)))}) (car-atom (bonds:forces $a {members} (bonds:surely (goal{i})) {begin})))",
                          *(f"(car-atom (bonds:forces (arena{i}) {members} (goal{i}) {to(s)}))" for s in start)]

        way("as it is")
        way("other names, another order", to=new.get, order=tuple(rng.sample(arena.states, len(arena.states))))
        more = [s for s in arena.states if s not in dim.goal]
        way("a wider goal", goal=dim.goal | set(rng.sample(more, rng.randrange(len(more) + 1))))
        others = [p for p in arena.people if p not in dim.group]
        way("one more member", group=dim.group + tuple(others[:1]))
        way("fewer possible states", start=dim.start[:1])
        sharp = {s: v + rng.choice("mn") for s, v in dim.shows.items()}
        seen = tuple(s for s in dim.start if sharp[s] == sharp[dim.start[0]])
        way("sharper eyes for all", shows=sharp, start=seen)
        way("sharper eyes for each", own={k: v + rng.choice("mn") for k, v in dim.own.items()})
        flat = iter(lib.ask("\n".join(definitions), [q for questions in ways.values() for q in questions]))
        said = {name: [next(flat) for _ in questions] for name, questions in ways.items()}
        base = said["as it is"]
        same((seed, "other names"), said["other names, another order"], base)
        for name in ("a wider goal", "one more member", "fewer possible states", "sharper eyes for all", "sharper eyes for each"):
            for before, after in zip(base, said[name]):
                if (before, after) == ("Forced", "Kept"):
                    raise AssertionError((seed, name, "takes something away", base, said[name]))
                changed += before != after
        if base[0] == "Forced" and set(base[1:]) != {"Forced"}:
            raise AssertionError((seed, "less sight does more", base))
    if not changed:
        raise AssertionError("nothing was ever gained")
    return changed


def doors(binary):
    """N doors, M words and K tries, in the story, against the theorem that says N <= M K."""
    story = Story(binary, "who_knows")
    cases = [(n, m, k) for n in range(1, 4) for m in range(1, 4) for k in range(1, 3) if m ** n * n ** k < 100]
    for (n, m, k), said in zip(cases, story.ask([f"(car-atom (sure {n} {m} {k} (alone)))" for n, m, k in cases])):
        same(("doors", n, m, k), said, "Forced" if n <= m * k else "Kept")
    same("nobody knows", story.ask(["(car-atom (sure 2 2 1 (blind)))", "(car-atom (sure 2 1 2 (blind)))"]), ["Kept", "Forced"])


def valid(arena, group, goal, start, report):
    kind, *body = report
    if kind == "Kept":
        region = set(body)
        return (all(s in arena.states for s in region) and start in region and not region & goal
                and all(arena.outcomes(group, s, a) & region for s in region for a in arena.joint(s)))
    if kind not in ("Forced", "Again") or any(not isinstance(e, tuple) or len(e) != 4 for e in body):
        return False
    rank = {e[1]: e[2] for e in body}
    if len(rank) != len(body) or start not in rank or any(s not in arena.states for s in rank):
        return False
    for _, s, r, a in body:
        if r == 0 and s not in goal or (r or kind == "Again") and a not in arena.joint(s):
            return False
        if r and any(t not in rank or rank[t] >= r for t in arena.outcomes(group, s, a)):
            return False
        if not r and kind == "Again" and any(t not in rank for t in arena.outcomes(group, s, a)):
            return False
    return True


def habits(lib, seeds):
    """Least groups under habits, against reachability with the group free and all others bound."""
    names = {0: "no", 1: "yes"}
    states = list(product((0, 1), repeat=3))
    for seed in seeds:
        rng = random.Random(seed)
        # a monotone habit for each person, from random sets of others whose trust is enough
        enough = [[set(rng.sample([j for j in range(3) if j != i], rng.randrange(3))) for _ in range(rng.randrange(3))]
                  for i in range(3)]
        follow = lambda i, s: int(any(all(s[j] for j in need) for need in enough[i]))

        def least(start, goal):
            for size in range(4):
                for group in combinations(range(3), size):
                    seen, todo = {start}, [start]
                    while todo:
                        s = todo.pop()
                        for t in states:
                            if t not in seen and all(t[i] == follow(i, s) for i in range(3) if i not in group):
                                seen.add(t), todo.append(t)
                    if goal in seen:
                        return size
        text = lambda s: write(tuple(names[b] for b in s))
        table = write(tuple(((i, tuple(names[b] for b in s)), names[follow(i, s)]) for i in range(3) for s in states))
        definitions = TABLES + (f"(= (circle) (Arena (0 1 2) ({' '.join(map(text, states))}) (fn p (fn s (no yes))) (fn s (fn a a))))\n"
                                f"(= (habit) (fn p (fn s (look {table} (p s)))))\n(= (how-many (Least $g $r)) (size-atom $g))\n")
        low, high = (0, 0, 0), (1, 1, 1)
        up, down = lib.ask(definitions, [
            f"(how-many (bonds:least (circle) (habit) (fn s (== s {text(goal)})) {text(start)}))"
            for start, goal in ((low, high), (high, low))])
        same((seed, enough), (up, down), (least(low, high), least(high, low)))
        if up + down > 3:
            raise AssertionError((seed, enough, up, down))
    # what the arena does not offer is no habit there: with it nothing is reached, neither alone nor with the group's help
    arena = "(Arena (ann bo) (apart together) (fn p (fn s (stay))) (fn s (fn a (if (== (index-atom a 0) come) together apart))))"
    same("no such act", lib.ask("", [f"(bonds:least {arena} (fn p (fn s come)) (fn s (== s together)) apart)",
                                     f"(let $r (bonds:forces (bonds:habitual {arena} (bo) (fn p (fn s come))) (bo) (fn s (== s together)) apart) (car-atom $r))",
                                     f"(let $r (bonds:least {arena} (fn p (fn s stay)) (fn s (== s apart)) apart) (car-atom $r))"]), ["None", "Kept", "Least"])


# Kept proofs ---------------------------------------------------------------------------

READER = """
(= (seen $log $table) (Asked (fn p (let $noted (add-atom $log (Look p)) (look $table p)))))
(= (looks $log) (size-atom (collapse (match $log (Look $p) $p))))
"""


class Service:
    """The same service over plain lists, entries newest first.  It counts every look at the map and forgets nothing
    that would not be kept there."""

    def __init__(self, start, memory, step, kept=None, last=None):
        self.start, self.memory, self.step, self.kept, self.last = start, memory, step, kept, last
        self.looks = 0

    def way(self, entries, goal):
        """From the newest entry for the goal to an older one for the place before it, and so on."""
        path = []
        for e in entries:
            if isinstance(e, tuple) and len(e) == 3 and e[0] == "At" and e[1] == (path[-1] if path else goal):
                if e[2] == e[1]:
                    return (path or [goal])[::-1]
                path = (path or [goal]) + [e[2]]
        return None

    def answer(self, table, goal, budget):
        entries = self.kept[0] if self.kept else []
        path = self.way(entries, goal)
        if path and path[0] == self.start and not any(isinstance(p, str) and p.startswith("$") for p in path):
            for a, b in zip(path, path[1:]):
                self.looks += 1
                if b not in table[a]:
                    break
            else:
                return "Reachable", self.kept
        # what the present map still explains, or the start alone
        tree, out = [], {}
        if entries and entries[-1] == ("At", self.start, self.start):
            for e in reversed(entries):
                if not (isinstance(e, tuple) and len(e) == 3 and e[0] == "At") or "$" in e[1][:1] + e[2][:1]:
                    continue
                if e[1] not in out and (e[2] in out and e[1] in out[e[2]] if out else e[1] == e[2]):
                    self.looks += 1
                    out[e[1]] = table[e[1]]
                    tree.append(e)
            queue = [e[1] for e in tree if any(b not in out for b in out[e[1]])]
        else:
            tree, queue = [("At", self.start, self.start)], [self.start]
        known = {e[1] for e in tree}
        while queue and goal not in known and budget > 0:
            place, budget = queue.pop(0), budget - 1
            if place not in out:
                self.looks += 1
            for b in table[place]:
                if b not in known:
                    known.add(b), queue.append(b), tree.append(("At", b, place))
        verdict = "Reachable" if goal in known else "Unknown" if queue else "Unreachable"
        return verdict, (tree[::-1], not queue)

    def round(self, table, event, budget):
        verdict, kind, search = None, {"Ask": "ask", "Edit": "edit"}.get(event[0], "quiet"), self.kept
        if kind == "ask":
            verdict, search = self.answer(table, event[1], budget)
            self.last = event[1]
        self.memory, part = self.step(self.memory, kind)
        if part is None:
            self.kept = self.last = None
        else:
            self.kept = part(self, search) if search else None
        return verdict, len(self.kept[0]) if self.kept else 0


def whole(service, search):
    return search


def only_way(service, search):
    path = service.way(search[0], service.last) if service.last is not None else None
    return ([("At", b, a) for a, b in zip([path[0]] + path, path)][::-1], False) if path else search


def at_most(limit):
    def part(service, search):
        if len(search[0]) <= limit:
            return search
        less = only_way(service, search)
        return less if len(less[0]) <= limit else None
    return part


def controller(rng):
    names = [f"m{i}" for i in range(rng.randrange(1, 4))]
    states = tuple(("State", m, rng.choice(("yes", "no")), *((kind, rng.choice(names)) for kind in ("ask", "edit", "quiet")))
                   for m in names)
    go = {s[1]: dict(s[3:]) for s in states}
    holds = {s[1]: s[2] == "yes" for s in states}
    return (f"(keep:controlled {write(('Controller', *states))})", names[0],
            lambda m, k: (go[m][k], whole if holds[go[m][k]] else None))


def policies(rng):
    k, rate, most, repair = rng.randrange(4), rng.randrange(1, 5), rng.randrange(1, 6), rng.randrange(3)

    def patience(m, kind):
        left = (k if kind == "ask" else m) - (1 + repair if kind == "edit" else 1)
        return (left, whole) if left >= 0 else (0, None)
    return [
        ("(keep:retain)", "on", lambda m, kind: (m, whole)),
        ("(keep:cold)", "off", lambda m, kind: (m, None)),
        ("(keep:partly)", "on", lambda m, kind: (m, only_way)),
        (f"(keep:patience {k} {repair})", 0, patience),
        (f"(keep:learning {rate})", ("Seen", 1, 2),
         lambda m, kind: (("Seen", m[1] + (kind == "ask"), m[2] + 1),
                          whole if (m[1] + (kind == "ask")) * rate >= m[2] + 1 else None)),
        (f"(keep:at-most {most} (keep:way) (keep:retain))", "on", lambda m, kind: (m, at_most(most))),
        controller(rng),
    ]


def forged_search(rng, names, start, kept):
    """Something else in the place of what was kept: other trees, cycles, gaps, atoms of another shape."""
    entries = list(kept[0]) if kept else [("At", start, start)]
    how = rng.randrange(6)
    if how == 0:
        rng.shuffle(entries)
    elif how == 1:
        entries = [("At", rng.choice(names), rng.choice(names)) for _ in range(rng.randrange(1, 7))] + entries[-1:]
    elif how == 2:
        a, b = rng.choice(names), rng.choice(names)
        entries = [("At", a, b), ("At", b, a)] + entries
    elif how == 3 and len(entries) > 1:
        entries.pop(rng.randrange(len(entries)))
    elif how == 4:
        entries.insert(rng.randrange(len(entries) + 1), rng.choice(
            ["bogus", ("At", names[0]), ("At", "$x", names[0]), ("At", names[0], "$y"), ("Near", names[0], start), 7]))
    else:
        other = rng.choice(names)
        entries = [("At", rng.choice(names), other), ("At", other, other)]
    return entries, rng.random() < .5


def written(search):
    if search is None:
        return "None"
    entries = tuple(search[0])
    return write(("Explored",) + entries if search[1] else ("Unfinished", ("Seen",) + entries, ("Next",)))


def keeping(lib, seeds):
    paid = {}
    for seed in seeds:
        rng = random.Random(seed)
        names = [f"p{i}" for i in range(rng.randrange(3, 9))]

        def draw(old=None):
            table = {p: [] for p in names} if old is None else {p: [b for b in ends if rng.random() < .85] for p, ends in old.items()}
            for _ in range(rng.randrange(2, 12) if old is None else rng.randrange(3)):
                a, b = rng.choice(names), rng.choice(names)
                if b not in table[a]:
                    table[a].insert(rng.randrange(len(table[a]) + 1), b)
            return table
        start, table, events = rng.choice(names), draw(), []
        first, maps = table, []
        for _ in range(rng.randrange(2, 10)):
            kind = rng.random()
            if kind < .55:
                events.append(("Ask", rng.choice(names)))
            elif kind < .8:
                table = draw(table)
                maps.append(table)
                events.append(("Edit", table))
            else:
                events.append(("Quiet",))
        cut, budget = rng.randrange(len(events) + 1), rng.choice((0, 1, 2, 50, 50, 50))

        def run(policy, service, table, events, budget):
            """One call: every map is a reader over one log; the answer is the run and the number of looks."""
            maps = [table] + [e[1] for e in events if e[0] == "Edit"]
            text = lambda t: write(tuple((p, tuple(ends)) for p, ends in t.items()))
            told, n = [], 0
            for e in events:
                if e[0] == "Edit":
                    n += 1
                    told.append(f"(Edit $m{n})")
                else:
                    told.append("Quiet" if e[0] == "Quiet" else write(e))
            body = (f"(let (Run $rounds $service $map) (keep:run {policy} {service} $m0 {start} {budget} ({' '.join(told)})) "
                    f"(let $n (looks $log) (Ran $rounds $service $n)))")
            for i in reversed(range(len(maps))):
                body = f"(let $m{i} (seen $log {text(maps[i])}) {body})"
            return f"(let $log (new-space) {body})"

        def follow(service, table, events, budget):
            """The same here, and the right answers by a search that starts anew."""
            rounds = []
            for e in events:
                if e[0] == "Edit":
                    table = e[1]
                verdict, held = service.round(table, e, budget)
                if e[0] == "Ask":
                    roads = {(a, b) for a, ends in table.items() for b in ends}
                    fresh = "Reachable" if e[1] in reachable(roads, start) else "Unreachable"
                    if verdict != fresh and not (verdict == "Unknown" and budget < 50):
                        raise AssertionError((seed, "the model is wrong", e, verdict, fresh))
                    verdict = roads, e[1], verdict
                rounds.append((verdict, held))
            return rounds, table

        def compare(what, got, service, rounds):
            tag, replies, state, looks = got
            for (reply, held), (wanted, size) in zip(replies, rounds, strict=True):
                same((seed, what, "held"), held, ("Held", size))
                if wanted is None:
                    same((seed, what), reply, "Nothing")
                else:
                    roads, goal, verdict = wanted
                    same((seed, what, goal, reply), judge(roads, start, goal, reply[1]) or "Unknown", verdict)
                    if verdict == "Unknown":           # and then it is a search that can go on, with nothing made up in it
                        kind, (_, *seen), (_, *waiting) = reply[1]
                        same((seed, what, reply), (kind, len(grown(roads, seen)), bool(waiting)), ("Unfinished", len(seen), True))
            same((seed, what, "looks"), looks, service.looks)
            # nothing else is kept: neither an old question nor a copy of what was dropped
            tag, memory, kept, last = state
            same((seed, what, "memory"), memory, service.memory)
            same((seed, what, "last"), last, "None" if service.last is None else ("Goal", service.last))
            same((seed, what, "kept"), None if kept == "None" else plain(kept[1:] if kept[0] == "Explored" else kept[1][1:]),
                 plain(tuple(service.kept[0])) if service.kept else None)
            return state

        chosen = policies(rng)
        halves, services = [], []
        for policy, memory, step in chosen:
            service = Service(start, memory, step)
            halves.append((run(policy, f"(keep:start {policy})", first, events[:cut], budget),
                           follow(service, first, events[:cut], budget)))
            services.append(service)
        states = [compare(policy, got, service, rounds) for (policy, _, _), got, service, (_, (rounds, _)) in
                  zip(chosen, lib.ask(TABLES + READER, [q for q, _ in halves]), services, halves)]
        # the second half in another process, from the printed service; once with something forged in it; and once under
        # another policy and with another budget, perhaps with none, when only kept ways can be walked
        questions, expected = [], []
        for (policy, memory, step), service, state, (_, (_, now)) in zip(chosen, services, states, halves):
            for how in ("restarted", "forged", "changed"):
                kept, last, rule, begin, left = service.kept, service.last, step, service.memory, budget
                given, name = write(state), policy
                if how == "forged":
                    kept, last = forged_search(rng, names, start, service.kept), None
                    given = f"(Service {write(service.memory)} {written(kept)} None)"
                if how == "changed":
                    name, begin, rule = rng.choice(chosen)
                    left = rng.choice((0, 0, 1, 50))
                    given = f"(keep:under {name} {write(state)})"
                other = Service(start, begin, rule, kept, last)
                rounds, _ = follow(other, now, events[cut:], left)
                questions.append(run(name, given, now, events[cut:], left))
                expected.append((f"{policy} {how}", other, rounds, service.looks))
        for got, (what, service, rounds, before) in zip(lib.ask(TABLES + READER, questions), expected):
            compare(what, got, service, rounds)
            if what.endswith("restarted") and budget == 50:
                total = paid.setdefault(what.split()[0].strip("()"), [0, 0])
                total[0] += before + service.looks
                total[1] += sum(held for _, held in rounds)
    return paid


def patient(lib, seeds):
    """Patience on every stream of questions, edits and quiet rounds: what it holds against counting here, what that costs against
    the least cost of somebody who knows the stream, and the lot over its limits."""
    def pays(word, held, worth, repair):
        """A search costs its worth, a round in which it is held one, and one with an edit the repair as well."""
        cost, before = 0, False
        for event, holds in zip(word, held):
            cost += 0 if before else worth if event == "a" or holds else 0
            cost += (1 + repair if event == "e" else 1) if holds else 0
            before = holds
        return cost

    def least(word, worth, repair):
        now = {False: 0}
        for event in word:
            now = {holds: min(cost + (0 if before else worth if event == "a" or holds else 0) for before, cost in now.items())
                   + ((1 + repair if event == "e" else 1) if holds else 0) for holds in (False, True)}
        return min(now.values())

    def waits(word, limit, repair):
        held, spent = [], None
        for event in word:
            spent = 1 if event == "a" else None if spent is None else spent + 1 + (repair if event == "e" else 0)
            held.append(spent is not None and spent <= limit)
        return held
    names, dearest = {"a": "(Ask b)", "e": "(Edit ((Road a b)))", "q": "Quiet"}, Fraction(0)
    for seed in seeds:
        rng = random.Random(seed)
        worth, repair = rng.randrange(1, 7), rng.randrange(3)
        # one stream at random, and one in which each question comes just after the search has been let go
        words = ["".join(rng.choice("aaeqqq") for _ in range(rng.randrange(1, 16))), ("a" + "q" * worth) * 3 + "a" + "q" * worth, "a" + "q" * worth]
        policy = f"(keep:patience {worth - 1} {repair})"
        answers = lib.ask("", [f"(let (Run $rounds $s $m) (keep:run {policy} (keep:start {policy}) ((Road a b)) a 9 ({' '.join(names[e] for e in word)})) (map-atom $rounds ($r (Held $n)) $n))"
                               for word in words])
        for word, answer in zip(words, answers):
            held = [n > 0 for n in answer]
            same((seed, word, worth, repair), held, waits(word, worth - 1, repair))
            paid, best = pays(word, held, worth, repair), least(word, worth, repair)
            if worth * paid > (2 * worth - 1) * best:
                raise AssertionError((seed, word, worth, repair, paid, best))
            dearest = max(dearest, Fraction(worth * paid, (2 * worth - 1) * best) if best else 0)
    same("the bound is met", dearest, 1)
    # a search may cost anything from LOW to HIGH: the limit against all others, by the worst that can follow a question
    bounds = [(low, high) for low in range(1, 6) for high in range(low, 14)]

    def worst(limit, low, high):
        gaps = [Fraction(gap if gap <= limit else limit + worth, min(gap, worth)) for gap in range(1, limit + high + 2) for worth in range(low, high + 1)]
        return max(*gaps, Fraction(limit + low, low))
    for (low, high), limit in zip(bounds, lib.ask("", [f"(keep:limit-within {low} {high})" for low, high in bounds])):
        same(("limit within", low, high), worst(limit, low, high), min(worst(k, low, high) for k in range(high + 1)))
        if (worst(limit, low, high) - 1) ** 2 > Fraction(high - 1, low):
            raise AssertionError(("the promise for a cost within bounds", low, high, limit))
    # the lot: every limit has its exact chance, and the average cost keeps the best factor
    for worth in range(1, 5):
        weights = {worth - 1 - i: (worth - 1) ** i * worth ** (worth - 1 - i) for i in range(worth)}
        total = sum(weights.values())
        limits, = lib.ask("", [f"(map-atom (range-atom 0 {total}) $j (keep:limit {worth} (/ $j {total})))"])
        same(("lot", worth), {limit: limits.count(limit) for limit in set(limits)}, weights)
        factor, met = Fraction(worth ** worth, worth ** worth - (worth - 1) ** worth), Fraction(0)
        for seed in seeds:
            rng = random.Random(seed)
            word, repair = "".join(rng.choice("aaeqqq") for _ in range(rng.randrange(1, 12))) if seed else "a" + "q" * worth, rng.randrange(3)
            mean = sum(Fraction(weight, total) * pays(word, waits(word, limit, repair), worth, repair) for limit, weight in weights.items())
            best = least(word, worth, repair)
            if mean > factor * best:
                raise AssertionError(("lot", worth, word, repair, mean, best))
            met = max(met, mean / (factor * best) if best else 0)
        same(("the factor of the lot is met", worth), met, 1)


def typed(lib, seeds):
    """A policy that is a checked term does what the same table does as a controller, and nothing else is let in."""
    for seed in seeds:
        rng = random.Random(seed)
        names = [f"m{i}" for i in range(rng.randrange(1, 4))]
        table = {(m, k): (rng.choice(("all", "nothing")), rng.choice(names)) for m in names for k in ("ask", "edit", "quiet")}
        cases = " ".join(f"(Case keep:{k} (IndG Mood (Params) (fn x (keep:Choice Mood)) (Cases "
                         + " ".join(f"(Case {m} (keep:{table[m, k][0]} Mood {table[m, k][1]}))" for m in names)
                         + ") (Indices) m))" for k in ("ask", "edit", "quiet"))
        definitions = (f"(: Mood (Inductive 0 (Sort 0) (Constructors {' '.join(f'({m} Mood)' for m in names)})))\n"
                       "(: step (Definition (Pi m Mood (Pi e keep:Event (keep:Choice Mood)))\n"
                       f"  (fn m (fn e (IndG keep:Event (Params) (fn x (keep:Choice Mood)) (Cases {cases}) (Indices) e)))))\n")
        events, places = [], [f"p{i}" for i in range(4)]
        for _ in range(8):
            events.append(rng.choice(["Quiet", f"(Ask {rng.choice(places)})", "(Edit ((Road p0 p1) (Road p1 p2)))"]))
        run = f"(keep:run $p (keep:start $p) ((Road p0 p1) (Road p0 p3)) p0 9 ({' '.join(events)}))"
        (_, rounds, service, _), = lib.ask(definitions, [f"(let $p (keep:typed Mood {names[0]} (Ref step)) {run})"])
        # the same decisions here: whether something is kept after each round, and the memory at the end
        memory, kept, searched = names[0], [], False
        for event in events:
            kind = "ask" if event.startswith("(Ask") else "edit" if event.startswith("(Edit") else "quiet"
            choice, memory = table[memory, kind]
            searched = choice == "all" and (searched or kind == "ask")
            kept.append(searched)
        same((seed, table, events), ([held != ("Held", 0) for _, held in rounds], service[1]), (kept, memory))
        wrong = [f"(keep:typed Mood other (Ref step))", f"(keep:typed Mood {names[0]} (fn m (fn e m)))",
                 f"(keep:typed Mood {names[0]} (fn m (fn e (match &self $x $x))))", f"(keep:typed Mood {names[0]} (fn m m))",
                 f"(keep:typed Mood {names[0]} $any)"]
        for question, got in zip(wrong, lib.ask(definitions, wrong)):
            same(question, got[0], "NotTyped")


def broad(lib):
    """Where keeping pays: ways are short, and to find them many places have to be looked at."""
    names = ["here"] + [f"a{i}" for i in range(6)] + [f"b{i}{j}" for i in range(6) for j in range(6)]
    table = {"here": [f"a{i}" for i in range(6)], **{f"a{i}": [f"b{i}{j}" for j in range(6)] for i in range(6)},
             **{f"b{i}{j}": [] for i in range(6) for j in range(6)}}
    text = write(tuple((p, tuple(table[p])) for p in names))
    asked = " ".join(f"(Ask b5{j % 6})" for j in range(20))
    looks = {}
    for policy in ("(keep:cold)", "(keep:retain)", "(keep:partly)"):
        (_, n), = lib.ask(TABLES + READER, [
            f"(let $log (new-space) (let $m (seen $log {text}) (let (Run $r $s $e) "
            f"(keep:run {policy} (keep:start {policy}) $m here 1000 ({asked})) (let $n (looks $log) (Looks $n)))))"])
        looks[policy] = n
    if looks["(keep:cold)"] < 3 * looks["(keep:retain)"]:
        raise AssertionError(looks)
    return looks


# Processes that meet on channels -------------------------------------------------------------

class Processes:
    """Soups by the textbook: a bag of parts, every private channel an object of its own, and one step for each message
    that meets a receiver on the same channel.  Nothing is opened or closed, so there are no other steps."""

    @staticmethod
    def flat(p, env, fresh):
        """The parts of a process, with every private channel made new."""
        if isinstance(p, str):
            return [env.get(p, p)]
        head = p[0]
        if head == "Par":
            return [part for q in p[1:] for part in Processes.flat(q, env, fresh)]
        if head == "New":
            fresh[0] += 1
            return Processes.flat(p[2], {**env, p[1]: ("private", fresh[0])}, fresh)
        if head == "Recv":
            return [("Recv", env.get(p[1], p[1]), p[2], p[3], tuple(sorted(env.items(), key=repr)))]
        return [(head,) + tuple(env.get(a, a) if isinstance(a, str) else a for a in p[1:])]

    @staticmethod
    def steps(parts, fresh):
        for i, p in enumerate(parts):
            for j, q in enumerate(parts):
                if p[0] == "Send" and q[0] == "Recv" and p[1] == q[1]:
                    rest = [r for k, r in enumerate(parts) if k not in (i, j)]
                    yield rest + Processes.flat(q[3], {**dict(q[4]), q[2]: p[2]}, fresh)

    @staticmethod
    def signs(parts):
        show = lambda a: "Private" if isinstance(a, tuple) and a[:1] == ("private",) else a
        return {tuple(map(show, p)) for p in parts if p[0] not in ("Send", "Recv")}

    @staticmethod
    def nameless(parts):
        return {p[:1] + p[2:] for p in Processes.signs(parts)}

    @staticmethod
    def meetings(parts):
        return {("Meetings", sum(p[0] == "Send" and q[0] == "Recv" and p[1] == q[1] for p in parts for q in parts))}

    @staticmethod
    def seen(parts, fresh, signs=None):
        """All signs of all runs, and those that every run shows at some time."""
        signs = signs or Processes.signs
        now, nexts = signs(parts), list(Processes.steps(parts, fresh))
        if not nexts:
            return now, now
        later = [Processes.seen(n, fresh, signs) for n in nexts]
        return now.union(*(some for some, _ in later)), now | set.intersection(*(sure for _, sure in later))

    @staticmethod
    def runs(parts, steps, fresh):
        """What can be seen after each step, in each run of so many steps, or fewer if nothing is left to do."""
        nexts = list(Processes.steps(parts, fresh)) if steps else []
        return {(frozenset(Processes.signs(parts)), *run) for n in nexts for run in Processes.runs(n, steps - 1, fresh)} or {(frozenset(Processes.signs(parts)),)}

    @staticmethod
    def closed(parts):
        return all(isinstance(p[1], tuple) for p in parts if p[0] in ("Send", "Recv"))


def random_process(rng, names, size, bound=()):
    """Finite processes: messages, receivers whose bodies use what they get, private channels, signs."""
    pick = lambda: rng.choice(names + tuple(bound) * 2) if bound else rng.choice(names)
    if size <= 1:
        return ("Send", pick(), pick()) if rng.random() < .5 else ("Got", rng.choice(("a", "b")), pick())
    kind = rng.random()
    if kind < .35:
        x = f"x{len(bound)}"
        return ("Recv", pick(), x, random_process(rng, names, size - 1, bound + (x,)))
    if kind < .5:
        c = f"c{len(bound)}"
        return ("New", c, random_process(rng, names, size - 1, bound + (c,)))
    left = rng.randrange(1, size)
    return ("Par", random_process(rng, names, left, bound), random_process(rng, names, size - left, bound))


def spelled(p):
    if isinstance(p, str):
        return p
    if p[0] == "Recv":
        return f"(Recv {p[1]} ({p[2]}. {spelled(p[3])}))"
    if p[0] == "New":
        return f"(New ({p[1]}. {spelled(p[2])}))"
    return "(" + " ".join(map(spelled, p)) + ")"


def paid_history(lib):
    """The receiver supplies the rule text and endpoints; no discovery during replay."""
    source = """Module Costs {
  Theory Cost() {
    Types { State; }
    Terms {
      A . |- "a" : State; B . |- "b" : State;
      C . |- "c" : State; D . |- "d" : State;
    }
    Judgments { step(State) -> (State); fee(State); }
    Inferences {
      First . |- step("A", "B");
      Fee . |- fee("B");
      Second . | fee("B") |- step("B", "C");
    }
  }
}"""

    def compile_cost(text):
        with TemporaryDirectory() as work:
            path = Path(work) / "Costs.module"
            path.write_text(text)
            return '(= (p) ' + compile_views(lib.binary, [("Cost", path, "Cost")])["Cost"] + ')'

    rules = compile_cost(source)
    ab = '(Hop B (ByProof Cost (step ("proof:First")) (("A") ("B"))))'
    bc = '(Hop C (ByProof Cost (step ("proof:Second" ("proof:Fee"))) (("B") ("C"))))'
    def query(hops, goal="C", budget=10000):
        return f"(soup:cost-history (p) A {goal} (quote ({hops})) {budget})"

    cases = [query(f"{ab} {bc}"), query(f"{bc} {ab}"), query(ab),
             query(ab.replace("Hop B", "Hop C")), query(ab, "B", 0),
             query(""), query("(Hop B $p)"), query("wrong"),
             query(f"{ab} {bc}".replace('("proof:Fee")', '("proof:First")'))]
    result = lib.ask(rules, cases)
    same("funded chain", result[0], read("""(History (Steps 2) (Inferences 3)
      ((Paid A B (Inferences (0)) (ProofFields (step ("proof:First")) (("A") ("B"))))
       (Paid B C (Inferences (1 2)) (ProofFields (step ("proof:Second" ("proof:Fee"))) (("B") ("C"))))))"""))
    same("history controls", result[1:], [("Rejected", "article"), ("Rejected", "Endpoint"),
         ("Rejected", "article"), ("Pending", "budget"), ("Rejected", "History"),
         ("Outside", "open"), ("Rejected", "Hop"), ("Rejected", "article")])
    changed = compile_cost(source.replace('step("A", "B")', 'step("A", "D")'))
    same("changed rules", lib.ask(changed, [cases[0]]), [("Rejected", "article")])


def soups(lib, seeds):
    paid_history(lib)
    kinds = {}
    for seed in seeds:
        rng = random.Random(seed)
        parts = [random_process(rng, ("u", "v"), rng.randrange(1, 5)) for _ in range(rng.randrange(1, 4))]
        process = ("Par", *parts) if len(parts) > 1 else parts[0]
        some, sure = Processes.seen(Processes.flat(process, {}, [0]), [100])
        text = f"(quote {spelled(process)})"
        # other observers, a run, and scopes that are read off a list of soups; in a second process nearly all is private
        close = ("New", "c", ("New", "d", ("Par", *(random_process(rng, ("c", "d", "c", "d", "u"), rng.randrange(1, 4)) for _ in range(rng.randrange(2, 4))))))
        for soup in (process, close):
            flat = Processes.flat(soup, {}, [0])
            for observer, signs, possible in (("meetings", Processes.meetings, [("Meetings", n) for n in range(4)]),
                                              ("anonymous", Processes.nameless, [("Got", v) for v in ("u", "c", "Private")])):
                can, must = Processes.seen(flat, [100], signs)
                got = lib.ask("", [q for sign in possible for q in (
                    f"(let* (($s (quote {spelled(soup)})) ($r (soup:may (soup:rules) (soup:{observer}) $s {write(sign)} 200))) (soup:check (soup:rules) (soup:{observer}) $s {write(sign)} $r))",
                    f"(let* (($s (quote {spelled(soup)})) ($r (soup:must (soup:rules) (soup:{observer}) $s {write(sign)} 200))) (soup:check-must (soup:rules) (soup:{observer}) $s {write(sign)} 200 $r))")])
                for i, sign in enumerate(possible):
                    same((seed, spelled(soup), observer, sign), got[2 * i:2 * i + 2], ["Reachable" if sign in can else "Unreachable", "Can" if sign in must else "Cannot"])
            steps, chosen = rng.randrange(4), rng.choice(("(fn next (index-atom next 0))", "(fn next (index-atom next (- (size-atom next) 1)))"))
            run, = lib.ask("", [f"(let $run (soup:run (soup:rules) {chosen} (quote {spelled(soup)}) {steps}) (map-atom $run $s ((soup:named) (soup:parts $s))))"])
            if tuple(map(frozenset, run)) not in Processes.runs(flat, steps, [100]):
                raise AssertionError((seed, spelled(soup), steps, chosen, run))
        private = ("New", "e", ("Par", ("Send", "e", "u"), ("Got", "a", "e")))
        lists = [(process,), (close,), (private, close), (private, process), (close, private, process)]
        same((seed, "sealed"), lib.ask("", [f"(soup:sealed (quote ({' '.join(map(spelled, soups_))})))" for soups_ in lists]),
             [str(all(Processes.closed(Processes.flat(x, {}, [0])) for x in soups_)) for soups_ in lists])
        possible = [("Got", w, v) for w in ("a", "b") for v in ("u", "v", "Private")]
        asked = [q for sign in possible for q in (
            f"(let* (($s {text}) ($r (soup:may (soup:rules) (soup:named) $s {write(sign)} 200))) "
            f"((reach:kind $r) (soup:check (soup:rules) (soup:named) $s {write(sign)} $r)))",
            f"(let* (($s {text}) ($r (soup:must (soup:rules) (soup:named) $s {write(sign)} 200))) "
            f"((car-atom $r) (soup:check-must (soup:rules) (soup:named) $s {write(sign)} 200 $r)))")]
        got = lib.ask("", asked)
        for i, sign in enumerate(possible):
            same((seed, spelled(process), sign, "may"), got[2 * i], ("Path", "Reachable") if sign in some else ("Explored", "Unreachable"))
            same((seed, spelled(process), sign, "must"), got[2 * i + 1], ("Forced", "Can") if sign in sure else ("Kept", "Cannot"))
        kinds[len(some) > len(sure)] = kinds.get(len(some) > len(sure), 0) + 1
    # a step that the calculus does not finish is no evidence of anything, and least of all that nothing happens
    race = "(quote (Par (Send t 1) (Recv t (x. (Got a x)))))"
    slow = "(cons-atom (quote (budget 1)) (soup:rules))"
    for question in (f"(car-atom (soup:may {slow} (soup:named) {race} (Got c 1) 50))",
                     f"(car-atom (soup:must {slow} (soup:named) {race} (Got a 1) 50))",
                     f"(let* (($s {race}) ($r (soup:may (soup:rules) (soup:named) $s (Got c 1) 50))) "
                     f"(car-atom (soup:check {slow} (soup:named) $s (Got c 1) $r)))"):
        answer, = lib.ask("", [question])
        if answer in ("Explored", "Kept", "Forced", "Path") or answer in ("U", "R"):
            raise AssertionError((question, answer))
    # a scope that comes up on the way opens as well, and a message is no sign
    late = "(quote (Par (Send a 1) (Recv a (x. (New (c. (Send u c))))) (Recv u (y. (Got a y)))))"
    same(late, lib.ask("", [f"(car-atom (soup:must (soup:rules) (soup:named) {late} (Got a Private) 50))",
                            f"(reach:kind (soup:may (soup:rules) (soup:named) {late} (Send a 1) 50))"]), ["Forced", "Explored"])
    # two that wait alike are two meetings and one next soup
    twins = "(quote (Par (Send t 1) (Send t 1) (Recv t (x. (Got a x))) (Recv t (x. (Got a x)))))"
    same(twins, lib.ask("", [f"((soup:meetings) (soup:parts {twins}))", f"(size-atom (cdr-atom (soup:next (soup:rules) {twins})))"]),
         [(("Meetings", 4),), 1])
    # many parts beside each other are no reason to give up
    crowd = "(quote (Par (Send u u) (Recv u (y. (Recv u (x. (Got bo v))))) (Recv u (y. (Send u y))) (Send v u) (Par (Got ann v) (Got ann v)) (Par (Par (Send v v) (Send u v)) (Par (Send v u) (Send v u)))))"
    same(crowd, lib.ask("", [f"(let $r (soup:may (soup:rules) (soup:named) {crowd} (Got bo v) 300) (soup:check (soup:rules) (soup:named) {crowd} (Got bo v) $r))",
                             f"(let $r (soup:must (soup:rules) (soup:named) {crowd} (Got bo v) 300) (soup:check-must (soup:rules) (soup:named) {crowd} (Got bo v) 300 $r))"]), ["Reachable", "Can"])
    # a message is taken once, so neither of the two who wait is sure of it
    pair = "(quote (Par (Send t 1) (Recv t (x. (Got a x))) (Recv t (x. (Got b x)))))"
    same(pair, lib.ask("", [f"(car-atom (soup:must (soup:rules) (soup:named) {pair} (Got {who} 1) 50))" for who in "ab"] + [f"(size-atom (cdr-atom (soup:next (soup:rules) {pair})))"]), ["Kept", "Kept", 2])
    # two private channels are two, and what is made for the observers is not for the soups
    apart = "(quote (Par (New (c. (Send c 1))) (New (c. (Recv c (x. (Got ann x)))))))"
    same(apart, lib.ask("", [f"((soup:meetings) (soup:parts {apart}))", f"(soup:next (soup:rules) {apart})"]), [(("Meetings", 0),), ("Steps",)])
    for word in ("(Par (Send Private 1) (Got ann 1))", "(Sign (Got ann 1))", "(New (c. (Got (Private 1) c)))"):
        same(word, lib.ask("", [f"(soup:may (soup:rules) (soup:named) (quote {word}) (Got ann 1) 9)", f"(soup:check (soup:rules) (soup:named) (quote {word}) (Got ann 1) (Path (quote {word})))",
                                f"(soup:must (soup:rules) (soup:named) (quote {word}) (Got ann 1) 9)", f"(soup:check-must (soup:rules) (soup:named) (quote {word}) (Got ann 1) 9 (Forced))",
                                f"(soup:sealed (quote ({word})))"]),
             [("Refused", "Names"), ("Rejected", ("Refused", "Names")), ("Refused", "Names"), ("Rejected", ("Refused", "Names")), "False"])
    return kinds


# The two stories -------------------------------------------------------------------------

def forms(file):
    """The atoms of a program, without its comments."""
    text = "\n".join(line.split(";")[0] for line in Path(file).read_text().splitlines())
    depth, start = 0, None
    for i, c in enumerate(text):
        if c == "(":
            if depth == 0:
                start = i - (text[i - 1:i] == "!")
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                yield text[start:i + 1]


def tokens(binary, seeds, files={}):
    """The story of the token: who can win, scopes that nobody outside can reach, and choices made beforehand."""
    story = Story(binary, "one_token", files)
    private = lambda a: isinstance(a, tuple) and a[:1] == ("private",)

    def states(parts, fresh):
        yield parts
        for n in Processes.steps(parts, fresh):
            yield from states(n, fresh)
    questions, wanted = [], []
    sealed = 0
    for seed in seeds:
        rng = random.Random(seed)
        # as many as wait, some of them on another channel
        people = [f"n{i}" for i in range(rng.randrange(1, 5))]
        waits = [("Recv", rng.choice(("token", "token", "seat")), "x", ("Got", n, "x")) for n in people]
        soup = ("Par", ("Send", "token", "one"), *waits)
        questions.append(f"(let $who (winners (quote {spelled(soup)})) (answers:values (reify (superpose $who))))")
        wanted.append(tuple(sorted(n for n, w in zip(people, waits) if w[1] == "token")))
        # a process in which all channels are private, or some are not
        body = random_process(rng, ("c", "d", "u") if rng.random() < .4 else ("c", "d"), rng.randrange(2, 5))
        inner = ("New", "c", ("New", "d", body))
        parts = Processes.flat(inner, {}, [0])
        safe = all(private(p[1]) for state in states(parts, [100]) for p in state if p[0] in ("Send", "Recv"))
        questions.append(f"(soup:sealed (all-soups (quote {spelled(inner)})))")
        wanted.append(str(safe))
        if safe:                       # what it never shows it does not show beside anybody
            sealed += 1
            alone, _ = Processes.seen(parts, [200])
            outsider = random_process(rng, ("c", "d", "u"), rng.randrange(1, 4))
            other, _ = Processes.seen(Processes.flat(outsider, {}, [300]), [400])
            for sign in [("Got", w, v) for w in ("a", "b") for v in ("c", "d", "u", "Private")]:
                questions.append(f"(reach:kind (may (soup:named) (beside (quote {spelled(inner)}) (quote {spelled(outsider)})) {write(sign)}))")
                wanted.append("Path" if sign in alone | other else "Explored")
    for question, got, want in zip(questions, story.ask(questions), wanted):
        same(question, got, want)
    # choices made beforehand, over all secret orders of the four names
    names = ("ann", "bo", "cy", "dov")
    cases = [(k, leave) for k in (1, 2, 3) for leave in list(permutations(names, 4 - k))[::5]]
    totals = story.ask([f"(foldl-atom (orders (names)) 0 $sum $o (+ $sum (moves {k} $o {write(leave)})))" for k, leave in cases])
    for (k, leave), total in zip(cases, totals):
        same((k, leave), Fraction(total, 24), sum(Fraction(k, m) for m in range(k + 1, 5)))
    return sealed


class Story(Relay):
    """The definitions of an example, without its questions."""

    def __init__(self, binary, name, files={}):
        self.binary, self.asked, self.definitions = Path(binary).resolve(), 0, []
        self.questions, imports = [], []
        for form in forms(ROOT / "examples/relay" / f"{name}.metta"):
            (imports if form.startswith("!(import") else self.questions if form.startswith("!") else self.definitions).append(form)
        self.head, self.modules = "\n".join(imports) + "\n", len(imports)
        for module, file in files.items():
            if file:
                self.head = self.head.replace(f"(import! &self {module})", f'(import-as! &self "{Path(file).resolve()}" {module})')

    def ask(self, questions):
        return super().ask("\n".join(self.definitions), questions)


BRIDGES = ("oak", "stone", "iron", "rope")


def crossing(manner, n, orders, days, now=None):
    """The same days here.  Returns what is public, the moves, and how many looks each traveller has paid."""
    def refill(slots, still):
        slots = [b if b in still else None for b in slots]
        for i, b in enumerate(slots):
            if b is None:
                slots[i] = next((x for x in BRIDGES if x in still and x not in slots), None)
        return slots

    def own(slots, order):
        return next(slots[i] for i in order if slots[i] is not None)

    day, slots, still = now or (0, refill([None] * n, BRIDGES), list(BRIDGES))
    moves, looks = [], {who: 0 for who in orders}
    for day in range(day, day + days):
        asked = {who: [own(slots, order)] if manner == "Openly" else [b for b in slots if b] for who, order in orders.items()}
        for who in orders:
            looks[who] += 2 * len(asked[who])
        weight = {b: sum(Fraction(1, len(a)) for a in asked.values() if b in a) for b in still}
        gone = max(still, key=lambda b: weight[b])                      # the first of the best
        rest = [b for b in still if b != gone]
        after = refill(slots, rest)
        moves += [("Moved", who, gone, own(after, order), ("Seen-among", len(asked[who])), ("Could-hide-among", len(still)))
                  for who, order in orders.items() if own(slots, order) == gone]
        slots, still = after, rest
    return (day + 1, slots, still), moves, looks


def travellers(binary, seeds):
    story = Story(binary, "crossing_together")
    names = ("ann", "bo", "cy")
    told = lambda orders: write(tuple(("Order", who, tuple(order)) for who, order in orders.items()))
    shown = lambda slots: tuple(("Slot", b) if b else "Free" for b in slots)
    questions, wanted = [], []
    for seed in seeds:
        rng = random.Random(seed)
        n, manner = rng.randrange(1, 5), rng.choice(("Openly", "Among-all"))
        orders = {who: rng.sample(range(n), n) for who in names}
        _, moves, looks = crossing(manner, n, orders, 3)
        questions.append(f"(play {manner} {n} {told(orders)})")
        wanted.append(("Result", ("Moves", tuple(moves)), ("Looks", tuple(looks.items()))))
        # stop after a day, and go on from what is printed
        now, first, _ = crossing(manner, n, orders, 1)
        questions.append(f"(days (new-space) {manner} {told(orders)} (morning {n}) 1)")
        wanted.append(("Now", now[0], shown(now[1]), tuple(now[2]), tuple(first)))
        questions.append(f"(days (new-space) {manner} {told(orders)} {write(wanted[-1])} 2)")
        end, later, _ = crossing(manner, n, orders, 2, now)
        wanted.append(("Now", end[0], shown(end[1]), tuple(end[2]), tuple(first + later)))
    for question, got, want in zip(questions, story.ask(questions), wanted):
        same(question, got, want)
    # what a private order is worth, on average over all of them, and the same for a mind that after the first day has
    # forgotten the order and knows only its slot: it draws the rest anew
    for n in range(1, 5):
        price = sum(Fraction(1, min(k, n)) for k in range(2, 5))
        orders = list(permutations(range(n)))
        whole = story.ask([f"(play Among-all {n} {told({who: o for who in names})})" for o in orders])
        moves = Fraction(sum(len(r[1][1]) for r in whole), 3 * len(orders))
        same(("one of", n), moves, price)
        first = story.ask([f"(days (new-space) Among-all {told({'ann': o})} (morning {n}) 1)" for o in orders])
        total, runs, questions = 0, 0, []
        for o, now in zip(orders, first):
            slot = next(i for i in o if now[2][i] != "Free")
            for rest in permutations([i for i in range(n) if i != slot]):
                questions.append(f"(days (new-space) Among-all {told({'ann': (slot, *rest)})} {write(now)} 2)")
        for end in story.ask(questions):
            total, runs = total + len(end[4]), runs + 1
        same(("one of", n, "with less memory"), Fraction(total, runs), price)
    return story


def circles(binary):
    """All habits of two people, led by nobody, one or both, and thresholds for up to six: against reachability."""
    story = Story(binary, "circles_of_habit")
    states = list(product((False, True), repeat=2))
    tables = [dict(zip(states, acts)) for acts in product((False, True), repeat=4)]
    text = lambda s: write(tuple(map(str, s)))
    story.definitions += [f"(= (h{i} $mine $other) (look {write(tuple((tuple(map(str, s)), str(a)) for s, a in t.items()))} ($mine $other)))"
                          for i, t in enumerate(tables)] + ["(= (look $t $k) (foldl-atom $t None $x ($q $a) (if (== $q $k) $a $x)))",
                                                            "(= (vague $mine $other) (if $mine $other Perhaps))"]

    def walk(one, two, leads):
        steps = {(s, (a, b)) for s in states for a in ((False, True) if leads[0] else (one[s],))
                 for b in ((False, True) if leads[1] else (two[s[::-1]],))}
        return steps, reachable(steps, (False, False))
    cases = [(i, j, leads) for i in range(16) for j in range(16) for leads in states if (i * 16 + j + leads[0] + 2 * leads[1]) % 3 == 0]
    questions = [f"(way-out (Pair h{i} h{j}) (Leads {l[0]} {l[1]}))" for i, j, l in cases]
    reports = story.ask(questions)
    for (i, j, leads), report in zip(cases, reports):
        steps, seen = walk(tables[i], tables[j], leads)
        same((i, j, leads), report[0], "Path" if (True, True) in seen else "Explored")
        plain_steps = {(tuple(map(str, a)), tuple(map(str, b))) for a, b in steps}
        same((i, j, leads, report), judge(plain_steps, ("False", "False"), ("True", "True"), report),
             "Reachable" if (True, True) in seen else "Unreachable")
    # the same reports, printed, read by another process with the other form of the import
    other = Story(binary, "circles_of_habit")
    other.definitions = story.definitions
    other.head = other.head.replace("(import! &self reach)", "(import-as! &self reach reach)")
    for (i, j, leads), report, verdict in zip(cases, reports, other.ask([
            f"(reach:check (roads (Pair h{i} h{j}) (Leads {l[0]} {l[1]})) (False False) (True True) {write(r)})"
            for (i, j, l), r in zip(cases, reports)])):
        same((i, j, leads, "other import"), verdict, "Reachable" if report[0] == "Path" else "Unreachable")
    # one of them takes up another habit: the old report is a hint for the new map
    changed = [((i * 5 + 3) % 16, j, leads) for i, j, leads in cases[::7]]
    for (i, j, leads), report in zip(changed, story.ask([
            f"(reach:resume (roads (Pair h{i} h{j}) (Leads {l[0]} {l[1]})) (True True) {write(r)} 9)"
            for (i, j, l), r in zip(changed, reports[::7]) if r[0] == "Explored"])):
        pass
    for (i, j, leads), old in zip(changed, reports[::7]):
        if old[0] == "Explored":
            report, = story.ask([f"(reach:resume (roads (Pair h{i} h{j}) (Leads {leads[0]} {leads[1]})) (True True) {write(old)} 9)"])
            same((i, j, leads, "changed"), report[0], "Path" if (True, True) in walk(tables[i], tables[j], leads)[1] else "Explored")
    # who does not say what to do makes no map, and strange rules or none at all are never a denial
    for pair in ("(Pair vague forgive)", "(Pair forgive vague)", "(Pair nobody-knows forgive)"):
        report, = story.ask([f"(way-out {pair} (Leads False False))"])
        same(pair, report[0], "Malformed")
    # states at rest
    pairs = [(i, j) for i in range(16) for j in range(0, 16, 3)]
    for (i, j), rest in zip(pairs, story.ask([f"(at-rest h{i} h{j})" for i, j in pairs])):
        same((i, j, "rest"), rest, tuple(tuple(map(str, s)) for s in states if (tables[i][s], tables[j][s[::-1]]) == s))
    # thresholds: the least number of people who can do it by any acts at all, not only by keeping to one
    for n in range(2, 6):
        for k in range(1, n):
            def least(act):
                goal, start = (act,) * n, (not act,) * n
                for m in range(n + 1):
                    seen, todo = {start}, [start]
                    while todo:
                        s = todo.pop()
                        habit = tuple(sum(s) - s[i] >= k for i in range(m, n))
                        for free in product((False, True), repeat=m):
                            if free + habit not in seen:
                                seen.add(free + habit), todo.append(free + habit)
                    if goal in seen:
                        return m
            same((n, k), story.ask([f"(least {n} {k} True)", f"(least {n} {k} False)"]), [least(True), least(False)])
    return len(cases)


def leaving(binary):
    """The agreement, written down again from its description, for every group, goal and start."""
    story = Story(binary, "right_to_leave")
    states = ("apart", "asked", "together", "strained", "lamp-open", "lamp-taken")
    acts = {"apart": ("wait", "ask"), "asked": ("wait", "yes", "no"), "together": ("stay", "speak", "leave"),
            "strained": ("stay", "mend", "leave"), "lamp-open": ("wait", "take"), "lamp-taken": ("wait", "ask")}

    def after(state, both):
        if state in ("apart", "lamp-taken"):                   # a proposal can always be made
            return "asked" if "ask" in both else state
        if state == "asked":                                   # one no is enough, and only two yes bind
            return "apart" if "no" in both else "together" if set(both) == {"yes"} else state
        if state == "lamp-open":
            return "lamp-taken" if "take" in both else state
        if "leave" in both:                                    # from together and from strained
            return "lamp-open"
        if state == "together":
            return "strained" if "speak" in both else state
        return "together" if set(both) == {"mend"} else state

    arena = Arena.__new__(Arena)
    arena.people, arena.states = ("ann", "bo"), states
    arena.acts = {(p, s): acts[s] for p in arena.people for s in states}
    arena.next = {(s, a): after(s, a) for s in states for a in arena.joint(s)}
    questions, wanted = [], []
    for group in ((), ("ann",), ("bo",), ("ann", "bo")):
        for size in range(1, len(states)):
            for goal in combinations(states, size):
                once, again = arena.forces(group, set(goal)), arena.again(group, set(goal))
                start = states[(size + len(group) + len(goal[0])) % len(states)]
                # the goal has a head of its own: a bare (apart) would be a call of the example's function
                head = f"(agreement) {write(group)} (fn s (bonds:member s {write(('Goal', *goal))})) {start}"
                questions += [f"(let $r (bonds:forces {head}) ((car-atom $r) (bonds:check {head} $r)))", f"(car-atom (bonds:again {head}))"]
                wanted += [("Forced", "Can") if start in once else ("Kept", "Cannot"), "Again" if start in again else "Not-again"]
    for question, got, want in zip(questions, story.ask(questions), wanted):
        same(question, got, want)
    return len(questions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    for module in ("minds", "bonds", "keep", "soup"):
        parser.add_argument(f"--{module}", type=Path, help=f"another version of lib/relay_{module}.metta")
    parser.add_argument("--seeds", type=int, default=40)
    opts = parser.parse_args()
    minds, bonds, keep = (Relay(opts.binary, **{m: getattr(opts, m)}) for m in ("minds", "bonds", "keep"))
    watched(minds, range(opts.seeds))
    prices(minds)
    redrawn(minds)
    refilled(minds)
    slotted(minds)
    standing_openly(minds, range(opts.seeds // 4))
    verdicts = arenas(bonds, range(opts.seeds))
    ways = unseen(bonds, range(opts.seeds))
    gained = related(bonds, range(opts.seeds // 2))
    doors(opts.binary)
    habits(bonds, range(opts.seeds // 3))
    paid = keeping(keep, range(opts.seeds))
    patient(keep, range(opts.seeds // 2))
    typed(keep, range(opts.seeds // 4))
    looks = broad(keep)
    soups(Relay(opts.binary, soup=opts.soup, reach=None), range(opts.seeds))
    closed = tokens(opts.binary, range(opts.seeds), {"soup": opts.soup})
    story = travellers(opts.binary, range(opts.seeds))
    leaving(opts.binary)
    circles(opts.binary)
    print(f"PASS: {opts.seeds} watched plays, prices for 5 divisions, {opts.seeds} arenas with verdicts {verdicts}, and with less in sight, {ways[0]} times against all ways to act and {ways[1]} fictitious guarantees, {gained} times something was gained, "
          f"{opts.seeds // 3} circles, {opts.seeds} random processes and {closed} beside outsiders, {len(paid)} kinds of policies on {opts.seeds} streams, twenty questions on a broad map "
          f"with looks {looks}; {minds.asked + bonds.asked + keep.asked} questions")
    for policy, (seen, held) in paid.items():
        print(f"      {policy:<16} looks {seen:>5}  held after the restart {held:>5}")


if __name__ == "__main__":
    main()
