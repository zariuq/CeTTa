#!/usr/bin/env python3
"""Reports about maps and plays of agents against sources, read by an independent judge.

Every report, true or forged, is judged here from its own text and from the map, never by asking
the library. Every play is counted again from its record.
"""
import argparse
from collections import deque
from itertools import permutations, product
from pathlib import Path
import random
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def read(text):
    """The value of one printed atom: tuples, integers, words and variables."""
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(int(token) if re.fullmatch(r"-?\d+", token) else
                             float(token) if re.fullmatch(r"-?\d+\.\d+", token) else token)
    (value,), = stack
    return value


def write(value):
    return "(" + " ".join(map(write, value)) + ")" if isinstance(value, tuple) else str(value)


def variable(value):
    return isinstance(value, str) and value.startswith("$")


def given(question, *values):
    """A question about data.  Written in a program, an expression with a variable at its head is a call;
    here it is put together first."""
    lets = []

    def name(value):
        if not isinstance(value, tuple) or not calls(value):
            return write(value)
        parts = name(value[0]), name(value[1:])
        lets.append("(cons-atom " + " ".join(parts) + ")")
        return f"$made{len(lets)}"

    def calls(value):
        return isinstance(value, tuple) and value != () and (variable(value[0]) or any(map(calls, value)))

    text = question.format(*map(name, values))
    for i in range(len(lets), 0, -1):
        text = f"(let $made{i} {lets[i - 1]} {text})"
    return text


def plain(value):
    """The same value with all variables called alike: their names are not kept."""
    if isinstance(value, tuple):
        return tuple(map(plain, value))
    return "$" if variable(value) else value


class Library:
    def __init__(self, binary, name, file=None):
        self.binary = Path(binary).resolve()
        self.head = (f'!(import-as! &self "{Path(file).resolve()}" {name})\n' if file
                     else f"!(import! &self {name})\n")
        self.asked = 0

    def ask(self, questions, timeout=60):
        done = subprocess.run([self.binary, "--lang", "relay", "-e", self.head + "\n".join(
            "!" + question for question in questions)], text=True, capture_output=True, timeout=timeout)
        lines = done.stdout.splitlines()
        if done.returncode or done.stderr or len(lines) != len(questions) + 1:
            raise AssertionError((done.returncode, done.stderr[:500], lines[:3], questions[:2]))
        self.asked += len(questions)
        return [read(line[1:-1]) for line in lines[1:]]


def same(question, got, wanted):
    if got != wanted:
        raise AssertionError(f"{question}\n  answered {got}\n  expected {wanted}")


# Maps with finitely many places ------------------------------------------------

def reachable(roads, start):
    seen, queue = {start: 0}, deque([start])
    while queue:
        here = queue.popleft()
        for a, b in roads:
            if a == here and b not in seen:
                seen[b] = seen[here] + 1
                queue.append(b)
    return seen


def grown(roads, entries):
    """The search tree in a list of entries (newest first): each place once, entered by a road from an older one."""
    seen = []
    for entry in reversed(entries):
        if isinstance(entry, tuple) and len(entry) == 3 and entry[0] == "At":
            _, place, before = entry
            known = [p for _, p, _ in seen]
            if place == before if not seen else place not in known and before in known and (before, place) in roads:
                seen.append(entry)
    return seen


def judge(roads, start, goal, report):
    """What a report shows about this map; None if nothing."""
    kind, *body = report
    if kind == "Path":
        good = (body and body[0] == start and body[-1] == goal
                and all((a, b) in roads for a, b in zip(body, body[1:])))
        return "Reachable" if good else None
    if kind == "Explored":
        places = {entry[1] for entry in body}
        tree = grown(roads, body)
        right = body and len(tree) == len(body) and tree[0][1] == start
        closed = all(b in places for a, b in roads if a in places)
        return "Unreachable" if right and goal not in places and closed else None
    if kind == "Fence":
        closed = all(b in body for a, b in roads if a in body)
        return "Unreachable" if start in body and goal not in body and closed else None
    return None


def forgeries(rng, report, names):
    kind, *body = report
    yield report
    for i in range(len(body)):
        yield (kind, *body[:i], *body[i + 1:])
        if kind == "Path":
            yield (kind, *body[:i], rng.choice(names), *body[i + 1:])
    if kind == "Path":
        yield (kind, *body[::-1])
    if kind == "Explored":
        yield (kind, *body, ("At", rng.choice(names), body[0][1]))
        yield (kind, ("At", rng.choice(names), rng.choice(names)), *body)
        yield (kind, *rng.sample(body, len(body)))
        i = rng.randrange(len(body))
        yield (kind, *body[:i], ("At", body[i][1], rng.choice(names)), *body[i + 1:])
        yield (kind, *body[:i], (*body[i], "more"), *body[i + 1:])
        yield (kind, *body, body[i])
        # the same places as a region, which needs no ways to them
        yield ("Fence", *(entry[1] for entry in body))
        yield ("Fence", *(entry[1] for entry in body[1:]))


def term(roads):
    return write(tuple(("Road", a, b) for a, b in sorted(roads)))


def finite_maps(lib, seeds):
    kinds = {}
    for seed in seeds:
        rng = random.Random(seed)
        names = [f"p{i}" for i in range(rng.randrange(3, 9))]
        roads = {(rng.choice(names), rng.choice(names)) for _ in range(rng.randrange(1, 12))}
        start, goal = rng.choice(names), rng.choice(names)
        budget = rng.choice([0, 1, 2, 3, 50])
        ask = f"(reach:explore {term(roads)} {start} {goal} {budget})"
        report, whole, elsewhere = lib.ask([ask, f"(reach:resume {term(roads)} {goal} {ask} 50)",
                                            f"(reach:explore {term(roads)} {rng.choice(names)} {goal} 50)"])
        seen = reachable(roads, start)
        kinds[report[0]] = kinds.get(report[0], 0) + 1
        if goal in seen:
            if whole[0] != "Path" or len(whole) != seen[goal] + 2:
                raise AssertionError((ask, whole))
        elif whole[0] != "Explored" or {entry[1] for entry in whole[1:]} != set(seen):
            raise AssertionError((ask, whole))
        # the budget counts the places whose roads are followed, and to be at the end all of them have to be
        if goal not in seen:
            same(ask, report[0], "Unfinished" if budget < len(seen) else "Explored")
        if budget == 50:
            same(ask, report, whole)
        elif report[0] == "Unfinished" and goal in reachable(roads, start) and seen[goal] == 0:
            raise AssertionError((ask, report))
        # the same report, forged reports, and the same reports about a map with more roads
        more = roads | {(rng.choice(names), rng.choice(names)) for _ in range(2)}
        tried = [(m, r) for m in (roads, more) for r in [*forgeries(rng, whole, names), elsewhere]]
        verdicts = lib.ask([f"(reach:check {term(m)} {start} {goal} {write(r)})" for m, r in tried]
                           + [f"(reach:check {term(roads)} {start} {goal} {write(report)})",
                              f"(reach:resume {term(more)} {goal} {write(whole)} 50)"])
        for (m, r), verdict in zip(tried, verdicts):
            wanted = judge(m, start, goal, r)
            shown = verdict if verdict in ("Reachable", "Unreachable") else None
            same((term(m), start, goal, r), shown, wanted)
        if report[0] == "Unfinished":
            same(ask, verdicts[-2], "Unknown")
        again, late = verdicts[-1], reachable(more, start)
        if judge(more, start, goal, again) != ("Reachable" if goal in late else "Unreachable"):
            raise AssertionError((term(more), start, goal, whole, again))
        # any list of entries is a hint: what the search makes of it is right for the present map
        other = {road for road in more if rng.random() < .7}
        hints = [r for r in forgeries(rng, whole, names) if r[0] == "Explored"]
        hints += [("Unfinished", ("Seen", *r[1:]), ("Next", *rng.sample(names, rng.randrange(3)))) for r in hints]
        for hint, went_on in zip(hints, lib.ask(
                [f"(reach:resume {term(other)} {goal} {write(hint)} 50)" for hint in hints])):
            entries = hint[1:] if hint[0] == "Explored" else hint[1][1:]
            tree = grown(other, entries)
            if tree:
                root = tree[0][1]
                same((term(other), goal, hint, went_on), judge(other, root, goal, went_on),
                     "Reachable" if goal in reachable(other, root) else "Unreachable")
            else:
                same((term(other), goal, hint), went_on, ("Malformed", hint))
    return kinds


# Maps given by schemas ----------------------------------------------------------

def matches(pattern, value, env):
    """One-way matching; variables of the value count as names of their own."""
    if isinstance(pattern, str) and pattern.startswith("$"):
        if pattern in env:
            return env if env[pattern] == value else None
        return {**env, pattern: value}
    if isinstance(pattern, tuple) and isinstance(value, tuple) and len(pattern) == len(value):
        for p, v in zip(pattern, value):
            env = matches(p, v, env)
            if env is None:
                return None
        return env
    return env if pattern == value else None


def replace(pattern, env):
    if isinstance(pattern, tuple):
        return tuple(replace(p, env) for p in pattern)
    return env.get(pattern, pattern) if isinstance(pattern, str) else pattern


def size(value):
    return 1 + sum(map(size, value)) if isinstance(value, tuple) else 1


def renamed(value):
    """Variables as constants, so that a value with variables can be matched."""
    if isinstance(value, tuple):
        return tuple(map(renamed, value))
    return "?" + value[1:] if isinstance(value, str) and value.startswith("$") else value


def fences(lib, seeds):
    shown = {"Unreachable": 0, "DoesNotFit": 0}
    for seed in seeds:
        rng = random.Random(seed)

        def place(depth, variables):
            if depth == 0 or rng.random() < .35:
                return rng.choice(["a", "b"] + variables * 2)
            if rng.random() < .25:
                return "both", place(depth - 1, variables), place(depth - 1, variables)
            return rng.choice(["f", "g"]), place(depth - 1, variables)

        roads = [(place(2, ["$x"]), place(2, ["$x"] if rng.random() < .7 else ["$x", "$y"]))
                 for _ in range(rng.randrange(1, 4))]
        start, goal = place(1, []), place(2, [])
        if seed % 2:
            region = [place(2, ["$z", "$w"]) for _ in range(rng.randrange(1, 5))]
        else:
            # the start and the ends of all roads always fit; sometimes one of them is forgotten
            region = [start] + [b for _, b in roads]
            if seed % 4:
                region.pop(rng.randrange(len(region)))
        region += rng.sample(region, rng.randrange(2) if region else 0)     # a pattern may stand twice
        ask = (f"(reach:check {write(tuple(('Road', a, b) for a, b in roads))} {write(start)} "
               f"{write(goal)} {write(('Fence', *region))})")
        verdict, = lib.ask([ask])
        inside = lambda value: any(matches(p, renamed(value), {}) is not None for p in region)
        if verdict == "Unreachable":
            shown["Unreachable"] += 1
            # follow the roads as far as they lead in many steps: always inside, never at the goal
            seen, queue = {start}, deque([start])
            while queue and len(seen) < 150:
                here = queue.popleft()
                if not inside(here) or here == goal:
                    raise AssertionError((ask, verdict, here))
                for a, b in roads:
                    env = matches(a, here, {})
                    if env is None:
                        continue
                    # an end that the beginning leaves open can be any place
                    for free in product(["a", "b", ("f", "b"), ("g", "a")], repeat=1):
                        there = replace(b, {"$x": free[0], "$y": free[0], **env})
                        if size(there) < 40 and there not in seen:
                            seen.add(there)
                            queue.append(there)
        else:
            shown["DoesNotFit"] += 1
            same(ask, verdict[0], "DoesNotFit")
            why = verdict[1]
            if why[0] == "Misses":
                same(ask, inside(start), False)
            elif why[0] == "Contains":
                same(ask, inside(goal), True)
            else:
                # the road that is named really is one, begins inside and ends outside every pattern
                _, here, there = why
                if not any(matches((a, b), (renamed(here), renamed(there)), {}) is not None for a, b in roads):
                    raise AssertionError((ask, why, "not a road of the map"))
                same((ask, why), (inside(here), inside(there)), (True, False))
    return shown


def open_goals(lib, seeds):
    """A goal with a variable stands for all its instances, in every kind of report."""
    for seed in seeds:
        rng = random.Random(seed)
        names = [(rng.choice(["at", "in", "Start", "None"]), i % 3) for i in range(rng.randrange(3, 8))]
        roads = {(rng.choice(names), rng.choice(names)) for _ in range(rng.randrange(1, 9))}
        start = rng.choice(names)
        seen = reachable(roads, start)
        head = f"{term(roads)} {write(start)}"
        whole, = lib.ask([f"(reach:explore {head} nowhere 50)"])
        same(head, (whole[0], {entry[1] for entry in whole[1:]}), ("Explored", set(seen)))
        for goal, instance in ((("at", "$k"), lambda p: p[0] == "at"), (("None", "$k"), lambda p: p[0] == "None"),
                               ("$k", lambda p: True)):
            goal_text = write(goal)
            verdict, = lib.ask([f"(reach:check {head} {goal_text} {write(whole)})"])
            same((head, goal, whole), verdict == "Unreachable", not any(map(instance, seen)))
            for place in seen:
                walk, = lib.ask([f"(reach:explore {head} {write(place)} 50)"])
                verdict, = lib.ask([f"(reach:check {head} {goal_text} {write(walk)})"])
                same((head, goal, walk), verdict == "Reachable", instance(place))


def odd_searches(lib):
    """A budget that is no positive number stops a search, and a list that no search has made has no way back."""
    endless = "((Road here (km 0)) (Road (km $n) (km (s $n))))"
    for question, wanted in [
            (f"(reach:explore {endless} here sea many)", "(Unfinished (Seen (At here here)) (Next here))"),
            (f"(reach:explore {endless} here sea -1)", "(Unfinished (Seen (At here here)) (Next here))"),
            ("(reach:resume ((Road a c)) b (Explored (At a b) (At b a)) 5)",
             "(Malformed (Explored (At a b) (At b a)))"),
            ("(reach:resume ((Road a c)) a (Explored (At a x)) 5)", "(Malformed (Explored (At a x)))"),
            # the places that wait are found again; the list of them is a hint too
            (f"(reach:resume {endless} sea (Unfinished (Seen (At here here)) (Next)) 1)",
             "(Unfinished (Seen (At (km 0) here) (At here here)) (Next (km 0)))"),
            ("(reach:resume ((Road a b) (Road a c)) c (Explored (At b a) (At a a)) 5)", "(Path a c)"),
            # the only road to the mill is gone, and what lay behind it with it
            ("(reach:resume ((Road mill sea)) sea (Explored (At mill here) (At here here)) 5)",
             "(Explored (At here here))"),
            ("(reach:resume ((Road a b)) c (Path a b) 5)", "(Path a b)"),
            ("(reach:resume ((Road a b)) c (Unfinished here there) 5)", "(Unfinished here there)")]:
        answer, = lib.ask([question])
        same(question, write(answer), wanted)


def malformed(lib):
    """What is no map, or no list of places, shows nothing."""
    for roads in ("(caost)", "(Road here sea)", "((Raod here sea))", "((Road here sea toll))", "caost"):
        for question in (f"(reach:explore {roads} here sea 9)",
                         f"(reach:check {roads} here sea (Explored (At here here)))",
                         f"(reach:check {roads} here sea (Fence here))",
                         f"(reach:check {roads} here sea (Path here sea))"):
            answer, = lib.ask([question])
            same(question, "Malformed" in write(answer), True)
    for question, wanted in [
            ("(reach:check ((Road here sea)) here sea (Explored here))", "(Rejected (Malformed here))"),
            ("(reach:check ((Road here (km $n)) (Road (km 7) sea)) here sea (Path here (km 7) sea))", "Reachable"),
            ("(reach:check ((Road here (km $n))) here sea (Path here sea))", "(Rejected (NoRoad here sea))"),
            ("(reach:check ((Road here (km $n))) here sea (Unbound here))", "Unknown"),
            ("(car-atom (reach:explore ((Road here (km 0)) (Road (km $n) (km (s $n)))) here sea -3))", "Unfinished"),
            ("(car-atom (reach:explore ((Road here (km 0)) (Road (km $n) (km (s $n)))) here sea 1.5))", "Unfinished")]:
        answer, = lib.ask([question])
        same(question, write(answer), wanted)
    # a variable is neither a road nor an entry nor a report, whatever it could become
    shape = "$x", ("$x", "here", "sea"), ("Road", "here"), ("$x",), ("Road", "$x"), ()
    questions = [given(f"(reach:{operation}", road) for road in shape for operation in (
        "check ({}) here sea (Path here sea))", "check ({}) here sea (Fence here))",
        "check ({}) here sea (Explored (At here here)))", "explore ({}) here sea 5)",
        "resume ({}) sea (Explored (At here here)) 5)")]
    for question, answer in zip(questions, lib.ask(questions)):
        same(question, answer[0] == "Malformed" or answer[:1] == ("Rejected",) and answer[1][0] == "Malformed", True)
    questions = [given("(reach:check ((Road here mill)) here sea {})", report) for report in (
        "$x", ("$x", "here"), ("$x", ("At", "here", "here")), ("Explored", "$x"), ("Explored", ("$x", "here", "here")),
        ("Explored", ("At", "mill", "here"), ("At", "$x", "$x")), ("Explored", ("At", "$x", "here"), ("At", "here", "here")),
        ("Path", "$x"), ("Path", "here", "$x"), (), "Path", ("Explored",), ("Path",), ("Fence",))]
    for question, answer in zip(questions, lib.ask(questions)):
        same(question, answer[0] in ("Rejected", "DoesNotFit"), True)
    # right in every other way: only the word at its head is missing, or its places are not all given
    questions = {given("(reach:check ((Road here mill)) here {} {})", goal, report): wanted for goal, report, wanted in (
        ("mill", ("Path", "here", "mill"), "Reachable"), ("mill", ("$x", "here", "mill"), ("Rejected", "NoReport")),
        ("sea", ("Fence", "here", "mill"), "Unreachable"), ("sea", ("$x", "here", "mill"), ("Rejected", "NoReport")),
        ("sea", ("Explored", ("At", "mill", "here"), ("At", "here", "here")), "Unreachable"),
        ("sea", ("$x", ("At", "mill", "here"), ("At", "here", "here")), ("Rejected", "NoReport")))}
    for (question, wanted), answer in zip(questions.items(), lib.ask(list(questions))):
        same(question, answer, wanted)
    # the finished search from another place, although it came through this one
    answer, = lib.ask(["(reach:check ((Road here mill)) mill sea (Explored (At mill here) (At here here)))"])
    same("another start", answer, ("Rejected", ("Misses", "mill")))
    open_road = "(reach:check ((Road here (km $y))) here sea "
    for report, wanted in [("(Fence here (km $x))", "Unreachable"),
                           ("(Explored (At (km $x) here) (At here here))", "(Rejected (Unbound (At (km $) here)))")]:
        answer, = lib.ask([open_road + report + ")"])
        same(report, write(plain(answer)), wanted)
    # an end that the map leaves open is a road all the same
    for question, wanted in [
            ("(reach:check ((Road here $x)) here sea (Path here sea))", "Reachable"),
            ("(reach:check ((Road here $x)) here sea (Explored (At here here)))", None),
            ("(reach:check (($x here sea)) here sea (Path here sea))", None)]:
        answer, = lib.ask([question if "(($x" not in question else given(
            "(reach:check ({}) here sea (Path here sea))", ("$x", "here", "sea"))])
        same(question, answer if answer == "Reachable" else None, wanted)
    # places with variables: whatever the reason, nothing is shown about an instance that can be reached
    question = ("(reach:check ((Road (km $x) (town $x))) (km $n) (town 3) "
                "(Explored (At (town $n) (km $n)) (At (km $n) (km $n))))")
    answer, = lib.ask([question])
    same(question, answer[0], "Rejected")


def narrow_fences(lib):
    """Regions that look right: a road leads to more places than its pattern shows."""
    cases = [
        ("((Road here $x))", "here", "sea", "(Fence here)", False),
        ("((Road here $x))", "here", "sea", "(Fence here here)", False),
        ("((Road (at $x) (at $y)))", "(at 0)", "sea", "(Fence (at 0) (at 1) (at 0))", False),
        ("((Road (at $x) (at $y)))", "(at 0)", "sea", "(Fence (at $z))", True),
        ("((Road here (both $x $y)))", "here", "sea", "(Fence here (both $z $z))", False),
        ("((Road here (both $x $x)))", "here", "sea", "(Fence here (both $z $w))", True),
        ("((Road here (km 0)) (Road (km $n) (km (s $n))))", "here", "sea", "(Fence here (km $n))", True),
        ("((Road here (km 0)) (Road (km $n) (km (s $n))))", "here", "sea", "(Fence here (km 0))", False),
        ("((Road here (km 0)) (Road (km $n) (km (s $n))))", "here", "(km (s 0))", "(Fence here (km $n))", False),
        ("((Road here (km 0)) (Road (km $n) (km (s $n))) (Road (km (s 0)) sea))", "here", "sea",
         "(Fence here (km $n))", False),
        ("((Road mill lake))", "here", "sea", "(Fence mill lake)", False),
        # a start with variables stands for all its instances
        ("((Road (at 1) sea))", "(at $n)", "sea", "(Fence (at 0))", False),
        ("((Road (at 1) sea))", "(at $n)", "lake", "(Fence (at 0) sea)", False),
        ("((Road (at 1) sea))", "(at $n)", "lake", "(Fence (at $n) sea)", True),
    ]
    verdicts = lib.ask([f"(reach:check {roads} {start} {goal} {fence})" for roads, start, goal, fence, _ in cases])
    for case, verdict in zip(cases, verdicts):
        same(case, verdict == "Unreachable", case[-1])


# Agents and sources ---------------------------------------------------------------

def truth(view):
    return tuple({"True": True, "False": False, "Undecided": None}[answer] for answer in view)


def standing(steps):
    """Told at some step, and taken back at no later one."""
    return [step[1][1] for i, step in enumerate(steps)
            if step[0] == "Tell" and ("TakeBack", i) not in steps[i + 1:]]


def lawful(laws, view):
    """Some way to answer the open questions satisfies all laws."""
    return any(all(any(whole[q] != (b == "True") for q, b in law) for law in laws)
               for whole in product(*[[False, True] if answer is None else [answer] for answer in view]))


def specialist(laws, m, groups):
    possible = [v for v in product([False, True], repeat=m) if lawful(laws, v)]

    def order(part):
        rank = 0
        for bit in part:
            rank = 2 * rank + (bit if rank % 2 == 0 else 1 - bit)
        return rank

    view = [False] * m
    for group in groups:
        if possible:
            best = min((tuple(v[q] for q in group) for v in possible), key=order)
            for q, bit in zip(group, best):
                view[q] = bit
    return tuple(view)


def shown(laws, m):
    """The answers on which all lawful views agree; None where they differ."""
    possible = [v for v in product([False, True], repeat=m) if lawful(laws, v)]
    answers = [{v[q] for v in possible} for q in range(m)]
    return tuple(a.pop() if len(a) == 1 else None for a in answers)


def plays(lib, seeds):
    played = 0
    for seed in seeds:
        rng = random.Random(seed)
        m = rng.choice([1, 2, 3])
        names = {False: "False", True: "True"}

        def law():
            asked = rng.sample(range(m), rng.randrange(1, m + 1))
            return "Never", tuple((q, names[rng.random() < .5]) for q in asked)

        coin = rng.randrange(10 ** 6)
        steps, told = [], []
        for i in range(rng.randrange(1, 9)):
            if told and rng.random() < .25:
                steps.append(("TakeBack", told.pop(rng.randrange(len(told)))))
            elif rng.random() < .1:
                steps.append("Quiet")
            else:
                told.append(i)
                steps.append(("Tell", law()))
        questions = list(range(m))
        rng.shuffle(questions)
        cut = rng.randrange(1, m + 1)
        groups = [tuple(g) for g in (questions[:cut], questions[cut:]) if g]
        views = f"(minds:reflected {m})"
        drawn = f"(minds:drawn {coin} {views})"
        agents = [f"(minds:holding {views})", f"(minds:holding {drawn})",
                  f"(minds:specialists {m} {write(tuple(groups))})", f"(minds:stubborn {write(('False',) * m)})",
                  f"(minds:shown {views})"]
        sources = [f"(minds:listed {write(tuple(steps))})", f"(minds:contrary {views})"]
        rounds = 2 ** m + 2
        asked = [f"(minds:play {a} {s} {rounds})" for a in agents for s in sources]
        answers = lib.ask([views, drawn] + [f"(let $p {q} (Record $p (minds:account $p)))" for q in asked])
        reflected, order = (tuple(map(truth, views)) for views in answers[:2])
        if any(sum(a != b for a, b in zip(u, v)) != 1 for u, v in zip(reflected, reflected[1:])):
            raise AssertionError(reflected)
        same(views, set(reflected), set(product([False, True], repeat=m)))
        same(drawn, sorted(order), sorted(reflected))
        for question, (_, play, account) in zip(asked, answers[2:]):
            played += 1
            _, said, held = play
            held = [truth(view) for view in held]
            same(question, (len(said), len(held)), (rounds, rounds + 1))
            if "listed" in question:
                same(question, said, tuple(steps[:rounds]) + ("Quiet",) * (rounds - len(steps)))
            # the agent did what it says it does
            for n, view in enumerate(held):
                laws = standing(said[:n])
                if "stubborn" in question:
                    wanted = (False,) * m
                elif "specialists" in question:
                    wanted = specialist(laws, m, groups)
                elif "minds:shown" in question:
                    wanted = shown(laws, m)
                else:
                    tried = order if "drawn" in question else reflected
                    wanted = next((v for v in tried if lawful(laws, v)), tried[0])
                same((question, n), view, wanted)
            # and paid what the account says
            moves = [(u, v) for u, v in zip(held, held[1:]) if u != v]
            each = tuple(sum(u[q] != v[q] for u, v in moves) for q in range(m))
            laws = standing(said)
            _, (_, total), (_, answers_), verdict = account
            same(question, (total, answers_), (len(moves), each))
            same(question, verdict == "Lawful", lawful(laws, held[-1]))
            if verdict not in ("Lawful", "NoCompletion") and lawful([verdict[1][1]], held[-1]):
                raise AssertionError((question, verdict))
            # what the theorems say about these agents
            if "contrary" in question:
                if "holding" in question:
                    same(question, (total, verdict), (2 ** m - 1, "Lawful"))
                if question.startswith(f"(minds:play (minds:holding {views})"):
                    same(question, each, tuple(2 ** q for q in range(m)))
                elif "stubborn" in question:
                    same(question, verdict[0], "Breaks")
                elif "minds:shown" in question:
                    same(question, (total, set(said)), (0, {"Quiet"}))
            elif any(lawful(laws, v) for v in reflected) and not any(s[0] == "TakeBack" for s in steps):
                most = 2 if f"(minds:holding {views})" in question else 1 if "minds:shown" in question else None
                if most and any(paid > most ** q for q, paid in enumerate(each)):
                    raise AssertionError((question, each))
    return played


def records(lib):
    """Broken records are not accounts."""
    for play, wanted in [
            ("(Play ((Tell (Never ((0 False)))) Quiet) ((False) (False)))", "(Malformed (Steps 2) (Views 2))"),
            ("(Play () ())", "(Malformed (Steps 0) (Views 0))"),
            ("(Play ((TakeBack 1) (Tell (Never ((0 False))))) ((False) (False) (False)))",
             "(Account (Views 0) (Answers (0)) (Breaks (Never ((0 False)))))"),
            ("(Play ((Tell (Never ((5 True))))) ((False) (False)))",
             "(Account (Views 0) (Answers (0)) (Unanswered (Never ((5 True)))))"),
            ("(Play ((Tell (Never ((-1 False))))) ((False) (False)))", "(Malformed (Step (Tell (Never ((-1 False))))))"),
            ("(Play (None) ((False) (False)))", "(Malformed (Step None))"),
            ("(Play (Quiet) (None (False)))", "(Malformed (View None))"),
            ("(Play (Quiet) (Fine (False)))", "(Malformed (View Fine))"),
            ("(Play (Quiet) ((Wrong None) (False)))", "(Malformed (View (Wrong None)))"),
            ("(Play ((TakeBack bogus)) ((False) (False)))", "(Malformed (Step (TakeBack bogus)))"),
            ("(Play (Quiet (TakeBack 0)) ((Undecided) (Undecided) (Undecided)))",
             "(Account (Views 0) (Answers (0)) Lawful)"),
            ("(Play foo ((False)))", "(Malformed (Steps foo))"),
            ("(Play () foo)", "(Malformed (Views foo))"),
            ("(Play () (()))", "(Account (Views 0) (Answers ()) Lawful)"),
            ("(Play ((Tel (Never ((0 False))))) ((False) (False)))", "(Malformed (Step (Tel (Never ((0 False))))))"),
            ("(Play ((Tell (Never ((0 False))) now)) ((False) (False)))",
             "(Malformed (Step (Tell (Never ((0 False))) now)))"),
            ("(Play ((Tell (Never (0 False)))) ((False) (False)))", "(Malformed (Step (Tell (Never (0 False)))))"),
            ("(Play (Quiet Quiet) ((False) (False True) (False)))", "(Malformed (View (False True)))"),
            ("(Play ((Tell (Never ((0 True))))) ((yes) (yes)))", "(Malformed (View (yes)))"),
            ("(Play (Quiet) (False False))", "(Malformed (View False))"),
            # an open question: some answer must be left
            ("(Play ((Tell (Never ((0 True) (1 True))))) ((True Undecided) (True Undecided)))",
             "(Account (Views 0) (Answers (0 0)) Lawful)"),
            ("(Play ((Tell (Never ((0 True) (1 True)))) (Tell (Never ((0 True) (1 False))))) "
             "((True Undecided) (True Undecided) (True Undecided)))", "(Account (Views 0) (Answers (0 0)) NoCompletion)")]:
        answer, = lib.ask([f"(minds:account {play})"])
        same(play, write(answer), wanted)


def natural(n):
    return isinstance(n, int) and n >= 0


def is_step(step):
    if step == "Quiet":
        return True
    if not isinstance(step, tuple) or len(step) != 2:
        return False
    kind, body = step
    if kind == "TakeBack":
        return natural(body)
    return (kind == "Tell" and isinstance(body, tuple) and len(body) == 2 and body[0] == "Never"
            and isinstance(body[1], tuple)
            and all(isinstance(x, tuple) and len(x) == 2 and natural(x[0]) and x[1] in ("True", "False")
                    for x in body[1]))


def odd_records(lib, seeds):
    """Records with strange parts: each is named, or the play is counted, and nothing passes for what it could become."""
    strange_steps = ["None", "Fine", "Quite", "$s", (), 7, "True", ("Wrong", "Quiet"), ("Some", "Quiet"), ("$f", 0),
                     ("TakeBack", "bogus"), ("TakeBack", -1), ("TakeBack", 0.5), ("TakeBack", 1.0), ("TakeBack", "$n"),
                     ("TakeBack",), ("TakeBack", 0, 1), ("Tell", "$law"), ("Tell", ("$never", ((0, "True"),))),
                     ("Tell", ("Never", "$p")), ("Tell", ("Never", ("$x",))), ("Tell", ("Never", (("$q", "True"),))),
                     ("Tell", ("Never", ((0, "$b"),))), ("Tell", ("Never", ((0, "Undecided"),))),
                     ("Tell", ("Never", ((0.5, "True"),))), ("Tell", ("Never", ((0, "True", "True"),)))]
    strange_views = ["None", "Fine", "$v", ("$b",), ("Wrong", "True"), ("yes",), "True", ("True",) * 5]
    broken = 0
    for seed in seeds:
        rng = random.Random(seed)
        m = rng.choice([1, 2])
        steps = [rng.choice(["Quiet", ("TakeBack", rng.randrange(6)), ("TakeBack", rng.randrange(6)),
                             ("Tell", ("Never", ((rng.randrange(m), rng.choice(["True", "False"])),)))])
                 for _ in range(rng.randrange(1, 6))]
        views = [tuple(rng.choice(["True", "False", "Undecided"]) for _ in range(m)) for _ in range(len(steps) + 1)]
        if rng.random() < .6:
            steps[rng.randrange(len(steps))] = rng.choice(strange_steps)
        if rng.random() < .3:
            views[rng.randrange(len(steps))] = rng.choice(strange_views)
        bad_step = next((x for x in steps if not is_step(x)), None)
        bad_view = next((x for x in views if not (isinstance(x, tuple) and len(x) == m and all(
            a in ("True", "False", "Undecided") for a in x))), None)
        account, numbered = lib.ask([given("(minds:account (Play {} {}))", tuple(steps), tuple(views)),
                                     given("(minds:standing-at {})", tuple(steps))])
        heard = [x if is_step(x) else "Quiet" for x in steps]
        same(steps, numbered, tuple((i, x[1]) for i, x in enumerate(heard)
                                    if x[0] == "Tell" and ("TakeBack", i) not in heard[i + 1:]))
        broken += bad_step is not None or bad_view is not None
        if bad_step is not None:
            same((steps, views), plain(account), ("Malformed", ("Step", plain(bad_step))))
        elif bad_view is not None:
            same((steps, views), plain(account), ("Malformed", ("View", plain(bad_view))))
        else:
            held = [truth(view) for view in views]
            _, (_, total), (_, each), verdict = account
            same((steps, views), (total, each),
                 (sum(u != v for u, v in zip(held, held[1:])),
                  tuple(sum(u[q] != v[q] for u, v in zip(held, held[1:])) for q in range(m))))
            same((steps, views), verdict == "Lawful", lawful(standing(steps), held[-1]))
    return broken


def coins(lib):
    """All orders of trying four views, against every order of excluding three of them."""
    views = list(product(["False", "True"], repeat=2))
    for removal in permutations(views):
        source = f"(minds:listed {write(tuple(('Tell', ('Never', tuple(enumerate(v)))) for v in removal[:3]))})"
        accounts = lib.ask([f"(minds:account (minds:play (minds:holding {write(order)}) {source} 4))"
                            for order in permutations(views)])
        same(source, sum(account[1][1] for account in accounts), 26)
        same(source, {account[3] for account in accounts}, {"Lawful"})


def places(lib):
    """Asking the questions in another order gives each of them the price of its place: 1, 2, 4, ..."""
    for m in (2, 3, 4):
        orders = list(permutations(range(m)))
        views = f"(minds:reflected {m})"
        accounts = lib.ask([
            f"(minds:account (minds:play (minds:holding (map-atom {views} $v (minds:project {write(place)} $v))) "
            f"(minds:contrary {views}) {2 ** m - 1}))" for place in orders])
        for place, (_, _, (_, each), verdict) in zip(orders, accounts):
            same(place, (each, verdict), (tuple(2 ** p for p in place), "Lawful"))


def walks(lib, seeds):
    """If only some views are possible, the least price is the length of the shortest walk through them."""
    def length(walk):
        return sum(a != b for u, v in zip(walk, walk[1:]) for a, b in zip(u, v))

    for seed in seeds:
        rng = random.Random(seed)
        m = rng.choice([2, 3])
        possible = rng.sample(list(product(["False", "True"], repeat=m)), rng.randrange(1, min(5, 2 ** m) + 1))
        orders = [min(permutations(possible), key=length), tuple(possible)]
        accounts = lib.ask([f"(minds:account (minds:play (minds:holding {write(order)}) "
                            f"(minds:contrary {write(order)}) {len(possible)}))" for order in orders])
        paid = [sum(each) for _, _, (_, each), _ in accounts]
        same(possible, paid[0], length(orders[0]))
        if paid[1] < paid[0]:
            raise AssertionError((possible, paid))


def credences(lib, seeds):
    for seed in seeds:
        rng = random.Random(seed)
        m = rng.choice([2, 3, 4])
        laws = tuple(("Never", tuple((q, rng.choice(["False", "True"])) for q in rng.sample(range(m), 2)))
                     for _ in range(rng.randrange(4)))
        q = rng.randrange(m)
        got, = lib.ask([f"(minds:credence (minds:reflected {m}) {write(laws)} {q})"])
        left = [v for v in product([False, True], repeat=m) if lawful([law[1] for law in laws], v)]
        same((laws, q), got, (sum(v[q] for v in left), len(left)))


def asked_maps(lib, seeds):
    """A map that can only be asked gives the same reports, no place is asked twice, and silence shows nothing."""
    for seed in seeds:
        rng = random.Random(seed)
        names = [f"p{i}" for i in range(rng.randrange(3, 9))]
        draw = lambda: {(rng.choice(names), rng.choice(names)) for _ in range(rng.randrange(1, 12))}
        roads, other, start, goal = draw(), draw(), rng.choice(names), rng.choice(names)
        budget = rng.choice([0, 1, 2, 50])
        logged = lambda m, question: (
            f"(let $log (new-space) (let $map (reach:asked {term(m)} (fn place (add-atom $log (Look place)))) "
            f"(let $report {question} (let* ("
            + " ".join(f"($n{i} (size-atom (collapse (match $log (Look p{i}) yes))))" for i in range(len(names)))
            + ") (Both $report (" + " ".join(f"$n{i}" for i in range(len(names))) + "))))))")
        whole, = lib.ask([f"(reach:explore {term(roads)} {start} {goal} 50)"])
        hint = whole if whole[0] == "Explored" else ("Explored", ("At", start, start))
        questions = [(roads, "(reach:explore {} " + f"{start} {goal} {budget})"),
                     (other, "(reach:resume {} " + f"{goal} {write(hint)} {budget})"),
                     (roads, "(reach:check {} " + f"{start} {goal} {write(whole)})"),
                     (other, "(reach:check {} " + f"{start} {goal} {write(whole)})")]
        told = lib.ask([q.format(term(m)) for m, q in questions])
        heard = lib.ask([logged(m, q.format("$map")) for m, q in questions])
        for (m, q), one, (_, two, looks) in zip(questions, told, heard):
            same((seed, q, "asked"), two, one)
            if max(looks) > 1:
                raise AssertionError((seed, q, "looks twice", looks))
        if budget and start != goal and not any(heard[0][2]):
            raise AssertionError((seed, "a search without a look", heard[0]))
        # a fence speaks about all roads, and a map that is asked tells about single places
        same("fence", lib.ask([f"(reach:check (reach:asked {term(roads)} (fn place Noted)) {start} {goal} (Fence $x))"])[0], "Unknown")
        # one place says nothing: then nothing is shown about what lies behind it
        mute = rng.choice(names)
        silent = f"(Asked (fn place (if (== place {mute}) Silence (reach:next {term(roads)} place))))"
        report, verdict = lib.ask([f"(reach:explore {silent} {start} {goal} 50)",
                                   f"(reach:check {silent} {start} {goal} {write(whole)})"])
        seen = reachable({(a, b) for a, b in roads if a != mute}, start)
        if mute not in seen:
            allowed = {whole[0]}
        elif goal in seen:                 # the way may be found before the silent place is asked
            allowed = {"Path"} if seen[goal] <= seen[mute] else {"Path", "Unbound"}
        else:
            allowed = {"Unbound"}
        if report[0] not in allowed or mute in seen and verdict == "Unreachable":
            raise AssertionError((seed, "silence is no evidence", mute, report, verdict))


INTENTIONS = ROOT / "examples/relay/intentions.metta"


def intentions(lib, seeds):
    """Random plans in random gardens.  Whether a plan comes back, where and with which question is
    worked out here by walking; Relay carries it out and also looks ahead."""
    example = INTENTIONS.read_text()
    run = subprocess.run([str(lib.binary), "--quiet", "--lang", "relay", str(INTENTIONS)], cwd=ROOT,
                         capture_output=True, text=True, timeout=30)
    shown = [read(line[1:-1]) for line in run.stdout.splitlines()]
    same("example", (len(shown), run.returncode), (8, 0))
    same("example", [shown[i] for i in (0, 1, 3, 5, 6, 7)],
         [("Back", (2, 4), ("climb", "Exit")), ("Back", (1, 4), ("climb", "Exit")), "Reachable", "Unreachable",
          ("Back", (1, 3), ("climb", "Key")), ("Back", (2, 4), ("climb", "Exit"))])
    same("example", (shown[2][0], shown[4][0]), ("Path", "Explored"))
    machine = [part for part in re.split(r"\n(?=\(=|!|;)", example)
               if re.match(r"\(= \((step|carry-out|ahead|forecast|returns\?) ", part)]
    ways, kept = {"up": (0, 1), "right": (1, 0), "down": (0, -1), "left": (-1, 0)}, [0, 0]
    program, wanted = [lib.head, *machine], []
    for seed in seeds:
        rng = random.Random(seed)
        places = list(product(range(3), repeat=2))
        roads = {(p, w): (p[0] + x, p[1] + y) for p in places for w, (x, y) in ways.items()
                 if (p[0] + x, p[1] + y) in places and rng.random() < .6}
        signs = {p: rng.choice(("Key", "Exit")) for p in places if rng.random() < .15}
        plan = {seen: rng.choice(list(ways)) for seen in ("Clear", "Wall", "Key") if rng.random() < .8}
        now, been = ((0, 0), "Clear"), []
        while now not in been and now[1] in plan:
            been.append(now)
            there = roads.get((now[0], plan[now[1]]))
            now = (now[0], "Wall") if there is None else (there, signs.get(there, "Clear"))
        program += [f"(= (land{seed} {write(p)} {w}) {write(q)})" for (p, w), q in roads.items()]
        program += [f"(= (sign land{seed} {write(p)}) {s})" for p, s in signs.items()]
        program += [f"(= (plan{seed} {seen}) (Go {w}))" for seen, w in plan.items()]
        start = f"plan{seed} land{seed} (At (0 0) Clear)"
        ends = now[1] not in plan
        kept[ends] += 1
        program.append(f"!(returns? {start})")
        wanted.append("Reachable" if ends else "Unreachable")
        if ends:
            program.append(f"!(carry-out {start})")
            wanted.append(("Back", now[0], (f"plan{seed}", now[1])))
    run = subprocess.run([str(lib.binary), "--quiet", "--lang", "relay", "-e", "\n".join(program)],
                         capture_output=True, text=True, timeout=60)
    same("intentions", [read(line[1:-1]) for line in run.stdout.splitlines()][-len(wanted):], wanted)
    if not all(kept):
        raise AssertionError(("only one kind of plan", kept))
    return kept


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--reach", type=Path, help="another version of lib/relay_reach.metta")
    parser.add_argument("--minds", type=Path, help="another version of lib/relay_minds.metta")
    parser.add_argument("--seeds", type=int, default=150)
    opts = parser.parse_args()
    maps = Library(opts.binary, "reach", opts.reach)
    kinds = finite_maps(maps, range(opts.seeds))
    narrow_fences(maps)
    malformed(maps)
    odd_searches(maps)
    asked_maps(maps, range(opts.seeds // 3))
    open_goals(maps, range(opts.seeds // 5))
    shown = fences(maps, range(4 * opts.seeds))
    walked = intentions(maps, range(opts.seeds // 3))
    minds = Library(opts.binary, "minds", opts.minds)
    played = plays(minds, range(opts.seeds))
    records(minds)
    broken = odd_records(minds, range(2 * opts.seeds))
    coins(minds)
    places(minds)
    walks(minds, range(opts.seeds // 3))
    credences(minds, range(opts.seeds // 3))
    print(f"PASS: {opts.seeds} maps {kinds}, fences {shown}, {played} plays, {broken} broken records, "
          f"{sum(walked)} intentions, {walked[1]} of which come back, "
          f"576 plays with coins; "
          f"{maps.asked + minds.asked} questions")


if __name__ == "__main__":
    main()
