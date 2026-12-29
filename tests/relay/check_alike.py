#!/usr/bin/env python3
"""Places that are alike: judged by an independent model of random programs, and by the calculus on compiled ones.

A program has nested binders, a bag, a set, a row, a hall whose workers share tools, boxes that shut, and rules that grow,
delete, look at an order or ask a judgment.  The model here runs it on every term it can reach.  The central question is
about meaning only: two terms that the library takes to be one must have the same next terms, up to the same identification.
Then every search, every way that was lifted back, every exact goal and all evidence is compared with the full enumeration.
For programs that the compiler writes for the presentations beside the tests, the calculus itself is run step by step.
"""
import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations
from pathlib import Path
import random
import re
import subprocess
import tempfile

from check_community import Story

ROOT = Path(__file__).resolve().parents[2]
PLACES = ("P0", "P1", "P2", "R0", "R1")
CONSTANTS = ("a", "b", "c", "Nil", "Tool", "Worn")
BAGS, SETS = ("Heap", "Hall", "Soup"), ("Kinds",)


# Terms: (HEAD PART ...), a bound variable is (# DEPTH), and (^ BODY) binds one ----------------

def tidy(t):
    """Members of a bag have no order, and those of a set no number either.  A soup in a soup is one soup, nil is the
    empty one, and a soup of one is its member."""
    if t[0] == "#":
        return t
    parts = [tidy(x) for x in t[1:]]
    if t[0] in SETS:
        parts = set(parts)
    if t[0] == "Soup":
        parts = [y for x in parts for y in (x[1:] if x[0] == "Soup" else [x]) if y != ("Nil",)]
        if len(parts) < 2:
            return parts[0] if parts else ("Nil",)
    return (t[0], *(sorted(parts, key=repr) if t[0] in BAGS + SETS else parts))


def lower(t, depth):
    """The body of a binder whose variable it does not mention, without that binder."""
    return ("#", t[1] - (t[1] > depth)) if t[0] == "#" else (t[0], *(lower(x, depth) for x in t[1:]))


def match(p, t, found):
    """All ways in which a pattern fits; (? X) is a variable, and (?* R) takes the other members."""
    if p[0] == "?":
        if p[1] not in found:
            yield {**found, p[1]: t}
        elif found[p[1]] == t:
            yield found
    elif t[0] != "#" and p[0] == t[0]:
        rest = p[-1] if len(p) > 1 and p[-1][0] == "?*" else None
        members = p[1:-1] if rest else p[1:]
        if p[0] == "Row":                   # a pattern of a row takes the first ones
            if len(members) <= len(t) - 1 and (rest or len(members) == len(t) - 1):
                ways = [found]
                for m, x in zip(members, t[1:]):
                    ways = [w2 for w in ways for w2 in match(m, x, w)]
                yield from ({**w, rest[1]: t[1 + len(members):]} if rest else w for w in ways)
        elif p[0] in BAGS:
            for chosen in permutations(range(1, len(t)), len(members)):
                if not rest and len(chosen) != len(t) - 1:
                    continue
                ways = [found]
                for m, i in zip(members, chosen):
                    ways = [w2 for w in ways for w2 in match(m, t[i], w)]
                others = tuple(t[i] for i in range(1, len(t)) if i not in chosen)
                yield from ({**w, rest[1]: others} if rest else w for w in ways)
        elif len(p) == len(t):
            ways = [found]
            for a, b in zip(p[1:], t[1:]):
                ways = [w2 for w in ways for w2 in match(a, b, w)]
            yield from ways


def fill(p, found, depth):
    if p[0] == "?":
        return found[p[1]]
    if p[0] == "new":
        return ("#", depth)
    parts = []
    for x in p[1:]:
        parts.extend(found[x[1]] if x[0] == "?*" else [fill(x, found, depth)])
    return (p[0], *parts)


class Program:
    def __init__(self, rules, frames, typed):
        self.rules, self.frames, self.typed = rules, frames, typed      # rules: name, left, right, premise
        self.names = {}                         # other names for a head, by an equation of the program
        self.carried = ()                       # bags and sets that are written with their carrier, as the compiler does
        self.own = {}                           # and carriers of the calculus itself, bag and set, which need no declaration
        self.together = False                   # two rules written as one rewrite with two instances
        self.extra = []                         # forms that change nothing
        self.sorts = False                      # names and terms are two sorts

    def holds(self, premise, found):
        return premise is None or premise == "lit" or premise[0] == "ready" and found[premise[1]] == ("a",)

    def open(self, head, port):
        return (head, None) in self.frames or (head, port) in self.frames

    def steps(self, t, depth=0):
        if t[0] == "#":
            return set()
        out = set()
        for name, left, right, premise in self.rules:
            if name == "unused":
                if t[0] == "Under" and depth not in free(t[1]):
                    out.add(tidy(lower(t[1][1], depth)))
            else:
                out |= {tidy(fill(right, w, depth)) for w in match(left, t, {}) if self.holds(premise, w)}
        for i in range(1, len(t)):
            if not self.open(t[0], i - 1):
                continue
            part, below = t[i], depth
            while part[0] == "^":           # a frame leads below all binders of a row
                part, below = part[1], below + 1
            for new in self.steps(part, below):
                for _ in range(below - depth):
                    new = ("^", new)
                out.add(tidy((*t[:i], new, *t[i + 1:])))
                if t[0] in SETS:
                    out.add(tidy((*t, new)))
        return out

    def reach(self, start, limit):
        """All terms that can be reached, with those before them, or None if there are more than that."""
        before, todo = {start: start}, [start]
        for t in todo:
            for u in sorted(self.steps(t), key=repr):
                if u not in before:
                    if len(before) >= limit:
                        return None
                    before[u] = t
                    todo.append(u)
        return before

    # As text for the calculus ---------------------------------------------------------------

    def sort(self, h):
        """If names and terms are two sorts, R0 and R1 make names, and a box holds one."""
        return "Name" if self.sorts and h in ("a", "b", "c", "R0", "R1") else "Term"

    def head(self, h):
        return f'"{h}"' if self.typed else self.own.get(h, h)

    def members(self, h, parts):
        """The members of a bag or a set, in a carrier of their own if this is how the program writes them."""
        return [f'((Hash{"Set" if h in SETS else "Bag"} "Term") {" ".join(parts)})'] if h in self.carried else parts

    def pattern(self, p):
        if p[0] in ("?", "?*"):
            return f"${p[1]}" if p[0] == "?" else f"(@rest ${p[1]})"
        if p[0] in self.carried:
            return f'("{p[0]}" {f"${p[1][1]}" if len(p) == 2 and p[1][0] == "?*" else self.members(p[0], [*map(self.pattern, p[1:])])[0]})'
        if p[0] == "^":
            return f"(z. {self.pattern(p[1])})"
        return "z" if p[0] == "new" else "(" + " ".join([self.head(p[0]), *map(self.pattern, p[1:])]) + ")"

    def spell(self, t, rng, names=()):
        """The term with bound names chosen at random, also names that are used again further in."""
        if t[0] == "#":
            return names[t[1]]
        if t[0] == "^":
            used = {names[d] for d in free(t[1]) if d < len(names)}
            name = rng.choice([n for n in ("x", "y", "z", "u", "v", "w") if n not in used][:3])
            return f"({name}. {self.spell(t[1], rng, (*names, name))})"
        parts = [self.spell(x, rng, names) for x in t[1:]]
        if t[0] == "Soup" and rng.random() < .5:            # the same soup, not as short as it could be
            parts = [f"({self.head('Soup')} {' '.join(parts[:2])})", *parts[2:], f"({self.head('Nil')})"]
        if t[0] in SETS and rng.random() < .5:              # the same set, with a member written twice
            parts.append(self.spell(t[1], rng, names))
        if t[0] in BAGS + SETS:
            rng.shuffle(parts)
        text = "(" + " ".join([self.head(rng.choice((t[0], *(self.names.get(t[0], ()) if len(t) == 2 else ())))), *self.members(t[0], parts)]) + ")"
        return f"({self.head('Soup')} {text})" if rng.random() < .04 and self.sort(t[0]) == "Term" else text      # a soup of one

    def text(self):
        forms = ["(step one)", "(native-binder lam)"]
        arity = {**dict.fromkeys(CONSTANTS, 0), "Ask": 1, "P0": 1, "P1": 1, "P2": 1, "R0": 2, "R1": 2, "Pair": 2, "Twin": 2,
                 "Open": 1, "Shut": 1, "Door": 1, "Box": 1, "New": 1}
        if self.typed:
            words = (*PLACES, "Ask", "Door", "New", "Box") if self.sorts else ()
            for h, n in arity.items():
                forms += [f'(result-sort "{h}" "{self.sort(h)}")']
                forms += [f'(congruence "{h}" {i} "{"Name" if h in words else "Term"}")' for i in range(n)]
            bound = "Name" if self.sorts else "Term"
            forms += ['(result-sort "Fun" "Term")', f'(congruence "Fun" 0 (Arrow "{bound}" (Arrow "{bound}" "Term")) (body "{bound}"))',
                      '(result-sort "Row" "Term")', '(collection "Row" vec (rest (Vec "Term")) (sort "Term"))']
            for h in ("Under", *BAGS, *SETS):
                forms.append(f'(result-sort "{h}" "Term")')
            forms.append(f'(congruence "Under" 0 (Arrow "{bound}" "Term") (body "{bound}"))')
            for h in BAGS + SETS:
                kind, carrier = ("bag", '(HashBag "Term")') if h in BAGS else ("set", '(HashSet "Term")')
                laws = ' flatten (unit ("Nil"))' if h == "Soup" else ""
                forms.append(f'(congruence "{h}" 0 {carrier})' if h in self.carried else f'(collection "{h}" {kind} (rest {carrier}) (sort "Term"){laws})')
            forms += ["(object-signature)", *(f"(mode {j} (in) (out) (sorts))" for j in ("lamp", "key", "lit", "never", "dark")),
                      '(mode good (in $p) (out) (sorts "Term"))', '(mode ready (in $p) (out) (sorts "Term"))',
                      "(infer Lamp --- (lamp))", "(infer Key (lamp) --- (key))", "(infer Lit (key) --- (lit))",
                      "(infer Dark (never) --- (dark))", '(infer Good --- (good ("a")))', '(infer Ready (($x "Term")) (good $x) --- (ready $x))']
        else:
            forms += [f"(collection {h} bag{' flatten (unit (Nil))' if h == 'Soup' else ''})" for h in BAGS if h not in self.own]
            forms += [f"(collection {h} set)" for h in SETS if h not in self.own] + ["(collection Row vec)"]
        for h, port in sorted(self.frames, key=repr):
            if self.typed and h in BAGS + SETS:
                sides = [f'("{h}" {" ".join(self.members(h, [m, "(@rest $r)"]))})' for m in ("$P", "$Q")]
                forms.append(f'(rewrite "In{h}" (at "Term" {sides[0]} ~> {sides[1]} (when (step "Term" $P $Q))))')
            elif h in ("Under", "Fun"):
                forms.append(f'(context "{h}" 0 (body "{bound}"))' if self.typed else f"(context {h} 0 body)")
            elif self.typed and (h, port) == ("Row", 0):
                forms.append('(rewrite "InRow" (at "Term" ("Row" $P (@rest $r)) ~> ("Row" $Q (@rest $r)) (when (step "Term" $P $Q))))')
            else:
                ports = [port] if port is not None else range(arity[h]) if self.typed and h in arity else ["each"]
                forms += [f"(context {self.head(h)} {p})" for p in ports]
        instances = []
        for name, left, right, premise in self.rules:
            step = f"{self.pattern(left)} ~> {self.pattern(right)}"
            if self.typed:
                when = "" if premise is None else (f' (when (relation "{premise}" (sorts)))' if isinstance(premise, str) else
                                                    f' (when (relation "ready" (sorts "Term") ${premise[1]}))')
                step = f'(at "{self.sort(left[0])}" {step}{when})'
            if self.together and name in ("p0", "p1", "take", "back"):
                instances.append(step if self.typed else f"({step})")
            else:
                forms.append(f"(rewrite {name} {step})")
        forms += self.extra
        if instances:
            forms.append(f"(rewrite together {' '.join(instances)})")
        for h, others in self.names.items():
            for other in others:
                same = f"({self.head(other)} $x) = ({self.head(h)} $x)"
                forms.append(f'(equation wake (at "Term" {same}))')
        return "(" + "\n".join(forms) + ")"


def free(t):
    return {t[1]} if t[0] == "#" else set().union(*(free(x) for x in t[1:]), set())


def parse(text):
    stack = [[]]
    for token in re.findall(r'"(?:\\.|[^"\\])*"|[()]|[^\s()"]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    (value,), = stack
    return value


def term(value, names=()):
    """A printed term, read back without its names."""
    if isinstance(value, str):
        known = [i for i, n in enumerate(names) if n == value]
        return ("#", known[-1]) if known else (value.strip('"'),)
    if len(value) == 2 and isinstance(value[0], str) and value[0].endswith("."):
        return ("^", term(value[1], (*names, value[0][:-1])))
    head, parts = value[0].strip('"'), value[1:]
    if len(parts) == 1 and isinstance(parts[0], tuple) and parts[0] and parts[0][0] in (("HashBag", '"Term"'), ("HashSet", '"Term"')):
        parts = parts[0][1:]
    if head == "Ask" and len(parts) == 1:
        head = "P0"
    return ({"bag": "Heap", "set": "Kinds"}.get(head, head), *(term(x, names) for x in parts))


def in_its_notation(program, value):
    """Whether bags and sets are written as this program writes them, with a carrier or without."""
    if isinstance(value, str):
        return True
    head = value[0].strip('"') if isinstance(value[0], str) else None
    carrier = ("HashSet" if head in SETS else "HashBag", '"Term"')
    has = len(value) == 2 and isinstance(value[1], tuple) and value[1][:1] == (carrier,)
    if head in BAGS + SETS and has != (head in program.carried):
        return False
    return all(in_its_notation(program, x) for x in (value[1][1:] if has else value[1:]))


def show(value):
    return value if isinstance(value, str) else "(" + " ".join(map(show, value)) + ")"


# Random programs ----------------------------------------------------------------------------

X, Y, R = ("?", "x"), ("?", "y"), ("?*", "r")


def in_some_notation(program, rng, carried=False):
    """The same program can be written in several ways."""
    if program.typed and (carried or rng.random() < .5):
        program.carried = ("Heap", "Hall", "Kinds")
    if not program.typed and rng.random() < .5:
        program.own = {"Heap": "bag", "Kinds": "set"}
        # the members of the calculus's own bag cannot be poured into a declared one: such a rule takes no step
        program.rules = [r for r in program.rules if r[0] != "pour"]
    program.together = rng.random() < .4


def random_program(rng, typed, endless=False):
    calm = not endless and rng.random() < .6         # in these, many places are alike
    premise = lambda: rng.choice([None, "lit", "lit"] if calm else [None, None, "lit", "dark", ("ready", "x")]) if typed else None
    rules = [("p0", ("P0", X), ("P1", X), premise()), ("p1", ("P1", X), ("P2", X), None if endless else premise())]
    if rng.random() < .3:
        rules.append(("p2", ("P2", X), ("P0", X), None))
    rules.append(("r0", ("R0", X, Y), ("R1", X, Y), premise()))
    frames = {("Under", 0), ("Heap", None), ("Soup", None)} | ({("Pair", None)} if rng.random() < .85 else {("Pair", 0)})
    if rng.random() < .8:
        frames.add(("Kinds", None))
    if rng.random() < .5:
        frames.add(("Hall", None))
    if rng.random() < .15:
        frames.add(("P0", 0))
    frames.add(("Open", 0))
    if rng.random() < .8:
        frames.add(rng.choice((("Row", None), ("Row", 0))))
    if rng.random() < .6:
        frames.add(("Fun", 0))
    more = {
        "shut": ("shut", ("Open", X), ("Shut", X), None),
        "unbox": ("unbox", ("Box", X), X, None),
        "take": ("take", ("Hall", ("P0", X), ("Tool",), R), ("Hall", ("P1", X), R), None),
        "back": ("back", ("Hall", ("P1", X), R), ("Hall", ("P2", X), ("Tool",), R), None),
        "both": ("both", ("Hall", ("P0", X), ("P0", Y), R), ("Hall", ("P1", X), ("P1", Y), R), None),
        "over": ("over", ("Hall", ("P1", X), ("P0", Y), R), ("Hall", ("P0", X), ("P1", Y), R), None),
        "robs": ("robs", ("Hall", ("P1", X), ("P0", Y), R), ("Hall", ("P1", X), R), None),
        "meets": ("meets", ("Heap", ("P1", X), ("P1", Y), R), ("Heap", ("R0", X, Y), R), None),
        "leave": ("leave", ("P2", X), ("Nil",), None),
        "order": ("order", ("Twin", ("P1", X), Y), ("Twin", Y, ("P2", X)), None),
        "first": ("first", ("Twin", X, Y), X, None),
        "fresh": ("fresh", ("New", X), ("Under", ("^", ("R0", ("new",), X))), None),
        "hire": ("hire", ("Door", X), ("Pair", ("P0", X), ("Door", X)), None),
        "close": ("close", ("Door", X), ("Nil",), None),
        "wear": ("wear", ("Tool",), ("Worn",), None),
        "join": ("join", ("Hall", ("P0", X), ("R0", X, Y), R), ("Hall", ("P1", X), ("R1", X, Y), R), None),
        "deep": ("deep", ("Hall", ("P0", X), ("Open", ("P1", ("a",))), R), ("Hall", ("P1", X), ("Open", ("P1", ("a",))), R), None),
        "stir": ("stir", ("Soup", ("P1", X), ("P0", Y), R), ("Soup", ("P2", X), R), None),
        "unused": ("unused", ("Under", ("^", X)), X, None),
        "pour": ("pour", ("Heap", R), ("Hall", R), None),
        "eats": ("eats", ("Hall", X, R), ("Hall", R), None),            # any member, not only a place
        "only": ("only", ("Hall", ("P0", X), ("Tool",)), ("Hall", ("P1", X)), None),
        "next": ("next", ("Row", ("P1", X), Y, R), ("Row", Y, ("P2", X), R), None),
        "wide": ("wide", ("P2", X, Y), ("P0", X, Y), None),      # the same names with another number of arguments
    }
    if typed:
        del more["wide"]
    names = [n for n in more if n not in ("hire", "close") and rng.random() < .3]
    if calm:
        names = [n for n in names if n in ("shut", "unbox", "fresh", "wear", "unused")] + (["take", "back"] if rng.random() < .5 else [])
    if endless:
        names = [n for n in names if n not in ("leave", "unused")] + ["hire"] + (["close"] if rng.random() < .4 else [])
    rules += [more[n] for n in names]
    rng.shuffle(rules)
    program = Program(rules, frames, typed)
    if rng.random() < .3 and typed:         # without sorts the calculus does not come to an end with an equation
        program.names = {"P0": ("Ask",)}
    in_some_notation(program, rng)
    return program


# Programs in which one condition decides ---------------------------------------------------

EVERYWHERE = {("Under", 0), ("Pair", None), ("Heap", None), ("Soup", None), ("Kinds", None), ("Hall", None), ("Open", 0)}
P0, P1, P2 = ("p0", ("P0", X), ("P1", X), None), ("p1", ("P1", X), ("P2", X), None), ("p2", ("P2", X), ("P0", X), None)
TAKE = ("take", ("Hall", ("P0", X), ("Tool",), R), ("Hall", ("P1", X), R), None)
BACK = ("back", ("Hall", ("P1", X), R), ("Hall", ("P2", X), ("Tool",), R), None)


def designed(rng, theme):
    """A program, a term, and goals that matter: what the premise asks, what the rules for a hall compare, lose or look
    into, and so on."""
    goals = []
    a, b, c, x = ("a",), ("b",), ("c",), ("#", 0)
    some = lambda n: rng.sample([a, b, c, x], n)
    below = lambda *parts: tidy(("Under", ("^", parts[0] if len(parts) == 1 else ("Pair", parts[0], below(*parts[1:])[1][1]))))
    row = lambda *parts: tidy(("Under", ("^", chain(parts))))
    chain = lambda parts: parts[0] if len(parts) == 1 else ("Pair", parts[0], chain(parts[1:]))
    carried = theme in ("heap", "tools", "set")          # written as the compiler writes them
    typed = theme == "asks" or carried or rng.random() < .5
    frames, args = set(EVERYWHERE), some(4)
    if theme == "asks":
        rules, start = [P0[:3] + (("ready", "x"),), P1], row(*(("P0", y) for y in rng.sample(args, 3)), ("P1", b))
    elif theme == "wide":
        typed = False
        rules, start = [P0, P1, ("wide", ("P2", X, Y), ("P1", X, Y), None)], row(("P0", args[0]), ("P1", args[1]), ("P2", args[2], a), ("P1", args[3], b))
    elif theme == "join":
        rules = [("join", ("Hall", ("P0", X), ("R0", X, Y), R), ("Hall", ("P1", X), ("R1", X, Y), R), None)]
        start = row(("Hall", *(("P0", y) for y in args[:3]), ("R0", args[0], b), ("R0", args[3], c)), ("P0", a))
    elif theme == "deep":
        rules = [("deep", ("Hall", ("P0", X), ("Open", ("P1", a)), R), ("Hall", ("P2", X), ("Open", ("P1", a)), R), None), P1]
        start = row(("Hall", ("P0", args[0]), ("P0", args[1]), ("Open", ("P1", a))), ("P1", args[2]))
    elif theme == "robs":
        rules = [("robs", ("Hall", ("P1", X), ("P0", Y), R), ("Hall", ("P1", X), R), None), P0]
        start = row(("Hall", ("P1", args[0]), *(("P0", y) for y in args[1:])))
    elif theme == "swaps":              # the arguments go to the other head, which is still fair to all of them
        rules = [("over", ("Hall", ("P1", X), ("P0", Y), R), ("Hall", ("P0", X), ("P1", Y), R), None), P1]
        start = row(("Hall", ("P1", args[0]), *(("P0", y) for y in args[1:])), ("P1", a))
    elif theme == "closed hall":
        frames.discard(("Hall", None))
        rules, start = [TAKE, BACK, P2], row(("Hall", ("P2", args[0]), ("P0", args[1]), ("P1", args[2]), ("Tool",)), ("P2", args[3]))
    elif theme == "tools":
        rules, start = [TAKE, BACK, *rng.choice(([], [P2], [P1]))], row(("Hall", *(("P0", y) for y in args[:3]), *[("Tool",)] * rng.randrange(1, 3)), ("P1", args[3]))
    elif theme == "nested":             # each place speaks of its own binder, which often has the name of an outer one
        inner = ("Under", ("^", ("Pair", ("P0", ("#", 2)), ("R0", ("#", 1), ("#", 2)))))
        rules = [P0, P1, ("r0", ("R0", X, Y), ("R1", X, Y), None), ("fresh", ("New", X), ("Under", ("^", ("P0", ("new",)))), None)]
        start = tidy(("Under", ("^", ("Pair", ("P0", x), ("Under", ("^", ("Pair", ("P1", ("#", 1)), rng.choice((inner, ("New", ("#", 1)))))))))))
    elif theme == "new tools":          # a rule for the hall makes tools, and tools have a rule of their own
        rules = [BACK, P0, ("wear", ("Tool",), ("Worn",), None)]
        start = row(("Hall", ("P1", args[0]), ("P1", args[1]), ("P0", args[2])), ("Tool",))
    elif theme == "two binders":        # one right after the other, often with one name
        rules, start = [P0, P1], row(("Fun", ("^", ("^", ("R0", ("#", 1), ("#", 2))))), ("P0", args[0]), ("Fun", ("^", ("^", ("P0", rng.choice((("#", 1), ("#", 2))))))), ("P1", b))
    elif theme == "a row of binders":   # the frame leads below both
        frames.add(("Fun", 0))
        within = ("Fun", ("^", ("^", ("P0", rng.choice((("#", 2), ("#", 3), ("#", 4)))))))
        rules, start = [P0, P1], row(("Fun", ("^", ("^", ("Pair", ("P0", ("#", 1)), ("P1", ("#", 2)))))), ("P0", args[0]), ("Fun", ("^", ("^", within))))
    elif theme == "eats":               # the variable of one rule has the name of a variable of another one
        rules, start = [("eats", ("Hall", X, R), ("Hall", R), None), P0], row(("Hall", ("P0", args[0]), ("P1", args[1]), ("Tool",)), ("P0", args[2]), ("P0", args[3]))
    elif theme == "whole bag":
        rules, start = [("only", ("Hall", ("P0", X), ("Tool",)), ("Hall", ("P1", X)), None), P1], row(("Hall", ("P0", args[0]), ("Tool",)), ("P1", args[1]), ("Hall", ("P0", args[2]), ("P1", a), ("Tool",)))
    elif theme == "vanishes":           # a place becomes the empty soup
        rules = [("tick", ("Tool",), ("Nil",), None), P0]
        start = row(("Soup", ("Tool",), ("P0", args[0])), ("Soup", ("Tool",), ("Tool",), ("P1", b)), ("Tool",))
    elif theme == "rows":
        frames.add(rng.choice((("Row", None), ("Row", 0))))
        rules = [P0, P1] + rng.choice(([], [("next", ("Row", ("P1", X), Y, R), ("Row", Y, ("P2", X), R), None)]))
        start = tidy(("Pair", ("Row", ("P0", a), ("P0", b), ("P1", a)), ("P0", c)))
    elif theme == "two sorts":
        typed = True
        rules = [P0, P1, ("r0", ("R0", X, Y), ("R1", X, Y), None)]
        frames |= {("Box", 0), ("Fun", 0)}
        inmost = ("Fun", ("^", ("^", ("Pair", ("Box", ("R0", ("#", 2), b)), ("P1", ("#", 3))))))
        start = tidy(("Under", ("^", ("Pair", ("P0", x), ("Under", ("^", ("Pair", ("Box", ("R0", x, ("#", 1))), ("Pair", ("P1", ("#", 1)), inmost))))))))
    elif theme == "another size":       # a head that stands there with more arguments too, and then no rule is meant for it
        typed = False
        rules, start = [P0, P1], row(("P0", args[0]), ("P0", args[1], b), ("P0", args[2]), ("P1", a, b))
        goals = [row(("P0", args[0]), ("P1", args[1], b), ("P0", args[2]), ("P1", a, b)), row(("P0", args[0]), ("P0", args[1], b), ("P0", args[2]), ("P2", a, b))]
    elif theme == "outside":
        frames.discard(("Under", 0))
        rules, start = [P0, P1], tidy(("Pair", ("P0", a), ("Pair", ("Under", ("^", ("P0", ("#", 0)))), ("P1", b))))
    elif theme == "half open":
        frames = (frames - {("Pair", None)}) | {("Pair", 0)}
        rules, start = [P0, P1], tidy(("Pair", ("Pair", ("P0", a), ("P0", b)), ("Heap", ("P0", c), ("P1", a))))
    elif theme == "boxes":
        rules = [("shut", ("Open", X), ("Shut", X), None), P0]
        others = (("Open", ("P0", rng.choice((a, b)))), ("P0", b))
        start = tidy(("Heap", ("Open", ("P0", a)), ("Shut", ("P0", a)), *others))
        # the open one could become either, and the shut one cannot: so not everybody may take the first that fits
        goals = [tidy(("Heap", ("Shut", ("P0", a)), ("Shut", ("P1", a)), *others))]
    elif theme == "heap":
        rules, start = [P0, P1], tidy(("Heap", ("P0", a), ("P0", a), ("P1", a), ("P0", b)))
    elif theme == "soup":
        rules = [("leave", ("R1", X, Y), ("Nil",), None), P0, ("r0", ("R0", X, Y), ("R1", X, Y), None)]
        start = row(("Soup", ("P0", args[0]), ("R0", a, b), ("Soup", ("R0", b, x), ("P0", args[1]))), ("P1", args[2]))
    elif theme == "set":
        rules, start = [P0, P1], row(("Kinds", ("P0", a), ("P1", a)), ("P0", args[0]), ("P1", args[1]))
    else:                               # a rule for the whole term
        rules, start = [P0, P1, ("unbox", ("Box", X), X, None)], tidy(("Box", ("Pair", ("P0", a), ("Pair", ("P1", b), ("P0", c)))))
        frames.add(("Box", 0))
    program = Program(rules, frames, typed)
    in_some_notation(program, rng, carried)
    program.sorts = theme == "two sorts"
    if theme == "outside":              # a frame that leads to a binder and not into it
        program.extra = [f"(context {program.head('Under')} 0)"]
    return program, start, goals


THEMES = ("asks", "wide", "join", "deep", "robs", "swaps", "closed hall", "tools", "new tools", "nested", "two binders", "a row of binders", "eats", "whole bag", "vanishes", "rows", "two sorts", "another size", "outside", "half open", "boxes", "heap", "soup", "set", "whole")


# where some places are alike in every term of the family
ALIKE = ("two binders", "a row of binders", "two sorts", "nested", "another size", "eats", "vanishes", "tools", "heap")


def designs(lib, theme, seeds, count):
    for seed in seeds:
        rng, before = random.Random(f"{theme} {seed}"), count["merged"]
        program, start, goals = designed(rng, theme)
        judge(lib, rng, (theme, seed), program, start, count, limit=300, special=goals)
        if theme in ALIKE and count["merged"] == before:
            raise AssertionError((theme, seed, "no places are alike here, although some should be", program.text()))


def unreadable(lib):
    """Terms that are not read here: bound variables written as numbers, words that are made here, parts still to be computed.
    They are refused by the searches and by both checks, also where the goal would be reached under a wrong name."""
    text = "(= (the-program) (quote ((step one) (native-binder lam) (context Under 0 body) (context Pair each) (rewrite p0 (P0 $x) ~> (P1 $x)))))\n"
    for start, goal in (("(Under (lam (P0 ^0)))", "(Under (lam (P1 ^0)))"), ("(Under (x. (P0 ^0)))", "(Under (x. (P1 x)))"), ("(Under (x. (Pair x alike_0)))", "(Under (x. (Pair x x)))"),
                        ("(Pair (P0 (a)) (P0 (b)))", '(Pair ("hole of P0" 1) (P0 (b)))'), ("(Pair (P0 (a)) (P0 (b)))", '(Pair ("is P0") (P0 (b)))'),
                        ("(Pair (P0 (a)) (P0 (b)))", '("here P0" (P0 (a)) (P0 (b)))'), ("(Pair (P0 (a)) (P0 (b)))", "(Pair (@apply (x. (P1 x)) (a)) (P0 (b)))"),
                        ("(Pair (P0 (a)) (P0 -0.0))", "(Pair (P0 (a)) (P0 0.0))")):
        for first, last in ((start, goal), (goal, start)):
            ways = [f"(Path (the-{a}) (the-{b}))" for a, b in (("start", "goal"), ("start", "start"), ("goal", "goal"))] + ["(let $r (alike:clean (the-plan) () (the-start)) (cons-atom Path (cons-atom $r ())))"]
            answers = lib.ask(text + f"(= (the-start) (quote {first}))\n(= (the-goal) (quote {last}))\n(= (the-plan) (alike:plan (the-program) (quote (Pair (P0 (a)) (P0 (b))))))",
                              ["(car-atom (alike:search (the-plan) (the-start) (the-goal) 9))", "(car-atom (alike:exact (the-plan) (the-start) (the-goal) 9))",
                               *(f"({check} (the-program) (the-start) (the-goal) {way})" for check in ("alike:check", "alike:check-exact") for way in ways)])
            if answers[:2] != ["Refused", "Refused"] or any(a != ("Rejected", ("Refused", "Names")) for a in answers[2:]):
                raise AssertionError(("a term that is not read", first, last, answers))


def undecided(lib):
    """Where the work or the patience is at an end there is no answer, neither yes nor no, and no evidence is accepted."""
    program = Program([P0, P1], EVERYWHERE, True)
    start = tidy(("Under", ("^", ("Pair", ("P0", ("a",)), ("Heap", ("P0", ("b",)), ("P0", ("#", 0)))))))
    goal = tidy(("Under", ("^", ("Pair", ("P2", ("a",)), ("Heap", ("P2", ("b",)), ("Nil",))))))
    rng = random.Random(1)
    texts = definitions(program, {"start": program.spell(start, rng), "goal": program.spell(goal, rng)})
    asks = ["(let $r (alike:search (the-plan) (the-start) (the-goal) 400) (Answer (car-atom $r) (alike:check (the-program) (the-start) (the-goal) $r)))",
            "(let $r (alike:exact (the-plan) (the-start) (the-goal) 400) (Answer (if (== $r Unknown) $r (car-atom $r)) (alike:check-exact (the-program) (the-start) (the-goal) $r)))"]
    if lib.ask(texts, asks) != [("Answer", "Explored", "Unreachable"), ("Answer", "Never", "Unreachable")]:
        raise AssertionError("with enough work there is an answer")
    short = texts.replace("(step one)", "(step one) (budget 60)", 1)
    if [a[2] for a in lib.ask(short, asks)] != ["Unknown", "Unknown"]:
        raise AssertionError(("without enough work there is none", lib.ask(short, asks)))
    # A fresh zero-edge claim doesn't consult the successor relation at all.
    # It must not bypass the initial completeness check for this program.
    singleton = ("(let $s (alike:clean (the-plan) () (the-start)) "
                 "(alike:check-exact (the-program) (the-start) (the-start) (Path $s)))")
    for given, want in ((texts, "Reachable"), (short, "Unknown")):
        got = lib.ask(given, ["(car-atom (the-plan))", singleton])
        if got != ["Plan", want]:
            raise AssertionError(("unchecked zero-edge report", want, got))
    # a part that a rule holds together, and that grows without end
    endless = Program([("hire", ("Door", X), ("Pair", ("P0", X), ("Door", X)), None), ("first", ("Twin", X, Y), X, None), P0], EVERYWHERE | {("Twin", None)}, False)
    texts = definitions(endless, {"start": "(Twin (Door (a)) (b))", "goal": "(Twin (P1 (a)) (b))"})
    if lib.ask(texts, [asks[1]]) != [("Answer", "Unknown", "Unknown")]:
        raise AssertionError(("a search without end proves nothing", lib.ask(texts, [asks[1]])))


REFUSED = {
    "a rule for every term": "(rewrite all $x ~> (Got $x))",
    "a rule for every head": "(rewrite all (@apply $p $x) ~> $x)",
    "an equation without a sort": "(equation wake (Ask $x) = (P0 $x))",
    "an inference that makes steps": "(infer Odd --- (prove (P0 $x) ~> (P1 $x)))",
    "a rule for a lone member": "(collection Soup bag flatten) (rewrite lone (Soup (P0 $x) (@rest $r)) ~> (Soup (@rest $r)))",
    "two collections with laws of their own": "(collection Soup bag flatten) (collection Stew bag flatten)",
    "a frame for the binder itself": "(context lam 0)",
    "a numbered member of a bag": "(collection Heap bag) (context Heap 0)",
    "a carrier with a law of its own that is not known here": "(collection set flatten)",
    "another kind of step": "(step every)",
    "a rule that makes a term between two sorts": '(rewrite toss (at (sorts "Coin" "Side") (Toss $x) ~> (Heads $x))) (rewrite go (Go $x) ~> (Toss $x))',
    "a form that is not known": "(marvel P0 P1)",
    "names that are made here": "(rewrite odd (alike_0 $x) ~> (P0 $x))",
    "a rule for every abstraction, with the word for them": "(rewrite odd (lam $b) ~> (Got $b))",
    "a rule that makes an abstraction with the word for them": "(rewrite odd (Make $b) ~> (New (lam (Two (n) $b))))",
    "a variable that is written as a number": "(rewrite odd (Make $b) ~> (Two ^0 $b))",
    "a bound name at the head of a term": "(rewrite odd (Make $b) ~> (New (f. (f $b))))",
    "a zero that is another one for the calculus": "(rewrite odd (Make $b) ~> (Two -0.0 $b))",
    "a numbered member of a bag that flattens": "(collection Soup bag flatten) (context Soup 0)",
}


# The same for a program with sorts, where an equation can be a definition: all of these are none
NO_DEFINITION = {
    "an equation that says more": '(equation odd (at "T" ("P0" $x) = ("P1" ("P0" $x))))',
    "a word that stands for its part": '(equation wake (at "T" ("Ask" $x) = $x))',
    "a word that forgets a part": '(equation wake (at "T" ("Ask" $x) = ("a")))',
    "a word that says more than its parts": '(equation wake (at "T" ("Ask" $x) = ("Pair" $x $y)))',
    "a word with two equal parts": '(equation wake (at "T" ("Twin" $x $x) = ("Pair" $x $x)))',
    "a word that a sort contains": '(equation wake (at "T" ("Ask" $x) = ("Pair" $x ("a")))) (result-sort "Use" "T") (congruence "Use" 0 ("Vec" ("Ask" ("a"))))',
    "a word that the sort of a rule contains": '(equation wake (at "T" ("Ask" $x) = ("Pair" $x ("a")))) (result-sort "nil" ("Vec" ("Ask" ("a")))) (result-sort "nul" ("Vec" ("Ask" ("a")))) '
                                               '(rewrite odd (at ("Vec" ("Ask" ("a"))) ("nil") ~> ("nul")))',
}


def refusals(lib):
    """What the library does not know how to read it refuses as a whole, with a reason, and it accepts no evidence for it."""
    sorted_ = '(context "Pair" each) (rewrite p0 (at "T" ("P0" $x) ~> ("P1" $x))) ' + declared({"Pair": ("T", "T", "T"), "P0": ("T", "T"), "P1": ("T", "T"), "Ask": ("T", "T"), "Twin": ("T", "T", "T"), "a": ("T",), "b": ("T",)})
    texts = [(title, f"(context Pair each) (rewrite p0 (P0 $x) ~> (P1 $x)) {forms}", "(Pair (P0 (a)) (P0 (b)))", "(Pair (P1 (a)) (P0 (b)))") for title, forms in REFUSED.items()] + \
        [(title, f"{sorted_} {forms}", '("Pair" ("P0" ("a")) ("P0" ("b")))', '("Pair" ("P1" ("a")) ("P0" ("b")))') for title, forms in NO_DEFINITION.items()]
    for title, forms, start, goal in texts:
        text = f"(= (the-program) (quote ((step one) (native-binder lam) {forms})))\n(= (the-start) (quote {start}))\n(= (the-goal) (quote {goal}))\n(= (the-plan) (alike:plan (the-program) (the-start)))"
        answers = lib.ask(text, ["(car-atom (the-plan))", "(car-atom (alike:given (the-plan) (the-start)))", "(car-atom (alike:search (the-plan) (the-start) (the-goal) 9))", "(car-atom (alike:exact (the-plan) (the-start) (the-goal) 9))",
                                 "(car-atom (alike:check (the-program) (the-start) (the-goal) (Path (the-start) (the-goal))))",
                                 "(car-atom (alike:check-exact (the-program) (the-start) (the-goal) (Path (the-start) (the-goal))))"])
        if answers != ["Refused"] * 4 + ["Rejected"] * 2:
            raise AssertionError(("not refused", title, answers))


TYPED = [False]          # whether the terms made at the moment need the right number of arguments


def random_term(rng, depth, size, names):
    leaf = lambda: ("#", rng.randrange(names)) if names and rng.random() < .6 else (rng.choice("abc"),)
    kind = rng.choice(("place", "place", "place", "pair", "under", "heap", "hall", "soup", "kinds", "row", "fun", "box", "other") if depth else ("place", "place", "leaf"))
    inner = lambda n=names: random_term(rng, depth - 1, size, n)
    if kind == "place":
        h = rng.choice(PLACES)
        return (h, leaf()) if h[0] == "P" and rng.random() < .95 else (h, leaf(), leaf()) if h[0] == "R" or not TYPED[0] else (h, leaf())
    if kind == "leaf":
        return leaf()
    if kind == "pair":
        return (rng.choice(("Pair", "Pair", "Twin")), inner(), inner())
    if kind == "under":
        return ("Under", ("^", inner(names + 1)))
    if kind == "heap":
        return ("Heap", *(inner() for _ in range(rng.randrange(1, size))))
    if kind == "hall":
        more = [random_term(rng, 0, size, names)] if rng.random() < .4 else [("Open", ("P1", ("a",)))] if rng.random() < .3 else []
        return ("Hall", *([("Tool",)] * rng.randrange(1, 3)), *more, *((rng.choice(PLACES[:3]), leaf()) for _ in range(rng.randrange(1, size))))
    if kind == "soup":
        return ("Soup", *(inner() for _ in range(rng.randrange(2, size))))
    if kind == "kinds":
        return ("Kinds", *(inner() for _ in range(rng.randrange(1, 3))))
    if kind == "row":
        return ("Row", *(inner() for _ in range(rng.randrange(1, 4))))
    if kind == "fun":                   # two binders, one right after the other
        return ("Fun", ("^", ("^", inner(names + 2))))
    if kind == "box":
        return (rng.choice(("Open", "Shut", "Box")), inner())
    return rng.choice((("New", leaf()), ("Tool",), ("Nil",)))


def places(t, at=()):
    """Where the heads of places stand."""
    if t[0] == "#":
        return
    if t[0] in PLACES:
        yield at
    for i, x in enumerate(t[1:], 1):
        yield from places(x, (*at, i))


def put(t, at, change):
    return change(t) if not at else (*t[:at[0]], put(t[at[0]], at[1:], change), *t[at[0] + 1:])


def look(t, at):
    return look(t[at[0]], at[1:]) if at else t


def gone(t, instead):
    """The term with something else where the last door was."""
    return instead if t[0] == "Door" else t if t[0] == "#" else (*t[:-1], gone(t[-1], instead)) if len(t) > 1 else t


def exchanged(rng, t):
    """The same term with the heads of two places changed over, if there are two that fit."""
    spots = [(a, b) for a in places(t) for b in places(t)
             if a < b and a != b[:len(a)] and len(look(t, a)) == len(look(t, b)) and look(t, a)[0] != look(t, b)[0]]
    if not spots:
        return t
    a, b = rng.choice(spots)
    ha, hb = look(t, a)[0], look(t, b)[0]
    return tidy(put(put(t, a, lambda x: (hb, *x[1:])), b, lambda x: (ha, *x[1:])))


# Relay -------------------------------------------------------------------------------------

class Relay:
    def __init__(self, binary, library=None):
        self.binary, self.asked = Path(binary).resolve(), 0
        self.head = (f'!(import-as! &self "{Path(library).resolve()}" alike)\n' if library else "!(import! &self alike)\n") + "!(import! &self reach)\n"

    def ask(self, definitions, questions, timeout=100):
        program = self.head + definitions + "\n" + "\n".join("!" + q for q in questions)
        with tempfile.NamedTemporaryFile("w", suffix=".metta") as file:
            file.write(program)
            file.flush()
            done = subprocess.run([self.binary, "--quiet", "--lang", "relay", file.name], text=True, capture_output=True, timeout=timeout)
        lines = done.stdout.splitlines()
        if done.returncode or done.stderr or len(lines) != len(questions):
            raise AssertionError((done.returncode, done.stderr[:400], [l[:300] for l in lines[-2:]], questions[:1]))
        self.asked += len(questions)
        return [parse(line[1:-1]) for line in lines]


def definitions(program, terms):
    return f"(= (the-program) (quote {program.text()}))\n" + "\n".join(f"(= (the-{n}) (quote {t}))" for n, t in terms.items()) + \
        "\n(= (the-plan) (alike:plan (the-program) (the-start)))"


def classes(lib, program, start, terms, rng):
    """What the library takes each term to be."""
    listed = "(" + " ".join(program.spell(t, rng) for t in terms) + ")"
    answer, = lib.ask(definitions(program, {"start": program.spell(start, rng), "terms": listed}),
                      ["(let $plan (the-plan) (map-atom (the-terms) $t (alike:given $plan $t)))"])
    if len(answer) != len(terms):
        raise AssertionError((show(answer)[:600], program.text()))
    return dict(zip(terms, map(show, answer)))


def one_program(lib, rng, seed, typed, count):
    program = random_program(rng, typed)
    TYPED[0] = typed
    for _ in range(300):
        start = tidy(("Under", ("^", ("Pair", random_term(rng, 2, 4, 1), random_term(rng, 2, 4, 1)))))
        if len(list(places(start))) > 2 and 11 < len(program.reach(start, 90) or ()):
            return judge(lib, rng, seed, program, start, count)


def judge(lib, rng, seed, program, start, count, limit=90, special=()):
    """Everything that the library says about this program and this term, compared with all terms that can be reached."""
    seen = program.reach(start, limit)
    # 1. Terms that count as one: also terms made from the reachable ones by changing two heads over.
    terms = set(seen)
    for t in rng.sample(sorted(seen, key=repr), min(12, len(seen))):
        terms |= {exchanged(rng, t), exchanged(rng, exchanged(rng, t))}
    after = {t: program.steps(t) for t in terms}
    terms |= {u for us in after.values() for u in us}
    terms = sorted(terms, key=repr)
    if len(terms) > 400:
        return
    named = classes(lib, program, start, terms, rng)
    if classes(lib, program, start, terms[:20], rng) != {t: named[t] for t in terms[:20]}:
        raise AssertionError(("names of bound variables", seed))
    groups = {}
    for t in after:
        groups.setdefault(named[t], []).append(t)
    for name, same in groups.items():
        nexts = {t: {named[u] for u in after[t]} for t in same}
        if any(nexts[t] != nexts[same[0]] for t in same):
            raise AssertionError(("not alike", seed, name, [(program.spell(t, rng), sorted(nexts[t] ^ nexts[same[0]])) for t in same][:3], program.text()))
    count["terms"] += len(terms)
    count["merged"] += len(terms) - len(set(named.values()))

    # 2. Goals: one that can be reached, one with heads changed over, one from elsewhere.
    reached = sorted(seen, key=repr)
    outside = [t for t in (exchanged(rng, rng.choice(reached)) for _ in range(12)) if t not in seen] or [exchanged(rng, rng.choice(reached))]
    # what could be reached if steps were allowed everywhere, but cannot
    ports = {(h, None) for h in ("Pair", "Twin", "Open", "Shut", "Box", "Under", "Fun", "Row", "Kinds", *BAGS)}
    liberal = Program(program.rules, ports, program.typed)
    tempting = [t for t in list(liberal.reach(start, 400) or ()) if t not in seen]
    goals = [*special, rng.choice(reached), outside[0], exchanged(rng, outside[-1]), *rng.sample(tempting, min(2, len(tempting))),
             tidy(put(reached[-1], a, lambda x: ("P0" if x[0] != "P0" else "P2", *x[1:2]) if x[0][0] == "P" else x)
                  if (a := rng.choice(list(places(reached[-1])) or [()])) else ("Nil",))]
    goals = list(dict.fromkeys(goals))
    goal_class = classes(lib, program, start, goals, rng)
    texts = {"start": program.spell(start, rng), **{f"goal{i}": program.spell(g, rng) for i, g in enumerate(goals)}}
    questions = []
    for i in range(len(goals)):
        questions += [f"(let* (($plan (the-plan)) ($r (alike:search $plan (the-start) (the-goal{i}) 400)))"
                      f" (Answer $r (alike:check (the-program) (the-start) (the-goal{i}) $r) (alike:lift (the-program) (the-start) $r)))",
                      f"(let* (($plan (the-plan)) ($r (alike:exact $plan (the-start) (the-goal{i}) 400)))"
                      f" (Answer $r (alike:check-exact (the-program) (the-start) (the-goal{i}) $r)))"]
    answers = lib.ask(definitions(program, texts), questions)
    number = len({named[t] for t in seen})
    reports = {}
    for i, goal in enumerate(goals):
        (_, report, verdict, lifted), (_, exact, checked) = answers[2 * i:2 * i + 2]
        possible = goal_class[goal] in {named[t] for t in seen}
        where = (seed, program.spell(goal, rng), show(report)[:200], show(exact)[:200], program.text())
        if report[0] != ("Path" if possible else "Explored") or verdict != ("Reachable" if possible else "Unreachable"):
            raise AssertionError(("search", possible, verdict, *where))
        if possible:
            run = [tidy(term(x)) for x in lifted[1:]]
            if lifted[0] != "Lifted" or not all(in_its_notation(program, x) for x in lifted[1:]) or run[0] != start or any(v not in program.steps(u) for u, v in zip(run, run[1:])) \
                    or named[run[-1]] != goal_class[goal] or len(run) != len(report) - 1:
                raise AssertionError(("lifted", show(lifted), *where))
        elif len(report) - 1 != number or lifted[0] != "NoWay":
            raise AssertionError(("states", len(report) - 1, number, show(lifted)[:200], *where))
        if exact[0] != ("Path" if goal in seen else "Never") or checked != ("Reachable" if goal in seen else "Unreachable"):
            raise AssertionError(("exact", goal in seen, checked, *where))
        if goal in seen:
            run = [tidy(term(x)) for x in exact[1:]]
            if run[0] != start or run[-1] != goal or any(v not in program.steps(u) for u, v in zip(run, run[1:])):
                raise AssertionError(("exact way", *where))
        reports[goal] = exact
        count["goals"] += 1
        count["possible"] += possible
        count["reached"] += goal in seen
    # 3. Forged evidence: what was shown about one goal is told of another one, or a part of it is missing.
    clean = {t: show(rename(t)) for t in goals}
    forged, wanted = [], []
    for goal in goals:
        for other in goals:
            if goal == other:
                continue
            lie = show(reports[other]) if reports[other][0] == "Path" else swap(program, show(reports[other]), other, goal)
            forged.append(f"(alike:check-exact (the-program) (the-start) (the-goal{goals.index(goal)}) (quote {lie}))")
            wanted.append(goal in seen)
        if len(reports[goal]) > 2:
            gap = rng.randrange(1, len(reports[goal]))
            lie = show((*reports[goal][:gap], *reports[goal][gap + 1:]))
            forged.append(f"(alike:check-exact (the-program) (the-start) (the-goal{goals.index(goal)}) (quote {lie}))")
            wanted.append(goal in seen)
    # everything but the goal itself, and all members of a bag as a crowd, which are not too many
    for goal in goals:
        if goal in seen and goal != start:
            pair = lambda t: f"{program.spell_as(rename(t))} {program.spell_as(rename(goal))}"
            lies = [[f"(Not () None {pair(t)})" for t in seen if t != goal]]
            if start[0] in BAGS:
                members = " ".join(program.spell_as(rename(x)) for x in start[1:])
                lies.append([f"(Not () None {pair(start)})", f"(Crowded () {pair(start)} ({members}))"])
            for lie in lies:
                forged.append(f"(alike:check-exact (the-program) (the-start) (the-goal{goals.index(goal)}) (quote (Never {' '.join(lie)})))")
                wanted.append(True)
    if forged:
        for question, answer, can in zip(forged, lib.ask(definitions(program, texts), forged), wanted):
            if answer == ("Unreachable" if can else "Reachable"):
                raise AssertionError(("forged evidence accepted", seed, can, question[:900], program.text()))
            count["forged"] += 1
            count["refused"] += isinstance(answer, tuple)


def rename(t, depth=0):
    """A term as the library writes it, with a bound variable named by its depth."""
    if t[0] == "#":
        return f"alike_{t[1]}"
    if t[0] == "^":
        return (f"alike_{depth}.", rename(t[1], depth + 1))
    return (t[0], *(rename(x, depth) for x in t[1:]))


def swap(program, text, old, new):
    spelled = lambda t: re.sub(r"\s+", " ", program.spell_as(rename(t)))
    return text.replace(spelled(old), spelled(new))


def spell_as(self, value):
    if isinstance(value, str):
        return value
    first = value[0] if value[0].endswith(".") else self.head(value[0])
    return "(" + " ".join([first, *map(self.spell_as, value[1:])]) + ")"


Program.spell_as = spell_as


def endless(lib, rng, seed, typed, count):
    """A door through which places come in for ever.  Exact goals are decided all the same; yes is replayed here, and no
    is compared with all terms that can be reached through terms of no more than a few places."""
    program = random_program(rng, typed, endless=True)
    start = tidy(("Under", ("^", ("Pair", ("Door", ("#", 0)), rng.choice((("P0", ("a",)), ("Door", ("b",)), ("Nil",)))))))
    near, todo = {start}, [start]
    for t in todo:
        for u in sorted(program.steps(t), key=repr):
            if u not in near and len(near) < 1200 and len(list(places(u))) < 6:
                near.add(u)
                todo.append(u)
    small = sorted((t for t in near if len(list(places(t))) < 5), key=repr)
    behind = lambda t: tidy(gone(t, rng.choice((("Nil",), ("P0", ("a",)), ("P2", ("#", 0))))))
    goals = list(dict.fromkeys([rng.choice(small), exchanged(rng, rng.choice(small)), behind(rng.choice(small)), behind(rng.choice(small))]))
    texts = {"start": program.spell(start, rng), **{f"goal{i}": program.spell(g, rng) for i, g in enumerate(goals)}}
    answers = lib.ask(definitions(program, texts), [
        f"(let* (($plan (the-plan)) ($r (alike:exact $plan (the-start) (the-goal{i}) 60)))"
        f" (Answer $r (alike:check-exact (the-program) (the-start) (the-goal{i}) $r)))" for i in range(len(goals))])
    for goal, (_, exact, checked) in zip(goals, answers):
        where = (seed, program.spell(goal, rng), show(exact)[:300], program.text())
        if goal in near and (exact[0], checked) != ("Path", "Reachable") or goal not in near and exact[0] == "Path":
            run = [tidy(term(x)) for x in exact[1:]] if exact[0] == "Path" else [None]
            if run[0] != start or run[-1] != goal or any(v not in program.steps(u) for u, v in zip(run, run[1:])) or checked != "Reachable":
                raise AssertionError(("endless", goal in near, checked, *where))
        if exact[0] != "Path" and (exact[0], checked) != ("Never", "Unreachable"):
            raise AssertionError(("endless: no answer", checked, *where))
        count["endless"] += 1
        count["endless no"] += exact[0] == "Never"


# The calculus as the judge -------------------------------------------------------------------

NEXT = """(= (judge:next $program $term)
   (let* (($terms (cons-atom $term ())) ($found (transform:step $program "" $terms)))
     (case (index-atom $found (- (size-atom $found) 1))
       (((stepped (successors $n) (finished true)) (foldl-atom $found () $all $one (case $one (((successor $next) (cons-atom $next $all)) ($other $all)))))
        ($other Silence)))))
"""


def variables(t):
    return [x for x in map(str, free_atoms(t)) if x.startswith("$")]


def free_atoms(t):
    return [a for x in t for a in free_atoms(x)] if isinstance(t, tuple) else [t]


def without_calls(t):
    """(z. (@apply $f z)) is $f."""
    if not isinstance(t, tuple):
        return t
    t = tuple(map(without_calls, t))
    if len(t) == 2 and isinstance(t[0], str) and t[0].endswith(".") and isinstance(t[1], tuple) and t[1][:1] == ("@apply",) and t[1][-1] == t[0][:-1] and t[0][:-1] not in t[1][1:-1]:
        return t[1][1] if len(t[1]) == 3 else t[1][:-1]
    return t


class Written:
    """A program as it stands, run by the calculus itself.  Terms are compared by what its collections say, and without the
    words that an equation defines."""

    def __init__(self, text):
        self.text, self.forms, self.laws, self.words = text, parse(f"({text})"), {}, {}
        for f in self.forms:
            sides = () if f[0] != "equation" else f[2][2:] if f[2][0] == "at" else f[2:]
            if len(sides) == 3:
                left, right = without_calls(sides[0]), without_calls(sides[2])
                # a part that the equation writes as an abstraction has to be one
                bodies = {x for side, short in ((sides[0], left), (sides[2], right)) for x in called(side) if x in variables(short)}
                for word, meaning in ((left, right), (right, left)):
                    if isinstance(word, tuple) and isinstance(meaning, tuple) and (word[0], len(word)) not in self.words and all(isinstance(x, str) and x.startswith("$") for x in word[1:]) \
                            and len(set(word)) == len(word) and set(variables(meaning)) == set(word[1:]) and not any(look(meaning, at)[0] == word[0] and len(look(meaning, at)) == len(word) for at in inside(meaning)):
                        self.words[word[0], len(word)] = (word[1:], meaning, bodies)
                        break
        for f in self.forms:
            if f[0] == "collection":
                self.laws[f[1]] = ("bag" if "bag" in f else "set" if "set" in f else "vec", "flatten" in f, next((o[1] for o in f if o[0] == "unit"), None))

    def same(self, value, names=(), given={}):
        """One value for all ways to write a term.  A text and a symbol are two things here.  Bound variables are numbered from
        the outermost one; what is GIVEN for a variable keeps the names that it had where it stood."""
        if isinstance(value, str):
            if value in given:
                what, seen, more = given[value]
                return self.same(what, (*seen, *[None] * (len(names) - len(seen))), more)
            return next((("#", i) for i in reversed(range(len(names))) if names[i] == value), value)
        if len(value) == 2 and isinstance(value[0], str) and value[0].endswith("."):
            return ("^", self.same(value[1], (*names, value[0][:-1]), given))
        # a bound name can be the head of a term
        head, size = self.same(value[0], names) if isinstance(value[0], str) else value[0], len(value)
        if (head, size) in self.words:
            own, meaning, bodies = self.words[head, size]
            if all(x not in bodies or self.is_abstraction(part, given) for x, part in zip(own, value[1:])):
                return self.same(meaning, (None,) * len(names), {x: (part, names, given) for x, part in zip(own, value[1:])})
        parts = [self.same(x, names, given) for x in value[1:]]
        kind, flat, unit = self.laws.get(head, ({"HashBag": "bag", "HashSet": "set"}.get(head[0]), False, None))
        if flat:
            nil = unit if unit is None or isinstance(unit, tuple) else (unit,)
            parts = [y for x in parts if x != nil for y in (x[1:] if x[0] == head else [x])]
        if kind == "set":
            parts = list(dict.fromkeys(parts))
        if flat and len(parts) < 2:
            return parts[0] if parts else nil
        return (head, *(sorted(parts, key=repr) if kind in ("bag", "set") else parts))

    def is_abstraction(self, value, given):
        while isinstance(value, str) and value in given:
            value, _, given = given[value]
        return isinstance(value, tuple) and len(value) == 2 and isinstance(value[0], str) and value[0].endswith(".")



def called(t):
    """The variables that are applied to bound names, as $f in (z. (@apply $f z))."""
    if not isinstance(t, tuple):
        return set()
    return ({t[1]} if t[:1] == ("@apply",) else set()).union(*map(called, t))


def by_the_calculus(lib, program, starts, count, rng, goals=(), least=2):
    """The same comparison as above, with all terms that the calculus itself reaches; whether the library read the program."""
    forms = f"{NEXT}(= (the-program) (quote ({program.text})))\n(= (the-raw) (quote ((budget 10000000) {program.text})))\n"
    name = lambda terms: "\n".join(f"(= (the-{n}) (quote {show(t)}))" for n, t in terms.items())
    runs = lib.ask(forms + name({f"start{i}": t for i, t in enumerate(starts)}),
                   [f"(reach:search (Asked (fn state (judge:next (the-raw) state))) (the-start{i}) nowhere 100)" for i in range(len(starts))])
    everything, read = [e[1] for run in runs if run[0] == "Explored" for e in run[1:]], None
    for start, run in zip(starts, runs):
        if run[0] != "Explored" or len(run) <= least:
            continue
        states = {program.same(e[1]): e[1] for e in run[1:]}
        asked = list(goals) or [rng.choice(run[1:])[1], run[-1][1], rng.choice(everything), changed_over(rng, rng.choice(run[1:])[1]), changed_over(rng, run[-1][1])]
        texts = forms + name({"start": start, "states": tuple(states.values()), **{f"goal{i}": g for i, g in enumerate(asked)}}) + "\n(= (the-plan) (alike:plan (the-program) (the-start)))"
        refused = "Refused" in lib.ask(texts, ["(car-atom (the-plan))", "(car-atom (alike:search (the-plan) (the-start) (quote (No Such Term)) 1))"])
        verdicts = [q for i in range(len(asked)) for q in (
            f"(let $r (alike:search (the-plan) (the-start) (the-goal{i}) 400) (Answer (alike:given (the-plan) (the-goal{i})) (alike:check (the-program) (the-start) (the-goal{i}) $r) (alike:lift (the-program) (the-start) $r)))",
            f"(let $r (alike:exact (the-plan) (the-start) (the-goal{i}) 400) (Answer $r (alike:check-exact (the-program) (the-start) (the-goal{i}) $r)))",
            # no more than the claim itself
            f"(let $same (index-atom (the-plan) 1) (let* (($s (alike:clean (the-plan) () (alike:renamed $same (the-start)))) ($g (alike:clean (the-plan) () (alike:renamed $same (the-goal{i}))))) "
            f"(alike:check-exact (the-program) (the-start) (the-goal{i}) (Never (Not () None $s $g)))))")]
        where = (show(start), program.text)
        if refused:
            for i, answer in enumerate(lib.ask(texts, [f"({check} (the-program) (the-start) (the-goal{i}) (Path (the-start) (the-goal{i})))" for i in range(len(asked)) for check in ("alike:check", "alike:check-exact")])):
                if answer[0] != "Rejected":
                    raise AssertionError(("a verdict about a program that is refused", answer, *where))
            count["not read"] += 1
            read = read or False
            continue
        read = True
        named, nexts, whole, *answers = lib.ask(texts, ["(map-atom (the-states) $t (alike:given (the-plan) $t))", "(map-atom (the-states) $t (map-atom (judge:next (the-raw) $t) $u (alike:given (the-plan) $u)))",
                                                        "(alike:search (the-plan) (the-start) (quote (No Such Term)) 400)", *verdicts])
        after = {}
        for t, us in zip(named, nexts):
            if after.setdefault(show(t), set(map(show, us))) != set(map(show, us)):
                raise AssertionError(("not alike", show(t), *where))
        if whole[0] != "Explored" or {show(e[1]) for e in whole[1:]} != set(after):
            raise AssertionError(("states", show(whole)[:400], sorted(after)[:4], *where))
        for i, goal in enumerate(asked):
            (_, group, verdict, lifted), (_, exact, checked), claim = answers[3 * i:3 * i + 3]
            possible, reached = show(group) in after, program.same(goal) in states
            if claim == ("Unreachable" if reached else "Reachable"):
                raise AssertionError(("a claim is taken for its proof", claim, show(goal), *where))
            if verdict != ("Reachable" if possible else "Unreachable") or checked not in ("Reachable" if reached else "Unreachable", "Unknown"):
                raise AssertionError(("by the calculus", possible, verdict, reached, checked, show(goal), show(exact)[:300], *where))
            if lifted[0] != ("Lifted" if possible else "NoWay") or possible and (program.same(lifted[1]) != program.same(start) or any(program.same(t) not in states for t in lifted[1:])):
                raise AssertionError(("lifted", show(lifted)[:300], *where))
            count["by the calculus"] += 1
            count["by it reached"] += reached
            count["undecided"] += checked == "Unknown"
    return read


def inside(t, at=()):
    """Where the terms with a head stand."""
    if isinstance(t, tuple) and t:
        if isinstance(t[0], str) and not t[0].endswith("."):
            yield at
        for i, x in enumerate(t[1:], 1):
            yield from inside(x, (*at, i))


def changed_over(rng, t):
    """The term with two heads changed over, if there are two with the same number of parts."""
    spots = [(a, b) for a in inside(t) for b in inside(t) if a < b and a != b[:len(a)] and len(look(t, a)) == len(look(t, b)) and look(t, a)[0] != look(t, b)[0]]
    if not spots:
        return t
    a, b = rng.choice(spots)
    ha, hb = look(t, a)[0], look(t, b)[0]
    return put(put(t, a, lambda x: (hb, *x[1:])), b, lambda x: (ha, *x[1:]))


def declared(sorts):
    """Constructors with the sorts of their parts: a part (S T) is a function from names of sort S, or (S1 S2 T) from two."""
    forms = []
    for head, (sort, *parts) in sorts.items():
        forms.append(f'(result-sort "{head}" "{sort}")' if isinstance(sort, str) else f'(result-sort "{head}" (Arrow "{sort[0]}" "{sort[1]}"))')
        for i, part in enumerate(parts):
            if isinstance(part, str):
                forms.append(f'(congruence "{head}" {i} "{part}")')
            else:
                arrow = f'"{part[-1]}"'
                for name in reversed(part[:-1]):
                    arrow = f'(Arrow "{name}" {arrow})'
                forms += [f'(congruence "{head}" {i} {arrow} (body "{part[0]}"))', f'(context "{head}" {i} (body "{part[0]}"))']
    return " ".join(forms)


# Two sorts: names can take steps of their own, below binders of both sorts and below two at once
NAMES = declared({"New": ("P", ("N", "P")), "Tag": ("N", ("P", "N")), "Both": ("P", ("N", "P", "P")), "Say": ("P", "N", "P"), "Nil": ("P",), "n": ("N",),
                  "Job": ("N", "N"), "Done": ("N", "N"), "Up": ("P", "P"), "Off": ("P", "P")}) + \
    ' (context "Say" 0) (context "Say" 1) (rewrite "Work" (at "N" ("Job" $x) ~> ("Done" $x))) (rewrite "Shut" (at "P" ("Up" $x) ~> ("Off" $x)))'

OPENS = "(rewrite make (Make $x) ~> (z. (Go z $x))) (rewrite go (Go $x $y) ~> (Went $x $y)) "

# Words that an equation defines. Up and Off are processes, Job and Done are names
WORDS = NAMES + " " + declared({"Twice": ("P", "P"), "Of": ("P", "P", "N"), "Zero": ("P",), "Kept": ("P", "N", "P"), "Hidden": ("P", ("N", "P")), "Late": ("P", "P"), "Met": ("P", "P")}).replace(' (context "Hidden" 0 (body "N"))', "")


def means(left, right, sort="P"):
    return f' (equation "{re.findall(chr(34) + "(.*?)" + chr(34), left)[0]}" (at "{sort}" {left} = {right}))'


# Programs with something unusual, a start, goals, and whether the library reads such a program (and then decides all of it)
ODD = {
    "a name below binders of both sorts": (NAMES, '("New" (x. ("Say" ("Tag" (y. ("Tag" (z. ("Job" x))))) ("New" (u. ("Up" ("Nil")))))))',
                                           ('("New" (x. ("Say" ("Tag" (y. ("Tag" (z. ("Done" x))))) ("New" (u. ("Off" ("Nil")))))))', '("New" (x. ("Say" ("Tag" (y. ("Tag" (z. ("Done" y))))) ("New" (u. ("Off" ("Nil")))))))'), True),
    "a row of binders of two sorts": (NAMES, '("Both" (x. (y. ("Say" ("Job" x) ("Up" y)))))', ('("Both" (x. (y. ("Say" ("Job" x) ("Off" y)))))', '("Both" (x. (y. ("Say" ("Done" x) ("Off" y)))))', '("Both" (x. (y. ("Say" ("Done" x) ("Off" ("Nil"))))))'), True),
    "a rule for the first of a row": (declared({"Job": ("T", "N"), "Done": ("T", "N"), "n": ("N",)}) + ' (result-sort "Row" "T") (collection "Row" vec (rest (Vec "T")) (sort "T")) '
                                      '(rewrite "First" (at "T" ("Row" $p (@rest $r)) ~> ("Row" $q (@rest $r)) (when (step "T" $p $q)))) (rewrite "Work" (at "T" ("Job" $x) ~> ("Done" $x)))',
                                      '("Row" ("Job" ("n")) ("Job" ("n")))', ('("Row" ("Done" ("n")) ("Job" ("n")))', '("Row" ("Job" ("n")) ("Done" ("n")))'), True),
    "nothing is said about steps": ("(native-binder lam) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(Pair (Job 1) (Job 2))", ("(Pair (Done 1) (Job 2))", "(Pair (Done 2) (Job 1))"), True),
    "a text and a symbol": ('(context Pair each) (rewrite r ("Job" $x) ~> (Job $x))', '(Pair (Job 1) ("Job" 2))', ('(Pair ("Job" 1) ("Job" 2))', "(Pair (Job 1) (Job 2))"), True),
    "a rule takes a binder away": ("(context New 0) (rewrite eta (y. (App $f y)) ~> $f)", "(New (c. (App g c)))", ("(New g)", "(New (c. g))"), False),
    "a rule makes a binder": ("(context Pair each) (rewrite make (Make $x) ~> (y. (Two y $x)))", "(Pair (Make 1) (Make 2))", ("(Pair (z. (Two z 1)) (Make 2))", "(Pair (z. (Two z 2)) (Make 2))"), True),
    "nothing below a new binder moves": (OPENS + "(context Pair each)", "(Pair (Make 1) (Make 2))", ("(Pair (z. (Go z 1)) (Make 2))", "(Pair (z. (Went z 1)) (Make 2))", "(Pair (z. (Go z 1)) (y. (Go y 2)))"), True),
    "a new binder in a place for bodies": (OPENS + "(context Box 0) (context Box 0 body) (context Pair each)", "(Pair (Box (Make 1)) (Make 2))",
                                           ("(Pair (Box (z. (Went z 1))) (Make 2))", "(Pair (Box (z. (Go z 1))) (z. (Went z 2)))", "(Pair (Box (z. (Went 1 z))) (Make 2))"), True),
    "a new binder below an open one": (OPENS + "(context New 0 body) (context Pair each)", "(New (x. (Make x)))", ("(New (x. (z. (Went z x))))", "(New (x. (z. (Went x z))))", "(New (x. (z. (Go z x))))"), True),
    "a new binder in a pair below an open one": (OPENS + "(context New 0 body) (context Pair each)", "(New (x. (Pair (Make x) (Go x 1))))", ("(New (x. (Pair (z. (Go z x)) (Went x 1))))", "(New (x. (Pair (z. (Went z x)) (Go x 1))))"), True),
    "two new binders, one after the other": (OPENS + "(rewrite twice (Twice $x) ~> (z. (Make z))) (context New 0 body) (context Pair each)", "(New (x. (Pair (Go x 1) (Twice x))))",
                                             ("(New (x. (Pair (Went x 1) (z. (Make z)))))", "(New (x. (Pair (Went x 1) (z. (y. (Go y z))))))"), True),
    "two new binders below an open one": (OPENS + "(rewrite twice (Twice $x) ~> (z. (Make z))) (context New 0 body)", "(New (x. (Twice x)))", ("(New (x. (z. (y. (Went y z)))))", "(New (x. (z. (y. (Went z y)))))", "(New (x. (z. (y. (Went y x)))))"), True),
    "the term becomes an abstraction": (OPENS + "(context New 0 body)", "(Make 1)", ("(y. (Go y 1))", "(y. (Went y 1))"), True),
    "a new binder of two sorts": (declared({"New": ("P", ("N", "M", "P")), "Open": (("M", "P"), "N"), "Say": ("P", "N", "M"), "Said": ("P", "N", "M"), "Job": ("N", "N"), "Done": ("N", "N"), "m": ("M",)}) + ' (context "Said" 0) '
                                  '(rewrite "Make" (at (Arrow "M" "P") ("Open" $x) ~> (z. ("Say" $x z)))) (rewrite "Go" (at "P" ("Say" $x $y) ~> ("Said" $x $y))) (rewrite "Work" (at "N" ("Job" $x) ~> ("Done" $x)))',
                                  '("New" (x. ("Open" ("Job" x))))', ('("New" (x. (z. ("Said" ("Done" x) z))))', '("New" (x. (z. ("Said" ("Done" x) ("m")))))', '("New" (x. (z. ("Say" ("Done" x) z))))'), True),
    "a frame that does not enter the binder": ("(context New 0) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(Pair (Job 1) (New (x. (Job x))))", ("(Pair (Done 1) (New (x. (Job x))))", "(Pair (Job 1) (New (x. (Done x))))"), True),
    "a body where no binder is": ("(context New 0 body) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(Pair (Job 1) (New (Job 2)))", ("(Pair (Done 1) (New (Job 2)))", "(Pair (Job 1) (New (Done 2)))"), True),
    "the term is an abstraction itself": ("(context New 0 body) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(x. (Pair (Job x) (New (y. (Job x)))))",
                                          ("(y. (Pair (Job y) (New (x. (Job y)))))", "(y. (Pair (Done y) (New (x. (Job y)))))", "(y. (Pair (Job y) (New (x. (Job x)))))"), True),
    "a row of binders without a body in its declaration": (NAMES.replace('(congruence "Both" 0 (Arrow "N" (Arrow "P" "P")) (body "N"))', '(congruence "Both" 0 (Arrow "N" (Arrow "P" "P")))'),
                                                           '("Both" (x. (y. ("Say" ("Job" x) ("Up" y)))))', ('("Both" (x. (y. ("Say" ("Done" x) ("Off" y)))))', '("Both" (x. (y. ("Say" ("Job" x) ("Off" ("Nil"))))))'), True),
    "a frame into the first of two binders": ("(context Fun 0 body) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(Pair (Job 1) (Fun (x. (y. (Job x)))))",
                                              ("(Pair (Job 1) (Fun (x. (y. (Done x)))))", "(Pair (Done 1) (Fun (x. (y. (Job x)))))", "(Pair (Done 1) (Fun (x. (y. (Done x)))))"), True),
    "the second one of a row": ("(collection Row vec) (context Row 1) (rewrite r (Job $x) ~> (Done $x))", "(Row (Job 1) (Job 2) (Job 3))", ("(Row (Job 1) (Done 2) (Job 3))", "(Row (Done 1) (Job 2) (Job 3))"), True),
    "a premise for one part": (declared({"Pair": ("T", "T", "T"), "Job": ("T", "N"), "Done": ("T", "N"), "n": ("N",)}) + ' (rewrite "Left" (at "T" ("Pair" $p $r) ~> ("Pair" $q $r) (when (step "T" $p $q)))) '
                               '(rewrite "Work" (at "T" ("Job" $x) ~> ("Done" $x)))',
                               '("Pair" ("Job" ("n")) ("Job" ("n")))', ('("Pair" ("Done" ("n")) ("Job" ("n")))', '("Pair" ("Job" ("n")) ("Done" ("n")))'), True),
    "from one sort to another": (declared({"Toss": ("Coin", "N"), "Heads": ("Side", "N"), "n": ("N",)}) + ' (rewrite "Throw" (at (sorts "Coin" "Side") ("Toss" $x) ~> ("Heads" $x)))',
                                 '("Toss" ("n"))', ('("Heads" ("n"))', '("Toss" ("n"))'), False),
    "a word for a term with its part twice": (WORDS + means('("Twice" $x)', '("Say" ("n") ("New" (y. ("Both" (u. (v. ("Say" u $x))) $x))))').replace('("Both" (u. (v. ("Say" u $x))) $x)', '("Say" y ("Say" ("Job" y) $x))').replace('("Say" ("n") ("New"', '("Say" ("Job" ("n")) ("New"'),
                                              '("Twice" ("Up" ("Nil")))', ('("Say" ("Done" ("n")) ("New" (y. ("Say" y ("Say" ("Done" y) ("Off" ("Nil")))))))', '("Twice" ("Off" ("Nil")))', '("Say" ("Done" ("n")) ("New" (y. ("Say" y ("Say" ("Done" ("n")) ("Off" ("Nil")))))))'), True),
    "a word whose parts change places": (WORDS + means('("Of" $x $y)', '("Say" $y $x)'), '("New" (x. ("Of" ("Up" ("Nil")) ("Job" x))))', ('("New" (x. ("Of" ("Off" ("Nil")) ("Done" x))))', '("New" (x. ("Say" ("Done" x) ("Up" ("Nil")))))', '("New" (x. ("Say" ("Done" ("n")) ("Up" ("Nil")))))'), True),
    "a word without parts": (WORDS + means('("Zero")', '("Up" ("Nil"))'), '("Say" ("Job" ("n")) ("Zero"))', ('("Say" ("Done" ("n")) ("Off" ("Nil")))', '("Say" ("Done" ("n")) ("Zero"))', '("Say" ("Job" ("n")) ("Nil"))'), True),
    "a word in the words for others": (WORDS + means('("Of" $x $y)', '("Say" $y ("Twice" $x))') + means('("Twice" $x)', '("Say" ("Job" ("n")) $x)') + means('("Zero")', '("Of" ("Nil") ("n"))'),
                                       '("Of" ("Zero") ("Job" ("n")))', ('("Say" ("Done" ("n")) ("Say" ("Done" ("n")) ("Say" ("n") ("Say" ("Done" ("n")) ("Nil")))))', '("Of" ("Zero") ("Done" ("n")))', '("Zero")'), True),
    "a rule for a word": (WORDS + means('("Twice" $x)', '("Say" ("n") ("Say" ("n") $x))') + ' (rewrite "Meet" (at "P" ("Twice" $x) ~> ("Met" $x)))', '("New" (x. ("Say" ("n") ("Say" ("n") ("Up" ("Nil"))))))',
                          ('("New" (x. ("Met" ("Up" ("Nil")))))', '("New" (x. ("Twice" ("Off" ("Nil")))))', '("New" (x. ("Say" ("n") ("Met" ("Nil")))))'), True),
    "a rule makes a word": (WORDS + means('("Late" $x)', '("New" (y. ("Say" ("Job" y) $x)))') + ' (rewrite "Wait" (at "P" ("Up" $x) ~> ("Late" $x)))', '("New" (y. ("Up" ("Say" y ("Nil")))))',
                            ('("New" (y. ("New" (z. ("Say" ("Done" z) ("Say" y ("Nil")))))))', '("New" (y. ("New" (z. ("Say" ("Done" z) ("Say" z ("Nil")))))))', '("New" (y. ("Late" ("Say" y ("Nil")))))'), True),
    "a word in itself, below names": (WORDS + means('("Late" $x)', '("New" (y. ("Say" ("Job" y) $x)))'), '("New" (y. ("Late" ("Late" ("Say" y ("Nil"))))))',
                                      ('("New" (a. ("New" (b. ("Say" ("Done" b) ("New" (c. ("Say" ("Job" c) ("Say" a ("Nil"))))))))))', '("New" (a. ("New" (b. ("Say" ("Done" b) ("New" (c. ("Say" ("Job" c) ("Say" b ("Nil"))))))))))'), True),
    "a word that is used before it is defined": (WORDS + means('("Twice" $x)', '("New" (y. ("Say" ("Job" y) ("Late" ("Say" y $x)))))') + means('("Late" $x)', '("New" (y. ("Say" ("Job" y) $x)))'), '("Twice" ("Up" ("Nil")))',
                                                ('("New" (a. ("Say" ("Done" a) ("New" (b. ("Say" ("Job" b) ("Say" a ("Off" ("Nil")))))))))', '("New" (a. ("Say" ("Done" a) ("New" (b. ("Say" ("Job" b) ("Say" b ("Off" ("Nil")))))))))', '("Twice" ("Off" ("Nil")))'), True),
    "a judgment with the name of a word": ((WORDS + means('("Late" $x)', '("Say" ("n") $x)') + ' (mode "Late" (in $p) (out) (sorts "P")) (infer Fine --- ("Late" ("Nil"))) (rewrite "Ask" (at "P" ("Met" $x) ~> $x (when (relation "Late" (sorts "P") $x))))').replace('"Late"', "Late"),
                                           '("Say" ("Job" ("n")) ("Met" ("Nil")))', ('("Say" ("Done" ("n")) ("Nil"))', '("Say" ("Job" ("n")) ("Nil"))'), False),
    "a judgment about a word": (WORDS + means('("Late" $x)', '("Say" ("n") $x)') + ' (mode ok (in $p) (out) (sorts "P")) (infer Fine --- (ok ("Late" ("Nil")))) (rewrite "Ask" (at "P" ("Met" $x) ~> $x (when (relation ok (sorts "P") $x))))',
                                '("Say" ("Job" ("n")) ("Met" ("Say" ("n") ("Nil"))))', ('("Say" ("Done" ("n")) ("Say" ("n") ("Nil")))', '("Say" ("Job" ("n")) ("Late" ("Nil")))', '("Say" ("Job" ("n")) ("Nil"))'), True),
    "a word with a part that is a function": (WORDS + means('("Hidden" (x. (@apply $f x)))', '("Say" ("Job" ("n")) ("New" (z. (@apply $f z))))'), '("Hidden" (x. ("Say" ("Job" x) ("Nil"))))',
                                              ('("Hidden" (x. ("Say" ("Done" x) ("Nil"))))', '("Say" ("Done" ("n")) ("Hidden" (x. ("Say" ("Job" x) ("Nil")))))', '("Hidden" (x. ("Say" ("Done" ("n")) ("Nil"))))'), True),
    "two words for one thing": (WORDS + means('("Zero")', '("Nil")') + means('("Met" $x)', '("Up" $x)') + means('("Up" $x)', '("Late" $x)'), '("Say" ("Job" ("n")) ("Met" ("Zero")))',
                                ('("Say" ("Done" ("n")) ("Off" ("Nil")))', '("Say" ("Done" ("n")) ("Late" ("Zero")))', '("Say" ("Job" ("n")) ("Off" ("Late" ("Nil"))))'), True),
    "a word that steps go into": (WORDS + means('("Late" $x)', '("Say" ("n") $x)') + ' (context "Late" 0)', '("Late" ("Up" ("Nil")))', ('("Late" ("Off" ("Nil")))', '("Say" ("n") ("Up" ("Nil")))'), False),
    "a frame of another name": (WORDS + means('("Late" $x)', '("Met" $x)') + ' (context "Late" 0)', '("Met" ("Up" ("Nil")))', ('("Met" ("Off" ("Nil")))', '("Late" ("Off" ("Nil")))', '("Off" ("Up" ("Nil")))'), True),
    "a word whose function gets another name": (WORDS + means('("Hidden" (x. (@apply $f x)))', '("New" (z. ("New" (y. (@apply $f z)))))'), '("Say" ("Job" ("n")) ("Hidden" (x. ("Say" ("Job" x) ("Nil")))))',
                                                ('("Say" ("Done" ("n")) ("New" (z. ("New" (y. ("Say" ("Job" z) ("Nil")))))))',), False),
    "a word that forgets a part": (WORDS + means('("Late" $x)', '("Nil")'), '("Say" ("Job" ("n")) ("Late" ("Nil")))', ('("Say" ("Done" ("n")) ("Nil"))',), None),
    "a word for its part": (WORDS + means('("Late" $x)', "$x"), '("Say" ("Job" ("n")) ("Late" ("Nil")))', ('("Say" ("Done" ("n")) ("Nil"))',), None),
    "two words, each in the other": (WORDS + means('("Late" $x)', '("Up" ("Met" $x))') + means('("Met" $x)', '("Off" ("Late" $x))'), '("Say" ("Job" ("n")) ("Nil"))', ('("Say" ("Done" ("n")) ("Nil"))',), False),
    "a word on a condition": (WORDS + ' (mode ok (in $p) (out) (sorts "P")) (infer Fine --- (ok ("Nil"))) (equation "Late" (at "P" ("Late" $x) = ("Up" $x) (when (relation ok (sorts "P") $x))))', '("Say" ("Job" ("n")) ("Late" ("Nil")))',
                              ('("Say" ("Done" ("n")) ("Off" ("Nil")))',), False),
    "a word for abstractions only": (WORDS + ' (result-sort "Make" (Arrow "N" "P")) (result-sort "Keep" "P") (congruence "Keep" 0 (Arrow "N" "P")) (result-sort "Hid" "P") (congruence "Hid" 0 (Arrow "N" "P"))' +
                                     means('("Hid" (x. (@apply $f x)))', '("Say" ("n") ("Keep" (z. (@apply $f z))))') + ' (rewrite "Meet" (at "P" ("Hid" $f) ~> ("Met" ("Keep" $f))))',
                                     '("Say" ("Job" ("n")) ("Say" ("n") ("Keep" ("Make"))))', ('("Say" ("Done" ("n")) ("Met" ("Keep" ("Make"))))', '("Say" ("Done" ("n")) ("Hid" ("Make")))'), False),
    "a bound name that is called like a rule's head": ("(context New 0 body) (context Pair each) (rewrite r (Job $x) ~> (Done $x))", "(New (Job. (Pair (Job 1) (Box 2))))", ("(New (Job. (Pair (Done 1) (Box 2))))", "(New (f. (Pair (f 1) (Box 2))))"), False),
    "numbers as heads": ("(context Pair each) (rewrite p (1 $x) ~> (2 $x)) (rewrite q (2 $x) ~> (3 $x))", "(Pair (1 a) (2 b))", ("(Pair (2 a) (2 b))", "(Pair (1 a) (1 b))", "(Pair (3 a) (2 b))", "(Pair (3 b) (3 a))"), True),
    "a member that is a variable": ("(collection Hall bag) (context Pair each) (context Hall each) (rewrite drop (Hall $x (@rest $r)) ~> (Hall (@rest $r))) (rewrite r (Job $x) ~> (Done $x))", "(Pair (Hall (Job 1) (Job 2)) (Job 3))",
                                    ("(Pair (Hall (Done 1)) (Job 3))", "(Pair (Hall) (Done 3))", "(Pair (Hall (Done 3)) (Job 3))"), True),
}


def odd(lib, count):
    for title, (forms, start, goals, readable) in ODD.items():
        program, before = Written(forms if "(native-binder lam)" in forms else f"(step one) (native-binder lam) {forms}"), count["undecided"]
        try:
            read = by_the_calculus(lib, program, [parse(start)], count, random.Random(1), [parse(g) for g in goals], least=1)
        except AssertionError as trouble:
            raise AssertionError(("something unusual", title, *trouble.args)) from None
        # None: the calculus itself finishes no step there
        if read != readable or readable is True and count["undecided"] > before:
            raise AssertionError(("something unusual", title, "read", read, "undecided", count["undecided"] - before))
    # evidence that says of a place for bodies that nothing moves there
    text = f"(= (the-program) (quote ((step one) (native-binder lam) {OPENS}(context Box 0) (context Box 0 body))))\n(= (the-start) (quote (Box (Make 1))))\n(= (the-goal) (quote (Box (z. (Went z 1)))))"
    pairs = lambda here: f"(quote (Never (Not () None (Box (Make 1)) (Box (alike_0. (Went alike_0 1)))) (Not () {here} (Make 1) (alike_0. (Went alike_0 1))) (Not () {here} (alike_0. (Go alike_0 1)) (alike_0. (Went alike_0 1)))))"
    for here in ("None", "Any"):
        said, = lib.ask(text, [f"(alike:check-exact (the-program) (the-start) (the-goal) {pairs(here)})"])
        if said[0] != "Rejected":
            raise AssertionError(("false evidence about a new abstraction", here, said))
    # evidence that is no list of pairs is rejected, and ends nothing
    junk = ("(Never (Not () None (Box (Make 1)) (Box (z. (Went z 1)))) (Crowded () a b $x))", "(Never $x)", "(Never (Not () None $a $b))", "(Never (Pair a b))", "(Never (Crowded () a b c))", "(Never (Not $u None a b))")
    for lie, said in zip(junk, lib.ask(text, [f"(alike:check-exact (the-program) (the-start) (the-goal) (quote {lie}))" for lie in junk])):
        if said != ("Rejected", "Malformed"):
            raise AssertionError(("evidence that is no list of pairs", lie, said))
    # where the calculus finishes no step there is no verdict: a rule that it refuses to read, and a term in which a part has the wrong sort
    for forms, start, goal in (("(context Pair each) (rewrite r (P0 $x) ~> (P1 $y))", "(Pair (P0 1) (P0 2))", "(Pair (P1 1) (P0 2))"),
                               # an equation whose sides disagree about the sort of a part
                               (WORDS + ' (equation "Late" (at "P" ("Late" $x) = ("Say" $x ("Nil"))))', '("Say" ("Job" ("n")) ("Nil"))', '("Say" ("Done" ("n")) ("Nil"))'),
                               (NAMES, '("Say" ("Up" ("Nil")) ("Nil"))', '("Say" ("Off" ("Nil")) ("Nil"))'), (NAMES, '("Say" ("Job" 1) ("Nil"))', '("Say" ("Done" 1) ("Nil"))')):
        text = f"(= (the-program) (quote ((step one) (native-binder lam) {forms})))\n(= (the-start) (quote {start}))\n(= (the-goal) (quote {goal}))\n(= (the-plan) (alike:plan (the-program) (the-start)))"
        lies = ("(Path (the-start) (the-goal))", f"(quote (Never (Not () None {start} {goal})))", "(quote (Never))", "(Path (the-start))", "(Explored)",
                "(alike:search (the-plan) (the-start) (the-goal) 9)", "(alike:exact (the-plan) (the-start) (the-goal) 9)")
        if lib.ask(text, ["(car-atom (the-plan))"]) != ["Refused"]:
            raise AssertionError(("not refused, although no step is finished", start, forms[-200:]))
        for check in ("alike:check", "alike:check-exact"):
            itself = "(if (== (car-atom (the-plan)) Refused) (the-start) (alike:clean (the-plan) () (the-start)))"
            said = lib.ask(text, [f"({check} (the-program) (the-start) (the-goal) {lie})" for lie in lies] +
                           # these would be right for any program whose rules do not start at the head of the term
                           [f"({check} (the-program) (the-start) (the-start) (let $r {itself} (cons-atom Path (cons-atom $r ()))))",
                            f"(let $r {itself} ({check} (the-program) (the-start) (quote (Elsewhere)) (Never (Not () None $r (Elsewhere)))))"])
            if {"Reachable", "Unreachable"} & {a for a in said if isinstance(a, str)}:
                raise AssertionError(("a verdict although no step is finished", check, start, said))


HEADS = {"New": ("P", ("N", "P")), "Tag": ("N", ("P", "N")), "Both": ("P", ("N", "P", "P")), "Say": ("P", "N", "P"), "Nil": ("P",), "n": ("N",), "Job": ("N", "N"), "Done": ("N", "N"), "Up": ("P", "P"), "Off": ("P", "P"), "Open": (("P", "P"), "N")}


def with_words(rng):
    """A random program over names and processes: words that its equations define, by terms that may bind names, use other words
    and repeat their parts; rules for words, rules that make words, and rules that make a binder."""
    heads = {h: v for h, v in HEADS.items() if h not in ("Tag", "Open") or rng.random() < .5}

    def term(sort, depth, names, use=()):
        """A random term with these names; those to USE are put somewhere."""
        if isinstance(sort, tuple):              # a function: its name is new
            if len(sort) == 2 and sort in {v[0] for v in heads.values()} and rng.random() < .5:
                return ('"Open"', term("N", depth - 1, names, use))
            function = [n for n, s in names if s == sort]
            if len(sort) == 2 and function and (function[0] in use or rng.random() < .3):
                return ("z.", ("@apply", function[0], "z"))
            own = f"{rng.choice('xyz')}{len(names)}"
            return (f"{own}.", term(sort[1] if len(sort) == 2 else sort[1:], depth, (*names, (own, sort[0])), use))
        here = [n for n, s in names if s == sort]
        if here and (depth <= 0 or rng.random() < .3) and (not use or list(use) == here[-1:]):
            return use[0] if use else rng.choice(here)
        fitting = [h for h, v in heads.items() if v[0] == sort and (depth > 0 or len(v) == 1 or use)]
        if use:
            fitting = [h for h in fitting if len(heads[h]) > 1]
        if depth < -4 or not fitting:
            raise LookupError
        h = rng.choice(fitting)
        ports = heads[h][1:]
        given = {}
        for u in use:
            given.setdefault(rng.randrange(len(ports)), []).append(u)
        return (f'"{h}"', *(term(s, depth - 1, names, tuple(given.get(i, ()))) for i, s in enumerate(ports)))

    def some(sort, depth, names, use=()):
        for _ in range(200):
            try:
                return term(sort, depth, names, use)
            except LookupError:
                pass
        return None
    forms, words = [], []
    for k in range(rng.randrange(1, 4)):
        sort, parts = rng.choice("PPN"), [rng.choice(("P", "N", "P", ("N", "P"))) for _ in range(rng.randrange(3))]
        names = [(f"$v{i}", s) for i, s in enumerate(parts)]
        meaning = some(sort, 2, tuple(names), tuple(n for n, _ in names))
        if meaning is None or not isinstance(meaning, tuple):
            continue
        whole = (f'"W{k}"', *(n if isinstance(s, str) else ("z.", ("@apply", n, "z")) for n, s in names))
        sides = (whole, meaning) if rng.random() < .7 else (meaning, whole)
        forms.append(f'(equation "W{k}" (at "{sort}" {show(sides[0])} = {show(sides[1])}))')
        heads[f"W{k}"] = (sort, *parts)
        words.append(f"W{k}")
    for k in range(rng.randrange(3)):
        plain = [h for h, v in heads.items() if all(isinstance(s, str) for s in v) and len(v) > 1 and h != "Say"]
        h = rng.choice([w for w in words if w in plain] or plain)
        names = tuple((f"$v{i}", s) for i, s in enumerate(heads[h][1:]))
        made = some(heads[h][0], 1, names)
        if made is not None and made != (left := (f'"{h}"', *(n for n, _ in names))):
            forms.append(f'(rewrite "R{k}" (at "{heads[h][0]}" {show(left)} ~> {show(made)}))')
    if "Open" in heads:
        forms.append(f'(rewrite "Open" (at (Arrow "P" "P") ("Open" $v) ~> {show(some(("P", "P"), 1, (("$v", "N"),), ("$v",)))}))')
    signature = " ".join(re.sub(r' \(context "W\d" \d \(body "."\)\)', "", declared({h: heads[h]})) for h in heads)
    program = Written(f'(step one) (native-binder lam) {signature} (context "Say" 0) (context "Say" 1) (rewrite "Work" (at "N" ("Job" $x) ~> ("Done" $x))) (rewrite "Shut" (at "P" ("Up" $x) ~> ("Off" $x))) {" ".join(forms)}')
    return program, [t for t in (some("P", rng.randrange(2, 5), ()) for _ in range(4)) if t is not None]


class Terms:
    """Random terms of a compiled program, made from its own declarations."""

    def __init__(self, forms):
        self.parts, self.members, sort = {}, {}, {}
        for f in forms:
            if f[0] == "result-sort":
                sort[f[1]] = f[2]
            elif f[0] == "congruence" and f[2] != "each":
                self.parts.setdefault(f[1], {})[int(f[2])] = f[3]
            elif f[0] == "collection":
                options = {o[0]: o[1] for o in f if isinstance(o, tuple)}
                if isinstance(options.get("rest"), tuple):
                    self.members[f[1]] = options["rest"][1]
        self.heads = {s: sorted(h for h in sort if sort[h] == s) for s in set(sort.values())}
        self.starts = sorted(self.heads, key=repr)

    def term(self, rng, sort, depth, names=()):
        known = [n for n, s in names if s == sort]
        if known and rng.random() < .5:
            return rng.choice(known)
        some = lambda s: [self.term(rng, s, depth - 1, names) for _ in range(rng.randrange(1, 4))]
        if isinstance(sort, tuple) and sort[0] in ("HashBag", "HashSet", "Vec"):
            return (sort, *some(sort[1]))
        if isinstance(sort, tuple) and sort[0] == "Arrow":
            name = f"{rng.choice('xyz')}{len(names)}"
            return (f"{name}.", self.term(rng, sort[2], depth, (*names, (name, sort[1]))))
        size = lambda h: 2 if h in self.members else len(self.parts.get(h, ()))
        heads = self.heads.get(sort, [])
        if depth <= 0:
            heads = [h for h in heads if size(h) == min(map(size, heads))]
        if not heads or depth < -3:
            raise LookupError(sort)             # nothing has this sort
        h = rng.choice(heads)
        return (h, *some(self.members[h])) if h in self.members else (h, *(self.term(rng, s, depth - 1, names) for _, s in sorted(self.parts.get(h, {}).items())))


def plain_telescopes(lib, count):
    """A manually supplied, non-dependent telescope can still compress."""
    plain = """(step one) (native-binder lam)
      (telescope "Say" (Pi "P" (a. (Pi "P" (b. (result "P"))))))
      (context "Say" 0) (context "Say" 1)
      (telescope "Up" (Pi "P" (a. (result "P"))))
      (telescope "Off" (Pi "P" (a. (result "P"))))
      (telescope "Nil" (result "P"))
      (telescope "New" (Pi (Arrow "P" "P") (f. (result "P"))))
      (context "New" 0 (body "P"))
      (rewrite "Shut" (at "P" ("Up" $x) ~> ("Off" $x)))"""
    above = '("New" (x. ("Say" ("Up" x) ("Up" ("Nil")))))'
    left = '("New" (x. ("Say" ("Off" x) ("Up" ("Nil")))))'
    right = '("New" (y. ("Say" ("Up" y) ("Off" ("Nil")))))'
    cases = [(plain, above, [left, right]), (plain, left, [right, above])]
    for forms, start, goals in cases:
        before = count["undecided"]
        read = by_the_calculus(lib, Written(forms), [parse(start)], count, None,
                               list(map(parse, goals)), least=1)
        if not read or count["undecided"] != before:
            raise AssertionError(("missing telescope verdict", start, goals, read))
    # A port proved independent still compresses, even below an abstraction.
    same, = lib.ask(f'(= (p) (alike:plan (quote ({plain})) (quote {above})))',
                    [f"(== (alike:given (p) (quote {left})) (alike:given (p) (quote {right})))"])
    if same != "True":
        raise AssertionError(("loss of binder symmetry", same))


def place_pages(lib, pages, host="petta"):
    """Read each signature, formation relation and one-step service from one checked source."""
    driver = """!(import! &self "lib/tcalc_gslt_transport.metta")
!(import! &self "lib/gslt/interpretation/checker_signatures.metta")
!(import! &self "lib/gslt/interpretation/place_observations.metta")
!(import! &self fs)
(= (save $image $name)
   (case $image
     (((Places $data $types $paths $laws $shape)
       (Saved (fs:write (str:concat $name ".data") $data)
              (fs:write (str:concat $name ".form") $types)
              (fs:write (str:concat $name ".steps") $paths)
              (fs:write (str:concat $name ".shape") (repr ($laws $shape)))))
      ($other $other))))
"""
    images = {}
    with tempfile.TemporaryDirectory() as work:
        for i, (path, entry) in enumerate(pages.values()):
            driver += (f'!(save (gslt:compile-places {json.dumps(str(path))} {json.dumps(entry)} LNil) '
                       f'{json.dumps(str(Path(work) / str(i)))})\n')
        p = subprocess.run([lib.binary, "--lang", host, "--profile", "extended", "-e", driver],
                           cwd=ROOT, timeout=180, capture_output=True, text=True)
        if p.returncode or p.stderr:
            raise AssertionError((host, p.returncode, p.stderr[:300], p.stdout[-300:]))
        permitted = {"step", "native-binder", "collection", "space", "normal-carrier", "normal-cancel", "transform"}
        for i, name in enumerate(pages):
            outputs = [Path(work, f"{i}.{key}") for key in ("data", "form", "steps", "shape")]
            if not all(out.is_file() for out in outputs):
                raise AssertionError((host, name, p.stdout[-600:]))
            data, types, paths, shape = (out.read_text() for out in outputs)
            for program in (types, paths):
                assert set(r[0] for r in parse(f"({program})")) <= permitted, name
            assert "(place-sort " in types and "(stage.visit " in paths, name
            images[name] = (data, types, paths, shape)
    return images


def place_data(page):
    data, types, paths, shape = page
    return "(Places " + " ".join(map(json.dumps, (data, types, paths))) + " " + shape[1:-1] + ")"


def typed_examples(lib, page, start, goals, count):
    """Class reachability, exact reachability and independent proof reading must all decide."""
    setup = f"""(= (page) (quote {place_data(page)}))
(= (start) (quote {start}))
(= (plan) (alike:plan (page) (start)))
(= (checked-place $g)
   (let* (($p (page)) ($s (start)) ($plan (plan))
          ($r (alike:search $plan $s $g 80))
          ($t (alike:exact $plan $s $g 80)))
     (Result (reach:kind $r) (alike:check $p $s $g $r)
       (car-atom (alike:lift $p $s $r)) (reach:kind $t) (alike:check-exact $p $s $g $t))))
"""
    rows = lib.ask(setup, [f"(checked-place (quote {g}))" for g in goals])
    for (goal, truth), observed in zip(goals.items(), rows, strict=True):
        possible, exact = truth if isinstance(truth, tuple) else (truth, truth)
        expected = ("Result", "Path" if possible else "Explored",
                    "Reachable" if possible else "Unreachable", "Lifted" if possible else "NoWay",
                    "Path" if exact else "Never", "Reachable" if exact else "Unreachable")
        if expected != observed:
            raise AssertionError((start, goal, expected, observed))
        count["by the calculus"] += 1
        count["by it reached"] += exact


def typed_pages(lib, images, count):
    nat, zero, alias = '("Nat")', '("Zero")', '("ZeroAlias")'
    empty = f'("Nil" {nat})'
    single = f'("Cons" {nat} {zero} {zero} {empty})'
    other = f'("Cons" {nat} {alias} {zero} {empty})'
    changed = f'("Cons" {nat} {zero} ("Succ" {zero}) {empty})'
    vector = images["Families"]
    typed_examples(lib, vector, zero, {f'("Succ" {zero})': True, alias: True, f'("Tag" {zero})': False}, count)
    typed_examples(lib, vector, empty, {single: True, changed: True, other: True}, count)
    typed_examples(lib, vector, single, {changed: True, empty: False}, count)
    typed_examples(lib, vector, other, {single: True, changed: True}, count)
    for bad in (f'("Zero" {nat})', f'("Cons" {nat} ("Succ" {zero}) {zero} {empty})',
                f'("Cons" {nat} {zero} {empty} {empty})'):
        defs = f"(= (p) (quote {place_data(vector)}))\n(= (bad) (quote {bad}))"
        answers = lib.ask(defs, ["(car-atom (alike:plan (p) (bad)))",
                                 "(car-atom (alike:check-exact (p) (bad) (bad) (Path (bad))))",
                                 f"(car-atom (alike:check (p) (quote {single}) (bad) (Path (bad))))"])
        assert answers == ["Invalid", "Rejected", "Rejected"], (bad, answers)

    fst = '("Fst" ("Expr") ("Exprs") ("Mk" ("Expr") ("Exprs") ("Atom") ("Nil")))'
    typed_examples(lib, images["General"], fst, {'("Atom")': True, fst: True, '("Nil")': False}, count)
    mapped = '("lcons" ("N") ("Z") ("lnil" ("N")))'
    typed_examples(lib, images["Lists"], f'("MapList" ("N") ("N") (i. i) {mapped})',
                   {mapped: True, '("lnil" ("N"))': False}, count)
    typed_examples(lib, images["Calls"], '("Send" (x. (y. y)))', {'("A")': True, '("B")': False}, count)
    typed_examples(lib, images["Calls"], '("Send" (x. (y. x)))', {'("A")': False}, count)
    for op in ("Bag", "Set", "Seq"):
        typed_examples(lib, images["Base"], f'("{op}" ("A") ("A"))',
                       {f'("{op}")': True, '("A")': False}, count)
    typed_examples(lib, images["Choices"], '("Group" ("Seed"))',
                   {'("Chosen")': True, '("Marked")': True, '("Cross")': False}, count)
    typed_examples(lib, images["Choices"], '("More" ("Seed"))',
                   {'("Chosen")': True, '("Marked")': False}, count)

    first = '("Room" (x. ("Beside" ("Dark" x) ("Dark" ("Wall")))))'
    left = '("Room" (x. ("Beside" ("Lit" x) ("Dark" ("Wall")))))'
    right = '("Room" (y. ("Beside" ("Dark" y) ("Lit" ("Wall")))))'
    last = '("Room" (v. ("Beside" ("Lit" v) ("Lit" ("Wall")))))'
    rooms = images["Rooms"]
    typed_examples(lib, rooms, first, {left: True, right: True, last: True}, count)
    typed_examples(lib, rooms, left, {right: (True, False), last: True}, count)
    typed_examples(lib, images["Visible"], left, {right: False, last: True}, count)
    # A test at the parent keeps the two positions distinct. An unchanged
    # pair of arguments is required by that rule even under an abstraction.
    typed_examples(lib, images["Visible"], '("Room" (x. ("Beside" ("Lit" x) ("Dark" x))))',
                   {'("Room" (z. ("Wall")))': True}, count)
    setup = f"""(= (page) (quote {place_data(rooms)}))
(= (start) (quote {first}))
(= (goal) (quote {last}))
(= (p) (alike:plan (page) (start)))
(= (restricted)
   (let (Places $data $types $moves $laws $shape) (page)
     (Places $data $types (str:concat "(budget 1)\\n" $moves) $laws $shape)))
"""
    checks = lib.ask(setup, [
        '(let* (($g (quote ("Wall"))) ($all (alike:search (p) (start) $g 80)) '
        '($exact (alike:exact (p) (start) $g 80))) '
        '(Sizes (size-atom (cdr-atom $all)) (size-atom (cdr-atom $exact)) '
        '(alike:check (page) (start) $g $all) (alike:check-exact (page) (start) $g $exact)))',
        '(car-atom (alike:check-exact (page) (start) (goal) (Path (start) (goal))))',
        '(car-atom (alike:check-exact (page) (start) (goal) (Never (Not () None (start) (goal)))))',
        '(car-atom (alike:check (page) (start) (goal) (Path (alike:given (p) (start)) (alike:given (p) (goal)))))',
        '(alike:exact (alike:plan (restricted) (start)) (start) (goal) 80)',
        '(let* (($path (alike:search (p) (start) (goal) 80)) '
        '($lift (alike:lift (page) (start) $path)) ($first (index-atom $lift 1))) '
        '(== (alike:given (p) $first) (alike:given (p) (start))))',
    ])
    assert checks == [("Sizes", "3", "4", "Unreachable", "Unreachable"),
                      "Rejected", "Rejected", "Rejected", "Unknown", "True"], checks


def typed_random(lib, images, rng, some, count):
    """Compare direct native focus against the receiver on typed random terms."""
    definition = """(= (differential $v $s)
   (let* (((Places $data $types $program $mode $shape) (page))
          ($query (quote (Source (Record (focus $s (e. $v) (r. (@ (answer (@apply r unit)))))))))
          ($body (str:concat $program (source:write metta $query)))
          ($trace (transform:outcomes $body "outcomes=answer"))
          ($summary (index-atom $trace (- (size-atom $trace) 1)))
          ($rows (filter-atom $trace $r (== (car-atom $r) outcome))))
     (Probe $summary (map-atom $rows (outcome (answer $x)) $x) (alike:steps (page) $v))))
"""
    # Indexed fields are exercised by typed_pages with their actual
    # dependent arguments. These families support arbitrary closed inputs
    # generated by result sort and lexical scope, including collections.
    for name in ("Base", "Calls", "Choices", "Rooms", "Visible"):
        table = images[name]
        signature = Written(table[0])
        constructors = Terms(signature.forms)
        terms = []
        for _ in range(max(16, 8 * some)):
            sort = rng.choice(constructors.starts)
            try:
                value = constructors.term(rng, sort, rng.randrange(1, 4))
            except (LookupError, IndexError):
                continue
            terms.append((sort, value))
        assert terms, name
        setup = f"(= (page) (quote {place_data(table)}))\n" + definition
        replies = lib.ask(setup, [f"(differential (quote {show(t)}) {show(s)})" for s, t in terms])
        for (sort, value), (head, end, native, received) in zip(terms, replies, strict=True):
            assert head == "Probe" and ("finished", "true") in end and received[0] == "Steps", (
                name, sort, value, end, received)
            assert {signature.same(x) for x in received[1:]} == {signature.same(x) for x in native}, (
                name, sort, value, native, received)
            count["terms"] += 1


def presentations(lib, rng, some, count):
    """Check the compiled declaration families and the independently authored telescope."""
    plain_telescopes(lib, count)
    sources = {
        "Families": ("tests/tcalc/indexed_formation.module", "Families"),
        "General": ("tests/tcalc/parameter_maps.module", "General"),
        "Lists": ("tests/relay/PlaceIndices.module", "Lists"),
        "Calls": ("tests/tcalc/spine_calls.module", "Calls"),
        "Base": ("examples/FlatGrowth.module", "Base"),
        "Choices": ("tests/tcalc/collection_alternatives.module", "Choices"),
        "Rooms": ("tests/relay/Places.module", "Rooms"),
        "Visible": ("tests/relay/Places.module", "Visible"),
    }
    images = place_pages(lib, sources)
    typed_pages(lib, images, count)
    subset = {k: sources[k] for k in ("Rooms", "Families")}
    assert place_pages(lib, subset, "he") == {k: images[k] for k in subset}
    # The book uses the installed in-memory closure with the source in
    # hand, independent of both file-based projections.
    text = (ROOT / sources["Rooms"][0]).read_text()
    script = f"""!(import! &self guest)
!(let (Book $pick) (guest:book {json.dumps(text)})
  (== ($pick (quote (Places "Rooms"))) (quote {place_data(images["Rooms"])})))"""
    result = subprocess.run([lib.binary, "--quiet", "--lang", "relay", "-e", script],
                            cwd=ROOT, capture_output=True, text=True, timeout=40)
    assert not result.returncode and not result.stderr and result.stdout == "[True]\n", result.stdout[:150]
    if some:
        typed_random(lib, images, rng, some, count)


def hands(binary):
    """The house, the yard and the street of the example, with other numbers, against counting done here."""
    story = Story(binary, "many_hands")

    def counts(start, moves):
        """All numbers of people in each state; a move takes one of each on the left and puts one of each on the right."""
        seen, todo = {start}, [start]
        for state in todo:
            for take, give in moves:
                if all(state[i] >= take.count(i) for i in set(take)):
                    after = tuple(n - take.count(i) + give.count(i) for i, n in enumerate(state))
                    if after not in seen:
                        seen.add(after)
                        todo.append(after)
        return seen
    turns = [((0,), (1,)), ((1,), (2,))]
    names = ("Dark", "Filled", "Lit")
    questions, wanted = [], []
    for n in range(1, 7):
        questions.append(f"(states (rules) (house {n} Dark))")
        wanted.append(len(counts((n, 0, 0), turns)))
    rng = random.Random(3)
    for _ in range(12):
        lanterns = [rng.choice(names) for _ in range(rng.randrange(2, 7))]
        term = "(Wall)"
        for lantern in lanterns:
            term = f"(Room (r. (Beside ({lantern} r) {term})))"
        questions.append(f"(states (rules) (quote {term}))")
        wanted.append(len(counts(tuple(lanterns.count(n) for n in names), turns)))
    # below, above, done and ladders
    for people in range(1, 6):
        for ladders in range(1, 4):
            for above in range(1, people + 1):
                seen = counts((people, 0, 0, ladders), [((0, 3), (1,)), ((1,), (2, 3))])
                goal = (people - above, above, 0, ladders - above)
                yard = lambda heads, left: "(Yard " + " ".join([f"({h} p{i})" for i, h in enumerate(heads)] + ["(Ladder)"] * left) + ")"
                start, end = yard(["Below"] * people, ladders), yard(["Above"] * above + ["Below"] * (people - above), max(0, ladders - above))
                questions.append(f"(let $r (alike:search (alike:plan (yard-rules) (quote {start})) (quote {start}) (quote {end}) 999)"
                                 f" ((reach:kind $r) (if (== (reach:kind $r) Explored) (size-atom (cdr-atom $r)) 0) (alike:check (yard-rules) (quote {start}) (quote {end}) $r)))")
                wanted.append(("Path", 0, "Reachable") if goal in seen else ("Explored", len(seen), "Unreachable"))
    # streets that end with a field, a house or a wall
    for _ in range(12):
        street = rng.choice(("(Field)", f"({rng.choice(names)} a)", "(Wall)", f"({rng.choice(names)} b)"))
        ends_well = street == "(Field)"
        for _ in range(rng.randrange(1, 4)):
            street = f"(Beside ({rng.choice(names)} a) {street})"
        questions.append(f"(let $r (exact (quote {street})) ((reach:kind $r) (alike:check-exact (street-rules) (quote (Field)) (quote {street}) $r)))")
        wanted.append(("Path", "Reachable") if ends_well else ("Never", "Unreachable"))
    for question, answer, right in zip(questions, story.ask(questions), wanted):
        if answer != right:
            raise AssertionError(("many hands", question, answer, right))
    return story.asked


def kernel(binary, seeds, count):
    """Every step of a way that was lifted back is proved once more by the kernel of the calculus, from the program as it
    was given.  A jump over several steps is refused."""
    lib = Relay(binary)
    for seed in range(seeds):
        rng = random.Random(1000 + seed)
        program = random_program(rng, True)
        TYPED[0] = True
        for _ in range(300):
            start = tidy(("Under", ("^", ("Pair", random_term(rng, 2, 4, 1), random_term(rng, 2, 4, 1)))))
            seen = program.reach(start, 90) if len(list(places(start))) > 2 else None
            if seen and len(seen) > 11:
                break
        else:
            continue
        goal = list(seen)[-1]
        texts = {"start": program.spell(start, rng), "goal": program.spell(goal, rng)}
        (_, lifted), = lib.ask(definitions(program, texts), [
            "(let* (($r (alike:search (the-plan) (the-start) (the-goal) 400))) (Answer (alike:lift (the-program) (the-start) $r)))"])
        run = lifted[1:]
        jumps = [(u, v) for u in run for v in run if tidy(term(v)) not in program.steps(tidy(term(u)))]
        questions = [(u, v, True) for u, v in zip(run, run[1:])] + [(u, v, False) for u, v in rng.sample(jumps, min(3, len(jumps)))]
        for u, v, fine in questions:
            with tempfile.NamedTemporaryFile("w", suffix=".tcalc") as file:
                file.write("(budget 10000000)\n" + program.text()[1:-1] + f'\n(prove "Term" {show(u)} ~> {show(v)})\n')
                file.flush()
                done = subprocess.run([lib.binary, "--quiet", "--lang", "tcalc", file.name], text=True, capture_output=True, timeout=60)
            if done.returncode not in (0, 1) or ("(proof proved" if fine else "(proof refused") not in done.stdout:
                raise AssertionError(("kernel", seed, fine, show(u), show(v), done.stdout[-500:], done.stderr[-300:], program.text()))
            count["kernel"] += 1


KINDS = ("terms", "merged", "goals", "possible", "reached", "forged", "refused", "endless", "endless no", "kernel", "by the calculus", "by it reached", "with words", "undecided", "not read")


def part(job):
    """One part of the test on its own, with what it counted."""
    binary, library, what, seed, more = job
    lib, count = Relay(binary, library), dict.fromkeys(KINDS, 0)
    if what == "refusals":
        refusals(lib)
        unreadable(lib)
        undecided(lib)
        odd(lib, count)
    elif what == "presentations":
        presentations(lib, random.Random(seed), more, count)
    elif what == "design":
        designs(lib, seed, more, count)
    elif what == "words":
        rng = random.Random(seed)
        program, starts = with_words(rng)
        try:
            count["with words"] += bool(starts and program.words and by_the_calculus(lib, program, starts, count, rng))
        except AssertionError as trouble:
            raise AssertionError(("words that are defined", seed, *trouble.args)) from None
    elif what == "program":
        rng = random.Random(seed)
        one_program(lib, rng, seed, seed % 3 != 0, count)
        endless(lib, rng, seed, seed % 2 == 0, count)
    elif what == "kernel":
        kernel(binary, more, count)
    else:
        lib.asked += hands(binary)
    return lib.asked, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--seeds", type=int, default=10)
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--alike", type=Path, help="another file for the library")
    options = parser.parse_args()
    rounds = range(options.first, options.first + options.seeds)
    jobs = [("presentations", options.first, max(5, options.seeds // 2))]
    jobs += [("design", theme, rounds[:max(1, options.seeds // 10)]) for theme in THEMES] + [("program", seed, None) for seed in rounds] + [("words", seed, None) for seed in rounds]
    if not options.first:
        jobs += [("refusals", None, None), ("kernel", None, max(2, options.seeds // 5)), ("hands", None, None)]
    with ProcessPoolExecutor(options.jobs) as pool:
        parts = list(pool.map(part, [(options.binary, options.alike, *job) for job in jobs]))
    count = {k: sum(c[k] for _, c in parts) for k in KINDS}
    if not count["merged"] or count["possible"] == count["reached"] or count["possible"] == count["goals"] or not 0 < count["by it reached"] < count["by the calculus"] or not count["with words"]:
        raise AssertionError(("the programs do not try anything", count))
    print(f"PASS: {sum(n for n, _ in parts)} questions about {options.seeds} programs; " + ", ".join(f"{n} {k}" for k, n in count.items()))


if __name__ == "__main__":
    main()
