#!/usr/bin/env python3
"""Compare how rules are read with readings printed by the formal definition.

modules/names holds small theories about names in rules. readings.txt holds,
for each of them, every reading of each rule: the sorts of its sides, the
binders that each name can use, and the scope of each premise. more_readings.txt
has the readings of the few theories that the printer does not read fully, with
a reason for each. The comparison knows no order of readings, of premises or of
the binders around a premise, and no names of bound variables. A parameter that
only freshness tests use is any value without the tested name, so a binder may
stand for it in each test.

The definition gives every parameter a value. The compiled rule asks for the
values that neither its left side nor a call gives. The comparison knows which
sorts have to have a value, once or for each member of a collection. The value
of a name that has to be absent from a member is closed, so the binders around
the test are absent from it.

The printed form does not show whether a premise is one step or a path. That is
compared with the page. The native reader has to accept every compiled text."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from itertools import permutations, product
import json
from pathlib import Path
import re
import subprocess

from fixture_jobs import fixture_jobs

HERE = Path(__file__).resolve().parent
PAGES = HERE / "modules" / "names"
COMPILER = HERE.parents[1] / "lib" / "tcalc_gslt_family.metta"
# What a scope knows beside its names: the binders of premises that have no
# name, innermost first, the number of functions inside the term, all
# binders around the premise, and the place of the premise in the rule.
NAMELESS, FUNCTIONS, FRAME, PREMISE = range(4)


class Refused(Exception):
    """A theory without a reading."""


# A term is ("bound", BINDER), ("name", NAME, ARGUMENTS), ("free", NAME),
# ("rest", TERM), ("fun", BINDER, BODY) or ("form", CONSTRUCTOR, ARGUMENTS).
# A binder is an object of its own, so no two binders are confused.

@dataclass(eq=False)
class Binder:
    kind: str  # "fun" in a term, "scope" around a premise, "member" of a test
    around: tuple = ()  # the binders around the test of a member


@dataclass
class Reading:
    rule: str
    sorts: tuple
    left: tuple
    right: tuple
    premises: list = field(default_factory=list)
    types: dict = field(default_factory=dict)
    calls: Counter = field(default_factory=Counter)  # how many steps and how many paths


def tokens(text):
    return re.findall(r'"(?:[^"\\]|\\.)*"|[()\[\]{},;]|[^\s()\[\]{},;"]+', text)


def put(term, binder, value):
    """The term with a value for a binder."""
    if term == ("bound", binder):
        return value
    if term is None or term[0] in ("bound", "free"):
        return term
    if term[0] in ("name", "form"):
        return (*term[:2], tuple(put(a, binder, value) for a in term[2]))
    return tuple(put(part, binder, value) if isinstance(part, tuple) else part for part in term)


def applied(head, arguments):
    """An abstraction with arguments is its body with their values. Forms
    differ in how far they write this out."""
    while arguments and head[0] == "fun":
        head, arguments = put(head[2], head[1], arguments[0]), arguments[1:]
    return head, arguments


# The printed form of the definition.

class Printed:
    """Read the conclusion and the premises of one printed reading."""

    def __init__(self, sorts, types, names):
        self.sorts, self.types, self.names = sorts, types, names
        self.shown = None  # the names of the conclusion, once it is read

    def expression(self, words):
        """Nested lists of words."""
        word = words.pop(0)
        if word not in "([{":
            return word
        items = [word]
        while words[0] not in ")]}":
            items.append(self.expression(words))
        words.pop(0)
        return items

    def name(self, index, scope):
        if index < len(scope):
            return ("bound", scope[-1 - index])
        place = len(self.types) - 1 - (index - len(scope))
        return ("name", self.names[place] if self.names else f"#{place}", ())

    def core(self, item, scope):
        """A side of the conclusion: positions instead of names, application by juxtaposition."""
        if isinstance(item, str):
            return self.name(int(item[1:]), scope) if item.startswith("#") else ("form", item, ())
        if item[1] == "fun.":
            binder = Binder("fun")
            return ("fun", binder, self.core(item[2], scope + [binder]))
        head, arguments = item, []
        while isinstance(head, list) and head[1] != "fun.":
            head, arguments = head[1], [head[2]] + arguments
        if isinstance(head, str) and head.startswith("CollNil."):
            return ("rest", None)
        if isinstance(head, str) and head.startswith("CollCons."):
            return ("members", self.core(arguments[1], scope), self.core(arguments[2], scope))
        return self.apply(self.core(head, scope), [self.core(a, scope) for a in arguments])

    def collection(self, term):
        """The type of a name without its arguments says whether it is a collection. For a name
        that only a premise has, a vector stands for the values of the members."""
        if term[0] in ("members", "rest"):
            return True
        if term[0] != "name":
            return False
        kind = self.types[self.position(term[1])]
        for _ in term[2]:
            kind = kind[3] if isinstance(kind, list) and kind[1] == "Pi" else kind
        if self.shown is not None and term[1] not in self.shown:
            while isinstance(kind, list) and kind[1] == "Coll.Vec":
                kind = kind[2]
        return isinstance(kind, list) and str(kind[1]).startswith("Coll.")

    def position(self, name):
        return self.names.index(name) if self.names else int(name[1:])

    def apply(self, head, arguments):
        head, arguments = applied(head, arguments)
        if head[0] == "name":
            return ("name", head[1], head[2] + tuple(arguments))
        if not arguments:
            return head
        assert head[0] == "form", head
        spread = []
        for argument in arguments:
            while argument[0] == "members":
                spread.append(argument[1])
                argument = argument[2]
            if argument == ("rest", None):
                continue
            spread.append(("rest", argument) if self.collection(argument) else argument)
        return ("form", head[1], head[2] + tuple(spread))

    def variable(self, word, scope):
        """A name of the premises: a binder around it, a parameter or a free name."""
        if word in scope:
            return ("bound", scope[word])
        if word.startswith("$$n"):
            word = word[3:].removesuffix("#1")
            sort = max((s for s in self.sorts if word.endswith(s)), key=len)
            return ("free", word.removesuffix(sort))
        assert word in self.names, (word, self.names)
        return ("name", word, ())

    def members(self, word, scope):
        """A tested collection. It stands at the first binders around the test, one for each
        binder of its sort, unless the word gives their numbers in strokes."""
        if marked := re.fullmatch(r"\$\$@([|.]*):(.*)", word):
            slots, word = [len(strokes) for strokes in marked[1].split(".")[:-1]], marked[2]
        else:
            kind, slots = self.types[self.names.index(word)], []
            while isinstance(kind, list) and kind[1] == "Pi":
                kind = kind[3]
                slots.append(len(slots))
        return ("name", word, tuple(("bound", scope[f"$$slot{i}"]) for i in slots))

    def pattern(self, item, scope):
        """A term of a premise, where names stand for themselves."""
        if isinstance(item, str):
            if item in scope:
                return ("bound", scope[item])
            if re.fullmatch(r"\^\d+", item):
                # A binder without a name, counted from the inside, past the functions of the term.
                return ("bound", scope[NAMELESS][int(item[1:]) - scope.get(FUNCTIONS, 0)])
            return self.variable(item[1:], scope) if item.startswith("$") else ("form", item, ())
        if item[0] == "{":
            rest, found = ("rest", None), []
            for part in item[1:]:
                if isinstance(part, str) and part.startswith("..."):
                    rest = self.variable(part[3:], scope)
                elif isinstance(part, list) and part[1] == "$$remainder":
                    # A rest with arguments, which can stand at any place.
                    rest = self.pattern(part[2], scope)
                elif part != ",":
                    found.append(part)
            for part in reversed(found):
                rest = ("members", self.pattern(part, scope), rest)
            return rest
        if isinstance(item[1], str) and item[1].startswith("\\"):
            binder = Binder("fun")
            words = [item[1][1:]] + item[2:-1]
            assert len(words) == 1, item
            inside = {**scope, words[0].removesuffix("."): binder, FUNCTIONS: scope.get(FUNCTIONS, 0) + 1}
            return ("fun", binder, self.pattern(item[-1], inside))
        arguments = [self.pattern(a, scope) for a in item[2:]]
        if item[1] == "@":
            return self.apply(arguments[0], arguments[1:])
        return self.apply(self.pattern(item[1], scope), arguments)

    def premises(self, words, scope):
        """The premises up to the end or a closing bracket, each with the binders around it."""
        found = []
        while words and words[0] != "]":
            if words[0] in ("and", ";"):
                words.pop(0)
            found += self.premise(words, scope)
        return found

    def premise(self, words, scope):
        if words[0] == "new":
            words.pop(0)
            name = words.pop(0).removesuffix(".")
            assert words.pop(0) == "["
            binder = Binder("scope")
            inside = self.premises(words, {**scope, name: binder, FRAME: (*scope.get(FRAME, ()), binder),
                                           NAMELESS: (binder, *scope.get(NAMELESS, ()))})
            assert words.pop(0) == "]"
            return inside
        if words[0] == "each":
            words.pop(0)
            source, member = self.members(words.pop(0), scope), words.pop(0).removesuffix(".")
            binder = Binder("member", scope.get(FRAME, ()))
            return [("each", source, binder, inner) for inner in self.premise(words, {**scope, member: binder})]
        if words[0] == "in":
            words.pop(0)
            for name in self.expression(words)[1:]:
                if name != ",":
                    binder = Binder("scope")
                    scope = {**scope, name: binder, FRAME: (*scope.get(FRAME, ()), binder)}
            assert words.pop(0) == ":"
        first = words.pop(0)
        if words and words[0] == "#":
            words.pop(0)
            return [("fresh", self.variable(first, scope), self.pattern(self.expression(words), scope))]
        words.insert(0, first)
        head = self.expression(words)
        if words and words[0] == "~>":
            words.pop(0)
            return [("step", self.pattern(head, scope), self.pattern(self.expression(words), scope))]
        arguments = [a for a in self.expression(words)[1:] if a != ","]
        return [("ask", head, *(self.pattern(a, scope) for a in arguments))]


def sort_text(kind):
    """A sort without the binders and the members that a parameter depends on."""
    while isinstance(kind, list):
        if kind[1] == "Pi":
            kind = kind[3]
        elif kind[1] == "Coll.Vec":
            kind = kind[2]
        else:
            return " ".join(k if isinstance(k, str) else sort_text(k) for k in kind[1:])
    return kind


def printed_types(text):
    reader = Printed((), [], [])
    words = tokens(text)
    assert words.pop(0) == "["
    kinds = []
    while words[0] != "]":
        if words[0] == ",":
            words.pop(0)
        kinds.append(reader.expression(words))
    # (Pi A. B): the binder type ends in a point.
    return kinds


def printed_reading(line, following, sorts):
    rule, types, conclusion = re.fullmatch(r"    ([^:]+): parameters (\[.*?\]) \|- (.*)", line).groups()
    kinds = printed_types(types)
    names, premises = [], ""
    if following:
        names, premises = re.fullmatch(r"        with \[(.*?)\] when (.*)", following).groups()
        names = names.split(", ") if names else []
    reader = Printed(sorts, kinds, names)
    side = lambda text: reader.core(reader.expression(tokens(text)), [])
    if "  ~>  " in conclusion:
        ends = [part.rsplit(" : ", 1) for part in conclusion.split("  ~>  ")]
        left, right = (side(end[0]) for end in ends)
        reading = Reading(rule, ("~>", *(plain_sort(end[1]) for end in ends)), left, right)
    else:
        sides, sort = conclusion.rsplit(" : ", 1)
        left, right = (side(end) for end in sides.split("  =  "))
        reading = Reading(rule, ("=", plain_sort(sort)), left, right)
    reader.shown = {use[1] for end in (left, right) for use in names_of(end)}
    # A comma inside a word would divide it.
    premises = re.sub(r"\$\$@[|,]*:", lambda mark: mark[0].replace(",", "."), premises)
    reading.premises = reader.premises(tokens(premises), {})
    keys = names or [f"#{i}" for i in range(len(kinds))]
    reading.types = {name: sort_text(kind) for name, kind in zip(keys, kinds)}
    own = {name for name, kind in zip(keys, kinds) if isinstance(kind, list) and kind[1] == "Coll.Vec"}
    reading.premises = [chosen_inside(p, own) for p in reading.premises]
    reading.premises += asked_values(reading, dict(zip(keys, kinds)), own)
    return rename(reading, {name: "own " + name for name in own})


def printed_text(kind):
    return kind if isinstance(kind, str) else "(" + " ".join(map(printed_text, kind[1:])) + ")"


def given_values(reading):
    """The names whose values an instance of the rule shows. A law is used from both sides, and
    its evidence has both."""
    sides = (reading.left, reading.right) if reading.sorts[0] == "=" else (reading.left,)
    return {use[1] for side in sides for use in names_of(side)}


def asked_values(reading, kinds, own):
    """The sorts that need a value for a parameter. The left side gives the values of its names,
    and a call those of its outputs. A step needs its source, even below binders."""
    given, around, used, absent = given_values(reading), {}, {u[1] for u in names_of(reading.right)}, set()
    steps = []

    def visit(premise, members):
        if premise[0] == "each":
            used.update(use[1] for use in names_of(premise[1]))
            return visit(premise[3], (*members, premise))
        if premise[0] == "fresh" and premise[1][0] == "name":
            absent.add(premise[1][1])
        if premise[0] == "step" and not members:
            inputs, outputs = ({use[1] for use in names_of(side)} for side in premise[1:])
            used.update(inputs | outputs)
            steps.append((inputs, outputs))
            return
        for use in (u for part in premise[1:] if isinstance(part, tuple) for u in names_of(part)):
            used.add(use[1])
            if use[1] in own:
                around.setdefault(use[1], members)
            if premise[0] != "fresh" and (use[1] in own or not members):
                given.add(use[1])

    for premise in reading.premises:
        visit(premise, ())
    # Follow the dependencies of top-level steps. In a cycle the first
    # step still needs a source value, even if a later step mentions it.
    needed = set()
    while steps:
        ready = next((step for step in steps if step[0] <= given), None)
        if ready is None:
            ready = next((step for step in steps
                          if not any((step[0] - given) & other[1] for other in steps if other is not step)),
                         steps[0])
        steps.remove(ready)
        inputs, outputs = ready
        needed.update(inputs - given)
        given.update(inputs | outputs)
    for name in [name for name in kinds if name not in given or name in needed]:
        kind, members = kinds[name], around.get(name, ())
        asked = [("value" if name in used else "unused",
                  plain_sort(sort_text(kind) if name in own else printed_text(kind)), name)]
        if name in absent and members:
            asked += [("fresh", ("bound", binder), ("name", name, ())) for binder in members[0][2].around]
        for premise in asked:
            for each in reversed(members):
                premise = (*each[:3], premise)
            yield premise


def without_known(reading, constants):
    """A parameter without any use asks for a value of its sort. A constant is one, and so is the
    value of another name of the left side."""
    known = constants | {reading.types.get(use[1]) for use in names_of(reading.left) if not use[2]}
    return replace(reading, premises=[p for p in reading.premises if p[0] != "unused" or p[1] not in known])



def chosen_inside(premise, own, around=()):
    """The value of a member is chosen below all binders around its test. A
    printed form that applies it to all of them says the same."""
    if premise[0] == "each":
        around = premise[2].around
    frame = {("bound", binder) for binder in around}

    def bare(use):
        if use[1] in own and frame <= set(use[2]):
            return ("name", use[1], tuple(a for a in use[2] if a not in frame))
        return use

    if premise[0] == "each":
        return (*premise[:3], chosen_inside(premise[3], own, around))
    return tuple(changed(part, bare) if isinstance(part, tuple) else part for part in premise)


def plain_sort(text):
    """(Pi A. B) and (Arrow A B) in the same words."""
    words = re.sub(r"[()\".]", " ", re.sub(r"\b(Coll|Sort)\.", "", text)).split()
    return " ".join("Arrow" if word == "Pi" else word for word in words)


def definition(text, sorts):
    """The readings of every theory of one page."""
    theories, lines = {}, text.splitlines()
    for at, line in enumerate(lines):
        if found := re.match(r"  (\S+): (installed|not installed: .*)$", line):
            theory = found[1]
            theories[theory] = [] if found[2] == "installed" else None
        elif re.match(r"    \S+: parameters ", line) and "|- judgment" not in line:
            following = lines[at + 1] if at + 1 < len(lines) and lines[at + 1].startswith("        with ") else ""
            theories[theory].append(printed_reading(line, following, sorts))
    return theories


# The compiled form.

def lists(text):
    """Nested lists of words of an S-expression text."""
    stack = [[]]
    for word in re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+', text):
        if word == "(":
            stack.append([])
        elif word == ")":
            item = stack.pop()
            stack[-1].append(item)
        else:
            stack[-1].append(word)
    assert len(stack) == 1, text
    return stack[0]


def compiled_name(word, scope):
    """$p is a parameter. $!y_0 is a value that each member y has of its own. Two premises can
    print two such values alike."""
    return f"own {scope.get(PREMISE)} {word[2:]}" if re.fullmatch(r"\$!.+_\d+", word) else word[1:]


def compiled_term(item, scope):
    if isinstance(item, str):
        if item in scope:
            return ("bound", scope[item])
        assert item.startswith("$"), item
        return ("name", compiled_name(item, scope), ())
    if len(item) == 2 and isinstance(item[0], str) and item[0].endswith(".") and not item[0].startswith('"'):
        binder = Binder("fun")
        return ("fun", binder, compiled_term(item[1], {**scope, item[0][:-1]: binder}))
    if item[0] == "@apply":
        head, arguments = applied(compiled_term(item[1], scope), [compiled_term(a, scope) for a in item[2:]])
        assert not arguments or head[0] == "name", head
        return ("name", head[1], head[2] + tuple(arguments)) if arguments else head
    if item[0] == "@rest":
        return ("rest", compiled_term(item[1], scope))
    if item[0] == "literal-name" or item[0][0] == "Free":
        return ("free", json.loads(item[1]))
    label = json.loads(item[0]) if item[0].startswith('"') else item[0]
    arguments = []
    for part in item[1:]:
        # ((HashBag "T") MEMBER...): the members are the arguments, as in the printed form.
        if isinstance(part, list) and isinstance(part[0], list) and part[0][0] != "Free":
            arguments += part[1:]
        else:
            arguments.append(part)
    return ("form", label, tuple(compiled_term(a, scope) for a in arguments))


def compiled_sorts(item):
    return item[1:] if isinstance(item, list) and item[0] == "sorts" else [item]


def written_sort(item):
    return plain_sort(item) if isinstance(item, str) else " ".join(written_sort(i) for i in item)


def compiled_premise(item, scope, types):
    """The premises of one printed premise, and the sorts of the bare names in them."""

    def note(term, sort):
        if term[0] == "name":
            while isinstance(sort, list) and sort[0] == "Arrow":
                sort = sort[2]
            types[term[1]] = written_sort(sort)
        return term

    head = item[0]
    if head == "inhabited":
        sort = item[1]
        if len(item) == 2:
            return [("unused", written_sort(sort))]
        if re.fullmatch(r"\$!.+_\d+", item[2]):
            while isinstance(sort, list) and sort[0] == "Arrow":
                sort = sort[2]
        return [("value", written_sort(sort), item[2][1:])]
    if head == "scope":
        body = item[2:]
        for _ in compiled_sorts(item[1]):
            (binder, *body), = body
            scope = {**scope, binder[:-1]: Binder("scope")}
        return [p for inner in body for p in compiled_premise(inner, scope, types)]
    if head == "each":
        source = compiled_term(item[2], scope)
        binder = Binder("member")
        word, body = item[3]
        several = body[1:] if body[0] == "when" else [body]
        return [("each", source, binder, p) for inner in several
                for p in compiled_premise(inner, {**scope, word[:-1]: binder}, types)]
    if head in ("step", "path"):
        kinds = compiled_sorts(item[1])
        return [("step", note(compiled_term(item[2], scope), kinds[0]),
                 note(compiled_term(item[3], scope), kinds[-1]))]
    if head == "fresh":
        return [("fresh", compiled_term(item[2], scope), note(compiled_term(item[3], scope), item[1]))]
    assert head == "relation", item
    return [("ask", json.loads(item[1]),
             *(note(compiled_term(t, scope), s) for t, s in zip(item[3:], compiled_sorts(item[2]))))]


def context_rules(text):
    """A step of one argument that gives a step of the whole form has no text as a rule.
    Its constructor and position are printed, and the signature gives the other arguments."""
    results, arguments = {}, {}
    for line in text.splitlines():
        if re.match(r"\((result-sort|congruence|context) ", line):
            (kind, head, *rest), = lists(line)
            head = json.loads(head)
            if kind == "result-sort":
                results[head] = written_sort(rest[0])
            elif kind == "congruence":
                arguments.setdefault(head, []).append(rest[1])
            else:
                sides, premise = [], []
                for end in ("from", "to"):
                    terms = []
                    for at, sort in enumerate(arguments[head]):
                        name, binders = end if at == int(rest[0]) else f"argument {at}", []
                        while isinstance(sort, list) and sort[0] == "Arrow":
                            binders.append(Binder("fun"))
                            sort = sort[2]
                        term = ("name", name, tuple(("bound", b) for b in binders))
                        if name == end:
                            premise.append((name, len(binders), written_sort(sort)))
                        for binder in reversed(binders):
                            term = ("fun", binder, term)
                        terms.append(term)
                    sides.append(("form", head, tuple(terms)))
                around = [Binder("scope") for _ in range(premise[0][1])]
                step = ("step", *(("name", name, tuple(("bound", b) for b in around)) for name, _, _ in premise))
                yield Reading("", ("~>", results[head], results[head]), *sides, [step],
                              {name: sort for name, _, sort in premise})


def compiled(text):
    """The readings of one compiled theory."""
    readings = list(context_rules(text))
    for line in text.splitlines():
        if not re.match(r"\((rewrite|equation) ", line):
            continue
        (_, rule, *cases), = lists(line)
        for case in cases:
            _, kinds, left, arrow, right, *conditions = case
            types, premises = {}, []
            for condition in conditions:
                assert condition[0] == "when", condition
                for at, premise in enumerate(condition[1:]):
                    premises += compiled_premise(premise, {PREMISE: at}, types)
            calls = Counter(re.findall(r"'(step|path)'", str(conditions)))
            sorts = [written_sort(k) for k in compiled_sorts(kinds)]
            sorts = [sorts[0], sorts[-1]] if arrow == "~>" else sorts
            reading = Reading(json.loads(rule) if rule.startswith('"') else rule, (arrow, *sorts),
                              compiled_term(left, {}), compiled_term(right, {}), premises, types, calls)
            given = given_values(reading)
            reading.premises = [p for p in premises if p[0] != "value" or p[2] not in given]
            readings.append(reading)
    return readings


def constants(text):
    """The sorts that have a constant."""
    results, inner = {}, set()
    for line in text.splitlines():
        if re.match(r"\((result-sort|congruence) ", line):
            (kind, head, *rest), = lists(line)
            if kind == "congruence":
                inner.add(head)
            else:
                results[head] = written_sort(rest[0])
    return {sort for head, sort in results.items() if head not in inner}


def written_calls(page):
    """How many premises of each rule are one step and how many are a path, for every rule of a
    theory. A rule of another theory of the page is found by its name."""
    found = defaultdict(list)
    for part in re.split(r"^  Theory ", re.sub(r"^\s*(--|//).*$", "", page, flags=re.M), flags=re.M)[1:]:
        theory = re.match(r"\w+", part)[0]
        for block in re.finditer(r"\b(?:Rewrites|Equations) \{", part):
            depth, end = 1, block.end()
            while depth:
                depth, end = depth + {"{": 1, "}": -1}.get(part[end], 0), end + 1
            for rule in part[block.end():end - 1].split(";"):
                if name := re.match(r'\s*(?:"([^"]*)"|([^\s.:]+))\s*[.:]', rule):
                    premises = re.search(r"\|(?!-)(.*)\|-|\b(?:if|let)\b(.*)\b(?:then|in)\b", rule, re.S)
                    calls = Counter("path" if call in ("~>*", "scopedPath(") else "step" for call in
                                    re.findall(r"~>\*|~>|scopedPath\(|scopedStep\(", premises[0] if premises else ""))
                    found[theory, name[1] or name[2]].append(calls)
                    found[name[1] or name[2]].append(calls)
    return found


# One text for all ways to write the same reading.

def tested_values(reading):
    """The freshness tests with a binder in place of each value that nothing else uses.
    A rest of a collection that nothing else uses can be empty."""
    parts = [reading.left, reading.right]
    inner = []
    for premise in reading.premises:
        while premise[0] == "each":
            parts.append(premise[1])
            premise = premise[3]
        inner.append(premise)
        parts += premise[1:2] if premise[0] == "fresh" else [p for p in premise[1:] if isinstance(p, tuple)]
    used = {use[1] for part in parts for use in names_of(part)}

    def without_rests(term):
        if term[0] == "form":
            return ("form", term[1], tuple(without_rests(a) for a in term[2]
                                           if a[0] != "rest" or {use[1] for use in names_of(a)} & used))
        return ("fun", term[1], without_rests(term[2])) if term[0] == "fun" else term

    def tested(premise):
        if premise[0] == "each":
            return (*premise[:3], tested(premise[3]))
        if premise[0] in ("value", "unused") and not used.intersection(premise[2:]):
            return premise[:2]
        if premise[0] != "fresh":
            return premise
        own = {}
        return (*premise[:2], changed(without_rests(premise[2]), lambda use: use if use[1] in used else
                                      ("bound", own.setdefault(use[1], Binder("scope")))))

    return [tested(p) for p in reading.premises]


def changed(term, change):
    """The term with every use of a name changed, from the inside out."""
    if term is None or term[0] in ("bound", "free"):
        return term
    if term[0] == "name":
        return change(("name", term[1], tuple(changed(a, change) for a in term[2])))
    if term[0] == "form":
        return ("form", term[1], tuple(changed(a, change) for a in term[2]))
    return (*term[:-1], changed(term[-1], change))


def rename(reading, names):
    def term(t):
        return changed(t, lambda use: ("name", names.get(use[1], use[1]), use[2]))

    def premise(p):
        if p[0] == "each":
            return ("each", term(p[1]), p[2], premise(p[3]))
        if p[0] == "value" and len(p) > 2:
            return (*p[:2], names.get(p[2], p[2]))
        return tuple(term(part) if isinstance(part, tuple) else part for part in p)

    return Reading(reading.rule, reading.sorts, term(reading.left), term(reading.right),
                   [premise(p) for p in reading.premises],
                   {names.get(n, n): s for n, s in reading.types.items()})


def names_of(term):
    """All uses of names, from left to right."""
    if term[0] == "name":
        yield term
        for argument in term[2]:
            yield from names_of(argument)
    elif term[0] == "fun":
        yield from names_of(term[2])
    elif term[0] == "rest":
        yield from names_of(term[1])
    elif term[0] == "form":
        for argument in term[2]:
            yield from names_of(argument)


def write(term, places, depth, scope):
    """The text of a term. places says in which order a name lists its arguments."""
    kind = term[0]
    if kind == "bound":
        if term[1] in depth:
            return depth[term[1]]
        return scope.setdefault(term[1], f"s{len(scope)}")
    if kind == "name":
        arguments, name = term[2], term[1]
        if name.startswith("own "):
            name = scope.setdefault(name, f"own{len(scope)}")
        order = places.get(term[1], ())
        if len(order) == len(arguments):
            arguments = [arguments[i] for i in order]
        written = [write(a, places, depth, scope) for a in arguments]
        return name + (f"({', '.join(written)})" if written else "")
    if kind == "fun":
        name = f"x{len(depth)}"
        return f"^{name}. {write(term[2], places, {**depth, term[1]: name}, scope)}"
    if kind == "rest":
        return "..." + write(term[1], places, depth, scope)
    if kind == "free":
        return f"'{term[1]}'"
    return f"{term[1]}[{', '.join(write(a, places, depth, scope) for a in term[2])}]"


def write_premise(premise, places, types, depth, scope):
    """The text of a premise, with the sort of a name where only the premise shows it."""
    kind = premise[0]
    if kind == "each":
        name, source = f"m{len(depth)}", write(premise[1], places, depth, scope)
        inside = write_premise(premise[3], places, types, {**depth, premise[2]: name}, scope)
        return f"each {source} {name}: {inside}"
    ends = [write(p, places, depth, scope) + (f" : {types.get(p[1])}" if p[0] == "name" else "")
            for p in premise[1:] if isinstance(p, tuple)]
    if kind == "step":
        return " ~> ".join(ends)
    if kind in ("value", "unused"):
        name = "".join(premise[2:])
        return f"some {premise[1]}" + (f" for {name}" if name and not name.startswith("own ") else "")
    return f"{ends[0].split(' : ')[0]} # {ends[1]}" if kind == "fresh" else f"{premise[1]}?({', '.join(ends)})"


def canonical(reading):
    """One text for a reading, whatever order and names its form chose."""
    renamed = {}
    reading = replace(reading, premises=tested_values(reading))
    for use in (*names_of(reading.left), *names_of(reading.right)):
        renamed.setdefault(use[1], f"%{len(renamed)}")
    reading = rename(reading, renamed)
    places, depth_of = {}, {}

    def first_uses(term, depth):
        """The first use of a name in the conclusion fixes the order of its arguments."""
        if term[0] == "fun":
            first_uses(term[2], {**depth, term[1]: len(depth)})
        elif term[0] == "rest":
            first_uses(term[1], depth)
        elif term[0] in ("name", "form"):
            if term[0] == "name" and term[1] not in places:
                keys = [depth[a[1]] if a[0] == "bound" else -1 for a in term[2]]
                places[term[1]] = sorted(range(len(keys)), key=keys.__getitem__)
            for argument in term[2]:
                first_uses(argument, depth)

    first_uses(reading.left, depth_of)
    first_uses(reading.right, depth_of)
    head = (f"{write(reading.left, places, {}, {})} : {reading.sorts[1]} {reading.sorts[0]} "
            f"{write(reading.right, places, {}, {})} : {reading.sorts[-1]}")

    def leaves(premise):
        parts = [p for p in premise[1:] if isinstance(p, tuple)]
        return [parts[0], *leaves(parts[1])] if premise[0] == "each" else parts

    other = {}
    for premise in reading.premises:
        for part in leaves(premise):
            for use in names_of(part):
                if use[1] not in places:
                    other.setdefault(use[1], len(use[2]))
    best = None
    for choice in product(*(permutations(range(n)) for n in other.values())):
        order = {**places, **dict(zip(other, choice))}
        found = sorted(write_premise(p, order, reading.types, {}, {}) for p in reading.premises)
        best = found if best is None or found < best else best
    return reading.rule, head + "".join(f"\n      when {p}" for p in best or [])


def compile_page(binary, page, work):
    """The compiled text of every theory of a page, None for a refused one."""
    theories = re.findall(r"^  Theory (\w+)\(\)", page.read_text(), re.M)
    script = work / f"{page.stem}.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(COMPILER))})
(= (names:text $file $theory)
   (case (gslt:map-reading $file $theory LNil)
     (((MapReading (MapTheory $lang $named) $scope)
       (case (gslt:inference-program $lang $named LNil)
         (((Compiled $rules $frames $source) $source)
          ($other "refused"))))
      ($other "refused"))))
''' + "".join(f"!(theory {json.dumps(t)} (names:text {json.dumps(str(page))} {json.dumps(t)}))\n"
              for t in theories))
    result = subprocess.run([binary, "--lang", "petta", script], capture_output=True, text=True)
    assert result.returncode == 0, (page.name, result.returncode, result.stderr[-400:], result.stdout[-400:])
    # println! writes a string without delimiters in HE. Return the
    # pair as data so both readers preserve quotes and embedded lines.
    output = result.stdout
    assert output.startswith("true\n"), (page.name, output[:240])
    at = len("true\n")
    string = json.JSONDecoder(strict=False)
    texts = {}
    for theory in theories:
        prefix = f'(theory {json.dumps(theory)} '
        assert output.startswith(prefix, at), (page.name, theory, output[at:at+240])
        text, at = string.raw_decode(output, at + len(prefix))
        assert isinstance(text, str) and output.startswith(")\n", at), (page.name, theory)
        assert theory not in texts, (page.name, theory)
        texts[theory] = text
        at += 2
    assert at == len(output), (page.name, output[at:at+240])
    return {t: None if text == "refused" else text for t, text in texts.items()}


def native_error(binary, text, file):
    """What the native reader says against a compiled text."""
    file.write_text(text)
    result = subprocess.run([binary, "--lang", "tcalc", file], capture_output=True, text=True)
    return "" if result.returncode == 0 else (result.stderr or result.stdout).strip()


def expected(readings):
    """The printed text of every page."""
    parts = re.split(r"^(\w+)\.module:$", readings, flags=re.M)[1:]
    return dict(zip(parts[::2], parts[1::2]))


def texts(readings):
    return None if readings is None else Counter(map(canonical, readings))


def compare(binary, page, printed, by_hand, work):
    """The theories of a page that are read in another way than the definition reads them."""
    sorts = [s for group in re.findall(r"\bTypes \{([^}]*)\}", page.read_text()) for s in re.findall(r"\w+", group)]
    wanted, corrected = definition(printed, sorts), definition(by_hand, sorts)
    for theory, other in re.findall(r"^  (\w+): read as (\w+)$", by_hand, re.M):
        corrected[theory] = {**wanted, **corrected}[other]
    wrong = [f"{page.stem}.{theory}: the entry in more_readings.txt has no use" for theory, readings in corrected.items()
             if theory not in wanted or texts(wanted[theory]) == texts(readings)]
    texts_found = compile_page(binary, page, work)
    wanted, found = {**wanted, **corrected}, {t: text and compiled(text) for t, text in texts_found.items()}
    calls = written_calls(page.read_text())
    for theory, text in texts_found.items():
        if text and (error := native_error(binary, text, work / f"{page.stem}.tcalc")):
            wrong.append(f"{page.stem}.{theory}: the native reader refuses the text: {error}")
        for reading in found[theory] or ():
            if reading.rule and reading.calls not in (calls.get((theory, reading.rule)) or calls[reading.rule]):
                wrong.append(f"{page.stem}.{theory}: {reading.rule} has the calls {dict(reading.calls)}")
    unread = [t for t in found if t not in wanted and found[t] != []] + [t for t in wanted if t not in found]
    assert not unread, (page.name, "theories without a printed reading", unread)
    for theory, readings in wanted.items():
        ours = found[theory]
        if (readings is None) != (ours is None):
            wrong.append(f"{page.stem}.{theory}: {'refused' if ours is None else 'accepted'}, not "
                         f"{'refused' if readings is None else 'accepted'}")
        elif readings is not None:
            known = constants(texts_found[theory])
            want, have = texts([without_known(r, known) for r in readings]), texts(ours)
            for rule, text in [r for r in have if not r[0]]:
                named = next((r for r in want if r[1] == text), None)
                if named:
                    have[named] += have.pop((rule, text))
            if want != have:
                lines = [f"    {side} {rule}: {text}" for side, readings in (("expected", want - have), ("compiled", have - want))
                         for rule, text in readings.elements()]
                wrong.append("\n".join([f"{page.stem}.{theory}:", *lines]))
    return len(wanted), sum(len(r) for r in wanted.values() if r), wrong


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("pages", nargs="*", help="only these pages")
    options = parser.parse_args()
    options.work.mkdir(parents=True, exist_ok=True)
    printed, by_hand = (expected((PAGES / name).read_text()) for name in ("readings.txt", "more_readings.txt"))
    pages = [p for p in sorted(PAGES.glob("*.module")) if not options.pages or p.stem in options.pages]
    unknown = set(options.pages) - {p.stem for p in pages}
    assert not unknown, ("no such page", sorted(unknown))
    missing = [p.stem for p in pages if p.stem not in printed]
    assert not missing, ("pages without a printed reading", missing)
    with ThreadPoolExecutor(fixture_jobs(2)) as pool:
        results = list(pool.map(lambda p: compare(options.cetta.resolve(), p, printed[p.stem],
                                                  by_hand.get(p.stem, ""), options.work), pages))
    wrong = [line for _, _, lines in results for line in lines]
    print("\n".join(wrong))
    print(f"{len(pages)} pages, {sum(r[0] for r in results)} theories, {sum(r[1] for r in results)} readings, "
          f"{len(wrong)} theories read differently.")
    raise SystemExit(bool(wrong))


if __name__ == "__main__":
    main()
