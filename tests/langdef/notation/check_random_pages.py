#!/usr/bin/env python3
"""Random notations: what a text is read as, against all terms it can stand for.

Usage: check_random_pages.py CETTA_BINARY WORK [--pages N] [--seed N] [--language petta|he]

The pages are small and their notations are made to be difficult: few words,
used again and again, operands right after each other, operators that begin
alike, binders, lists between words and at the ends, constructors without a
word, priorities lines that order some of the operators. This script works out
the operators from the notation lines itself, writes texts for pairs of
operators and for random terms, almost without brackets, and changes some of
them. For each text it finds all terms by trying every split, and drops those
that the notation excludes:

  order    in  a P b Q c  the operand b goes to the operator whose place has its
           sort, if the result of this operator can stand where the other one
           takes it. If both can take b, the priorities line decides. Without a
           line for them P takes all that follows if it ends in the body of a
           binder, and else both ways count
  body     x. body  goes on to the end of its row, and is written  ^x. body  in a
           row where a point separates, or an operator can go on with it. The
           last operand of an operator has a row of its own if nothing can go
           on after it
  many     p | q | r  is one operator with all these operands
  list     a word is behind an operand if it stands right behind the first
           operand of an operator, or if an operand begins with it right behind
           another one and no word of the operator comes later. In a list
           between two words no operator of a member has the separator behind an
           operand, and no list at the end of an operator has it with a second
           member: brackets are needed. The same holds for operators in the
           first member of a list that begins an operator, or in the only member
           of a list that is written without any word
  open     a list that no word closes goes on wherever its separator follows,
           also behind  x. body, until an outer operator takes its operator; of
           several such lists the one that began last goes on. Until then no
           operator has the separator behind an operand
  direct   an operand right before another one is one name or closed piece,
           unless an operator that begins alike, or a bracket, has none there;
           so is every member of a list, unless such an operator can stand in
           the same row
  bracket  ( a ) is a, but where a term can stand that the page itself writes
           as "(" a ")", as a list in brackets or as "(", it means this term

A text with one term must be read as this term, a text with several must be
refused with two readings, and a text without any must be refused, unless a
word in a wrong place is read as the name it can be. Random terms are also
written and read again.
"""
import argparse
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests/support"))
from cetta_atoms import atoms  # noqa: E402

SIGNS = ["+", "*", "-", "!", "?", ":", ";", "|", "=", "<", ">", "@", "&", "/", "~", "++", "->", ".", ",", "::"]
WORDS = ["if", "then", "else", "of", "in", "let", "not", "do", "end"]
PAIRS = [("(", ")"), ("[", "]"), ("{", "}"), ("<", ">"), ("<|", "|>")]
KINDS = {"bag": ("HashBag", "{", "}"), "vec": ("Vec", "[", "]"), "set": ("HashSet", "#{", "}")}


# ---- a random page
# A sort is a name, (coll, KIND, SORT) or (fun, DOMAIN, RESULT). An item of a notation is (word, W), (field, I) for the
# I-th argument, (binder, I) for the name it binds, (fields, I, SEPARATOR) or (delimited, I, OPEN, CLOSE) for its members.
class Page:
    def __init__(self, rng):
        self.rng, self.sorts = rng, ["A", "B", "C", "D"][:rng.choice((1, 2, 2, 3, 3, 4))]
        # Few words, so that operators meet
        self.signs, self.words = rng.sample(SIGNS, rng.randint(2, 6)), rng.sample(WORDS, rng.randint(1, 4))
        self.pairs = rng.sample(PAIRS, rng.randint(1, 2))
        self.constructors = [self.constructor(f"K{i}") for i in range(rng.randint(2, 8))]
        self.lines = [self.priorities() for chance in (.6, .2) if rng.random() < chance]

    def word(self):
        return self.rng.choice(self.signs if self.rng.random() < .65 else self.words)

    def constructor(self, label):
        """(LABEL, RESULT, SORTS, ITEMS)"""
        rng, sorts, fields = self.rng, [], []
        if rng.random() < .05:  # p | q | r
            sort = rng.choice(self.sorts)
            return label, sort, [("coll", rng.choice(list(KINDS)), sort)], [("fields", 0, self.word())]
        if rng.random() < .05:  # ( p ), or a list in brackets
            sort, separator = rng.choice(self.sorts), rng.choice((",", ",", self.word()))
            many = rng.random() < .4
            return label, rng.choice(self.sorts), [("coll", rng.choice(list(KINDS)), sort) if many else sort], [
                ("word", "("), ("fields", 0, separator) if many else ("field", 0), ("word", ")")]
        if rng.random() < .15:  # lists that no word closes:  k xs,  xs |- ys,  x , ys,  k xs ys  or  xs
            items, count = [], rng.choice((1, 2, 2))
            for i in range(count):
                many = i == count - 1 or rng.random() < .6
                sorts.append(("coll", rng.choice(list(KINDS)), rng.choice(self.sorts)) if many else rng.choice(self.sorts))
                items += [("word", self.word())] * (rng.random() < (.8 if i else .5)) + [("fields", i, self.word()) if many else ("field", i)]
            return label, rng.choice(self.sorts), sorts, items
        for i in range(rng.choice((0, 1, 1, 2, 2, 2, 3))):
            kind, sort, how = rng.random(), rng.choice(self.sorts), rng.random()
            if kind < .62:
                sorts.append(sort)
                fields.append([("field", i)])
            elif kind < .8:
                sorts.append(("coll", rng.choice(list(KINDS)), sort))
                fields.append([("fields", i, rng.choice((",", ";", self.word()))) if how < .6
                               else ("delimited", i, *rng.choice(self.pairs)) if how < .75 else ("field", i)])
            else:
                sorts.append(("fun", sort, rng.choice(self.sorts)))
                fields.append([("binder", i), ("field", i)] if how < .5 else [("field", i)])
        items, before = [], rng.random() < .6
        for n, item in enumerate(item for field in fields for item in field):
            items += [("word", self.word())] * ((rng.random() < .7) if n else before) + [item]
        if not fields or rng.random() < .25:
            items.append(("word", self.word()))
        if fields and rng.random() < .15:
            opening, closing = rng.choice(self.pairs)
            items = [("word", opening), *items, ("word", closing)]
        return label, rng.choice(self.sorts), sorts, items

    def priorities(self):
        """A line, groups (SIDE, LABELS) with the tightest first"""
        labels, line = self.rng.sample([c[0] for c in self.constructors], self.rng.randint(1, len(self.constructors))), []
        while labels:
            size = self.rng.choice((1, 1, 1, 2, 3))
            line.append((self.rng.choice(("left", "left", "right", "")), labels[:size]))
            labels = labels[size:]
        return line

    def text(self):
        out = ["Module P {", "  Theory Main() {", "    Types { " + " ".join(f"{s};" for s in self.sorts) + " }", "    Terms {"]
        for label, result, sorts, items in self.constructors:
            shown = {"word": json.dumps, "field": "xyz".__getitem__, "binder": "uvw".__getitem__,
                     "fields": lambda i, w: f'{"xyz"[i]} sep({json.dumps(w)})',
                     "delimited": lambda i, a, b: f'{"xyz"[i]}.*delim({json.dumps(a)}, {json.dumps(b)})'}
            params = [f"^{'uvw'[i]}.{'xyz'[i]}:[{s[1]} -> {s[2]}]" if s[0] == "fun" else
                      f"{'xyz'[i]}:{KINDS[s[1]][0]}({s[2]})" if s[0] == "coll" else f"{'xyz'[i]}:{s}" for i, s in enumerate(sorts)]
            out.append(f"      {label} . {', '.join(params)} |- {' '.join(shown[k](*rest) for k, *rest in items)} : {result};")
        out += ["      priorities " + " > ".join(f"{side} {', '.join(labels)}".strip() for side, labels in line) + ";"
                for line in self.lines]
        return "\n".join([*out, "    }", "  }", "  theory Main()", "}", ""])


# ---- its operators
# An operator is one way to write a constructor. Its slots are (word, W), (operand, SORT, TARGET), (name, SORT, TARGET)
# for a binder, (members, SORT, SEPARATOR, TARGET), (several, SORT, SEPARATOR, TARGET) for at least one member, and
# (wrapped, SORT, OPEN, CLOSE, TARGET). A target is (arg, I), (body, I), (bind, I), and (item, I, SEPARATOR) and
# (items, I) for the first and the other members of a list that is written out, with its separator if the list begins the
# operator. At last, absent is a list that has no members.
OPERANDS, LISTS = ("operand", "name", "members", "several"), ("members", "several")


class Operator:
    def __init__(self, label, result, slots):
        self.label, self.result, self.absent = label, result, slots[-1] == "absent"
        self.slots = [slot for slot in slots if slot != "absent"]
        first, last = self.slots[0], self.slots[-1]
        self.first = first[1] if first[0] == "operand" else None
        self.last = last[1] if last[0] in ("operand", "several") else None
        self.many, self.body = last[0] == "operand" and last[-1][0] == "items", last[-1][0] == "body"
        self.key = self.begun(len(self.slots) - 1)
        # The word that goes on after an operand of this operator, in a row, and the separator of a list at its end
        self.goes_on = self.slots[1][1] if first[0] in OPERANDS and self.slots[1:2] and self.slots[1][0] == "word" else None
        self.listed = last[2] if last[0] == "several" else None

    def slot(self, index):
        """The slots of p | q | r repeat."""
        return self.slots[index] if index < len(self.slots) else self.slots[1 + (index - 1) % (len(self.slots) - 1)]

    def begun(self, index):
        """How the operator is written up to a slot. A list at its end begins like an operand."""
        return tuple(("operand",) if self.single(i) or slot[0] == "name" else slot[:2] if slot[0] == "word" else (slot[0], *slot[2:-1])
                     for i, slot in enumerate(self.slots[:index + 1]))

    def single(self, index):
        """Whether an operand stands at a slot, or a list at the end, with its first member"""
        return self.slot(index)[0] == "operand" or self.slot(index)[0] == "several" and index == len(self.slots) - 1

    def directly(self, index):
        """Whether an operand stands right behind another one, and no word of the operator comes later"""
        return self.single(index) and index > 0 and all(slot[0] in OPERANDS for slot in self.slots[index - 1:]) if index < len(self.slots) else False

    def followed(self, index):
        """Whether an operand comes right after a slot"""
        return self.slots[index + 1][0] in OPERANDS if index + 1 < len(self.slots) else self.absent


def ways(result, sorts, items):
    """All ways to write a constructor"""
    named, choices = {i for kind, i, *_ in items if kind == "binder"}, []
    if len(items) == 1 and items[0][0] == "fields" and sorts[0][2] == result:
        return [[("operand", result, ("item", 0, None)), ("word", items[0][2]), ("operand", result, ("items", 0))]]
    for kind, i, *rest in items:
        if kind == "word":
            choices.append([[("word", i)]])
        elif kind == "field":
            choices.append([[("operand", sorts[i][2], ("body", i)) if i in named else ("operand", sorts[i], ("arg", i))]])
        elif kind == "binder":
            choices.append([[("name", sorts[i][1], ("bind", i))]])
        elif kind == "fields":
            choices.append([[("members", sorts[i][2], *rest, ("arg", i))]])
        else:
            choices.append([[], [("word", rest[0]), ("operand", sorts[i][2], ("item", i, None)), ("word", rest[1]),
                                 ("wrapped", sorts[i][2], *rest, ("items", i))]])
    return [way for parts in itertools.product(*choices) for end in ended(sum(parts, [])) for way in begun(end)]


def ended(slots):
    """A list at the end has members, or it is absent."""
    if not slots or slots[-1][0] != "members":
        return [slots]
    *before, (_, sort, separator, target) = slots
    # Without members the slot before it is the last one, and tells whether an operand could follow.
    return [before + [("several", sort, separator, target)]] + [
        way if way[-1] == "absent" or way[-1][0] in ("word", "wrapped") else way + ["absent"] for way in ended(before) if way]


def begun(slots):
    """A list at the beginning has no member, one, or one and others."""
    if not slots or slots[0][0] not in LISTS:
        return [slots]
    (kind, sort, separator, (_, i)), *rest = slots
    one = ("operand", sort, ("item", i, separator))
    return [[one, *rest], [one, ("word", separator), ("several", sort, separator, ("items", i)), *rest]] + (
        begun(rest) if kind == "members" else [])


def order(lines):
    """How A stands to B: tighter, looser, left, right or apart, None if the lines leave it open.
    Instead of this function False if the lines contradict each other."""
    level, sides, below = {}, {}, {}
    for side, labels in itertools.chain(*lines):  # groups that share a constructor are one level
        joined = set(labels).union(*(level[x] for x in labels if x in level))
        level.update({x: joined for x in joined})
    for side, labels in itertools.chain(*lines):
        sides.setdefault(min(level[labels[0]]), set()).update({side} - {""})
    for line in lines:
        for (_, high), (_, low) in zip(line, line[1:]):
            below.setdefault(min(level[high[0]]), set()).add(min(level[low[0]]))
    for _ in level:
        below = {x: found.union(*(below.get(y, ()) for y in found)) for x, found in below.items()}
    if any(len(found) > 1 for found in sides.values()) or any(x in found for x, found in below.items()):
        return False

    def compare(a, b):
        if a not in level or b not in level:
            return None
        a, b = min(level[a]), min(level[b])
        return next(iter(sides[a]), "apart") if a == b else "tighter" if b in below.get(a, ()) else "looser" if a in below.get(b, ()) else None
    return compare


# ---- the terms of a text
# A term is (name, X, SORT) with the sort of a bound name and None for a free one, (scope, X, BODY, CARET), (group, TERM) in
# brackets, (under, LABEL, TARGET, TERM) with a constructor that is not written, or (op, OPERATOR, VALUES) with a value
# for every slot: None for a word, a term, or (list, TERMS).
class Notation:
    def __init__(self, page):
        self.params = {label: sorts for label, _, sorts, _ in page.constructors}
        self.operators, self.silent, seen = [], [], set()
        for label, result, sorts, items in page.constructors:
            for slots in ways(result, sorts, items):
                if not slots or (label, tuple(slots)) in seen:
                    continue
                seen.add((label, tuple(slots)))
                if slots[0][0] == "operand" and slots[1:] in ([], ["absent"]):
                    self.silent.append((label, slots[0][1], result, slots[0][2]))
                else:
                    self.operators.append(Operator(label, result, slots))
        for sort in {s for sorts in self.params.values() for s in sorts if s[0] == "coll"}:
            _, opening, closing = KINDS[sort[1]]
            self.operators.append(Operator("collection", sort, [("word", opening), ("members", sort[2], ",", ("arg", 0)), ("word", closing)]))
        self.compare = order(page.lines)
        self.sets, self.free = {}, {}  # how operators begin up to an operand without another one behind it, and their results
        for op in self.operators:
            for i, slot in enumerate(op.slots):
                if slot[0] in OPERANDS and not op.followed(i):
                    self.free.setdefault(op.begun(i), set()).add(op.result)
        # The separator of a list at an end goes on like an operator between two of its members.
        between = {(("operand",), ("word", op.listed), ("operand",)): op.result for op in self.operators if op.listed}
        for begun, result in between.items():
            self.free.setdefault(begun, set()).add(result)
        # The last operands that share the row around: something can go on after a term of their sort. The others have a
        # row of their own, so the sets are worked out again without them.
        takers = {op.result for op in self.operators if op.slots[0][0] in OPERANDS or op.listed}
        self.open = {op.key for op in self.operators}
        self.open = {op.key for op in self.operators if op.listed or op.last and self.reach("both", op.last) & takers} | set(between)
        self.sets = {}

    # The sorts of the terms that can stand in a place of a sort: SIDE is silent for those that take all of it, first or
    # last for those at one open end of it, and both for all that share its row. A binder x. body is no end for others,
    # since it goes on to the end of its row.
    def reach(self, side, sort):
        if (side, sort) not in self.sets:
            found, todo = set(), [sort]
            while todo:
                s = todo.pop()
                if s not in found:
                    found.add(s)
                    todo += [s[2]] if s[0] == "fun" and side == "both" else []
                    todo += [source for _, source, target, _ in self.silent if target == s]
                    for op in self.operators:
                        if op.result == s:
                            todo += [op.first] if op.first and side in ("first", "both") else []
                            todo += [op.last] if side in ("last", "both") and self.shares(op) else []
            self.sets[side, sort] = found
        return self.sets[side, sort]

    def shares(self, op):
        """Whether the last operand of an operator shares its row"""
        return bool(op.last) and op.key in self.open and not self.direct(op, len(op.slots) - 1)

    def direct(self, op, index, row=None):
        """Whether the operands of a slot have to be closed pieces, if the operator stands in a row"""
        kind, begun = op.slots[index][0], op.begun(index)
        if kind not in OPERANDS or not op.followed(index) or index == 0 and kind == "operand" or begun == (("word", "("), ("operand",)):
            return False
        return not self.free.get(begun, set()) & self.around(row) if kind == "members" else begun not in self.free

    # A row is given by the sorts that are asked there, and by "." if this separates the members of a list around.
    def around(self, row):
        """The sorts of all terms that can share a row"""
        return set().union(*(self.reach("both", sort) for sort in row - {"."}))

    def within(self, op, index, row):
        """The row of an operand that does not share the one of its operator: those that begin alike are read together,
        and a binder among them is only a name"""
        begun = op.begun(index)
        if len(begun) == 2 and begun[0] == ("word", "("):
            return self.bracketed(row)
        return frozenset(q.slots[index][1] for q in self.operators if q.begun(index) == begun and q.slots[index][0] != "name"
                         and q.result in self.around(row)) | (row & {"."} if index == len(op.slots) - 1 else frozenset())

    def bracketed(self, row):
        """The row in brackets: what the page writes there itself is read together with a term that they only group"""
        sorts = self.around(row)
        slots = [op.slots[1] for op in self.operators if op.result in sorts and op.slots[0] == ("word", "(") and op.slots[1:]]
        return (row - {"."}).union(slot[1] for slot in slots if slot[0] in ("operand", *LISTS)) | (
            {"."} if any(slot[0] in LISTS and slot[2] == "." for slot in slots) else set())

    def brackets(self, sort):
        """Whether brackets only group at a place of a sort, because no term that can stand there is written "(" or "(" a ")\""""
        sorts = self.reach("silent", sort)
        return not any(op.result in sorts and op.slots[0] == ("word", "(") and (
            len(op.slots) == 1 or len(op.slots) == 3 and op.slots[1][0] != "word" and op.slots[2] == ("word", ")")) for op in self.operators)

    def point(self, row):
        """Whether a point separates in the row, or an operator or a list goes on with it; then a scope is ^x. body"""
        if "." in row:
            return True
        sorts = self.around(row)
        return any(op.result in sorts and (op.goes_on == "." or op.listed == "." and self.shares(op)) for op in self.operators)

    def terms(self, tokens, sort):
        """The terms of a text at a sort"""
        self.tokens, self.memo = tokens, {}
        found = [term for raw in self.at(sort, 0, len(tokens)) for term in self.bound(raw, sort, {})]
        return {json.dumps(self.data(term)) for term in found if self.allowed(term, frozenset([sort]))}

    def at(self, sort, i, j):
        if (sort, i, j) not in self.memo:
            self.memo[sort, i, j] = []
            t, plain = self.tokens, sort[0] != "fun"
            found = [("name", t[i][1], None)] if j - i == 1 and t[i][0] == "name" else self.operated(sort, i, j, (sort,)) if plain else []
            found += self.grouped(sort, sort, i, j)
            if not plain:
                caret = t[i] == ("word", "^")
                if j - i > 2 + caret and t[i + caret][0] == "name" and t[i + caret + 1] == ("word", "."):
                    found += [("scope", t[i + caret][1], body, caret) for body in self.at(sort[2], i + caret + 2, j)]
            self.memo[sort, i, j] = found
        return self.memo[sort, i, j]

    def grouped(self, place, sort, i, j):
        """The terms of a sort in brackets at a place of a sort"""
        t = self.tokens
        return [("group", term) for term in self.at(sort, i + 1, j - 1)] if (
            j - i > 2 and t[i] == ("word", "(") and t[j - 1] == ("word", ")") and self.brackets(place)) else []

    def operated(self, sort, i, j, above):
        """Terms with an operator at the root, perhaps under constructors that are not written, which lead through a sort
        once. Such a constructor can stand in brackets or around them: (a + b) is also a list with the member a + b."""
        found = [("op", op, values) for op in self.operators if op.result == sort for values in self.filled(op, i, j)]
        for label, source, target, place in self.silent:
            if target == sort and source not in above:
                under = self.operated(source, i, j, (*above, source)) if source[0] != "fun" else [
                    term for term in self.at(source, i, j) if term[0] == "scope"]
                under += [term for term in self.grouped(above[0], source, i, j) if inside(term)[0] != "name"]
                found += [("under", label, place, term) for term in under]
        return found

    def filled(self, op, i, j):
        """The values of the slots with the text from I to J"""
        if not op.many:
            return self.fill(op.slots, i, j)
        head, tail = op.slots[:1], op.slots[1:]
        return [one + more for k in range(i + 1, j) for more in self.again(tail, k, j) for one in self.fill(head, i, k)]

    def again(self, slots, i, j):
        return self.fill(slots, i, j) + [
            one + more for k in range(i + 1, j) for more in self.again(slots, k, j) for one in self.fill(slots, i, k)]

    def fill(self, slots, i, j):
        if not slots:
            return [()] if i == j else []
        (kind, what, *rest), later, t = slots[0], slots[1:], self.tokens
        if kind in ("word", "name"):
            fits = i < j and (t[i] == (kind, what) if kind == "word" else t[i][0] == "name")
            return [(None if kind == "word" else t[i][1],) + tail for tail in self.fill(later, i + 1, j)] if fits else []
        found = []
        for k in range(i + (kind in ("operand", "several")), j + 1) if later else [j]:
            tails = self.fill(later, k, j)
            if tails:
                values = ([] if k == i else self.at(what, i, k)) if kind == "operand" else [
                    ("list", terms) for terms in (self.wrapped(what, *rest[:2], i, k) if kind == "wrapped" else self.members(what, rest[0], i, k))]
                found += [(value,) + tail for value in values for tail in tails if kind != "several" or value[1]]
        return found

    def members(self, sort, separator, i, j):
        if i == j:
            return [()]
        found = [(term,) for term in self.at(sort, i, j)]
        for k in range(i + 1, j - 1):
            if self.tokens[k] == ("word", separator):
                found += [(term, *more) for more in self.members(sort, separator, k + 1, j) for term in self.at(sort, i, k)]
        return found

    def wrapped(self, sort, opening, closing, i, j):
        if i == j:
            return [()]
        ends = [k for k in range(i + 2, j) if self.tokens[k] == ("word", closing)] if self.tokens[i] == ("word", opening) else []
        return [(term, *more) for k in ends for more in self.wrapped(sort, opening, closing, k + 1, j) for term in self.at(sort, i + 1, k)]

    def chains(self, wanted, given, above=()):
        """The constructors that are not written from one sort up to another"""
        return [()] if wanted == given else [
            ((label, place), *more) for label, source, target, place in self.silent
            if target == wanted and source not in (*above, wanted) for more in self.chains(source, given, (*above, wanted))]

    def bound(self, term, sort, scope):
        """The term with the sorts of bound names, and the constructors a bound name needs at its place; none if its sort is another"""
        kind, what, *rest = term
        if kind == "name":
            if what not in scope:
                return [term]
            found = []
            for chain in self.chains(sort, scope[what]):
                term = ("name", what, scope[what])
                for label, place in reversed(chain):
                    term = ("under", label, place, term)
                found.append(term)
            return found
        if kind == "group":
            return [("group", inner) for inner in self.bound(what, sort, scope)]
        if kind == "scope":
            return [("scope", what, body, rest[1]) for body in self.bound(rest[0], sort[2], {**scope, what: sort[1]})]
        if kind == "under":
            source = next(source for label, source, _, place in self.silent if (label, place) == (what, rest[0]))
            return [("under", what, rest[0], inner) for inner in self.bound(rest[1], source, scope)]
        slots = [what.slot(i) for i in range(len(rest[0]))]
        names = {slot[-1][1]: {value: slot[1]} for slot, value in zip(slots, rest[0]) if slot[0] == "name"}
        choices = []
        for slot, value in zip(slots, rest[0]):
            inner = {**scope, **names[slot[-1][1]]} if slot[-1][0] == "body" else scope
            choices.append([value] if slot[0] in ("word", "name") else self.bound(value, slot[1], inner) if value[0] != "list" else [
                ("list", terms) for terms in itertools.product(*(self.bound(member, slot[1], inner) for member in value[1]))])
        return [("op", what, values) for values in itertools.product(*choices)]

    # ---- what the notation excludes
    def takes(self, sort, term):
        """Whether the term goes to a place of this sort"""
        term = inside(core(term))
        if term[0] == "name" and term[2] is None:
            return True
        sorts = self.reach("silent", sort)
        return any(s[0] == "fun" for s in sorts) if term[0] == "scope" else (term[1].result if term[0] == "op" else term[2]) in sorts

    def decide(self, p, b, q):
        """Which operator takes the operand between them in  P b Q"""
        if p.many and p.label == q.label:
            return "join"
        before = self.takes(p.last, b) and p.result in self.reach("last", q.first)
        after = self.takes(q.first, b) and q.result in self.reach("first", p.last)
        if before and after:
            return {"tighter": "before", "left": "before", "looser": "after", "right": "after"}.get(
                self.compare(p.label, q.label), "after" if p.body else "open")
        return "before" if before else "after"

    def last_of(self, term):
        """The operators whose last operand ends the term and shares its row, each with this operand"""
        term = core(term)
        if term[0] == "scope":
            return [("scope", None)] + self.last_of(term[2])
        if term[0] != "op" or not term[1].last or self.direct(term[1], len(term[1].slots) - 1):
            return []
        value = members_of(term[2][-1])[-1]
        return [(term[1], value)] + (self.last_of(value) if self.shares(term[1]) else [])

    def first_of(self, term):
        term = core(term)
        return [(term[1], term[2][0])] + self.first_of(term[2][0]) if term[0] == "op" and term[1].first else []

    def shared(self, term):
        """The operands of an operator that share its row, (INDEX, SLOT, VALUE)"""
        op, values = term[1:]
        return [(i, op.slot(i), value) for i, value in enumerate(values) if op.slot(i)[0] in ("operand", *LISTS) and (
            i == len(values) - 1 and not self.direct(op, len(op.slots) - 1) or op.slot(i)[0] == "operand" and (i == 0 or op.many))]

    def row(self, term, bodies=True):
        """The terms with an operator that stand in one row with the term, brackets aside. Without BODIES a scope that
        reaches to the end of the row is left out."""
        term = core(term)
        if term[0] == "scope":
            return self.row(term[2]) if bodies else []
        return [term] + [inner for _, _, value in self.shared(term) for member in members_of(value)
                         for inner in self.row(member, bodies or value is term[2][-1] and not self.shares(term[1]))] if term[0] == "op" else []

    def behind(self, term):
        """The words behind an operand of the operator of the term"""
        op, values = term[1:]
        return {op.goes_on} | {first_word(members_of(value)[0]) for i, value in enumerate(values) if op.directly(i)}

    def separated(self, target, term, bodies=True):
        """Whether the term begins a list, or is all of it, and has the separator behind an operand"""
        return target[0] == "item" and bool(target[2]) and any(target[2] in self.behind(inner) for inner in self.row(term, bodies))

    def pending(self, term):
        """The separators that go on right behind the term with a list at its end"""
        term = core(term)
        if term[0] == "scope":
            return self.pending(term[2])
        if term[0] != "op" or not term[1].last:
            return set()
        return {term[1].listed} - {None} | (self.pending(members_of(term[2][-1])[-1]) if self.shares(term[1]) else set())

    def allowed(self, term, row):
        """Whether the text of the term needs no more brackets in a row"""
        while term[0] == "under":
            _, _, target, term = term
            if self.separated(target, term, False):
                return False
        if term[0] in ("name", "group"):
            return term[0] == "name" or self.allowed(term[1], self.bracketed(row))
        if term[0] == "scope":
            return (term[3] or not self.point(row)) and self.allowed(term[2], row)
        op, values = term[1:]
        final, last, sharing = len(values) - 1, len(op.slots) - 1, {i for i, _, _ in self.shared(term)}
        for i, value in enumerate(values):
            slot, members = op.slot(i), members_of(value) if value else ()
            if slot[0] in ("word", "name"):
                continue
            goes_on = i == final and self.shares(op)
            inner = (row if goes_on or i in sharing and i < final else self.within(op, min(i, last), row)) | (
                {"."} if slot[0] in LISTS and slot[2] == "." and not goes_on else set())
            if not all(self.allowed(member, inner) for member in members):
                return False
            if self.direct(op, min(i, last), row) and not all(closed(member) for member in members):
                return False
            if slot[0] in LISTS:
                shown = [found for member in members for found in self.row(member)]
                if any(slot[2] in self.behind(found) for found in shown):
                    return False
                if any(slot[2] in self.pending(member) for member in members[:-1]) if goes_on else any(
                        found[1].listed == slot[2] and len(members_of(found[2][-1])) > 1 for found in shown):
                    return False
        for i, slot, value in self.shared(term):
            if i < final and (self.separated(slot[-1], value) or self.next_word(term, i) in self.pending(value) or any(
                    p == "scope" or self.decide(p, b, op) not in ("before", "open") for p, b in self.last_of(value))):
                return False
            if i and any(self.decide(op, b, q) not in ("after", "open") for member in members_of(value) for q, b in self.first_of(member)):
                return False
        return True

    def next_word(self, term, index):
        """The word right behind an operand that shares the row of its operator"""
        op, values = term[1:]
        slot = op.slot(index + 1)
        return slot[1] if slot[0] == "word" else first_word(members_of(values[index + 1])[0]) if op.directly(index + 1) else None

    # ---- as data
    def data(self, term, names=()):
        """The term as the reader answers it, without the names of its binders"""
        kind, what, *rest = term
        if kind == "name":
            return ["bvar", names.index(what)] if what in names else ["fvar", what]
        if kind == "group":
            return self.data(what, names)
        if kind == "scope":
            return ["lambda", self.data(rest[0], (what, *names))]
        given = {}  # the values for every argument
        if kind == "under":
            given[rest[0][1]] = [(rest[0][0], rest[1])]
        else:
            for i, value in enumerate(rest[0]):
                if value is not None:
                    given.setdefault(what.slot(i)[-1][1], []).append((what.slot(i)[-1][0], value))
        label = what if kind == "under" else what.label
        out = []
        for i, sort in enumerate(self.params[label] if label != "collection" else [what.result]):
            values = given.get(i, [])
            if any(role == "body" for role, _ in values):
                parts = dict(values)
                out.append(["lambda", self.data(parts["body"], (parts["bind"], *names))])
            elif sort[0] == "coll" and not any(role == "arg" and value[0] != "list" for role, value in values):
                out.append(["coll", sort[1], [self.data(member, names) for _, value in values for member in members_of(value)]])
            else:
                out.append(self.data(values[0][1], names))
        return out[0] if label == "collection" else ["apply", label, out]


def core(term):
    while term[0] == "under":
        term = term[3]
    return term


def inside(term):
    """The term in the brackets"""
    while term[0] == "group":
        term = core(term[1])
    return term


def members_of(value):
    return value[1] if value[0] == "list" else (value,)


def first_word(term):
    """The word that the text of a term begins with, or None for a name"""
    term = core(term)
    if term[0] != "op":
        return "(" if term[0] == "group" else "^" if term[0] == "scope" and term[3] else None
    slot = term[1].slots[0]
    return slot[1] if slot[0] == "word" else first_word(term[2][0]) if slot[0] == "operand" else None


def closed(term):
    term = core(term)
    return term[0] in ("name", "group") or term[0] == "op" and term[1].slots[0][0] == "word" and term[1].slots[-1][0] in ("word", "wrapped")


# ---- texts
class Writer:
    """Random texts of a page, almost without brackets"""

    def __init__(self, notation, rng):
        self.notation, self.rng, self.used = notation, rng, 0

    def name(self):
        self.used += 1
        return ("name", chr(ord("a") + (self.used - 1) % 26))

    def operator(self, op, operand, few=False):
        """The tokens of an operator, with operand(SORT, SCOPE, I) for the operand of the I-th slot"""
        rng, out = self.rng, []
        names = {slot[-1][1]: (self.name()[1], slot[1]) for slot in op.slots if slot[0] == "name"}
        slots = op.slots + op.slots[1:] * (rng.choice((0, 0, 1, 2)) if op.many and not few else 0)
        for i, (kind, what, *rest) in enumerate(slots):
            count = rng.choice((1, 1, 2) if few else (0, 1, 1, 2, 2, 3))
            if kind == "word":
                out.append((kind, what))
            elif kind == "name":
                out.append((kind, names[rest[0][1]][0]))
            elif kind == "operand":
                out += operand(what, dict([names[rest[0][1]]]) if rest[0][0] == "body" else {}, i)
            elif kind == "wrapped":
                for _ in range(count):
                    out += [("word", rest[0]), *operand(what, {}, i), ("word", rest[1])]
            else:
                for m in range(max(count, kind == "several")):
                    out += [("word", rest[0])] * (m > 0) + operand(what, {}, i)
        return out

    def term(self, sort, scope, depth):
        """The tokens of a random term"""
        rng, notation = self.rng, self.notation
        if sort[0] == "fun":
            if not depth or rng.random() < .3:
                return [self.name()]
            x = self.name()
            caret = [("word", "^")] * (notation.point(frozenset([sort])) or rng.random() < .2)
            return [*caret, x, ("word", "."), *self.term(sort[2], {**scope, x[1]: sort[1]}, depth - 1)]
        near = [x for x, given in scope.items() if given in notation.reach("silent", sort)]
        if near and rng.random() < .5:
            return [("name", rng.choice(near))]
        choices = [op for op in notation.operators if op.result in notation.reach("silent", sort)] if depth else []
        if not choices or rng.random() < .25:
            return [self.name()]
        out = self.operator(rng.choice(choices), lambda s, names, _: self.term(s, {**scope, **names}, depth - 1))
        return [("word", "("), *out, ("word", ")")] if rng.random() < .1 else out

    def texts(self, pairs, terms):
        """Texts (SORT, TOKENS), for every operator with every operator at every place, or for some of them if there are
        many, and for random terms"""
        rng, notation, found = self.rng, self.notation, []
        plain = [op for op in notation.operators if isinstance(op.result, str)]
        places = [(p, i, q) for p in plain for i, slot in enumerate(p.slots) if slot[0] not in ("word", "name") for q in notation.operators
                  if q.result in notation.reach("both" if slot[1][0] == "fun" else "silent", slot[1])]
        for p, i, q in rng.sample(places, min(pairs, len(places))):
            def operand(sort, names, k):
                if k != i:
                    return [self.name()]
                binder = [("word", "^")] * notation.point(frozenset([sort])) + [self.name(), ("word", ".")] if sort[0] == "fun" else []
                return binder + self.operator(q, lambda s, names, k: [self.name()], True)
            self.used = 0
            found.append((p.result, self.operator(p, operand, True)))
        for n in range(terms if plain else 0):
            self.used = 0
            sort = rng.choice(plain).result
            found.append((sort, self.term(sort, {}, 1 + n % 3)))
        words = [token for _, tokens in found for token in tokens]
        for sort, tokens in list(found):
            if rng.random() < .3:  # one token is taken away, put in or exchanged
                changed, at, how = list(tokens), rng.randrange(len(tokens)), rng.randrange(3)
                changed[at:at + (how != 1)] = [rng.choice(words)] if how else []
                found.append((sort, changed))
        return [(sort, tokens) for sort, tokens in found if 0 < len(tokens) <= 13]


# ---- the comparison
def answer(value):
    """A term as the program prints it, without the names of its binders"""
    def members(x):
        return [x[1]] + members(x[2]) if isinstance(x, list) else []

    def text(x):
        return x.decode() if isinstance(x, bytes) else x.removeprefix("Word:") if isinstance(x, str) else x
    head = text(value[0]) if isinstance(value, list) and value else None
    if head in ("bvar", "fvar"):
        return [head, text(value[1])]
    if head == "apply":
        return [head, text(value[1]), [answer(argument) for argument in members(value[2])]]
    if head == "lambda":
        return [head, answer(value[2])]
    if head == "coll" and text(value[3]) == "none":
        return [head, text(value[1]), [answer(member) for member in members(value[2])]]
    return ["another", repr(value)]


def names(value):
    """The labels, the free names and the names of the binders in a printed term"""
    return {value.decode()} if isinstance(value, bytes) else set().union(*map(names, value)) if isinstance(value, list) else set()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cetta")
    parser.add_argument("work")
    parser.add_argument("--pages", type=int, default=40)
    # The 40 pages of this seed have texts that most of the rules above decide. orders.metta, lists.metta and
    # brackets.metta have one for each of the others.
    parser.add_argument("--seed", type=int, default=24)
    parser.add_argument("--language", default="petta")
    options = parser.parse_args()
    work = Path(options.work)
    work.mkdir(parents=True, exist_ok=True)
    wanted, refused, terms, lines, shown = {}, set(), set(), [], {}
    for key in range(options.pages):
        rng = random.Random(f"{options.seed} {key}")
        page = Page(rng)
        shown[key], path = page.text(), work / f"page{options.seed}_{key}.module"
        path.write_text(shown[key])
        notation, texts, seen = Notation(page), [], set()
        if not notation.compare:
            refused.add(key)
        else:
            for sort, tokens in Writer(notation, rng).texts(40, 40):
                text = " ".join(token for _, token in tokens)
                if (sort, text) in seen:
                    continue
                seen.add((sort, text))
                wanted[key, len(texts)] = (sort, text, sorted(notation.terms(tokens, sort)))
                texts.append(f"({json.dumps(sort)} {json.dumps(text)})")
        listed = "LNil"
        for text in reversed(texts):
            listed = f"(LCons {text} {listed})"
        lines.append(f"!(random:page {key} {json.dumps(str(path.resolve()))} {listed})")
    program = work / f"pages{options.seed}.metta"
    program.write_text(f"!(import! &self {json.dumps(str(HERE / 'random_pages.metta'))})\n" + "\n".join(lines) + "\n")
    result = subprocess.run([os.path.abspath(options.cetta), "--lang", options.language, "--profile", "extended",
                             "--no-results", str(program)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    failures, counts = 0, {"read": 0, "two readings": 0, "no term": 0, "a word as a name": 0}

    def fail(key, *what):
        nonlocal failures
        failures += 1
        print(shown.pop(key, "") + "\n  ".join(("FAIL", *what)))

    written = 0
    for kind, key, *rest in atoms(result.stdout):
        if kind == "Word:theory":
            written += rest[2][1]
            terms.discard(key)
        if kind == "Word:wrong":
            fail(key, "a term that does not come back", repr(rest)[:900])
        if kind == "Word:page":
            if (key in refused) != (rest[0] != "Word:read"):
                fail(key, "the page is", str(rest)[:300], f"and its priorities contradict each other: {key in refused}")
            refused.discard(key)
            terms |= {key} if rest[0] == "Word:read" else set()
        if kind not in ("Word:read", "Word:refused"):
            continue
        sort, text, found = wanted.pop((key, rest[0]))
        given = json.dumps(answer(rest[1])) if kind == "Word:read" else None
        two = kind == "Word:refused" and rest[1] == b"the text has two readings"
        if not found and given and names(rest[1]) & set(WORDS):
            counts["a word as a name"] += 1  # check_random_grammars.py
        elif not found and given is None:
            counts["no term"] += 1
        elif given != (found[0] if len(found) == 1 else None) or two != (len(found) > 1):
            fail(key, f"{sort}: {text}", f"is {given or rest[1].decode()}", f"instead of {found or 'no term'}")
        else:
            counts["two readings" if two else "read"] += 1
    print(f"{options.pages} pages; {written} terms written and read again; texts: {counts}")
    if result.returncode or wanted or refused or terms:
        failures += 1
        print(f"FAIL exit {result.returncode}, {len(wanted)} texts and {len(refused | terms)} pages without an answer: "
              f"{result.stdout[-600:]}")
    print("FAIL" if failures else "PASS: every text is read as its one term, or refused, and every term comes back")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
