#!/usr/bin/env python3
"""What a session checks holds, and what holds is checked.

A small logic is written twice: as a program of the calculus, and below as a
function that says whether a step is right. Random derivations are cut into
lines that later ones cite, and each is also changed at a random place. The
session has to check each one as it was built. What it checks among the changed
ones has to be right by the function too. The same derivations have the same
verdict in a program that has the lines among its inferences. A hypothesis can
have names and hypotheses of its own. A derivation without assumptions is right
without its lines too, with their proofs in the place where it cites them. And
a question has the same answer whether a line is given to the session or is an
inference of the program.

A second logic has typed terms, whose types are arguments of their operations.
Random ones are written without the types that a part of them shows. The entry
is the whole term, or an error if a function below says that the parts do not
fit together.

Entries of tables are given back at random, against a model of the tables: a
number then stands for nothing and is not given again, and an answer is told
with entries that stand.

What is right is never refused because the budget was too small, and what is
wrong is never taken. Every kind of operation is asked under every small
budget: it says that the budget has ended until it says what it always says.

With --cetta the first derivations are checked from MeTTa too, and the examples of
sessions.metta are run in both dialects, each beside a wrong one.

usage: check_sessions.py RUNNER [--cetta CETTA] [--seeds N]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled."""
from collections import Counter
from pathlib import Path
import argparse
import os
import random
import re
import subprocess
import tempfile

from guest_derivations import forms

HERE = Path(__file__).resolve().parent
LOGIC = """(budget 1000000) (step one) (native-binder lam)
(result-sort "P" "Sort") (result-sort "T" "Sort")
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort "a" "P")
(telescope "s" (Pi ("P") (x. (result ("P")))))
(telescope "p" (Pi ("P") (x. (result ("T")))))
(telescope "q" (Pi ("P") (x. (result ("T")))))
(telescope "r" (Pi ("P") (x. (Pi ("P") (y. (result ("T")))))))
(telescope "imp" (Pi ("T") (x. (Pi ("T") (y. (result ("T")))))))
(telescope "all" (Pi (Arrow ("P") ("T")) (f. (result ("T")))))
(telescope "same" (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result ("T")))))))))
(mode ok (in 0) (out) (sorts "T"))
(family ok ok)
(infer P (($x ("P"))) --- (ok ("p" $x)))
(infer Q (($x ("P"))) (ok ("p" $x)) --- (ok ("q" $x)))
(infer R (($x ("P")) ($y ("P"))) (ok ("q" $x)) (ok ("q" $y)) --- (ok ("r" $x $y)))
(infer IMP (($x ("T")) ($y ("T"))) (with (ok $x) (ok $y)) --- (ok ("imp" $x $y)))
(infer MP (($x ("T")) ($y ("T"))) (ok ("imp" $x $y)) (ok $x) --- (ok $y))
(infer ALL (($f (Arrow ("P") ("T")))) (fresh ($x ("P")) (ok (@apply $f $x))) --- (ok ("all" $f)))
(infer AT (($f (Arrow ("P") ("T"))) ($x ("P"))) (ok ("all" $f)) --- (ok (@apply $f $x)))
(infer REFL (($A "Sort") ($x $A)) --- (ok ("same" $A $x $x)))
(infer SYM (($A "Sort") ($x $A) ($y $A)) (ok ("same" $A $x $y)) --- (ok ("same" $A $y $x)))
"""
RULES = ["P", "Q", "R", "IMP", "MP", "ALL", "AT", "REFL", "SYM"]
SEARCHED = "".join(line + "\n" for line in LOGIC.splitlines() if not re.match(r"\(infer (MP|AT|SYM) ", line))   # without these a search ends


# ---- Terms: a name is its number, ("^", K) a bound index, ("lam", BODY) an
# abstraction, and (HEAD, PART, ...) the rest. Sorts are terms, and "Sort" is theirs.

P, T, A = ("P",), ("T",), ("a",)
ARGUMENTS = {"a": ((), P), "s": ((P,), P), "p": ((P,), T), "q": ((P,), T), "r": ((P, P), T), "imp": ((T, T), T)}


def leaf(term):
    return isinstance(term, (int, str)) or term[0] == "^"


def names(term):
    return {term} if isinstance(term, int) else set() if leaf(term) else set().union(*map(names, term[1:]))


def abstract(term, name, depth=0):
    if term == name:
        return ("^", depth)
    if leaf(term):
        return term
    return (term[0], *(abstract(part, name, depth + (term[0] == "lam")) for part in term[1:]))


def instance(body, value, depth=0):
    """BODY of an abstraction at a closed value."""
    if body == ("^", depth):
        return value
    if leaf(body):
        return body
    return (body[0], *(instance(part, value, depth + (body[0] == "lam")) for part in body[1:]))


def at_values(term, values):
    """TERM with values for its names, all at once."""
    if isinstance(term, int):
        return values.get(term, term)
    return term if leaf(term) else (term[0], *(at_values(part, values) for part in term[1:]))


# A hypothesis that has names and hypotheses of its own is a term too: ("every", SORT, ("lam", REST)) for each name, and
# below them ("from", HYPOTHESIS, ..., FORMULA) if there are any. So it stays the same with other numbers for its names.

def headed(term, *heads):
    return isinstance(term, tuple) and term[0] in heads


def every(own, given, says):
    """That SAYS holds for these names wherever the formulas GIVEN do."""
    term = ("from", *given, says) if given else says
    for name, sort in reversed(own):
        term = ("every", sort, ("lam", abstract(term, name)))
    return term


def own_names(term):
    """How many names a hypothesis has of its own."""
    return 1 + own_names(term[2][1]) if headed(term, "every") else 0


def at_own(term, values):
    """The sorts of the names of a hypothesis, what it assumes and what it says, with VALUES for all its names."""
    sorts = []
    for value in values:
        sorts.append(term[1])
        term = instance(term[2][1], value)
    return (sorts, term[1:-1], term[-1]) if headed(term, "from") else (sorts, (), term)


def premise(term, own):
    """What a step for a hypothesis has to say and what it can assume, with the names OWN for those of the hypothesis."""
    sorts, given, says = at_own(term, own)
    return says, (*(("binding", *entry) for entry in zip(own, sorts)), *(("ok", h) for h in given))


def sort_of(term, sorts):
    """The sort of a term whose names have these sorts, None if it has none."""
    if isinstance(term, int):
        return sorts.get(term)
    if term in (P, T):
        return "Sort"
    if leaf(term):
        return None
    head, parts = term[0], term[1:]
    if head == "all":
        opened = {**sorts, -1: P}
        good = len(parts) == 1 and isinstance(parts[0], tuple) and parts[0][0] == "lam" and sort_of(instance(parts[0][1], -1), opened) == T
        return T if good else None
    if head == "same":
        good = len(parts) == 3 and sort_of(parts[0], sorts) == "Sort" and all(sort_of(x, sorts) == parts[0] for x in parts[1:])
        return T if good else None
    if head == "every":
        name = min([-1, *sorts]) - 1
        good = names(parts[0]) <= set(sorts) and sort_of(instance(parts[1][1], name), {**sorts, name: parts[0]}) in (T, "Sequent")
        return "Sequent" if good else None
    if head == "from":
        return "Sequent" if all(sort_of(part, sorts) == T for part in parts) else None
    if head not in ARGUMENTS:
        return None
    wanted, sort = ARGUMENTS[head]
    return sort if len(parts) == len(wanted) and all(sort_of(x, sorts) == s for x, s in zip(parts, wanted)) else None


# ---- Derivations. A context is a tuple of ("binding", NAME, SORT) and ("ok", HYPOTHESIS). A step is a
# dictionary with its context, what it says, and why: the rule, its values, the names it opens, its parents.

def sorts_of(context, ordered=False):
    """The sorts of the names of a well-formed context, None for another one. In that of a statement, which is
    ORDERED, a name stands before what mentions it. What is assumed about the members of a term that is no sort
    is assumed about nothing."""
    sorts = {} if ordered else {entry[1]: entry[2] for entry in context if entry[0] == "binding"}
    for entry in context:
        if not names(entry[-1]) <= set(sorts) or entry[0] == "ok" and sort_of(entry[1], sorts) not in (T, "Sequent"):
            return None
        if entry[0] == "binding" and sorts.setdefault(entry[1], entry[2]) != entry[2]:
            return None
    return sorts


def part_at(body, says, depth=0):
    """What stands in SAYS where BODY has its variable, None if there is no such place."""
    if body == ("^", depth):
        return says
    if leaf(body) or not isinstance(says, tuple) or len(says) != len(body):
        return None
    found = (part_at(b, s, depth + (body[0] == "lam")) for b, s in zip(body[1:], says[1:]))
    return next((x for x in found if x is not None), None)


def instance_of(step, steps, lines):
    """The values of the parameters of its rule, and what its parents have to say, each with what it can assume
    beside the context of the step. None if the step is no instance of its rule."""
    says, rule, given, sorts = step["says"], step["rule"], step["values"], sorts_of(step["context"])
    head, parts = (says[0], says[1:]) if isinstance(says, tuple) else (None, ())
    first = steps[step["parents"][0]]["says"] if step["parents"] else ()
    first = first if isinstance(first, tuple) else ()
    if isinstance(rule, tuple):
        line = lines.get(rule[1])
        if line is None or len(given) != len(line["names"]):
            return None
        values = {}
        for (name, sort), value in zip(line["names"], given):
            if sort_of(value, sorts) != at_values(sort, values):
                return None
            values[name] = value
        wanted, opens = [], step["opens"]
        for h in (at_values(h, values) for h in line["given"]):
            if len(opens) < own_names(h):
                return None
            wanted.append(premise(h, opens[:own_names(h)]))
            opens = opens[own_names(h):]
        return (given, wanted) if at_values(line["says"], values) == says else None
    if rule == "hypothesis":
        entry = step["context"][step["place"] - 1] if 1 <= step["place"] <= len(step["context"]) else ("none", None)
        if entry[0] != "ok" or sort_of(entry[1], sorts) != "Sequent" or len(given) != own_names(entry[1]):
            return None
        own, assumed, said = at_own(entry[1], given)
        fits = said == says and all(sort_of(value, sorts) == sort for value, sort in zip(given, own))
        return (given, [(h, ()) for h in assumed]) if fits else None
    if rule == "P" and head == "p":
        return parts, []
    if rule == "Q" and head == "q":
        return parts, [(("p", *parts), ())]
    if rule == "R" and head == "r":
        return parts, [(("q", x), ()) for x in parts]
    if rule == "IMP" and head == "imp":
        return parts, [(parts[1], (("ok", parts[0]),))]
    if rule == "MP" and first[:1] == ("imp",) and first[2] == says:
        return (first[1], says), [(first, ()), (first[1], ())]
    if rule == "ALL" and head == "all" and step["opens"]:
        return parts, [(instance(parts[0][1], step["opens"][0]), (("binding", step["opens"][0], P),))]
    if rule == "AT" and first[:1] == ("all",):
        value = part_at(first[1][1], says)
        value = value if value is not None else given[1] if len(given) > 1 else A
        found = sort_of(value, sorts) == P and instance(first[1][1], value) == says
        return ((first[1], value), [(first, ())]) if found else None
    if rule == "REFL" and head == "same" and parts[1] == parts[2]:
        return parts[:2], []
    if rule == "SYM" and head == "same":
        return (parts[0], parts[2], parts[1]), [(("same", parts[0], parts[2], parts[1]), ())]
    return None


def opened(wanted):
    """The names that a step opens for its parents, with their sorts."""
    return {entry[1]: entry[2] for _, more in wanted for entry in more if entry[0] == "binding"}


def right(steps, lines):
    """Whether each step of the derivation is right."""
    for i, step in enumerate(steps):
        sorts = sorts_of(step["context"], ordered=i == len(steps) - 1)
        if sorts is None or sort_of(step["says"], sorts) != T:
            return False
        if step["rule"] == "assumption":
            k = step["place"]
            if not 1 <= k <= len(step["context"]) or step["context"][k - 1] != ("ok", step["says"]):
                return False
            continue
        if any(not 0 <= p < i for p in step["parents"]):
            return False
        found = instance_of(step, steps, lines)
        if found is None:
            return False
        values, wanted = found
        if step["values"] != values[:len(step["values"])] or len(wanted) != len(step["parents"]):
            return False
        if tuple(opened(wanted)) != step["opens"] or set(step["opens"]) & (names(step["says"]) | set(sorts)):
            return False
        for (says, more), parent in zip(wanted, step["parents"]):
            if steps[parent]["says"] != says or not set(steps[parent]["context"]) <= {*step["context"], *more}:
                return False
    return True


def settled(steps, lines):
    """Whether the derivation says all that the session asks for: the values of a line, and those that nothing else
    in the step settles, one binding of a name in each context, and the opened names behind those of the sequent."""
    for step in steps:
        bound = [entry[1] for entry in step["context"] if entry[0] == "binding"]
        values = {"AT": 2}.get(step["rule"], 0) if isinstance(step["rule"], str) else len(lines[step["rule"][1]]["names"])
        if len(step["values"]) < values or len(bound) != len(set(bound)):
            return False
        if step["opens"]:
            known = names(step["says"]).union(*({e[1]} if e[0] == "binding" else names(e[1]) for e in step["context"]))
            if min(step["opens"]) <= max(known, default=-1):
                return False
    return True


def line_of(step):
    context = step["context"]
    return {"names": [entry[1:] for entry in context if entry[0] == "binding"],
            "given": [entry[1] for entry in context if entry[0] == "ok"], "says": step["says"], "context": context}


class Builder:
    """Random derivations that are right."""

    def __init__(self, seed, lines):
        self.random, self.lines, self.steps = random.Random(seed), lines, []

    def step(self, context, says, rule, parents=(), values=(), opens=(), place=0):
        if not parents and not place and self.random.random() < .5:
            context = self.least(context, [says, *values])
        self.steps.append({"context": context, "says": says, "rule": rule, "parents": tuple(parents),
                           "values": tuple(values), "opens": tuple(opens), "place": place})
        return len(self.steps) - 1

    def least(self, context, terms):
        """The bindings of the names that these terms have."""
        needed = set().union(*map(names, terms))
        for entry in reversed(context):
            if entry[0] == "binding" and entry[1] in needed:
                needed |= names(entry[2])
        return tuple(entry for entry in context if entry[0] == "binding" and entry[1] in needed)

    def term(self, sorts, sort=P, depth=2):
        """A term of this sort, None if there is none at hand."""
        known = [name for name, own in sorts.items() if own == sort]
        if sort == "Sort":
            return self.random.choice([P, T, *known])
        if sort == T:
            return self.random.choice([*known, self.formula(sorts, depth)])
        if sort != P:
            return self.random.choice(known) if known else None
        if depth and self.random.random() < .4:
            return ("s", self.term(sorts, P, depth - 1))
        return self.random.choice([A, *known, *known])

    def formula(self, sorts, depth=2):
        kinds = ["p", "q", "r", "same"] + ["imp", "all"] * bool(depth)
        kind = self.random.choice(kinds)
        if kind in "pq":
            return (kind, self.term(sorts))
        if kind == "r":
            return (kind, self.term(sorts), self.term(sorts))
        if kind == "imp":
            return (kind, self.formula(sorts, depth - 1), self.formula(sorts, depth - 1))
        if kind == "all":
            return (kind, ("lam", abstract(self.formula({**sorts, 10**6: P}, depth - 1), 10**6)))
        sort = self.random.choice([P, *(name for name, own in sorts.items() if own == "Sort" and name in sorts.values())])
        return (kind, sort, self.term(sorts, sort), self.term(sorts, sort))

    def context(self):
        """Names, some of them sorts, and what is assumed about them."""
        entries, sorts = [], {}
        for name in range(self.random.randrange(4)):
            sort = self.random.choice([P, P, P, T, "Sort", *(n for n, own in sorts.items() if own == "Sort")])
            entries.append(("binding", name, sort))
            sorts[name] = sort
        for _ in range(self.random.randrange(4)):
            entry = ("ok", self.formula(sorts) if self.random.random() < .5 else self.sequent(sorts))
            if entry not in entries:
                entries.append(entry)
        return tuple(entries)

    def sequent(self, sorts):
        """A hypothesis with names of its own, or with hypotheses, or with both."""
        own, sorts = [], dict(sorts)
        for name in range(10**7, 10**7 + self.random.randrange(3)):
            sort = self.random.choice([P, P, T, "Sort", *(n for n, own in sorts.items() if own == "Sort")])
            own.append((name, sort))
            sorts[name] = sort
        given = [self.formula(sorts, 1) for _ in range(self.random.randrange(not own, 3))]
        return every(own, given, self.random.choice([*given, *(self.formula(sorts) for _ in range(3))]))

    def with_entry(self, context, entry):
        return context if entry in context else (*context, entry)

    def fresh(self, context, *terms):
        return 1 + max({-1, *sorts_of(context)}.union(*map(names, terms)))

    def prove(self, goal, context, depth=3):
        """A step that says GOAL, None if this simple search finds none."""
        if ("ok", goal) in context:
            return self.step(context, goal, "assumption", place=context.index(("ok", goal)) + 1)
        head = goal[0] if isinstance(goal, tuple) else None
        if head == "p":
            return self.step(context, goal, "P")
        if head == "q":
            return self.step(context, goal, "Q", [self.prove(("p", goal[1]), context)])
        if head == "r":
            return self.step(context, goal, "R", [self.prove(("q", x), context) for x in goal[1:]])
        if head == "same" and goal[2] == goal[3]:
            return self.step(context, goal, "REFL")
        if head == "same" and ("ok", ("same", goal[1], goal[3], goal[2])) in context:
            return self.step(context, goal, "SYM", [self.prove(("same", goal[1], goal[3], goal[2]), context)])
        if head == "imp" and depth:
            below = self.prove(goal[2], self.with_entry(context, ("ok", goal[1])), depth - 1)
            return None if below is None else self.step(context, goal, "IMP", [below])
        if head == "all" and depth:
            name = self.fresh(context, goal)
            below = self.prove(instance(goal[1][1], name), (*context, ("binding", name, P)), depth - 1)
            return None if below is None else self.step(context, goal, "ALL", [below], opens=[name])
        return None

    def cite(self, context):
        """A citation of a line at random values, None if a hypothesis of it is not found."""
        label = self.random.choice(list(self.lines))
        line, sorts, given = self.lines[label], sorts_of(context), {}
        for name, sort in line["names"]:
            given[name] = self.term(sorts, at_values(sort, given))
            if given[name] is None:
                return None
        says, parents, opens = at_values(line["says"], given), [], []
        for h in (at_values(h, given) for h in line["given"]):
            first = max([self.fresh(context, says), *(name + 1 for name in opens)])
            own = range(first, first + own_names(h))
            goal, more = premise(h, own)
            opens += own
            parents.append(self.prove(goal, (*context, *(entry for entry in more if entry not in context))))
        if None in parents:
            return None
        return self.step(context, says, ("line", label), parents, list(given.values()), opens=opens)

    def use(self, context):
        """A hypothesis with names or hypotheses of its own at random values, None if what it assumes is not found."""
        place = self.random.choice([k for k, entry in enumerate(context, 1) if headed(entry[-1], "every", "from")])
        values, sorts, rest = [], sorts_of(context), context[place - 1][1]
        while headed(rest, "every"):
            values.append(self.term(sorts, rest[1]))
            if values[-1] is None:
                return None
            rest = instance(rest[2][1], values[-1])
        _, assumed, says = at_own(rest, ())
        parents = [self.prove(h, context) for h in assumed]
        return None if None in parents else self.step(context, says, "hypothesis", parents, values, place=place)

    def derive(self, context, depth):
        """A step that says something in this context."""
        sorts = sorts_of(context)
        kinds = ["leaf", "cite"] + ["cite", "R", "IMP", "MP", "ALL", "AT", "SYM"] * bool(depth)
        kinds += ["use"] * 3 * any(headed(entry[-1], "every", "from") for entry in context)
        kind = self.random.choice(kinds)
        if kind == "use" or kind == "cite" and self.lines:
            found = self.use(context) if kind == "use" else self.cite(context)
            if found is not None:
                return found
        if kind == "R":
            return self.prove(("r", self.term(sorts), self.term(sorts)), context)
        if kind == "IMP":
            left = self.formula(sorts)
            below = self.derive(self.with_entry(context, ("ok", left)), depth - 1)
            return self.step(context, ("imp", left, self.steps[below]["says"]), "IMP", [below])
        if kind == "MP":
            right_side = self.derive(context, depth - 1)
            left = self.steps[right_side]["says"]
            below = self.derive(self.with_entry(context, ("ok", left)), depth - 1)
            says = self.steps[below]["says"]
            whole = self.step(context, ("imp", left, says), "IMP", [below])
            return self.step(context, says, "MP", [whole, right_side])
        if kind in ("ALL", "AT"):
            name = self.fresh(context)
            below = self.derive((*context, ("binding", name, P)), depth - 1)
            body = ("lam", abstract(self.steps[below]["says"], name))
            whole = self.step(context, ("all", body), "ALL", [below], opens=[name])
            if kind == "ALL":
                return whole
            value = self.term(sorts)
            return self.step(context, instance(body[1], value), "AT", [whole], [body, value])
        if kind == "SYM":
            sort = self.random.choice([P, T])
            x = self.term(sorts, sort)
            return self.step(context, ("same", sort, x, x), "SYM", [self.prove(("same", sort, x, x), context)])
        assumed = [entry[1] for entry in context if entry[0] == "ok" and not headed(entry[1], "every", "from")]
        return self.prove(self.random.choice([*assumed, ("p", self.term(sorts)), ("same", P, *2 * [self.term(sorts)])]), context)

    def build(self, closed):
        self.steps = []
        context = () if closed else self.context()
        last = self.derive(context, self.random.randrange(4))
        if self.steps[last]["context"] != context:   # the last step has the whole context
            self.steps[last]["context"] = context
        return used(self.steps)


def used(steps):
    """The steps on which the last one rests, in their order."""
    needed, stack = set(), [len(steps) - 1]
    while stack:
        i = stack.pop()
        if i not in needed:
            needed.add(i)
            stack += steps[i]["parents"]
    place = {old: new for new, old in enumerate(sorted(needed))}
    return [{**steps[i], "parents": tuple(place[p] for p in steps[i]["parents"])} for i in sorted(needed)]


def without_lines(steps, lines, proofs, most=3000):
    """A derivation without assumptions, with the proof of each line where it was cited, None if this one is long. The
    place of a hypothesis in the proof of a line gets the proof that the derivation has for it, with the values for its
    names, and so does the place of a hypothesis in that one."""
    found = []

    def build(steps, i, values, given, context):
        """Step I with VALUES for its names, below the assumptions of CONTEXT. GIVEN builds the hypotheses."""
        step = steps[i]
        says, own = at_values(step["says"], values), [at_values(value, values) for value in step["values"]]
        if step["rule"] in ("assumption", "hypothesis"):
            entry = step["context"][step["place"] - 1][1]
            if entry in given:
                above = [lambda context, p=p: build(steps, p, values, given, context) for p in step["parents"]]
                return given[entry](own, above, context)
            return emit(context, says, "assumption", place=context.index(("ok", says)) + 1)
        if isinstance(step["rule"], tuple):
            line, inside, opens = lines[step["rule"][1]], {}, step["opens"]
            taken = dict(zip((name for name, _ in line["names"]), step["values"]))
            for parent, h in zip(step["parents"], line["given"]):
                new, opens = opens[:own_names(h)], opens[own_names(h):]
                assumed = at_own(at_values(h, taken), new)[1]

                def hypothesis(at, above, context, parent=parent, new=new, assumed=assumed):
                    more = {h: lambda _, __, context, build=build: build(context) for h, build in zip(assumed, above)}
                    return build(steps, parent, {**values, **dict(zip(new, at))}, {**given, **more}, context)

                inside[h] = hypothesis
            proof = proofs[step["rule"][1]]
            return build(proof, len(proof) - 1, dict(zip(taken, own)), inside, context)
        opens, below = [1 + max([-1, *sorts_of(context)])] if step["opens"] else [], context
        if opens:
            values, below = {**values, step["opens"][0]: opens[0]}, (*context, ("binding", opens[0], P))
        elif step["rule"] == "IMP" and ("ok", says[1]) not in context:
            below = (*context, ("ok", says[1]))
        return emit(context, says, step["rule"], [build(steps, p, values, given, below) for p in step["parents"]], own, opens)

    def emit(context, says, rule, parents=(), values=(), opens=(), place=0):
        if len(found) == most:
            raise OverflowError
        found.append({"context": context, "says": says, "rule": rule, "parents": tuple(parents), "values": tuple(values),
                      "opens": tuple(opens), "place": place})
        return len(found) - 1

    try:
        build(steps, len(steps) - 1, {}, {}, ())
    except OverflowError:
        return None
    return found


def changed(steps, lines, rng):
    """The derivation with one thing changed, right or wrong."""
    steps = [dict(step) for step in steps]
    i = rng.randrange(len(steps))
    step = steps[i]
    terms = [t for s in steps for t in (s["says"], *s["values"], *(e[-1] for e in s["context"])) if not headed(t, "every", "from")]

    def another(term):
        """The term with one part replaced by a part of another one."""
        if headed(term, "from") and rng.random() < .3:   # one part less
            k = rng.randrange(1, len(term))
            return term[3 - k] if len(term) == 3 else (*term[:k], *term[k + 1:])
        if headed(term, "every") and rng.random() < .7:
            return (*term[:2], ("lam", another(term[2][1])))
        if headed(term, "every"):
            return ("every", another(term[1]), term[2])
        if leaf(term) or len(term) == 1 or not headed(term, "from") and rng.random() < .3:
            other = rng.choice(terms)
            while not leaf(other) and len(other) > 1 and other[0] != "lam" and rng.random() < .6:
                other = rng.choice(other[1:])
            return other
        k = rng.randrange(1, len(term))
        return (*term[:k], another(term[k]), *term[k + 1:])

    kind = rng.choice(["says", "says", "values", "parents", "parents", "rule", "context", "context", "opens", "place", "steps"])
    if kind == "says":
        new = another(step["says"])
        old = step["says"]
        for s in steps if rng.random() < .3 else [step]:   # here, or wherever it stands
            if s["says"] == old:
                s["says"] = new
    elif kind == "values" and step["rule"] != "assumption":
        values = list(step["values"]) or [rng.choice(terms)]
        k = rng.randrange(len(values))
        values[k:k + 1] = rng.choice([[another(values[k])], [], [values[k]] * 2, [rng.choice(terms)]])
        step["values"] = tuple(values)
    elif kind == "parents" and step["parents"]:
        parents = list(step["parents"])
        k = rng.randrange(len(parents))
        parents[k:k + 1] = rng.choice([[rng.randrange(len(steps))], [], [parents[k]] * 2, [max(0, parents[k] - 1)]])
        rng.shuffle(parents)
        step["parents"] = tuple(parents)
    elif kind == "rule" and step["rule"] != "assumption":
        step["rule"] = ("line", rng.choice(list(lines))) if lines and rng.random() < .5 else rng.choice([*RULES, "hypothesis"])
        step["place"] = rng.randrange(len(step["context"]) + 1) if step["rule"] == "hypothesis" else 0
    elif kind == "context":
        context = list(step["context"])
        if context and rng.random() < .7:
            k = rng.randrange(len(context))
            entry = context.pop(k)
            if rng.random() < .5:
                context.insert(rng.randrange(len(context) + 1), (*entry[:-1], rng.choice([another(entry[-1]), P, T, "Sort"])))
        else:
            context.append(rng.choice([("ok", rng.choice(terms)), ("binding", rng.randrange(4), rng.choice([P, T, "Sort"]))]))
        for s in steps if rng.random() < .3 else [step]:
            if s is step or s["context"] == step["context"]:
                s["context"] = tuple(context)
    elif kind == "opens" and step["opens"]:
        first = max(0, step["opens"][0] + rng.choice([-2, -1, 1, 7]))
        step["opens"] = tuple(range(first, first + max(1, len(step["opens"]) + rng.choice([0, 0, 1, -1]))))
    elif kind == "place" and step["place"]:
        step["place"] = max(0, step["place"] + rng.choice([-1, 1]))
    elif kind == "steps" and i < len(steps) - 1:
        del steps[i]
        for s in steps[i:]:
            s["parents"] = tuple(p - (p > i) if p != i else rng.randrange(len(steps)) for p in s["parents"])
    return steps


# ---- How they are written: terms in place, as entries of the derivation, or as entries of a table of the session.

def in_place(term, depth=0):
    if isinstance(term, int):
        return f"@{term}"
    if term == "Sort":
        return '"Sort"'
    if term[0] == "^":
        return f"x{depth - 1 - term[1]}" if term[1] < depth else f"^{term[1]}"
    if term[0] == "lam":
        return f"(x{depth}. {in_place(term[1], depth + 1)})"
    return "(" + " ".join((f'"{term[0]}"', *(in_place(part, depth) for part in term[1:]))) + ")"


class Table:
    def __init__(self, first=1, abstracts=False):
        self.first, self.entries, self.place, self.abstracts = first, [], {}, abstracts

    def add(self, key, text):
        self.place[key] = self.first + len(self.entries)
        self.entries.append(text)
        return self.place[key]

    def number(self, term):
        if term in self.place:
            return self.place[term]
        if isinstance(term, int):
            return self.add(term, f"(name {term})")
        if term == "Sort":
            return self.add(term, '"Sort"')
        if term[0] == "^":
            return self.add(term, f"(bound {term[1]})")
        if term[0] == "lam":
            if self.abstracts:
                name = 1 + max({0, *names(term)})
                return self.add(term, f"(abstract {self.number(name)} {self.number(instance(term[1], name))})")
            return self.add(term, f"(lam {self.number(term[1])})")
        return self.add(term, "(app " + " ".join(('"@tuple"', f'"{term[0]}"', *(str(self.number(part)) for part in term[1:]))) + ")")


def assumption(entry, term=in_place, named=True):
    """The text of an entry of a context. A hypothesis is written with its family, or with the numbers of a program. Its
    names get the least numbers that it does not mention, also those of names around it."""
    if entry[0] == "binding":
        return f"(binding {term(entry[1])} {term(entry[2])})"
    free = (number for number in range(10**9) if number not in names(entry[1]))
    says, more = premise(entry[1], [next(free) for _ in range(own_names(entry[1]))])
    around = f"(context {' '.join(assumption(e, term, named) for e in more)})"
    if named:
        return f"(given (sequent {around} (ok {term(says)})))" if more else f"(given (ok {term(says)}))"
    return f"(hypothesis 0 0 (arguments {term(says)}){f' {around}' if more else ''})"


def written(steps, style, table=None, rules=None, abstracts=False, listed=False):
    """The text of a derivation. RULES are the places of lines among the inferences of a program."""
    own = Table(abstracts=abstracts) if style == "entries" else table
    term = in_place if style == "in place" else lambda t: str(own.number(t))
    contexts, places = [], {(): 0}

    def assumptions(context):
        return " ".join(assumption(entry, term, style == "in place" and not listed) for entry in context)

    def scope(context):
        if not listed:
            return f"(context {assumptions(context)})"
        if context not in places:
            outer = max((k for k in range(len(context)) if context[:k] in places))
            contexts.append(f"(context {places[context[:outer]]} {assumptions(context[outer:])})")
            places[context] = len(contexts)
        return str(places[context])

    lines = []
    for step in steps:
        sequent = f"(sequent 0 (arguments {term(step['says'])}) {scope(step['context'])})"
        if step["rule"] == "assumption":
            lines.append(f"(assumption {sequent} {step['place']})")
            continue
        values = [term(value) for value in step["values"]]
        if isinstance(step["rule"], tuple) and rules is None:
            why = "(" + " ".join(("line", str(step["rule"][1]), *values)) + ")"
        elif step["rule"] == "hypothesis":
            why = "(" + " ".join(("hypothesis", str(step["place"]), *values)) + ")"
        else:
            why = str(rules[step["rule"][1]] if isinstance(step["rule"], tuple) else RULES.index(step["rule"]))
            if values:
                why = f"(instance {why} " + " ".join(f"({k} {value})" for k, value in enumerate(values)) + ")"
        new = f" (fresh {step['opens'][0]} {len(step['opens'])})" if step["opens"] else ""
        parents = f" (parents {' '.join(str(p + 1) for p in step['parents'])})" if step["parents"] else ""
        lines.append(f"(inference {sequent} {why}{new}{parents})")
    around = f" (contexts {' '.join(contexts)})" if contexts else ""
    if style == "entries":
        return f"(derivation (terms {' '.join(own.entries)}){around} {' '.join(lines)})"
    return f"(derivation{' (terms t)' if style == 'table' else ''}{around} {' '.join(lines)})"


def sequent(context, says):
    return f"(context {' '.join(map(assumption, context))})", f"(ok {in_place(says)})"


# ---- Running

def output(runner, folder, program, commands):
    """What a session of this program answers."""
    first, second = Path(folder) / "program.tcalc", Path(folder) / "commands.txt"
    first.write_text(program)
    second.write_text("\n".join(commands) + "\n")
    done = subprocess.run([runner, first, second], capture_output=True, text=True, timeout=600)
    assert not done.stderr, (done.returncode, done.stderr[-400:])
    return done.stdout


def answers(runner, folder, program, commands):
    """The line that each command answers."""
    said = output(runner, folder, program, commands).splitlines()
    assert len(said) == len(commands), (len(said), len(commands))
    return said


def verdict(answer):
    """The verdict of a line that a session wrote, "refused" for an error."""
    if answer.startswith("error: "):
        return "refused"
    return re.fullmatch(r"\((?:lemma .* ([a-z-]+)|(?:proof|sequent-proof) ([a-z-]+)(?: .*)?)\)", answer).expand(r"\1\2")


STYLES = [("in place", {}), ("entries", {}), ("entries", {"listed": True}), ("entries", {"abstracts": True}),
          ("table", {"listed": True}), ("in place", {"listed": True})]


def derivations(seed, count=12):
    """Derivations as they were built and changed ones, by label, and the lines that they cite."""
    rng, lines, found = random.Random(seed), {}, {}
    for number in range(count):
        builder = Builder(rng.random(), lines)
        steps = found[number] = builder.build(False)
        lines[number] = line_of(steps[-1])
        for k in range(3):
            found[f"changed-{number}-{k}"] = changed(steps, lines, rng)
        found[f"closed-{number}"] = builder.build(True)
    return found, lines


def commands_of(found):
    """The commands of a session for these derivations, each with the label and the style of the derivation, or None
    for entries. A closed derivation proves what it ends with and nothing else."""
    table, commands = Table(), []
    for label, steps in found.items():
        for k, (style, how) in enumerate(STYLES):
            before = len(table.entries)
            text = written(steps, style, table, **how)
            if len(table.entries) > before:
                commands.append((None, f"(terms t {before + 1} {' '.join(table.entries[before:])})"))
            commands.append(((label, k), f"(lemma {f'again-{k}-{label}' if k else label} {text})"))
            if not steps[-1]["context"]:
                says = steps[-1]["says"]
                commands.append((("proof", label, True), f"(proof (ok {in_place(says)}) {text})"))
                commands.append((("proof", label, False), f"(proof (ok {in_place(('imp', says, says))}) {text})"))
    return commands


def judged(commands, said):
    """The verdict of each derivation, which is the same however it is written. A context that is listed for many
    steps has to be well-formed, or else the text is refused as a whole."""
    verdicts = {}
    for (key, command), answer in zip(commands, said):
        if key is None:
            assert answer.startswith("(terms t "), (command, answer)
        else:
            verdicts.setdefault(key if key[0] == "proof" else key[0], []).append(verdict(answer))
    for key, said in verdicts.items():
        assert all(other == said[0] or other == "refused" and "listed" in how for other, (_, how) in zip(said, STYLES)), (key, said)
    for key, said in verdicts.items():
        if isinstance(key, tuple):
            assert (said[0] == "checked") == (key[2] and verdicts[key[1]][0] == "checked"), (key, said)
    return {key: said[0] for key, said in verdicts.items() if not isinstance(key, tuple)}


def as_inferences(lines):
    """The lines as inferences of a program."""
    def shown(term):
        return re.sub(r"@(\d+)", r"$x\1", in_place(term))

    def premises(given):
        for k, h in enumerate(given, 1):
            says, more = premise(h, [1000 * k + n for n in range(own_names(h))])
            text = f"(ok {shown(says)})"
            for entry in reversed(more):
                text = f"(fresh ({shown(entry[1])} {shown(entry[2])}) {text})" if entry[0] == "binding" else f"(with (ok {shown(entry[1])}) {text})"
            yield text

    inferences = []
    for label, line in lines.items():
        parameters = " ".join(f"($x{name} {shown(sort)})" for name, sort in line["names"])
        inferences.append(f"(infer L{label} {f'({parameters})' if parameters else ''} {' '.join(premises(line['given']))} "
                          f"--- (ok {shown(line['says'])}))\n")
    return "".join(inferences)


def in_program(found, lines, runner, folder):
    """The verdicts with the lines among the inferences of the program. Only a line has a hypothesis that is a sequent, so
    a derivation that assumes one is refused."""
    places = {label: len(RULES) + k for k, label in enumerate(lines)}
    commands = []
    for steps in found.values():
        around, says = sequent(steps[-1]["context"], steps[-1]["says"])
        commands.append(f"(read-sequent {around} {written(steps, 'entries', rules=places)} (conclusion {says}))")
    return dict(zip(found, map(verdict, answers(runner, folder, LOGIC + as_inferences(lines), commands))))


def proofs_alone(found, lines, runner, folder, count):
    """What a derivation without assumptions proves holds without the lines: it has their proofs in it."""
    alone = [(label, without_lines(steps, lines, found)) for label, steps in found.items() if str(label).startswith("closed")]
    count["a proof with the proofs of its lines", "too long"] += sum(steps is None for _, steps in alone)
    alone = [(label, steps) for label, steps in alone if steps is not None]
    commands = []
    for label, steps in alone:
        assert right(steps, {}) and settled(steps, {}) and steps[-1]["says"] == found[label][-1]["says"], (label, found[label], steps)
        commands.append(f"(proof (ok {in_place(steps[-1]['says'])}) {written(steps, 'entries')})")
    for (label, steps), said in zip(alone, answers(runner, folder, LOGIC, commands)):
        assert said == "(proof checked)", (label, said, steps)
        cited = {step["rule"][1] for step in found[label] if isinstance(step["rule"], tuple)}
        used = any(headed(h, "every", "from") for k in cited for h in lines[k]["given"])
        count["a proof with the proofs of its lines", "for hypotheses that are sequents" if used else "right"] += 1


def questions(runner, folder, seed, count, tries=12):
    """A question is answered with a line that is given as with the same inference of a program."""
    builder, lines, asked = Builder(seed, {}), {}, []
    for label in range(3):
        context = builder.context()
        lines[label] = line_of({"context": context, "says": builder.formula(sorts_of(context))})
    for _ in range(tries):
        context = tuple(e for e in builder.context() if not headed(e[-1], "every", "from"))
        says = builder.formula(sorts_of(context))
        for line in lines.values():   # what a line says, with a term for each name that has one here
            given = {name: builder.term(sorts_of(context), sort) if sort in (P, T, "Sort") else None for name, sort in line["names"]}
            if None not in given.values() and builder.random.random() < .5:
                says = at_values(line["says"], given)
        around, judgment = sequent(context, says)
        asked.append(f"(ask q (sequent {around} {judgment}))")
    given = [f"(given {label} (sequent {' '.join(sequent(line['context'], line['says']))}))" for label, line in lines.items()]
    budget = "(budget 20000)" + SEARCHED.split(")", 1)[1]
    in_session = [output(runner, folder, budget, [*given, question]).splitlines()[len(given)] for question in asked]
    in_logic = [output(runner, folder, budget + as_inferences(lines), [question]).strip() for question in asked]
    for question, one, other in zip(asked, in_session, in_logic):
        kind = [re.match(r"\(asked (\w+)|(error)", said).expand(r"\1\2") for said in (one, other)]
        assert one == other or "incomplete" in kind, ("a line answers otherwise than an inference", seed, question, one, other, lines)
        count["a question with lines", kind[0] if one == other else "incomplete"] += 1


# ---- Entries that leave out what sorts show

TYPED = """(budget 1000000) (step one) (native-binder lam)
(result-sort "i" "Sort") (result-sort "o" "Sort")
(telescope "Fun" (Pi "Sort" (A. (Pi "Sort" (B. (result "Sort"))))))
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort "c" "i")
(telescope "Eq" (Pi "Sort" (A. (result ("Fun" A ("Fun" A ("o")))))))
(telescope "Ap" (Pi "Sort" (A. (Pi "Sort" (B. (Pi ("Fun" A B) (f. (Pi A (x. (result B))))))))))
(telescope "Lam" (Pi "Sort" (A. (Pi "Sort" (B. (Pi (Arrow A B) (f. (result ("Fun" A B)))))))))
(telescope "All" (Pi "Sort" (A. (Pi (Arrow A ("o")) (f. (result ("o")))))))
(mode ok (in 0) (out) (sorts "o"))
"""
I, O = ("i",), ("o",)


def arrow(source, target):
    return ("Fun", source, target)


def relation(sort):
    return arrow(sort, arrow(sort, O))


class TypedTerms:
    """Random terms as they are written: ("Ap", F, X), ("Lam", A, BODY), ("All", A, BODY), ("Eq", A), and ("Eq at", SORT)
    where the sort of the whole term is written. A body has the name of its variable: (NAME, TERM)."""

    def __init__(self, seed):
        self.random, self.next = random.Random(seed), 0

    def sort(self, sorts, depth=2):
        if depth and self.random.random() < .35:
            return arrow(self.sort(sorts, depth - 1), self.sort(sorts, depth - 1))
        return self.random.choice([I, O, *(name for name, sort in sorts.items() if sort == "Sort")])

    def fresh(self):
        self.next += 1
        return self.next

    def abstraction(self, head, sorts, sort, target, depth):
        name = self.fresh()
        return (head, sort, (name, self.term({**sorts, name: sort}, target, depth)))

    def term(self, sorts, sort, depth):
        """A term of this sort. One that no variable has is a name that the context gets."""
        known = [name for name, own in sorts.items() if own == sort]
        if depth and self.random.random() < .75:
            if isinstance(sort, tuple) and sort[0] == "Fun" and self.random.random() < .6:
                return self.abstraction("Lam", sorts, sort[1], sort[2], depth - 1)
            if sort == O and self.random.random() < .5:
                return self.abstraction("All", sorts, self.sort(sorts), O, depth - 1)
            if sort == O and self.random.random() < .5:
                side = self.sort(sorts, 1)
                eq = self.random.choice([("Eq", side), ("Eq at", relation(side))])
                return ("Ap", ("Ap", eq, self.term(sorts, side, depth - 1)), self.term(sorts, side, depth - 1))
            side = self.sort(sorts, 1)
            return ("Ap", self.term(sorts, arrow(side, sort), depth - 1), self.term(sorts, side, depth - 1))
        if sort == I and self.random.random() < .5:
            return ("c",)
        if known:
            return self.random.choice(known)
        self.outside.append((self.fresh(), sort))
        return self.next

    def build(self):
        """The names of a context with their sorts, and a term of the sort o."""
        self.next, self.outside = 0, []
        types = {self.fresh(): "Sort" for _ in range(self.random.randrange(3))}
        term = self.term(types, O, 4)
        return [*types.items(), *self.outside], term

    def changed(self, term):
        """The same with one part of it exchanged or left out."""
        parts = []

        def collect(t):
            parts.append(t)
            for part in t[1:] if isinstance(t, tuple) else ():
                collect(part[1] if isinstance(part, tuple) and isinstance(part[0], int) else part)

        collect(term)
        place, other = self.random.randrange(len(parts)), self.random.choice(parts)

        def walk(t):
            nonlocal place
            place -= 1
            if place == -1:
                return other
            if not isinstance(t, tuple):
                return t
            return (t[0], *((part[0], walk(part[1])) if isinstance(part, tuple) and isinstance(part[0], int) else walk(part)
                            for part in t[1:]))

        return walk(term)


def whole(term, sorts):
    """The term with all its arguments, and its sort. None if its parts do not fit together. A name that has lost its
    binder is one of the sort "Sort", as it is written."""
    if isinstance(term, int):
        return term, sorts.get(term, "Sort")
    head = term[0]
    if head in ("i", "o", "c"):
        return (term, I if head == "c" else "Sort") if len(term) == 1 else None
    first = whole(term[1], sorts)
    if first is None:
        return None
    if head == "Eq at":
        sort = first[0]
        fits = first[1] == "Sort" and isinstance(sort, tuple) and sort[0] == "Fun" and sort == relation(sort[1])
        return (("Eq", sort[1]), sort) if fits else None
    if head == "Eq":
        return (("Eq", first[0]), relation(first[0])) if first[1] == "Sort" else None
    if head in ("Lam", "All"):
        name, inside = term[2]
        body = whole(inside, {**sorts, name: first[0]}) if first[1] == "Sort" else None
        if body is None or head == "All" and body[1] != O:
            return None
        below = ("lam", abstract(body[0], name))
        return (("All", first[0], below), O) if head == "All" else (("Lam", first[0], body[1], below), arrow(first[0], body[1]))
    second = whole(term[2], sorts)
    if second is None:
        return None
    if head == "Fun":
        return (("Fun", first[0], second[0]), "Sort") if first[1] == second[1] == "Sort" else None
    fits = isinstance(first[1], tuple) and first[1][0] == "Fun" and first[1][1] == second[1]
    return (("Ap", first[1][1], first[1][2], first[0], second[0]), first[1][2]) if fits else None


class ShortTable(Table):
    """The entries of terms as they are written. The variable of a body is a name that is abstracted, or an index."""

    def context(self, context):
        """The entries of the sorts of these names."""
        sorts = {}
        for name, sort in context:
            sorts[name] = '"Sort"' if sort == "Sort" else self.write(sort, sorts, {})
        return sorts

    def write(self, term, sorts, depths, depth=0):
        """The number of the entry. SORTS has those of the names, and DEPTHS the binders of those that are indices."""
        if isinstance(term, int):
            sort = sorts.get(term, '"Sort"')
            return self.put(f"(bound {depth - depths[term] - 1} {sort})" if term in depths else f"(name {term} {sort})")
        head = term[0]
        if head == "Eq at":
            return self.put(f'(construct-at {self.write(term[1], sorts, depths, depth)} "Eq")')
        if head in ("Lam", "All"):
            (name, inside), sort = term[2], self.write(term[1], sorts, depths, depth)
            inner = {**sorts, name: sort}
            if self.abstracts:
                body = self.write(inside, inner, depths, depth)
                return self.put(f'(construct "{head}" (abstract {self.put(f"(name {name} {sort})")} {body}))')
            body = self.write(inside, inner, {**depths, name: depth}, depth + 1)
            return self.put(f'(construct "{head}" (lam {sort} {body}))')
        return self.put(" ".join((f'(construct "{head}"', *(str(self.write(part, sorts, depths, depth)) for part in term[1:]))) + ")")

    def put(self, text):
        return self.place[text] if text in self.place else self.add(text, text)


def constructs(seed, runner, folder, count, terms=40):
    """An entry that leaves out what sorts show is the whole term, or an error where there is none."""
    typed, commands, expected = TypedTerms(seed), [], []
    for number in range(terms):
        context, term = typed.build()
        for k in range(4):
            written_as = typed.changed(term) if k else term
            around = " ".join(f"(binding @{name} {in_place(sort)})" for name, sort in context)
            means = whole(written_as, dict(context))
            says = means and means[1] == O
            declared = says and names(means[0]) <= {name for name, _ in context}

            def give(label, term):
                commands.append(f"(given {label} (sequent (context {around}) (ok {term})))")
                expected.append(f"(given {label})" if declared else "refused")
                if declared:
                    commands.append(f"(line {label})")
                    expected.append(None)

            for abstracts in (False, True):
                table, label = ShortTable(abstracts=abstracts), f"{number}-{k}-{'names' if abstracts else 'indices'}"
                last = table.write(written_as, table.context(context), {})
                commands.append(f"(terms {label} 1 {' '.join(table.entries)})")
                expected.append(f"(terms {label} {len(table.entries) + 1})" if means else "refused")
                if says:
                    give(label, f"(of {label} {last})")
            if says:
                give(f"{number}-{k}", in_place(means[0]))
            count["right" if means else "wrong", "short term"] += 1
    lines = []
    for command, wanted, said in zip(commands, expected, answers(runner, folder, TYPED, commands)):
        if command.startswith("(line "):
            lines.append(said.split(" ", 2)[2])
            assert len(lines) % 3 or lines[-3:] == [lines[-1]] * 3, ("two ways to write one term differ", seed, command, lines[-3:])
        else:
            assert (said.startswith("error: ") if wanted == "refused" else said == wanted), (seed, command, wanted, said)


# ---- The budget

TYPES = """(step one) (native-binder lam) (seen ("a"))
(result-sort "Term" "Sort") (result-sort "Type" "Sort")
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort "a" "Term") (result-sort "f" "Term") (result-sort "o" "Type")
(telescope "to" (Pi ("Type") (x. (Pi ("Type") (y. (result ("Type")))))))
(telescope "app" (Pi ("Term") (x. (Pi ("Term") (y. (result ("Term")))))))
(telescope "fun" (Pi ("Type") (x. (Pi (Arrow ("Term") ("Term")) (y. (result ("Term")))))))
(telescope "At" (Pi ("Term") (n. (result "Sort"))))
(telescope "at" (Pi ("Term") (n. (result ("At" n)))))
(telescope "hold" (Pi (Arrow ("Term") "Sort") (P. (Pi ("Term") (n. (Pi (@apply P n) (p. (result ("Term")))))))))
(mode declared (in 0) (out 1) (sorts "Term" "Type")) (family declared declared)
(mode type (in 0) (out 1) (sorts "Term" "Type"))
(mode known (in 0) (out) (sorts "Term"))
(mode new (in 0) (out) (sorts "Term"))
(mode apart (in 0 1) (out) (sorts "Term" "Term"))
(infer 0-a --- (declared ("a") ("o")))
(infer 1-f --- (declared ("f") ("to" ("o") ("o"))))
(infer 2-declared (($x ("Term")) ($t ("Type"))) (declared $x $t) --- (type $x $t))
(infer 3-app (($f ("Term")) ($x ("Term")) ($s ("Type")) ($t ("Type"))) (type $f ("to" $s $t)) (type $x $s) --- (type ("app" $f $x) $t))
(infer 4-fun (($s ("Type")) ($f (Arrow ("Term") ("Term"))) ($t ("Type")))
   (fresh ($x ("Term")) (with (declared $x $s) (type (@apply $f $x) $t))) --- (type ("fun" $s $f) ("to" $s $t)))
(infer 5-known (($x ("Term"))) (read (seen $x)) --- (known $x))
(infer 6-new (($x ("Term"))) (absent (known $x)) --- (new $x))
(infer 7-apart (($x ("Term")) ($y ("Term"))) (check (apart $x $y)) --- (apart $x $y))
(admit see (read (see $x)) (type $x ("o")) --- (seen $x))
(telescope "of" (Pi ("Term") (n. (Pi ("At" n) (p. (result ("Term")))))))
(telescope "all" (Pi (Arrow ("Term") ("Term")) (f. (result ("Term")))))
(mode formed (in 0) (out) (sorts "Term"))
(mode opens (in 0) (out) (sorts "Term"))
(infer 9-formed (($x ("Term"))) --- (formed $x))
; the place of $x has one sort, ("At" ("a")), and another one for each n
(infer 10-opens (fresh $x (formed ("all" (n. ("of" ("a") $x))))) --- (opens ("a")))
(infer 11-opens (fresh $x (formed ("all" (n. ("of" n $x))))) --- (opens ("f")))
"""


def operations():
    """Operations that have nothing to do with each other, each with whether it is right."""
    a, f, o, to = '("a")', '("f")', '("o")', '("to" ("o") ("o"))'
    fa, once = f'("app" {f} {a})', '("fun" ("o") (x. ("app" ("f") x)))'
    deep = f'("app" {once} ("app" {once} {a}))'
    bad, name = f'("app" {deep} {a})', '(context (binding @0 ("Term")) (given (declared @0 %s)))'

    def step(judgment, inputs, outputs, rule, parents=""):
        return (f"(inference (sequent {judgment} (arguments {inputs}) (arguments{outputs}) (context)) {rule}"
                f"{f' (parents {parents})' if parents else ''})")

    first = " ".join([step(0, f, " " + to, 1), step(1, f, " " + to, 2, "1"), step(0, a, " " + o, 0), step(1, a, " " + o, 2, "3")])

    def ends(term, sort):
        return f'(derivation {first} {step(1, term, " " + sort, 3, "2 4")})'

    def held(at):
        return f'("hold" (n. ("At" n)) {fa} ("at" {at}))'

    def opened(term, at, rule):
        below = f'("all" (n. ("of" {at} @0)))'
        return (f'(derivation {step(5, below, "", 9)} (inference (sequent 6 (arguments {term}) (arguments) (context)) {rule} '
                "(fresh 0 1) (parents 1)))")

    entries = '(construct "a") (construct "f") (construct "at" 1) (app "@tuple" "Term") (lam 4 (construct "At" (bound 0 4)))'
    arrow = '(Arrow ("Term") ("Type"))'
    taken = f'(sequent (context (binding @0 {arrow}) (binding @1 ("At" {a}))) (declared ("c" @0 @1) {to}))'
    return [(f"(ask q (type {deep} {o}))", True), (f"(ask q (type {deep} {to}))", False), (f"(ask q (type {bad} {o}))", False),
            (f'(ask q (sequent {name % to} (type ("app" @0 {a}) {o})))', True), (f'(ask q (sequent {name % o} (type ("app" @0 {a}) {o})))', False),
            (f"(ask q (new {deep}))", True), (f"(ask q (new {a}))", False),
            (f"(ask q (apart {deep} {fa}))", True), (f"(ask q (apart {deep} {deep}))", False),
            (f"(ask-command q (see {fa}))", True), (f"(ask-command q (see {bad}))", False), (f"(ask-command q (see ({deep} {o})))", False),
            (f"(given g1 (known {held(fa)}))", True), (f"(given g2 (known {held(a)}))", False), (f"(given g3 (known {o}))", False),
            (f'(given g4 (sequent {name % o} (known ("app" @0 {deep}))))', True), (f'(given g5 (sequent {name % a} (known ("app" @0 {deep}))))', False),
            (f"(lemma l1 {ends(fa, o)})", True), (f"(lemma l2 {ends(fa, to)})", False), (f"(lemma l3 {ends(bad, o)})", False),
            (f"(proof (type {fa} {o}) {ends(fa, o)})", True), (f"(proof (type {fa} {to}) {ends(fa, o)})", False),
            (f"(proof (type {fa} {to}) {ends(fa, to)})", False),
            (f'(proof (new {deep}) (derivation {step(3, deep, "", 6)}))', True), (f'(proof (new {a}) (derivation {step(3, a, "", 6)}))', False),
            (f'(proof (apart {deep} {fa}) (derivation {step(4, f"{deep} {fa}", "", 7)}))', True),
            (f'(proof (apart {deep} {deep}) (derivation {step(4, f"{deep} {deep}", "", 7)}))', False),
            (f"(ask q (opens {a}))", True), (f"(ask q (opens {f}))", False),
            (f'(proof (opens {a}) {opened(a, a, 10)})', True), (f'(proof (opens {f}) {opened(f, "n", 11)})', False),
            (f'(terms t1 1 {entries} (abstract 1 (construct "hold" 5 1 3)) (at 6 1))', True), (f'(terms t2 1 {entries} (construct "hold" 5 2 3))', False),
            (f'(extend (telescope "c" (Pi {arrow} (x. (Pi ("At" {a}) (y. (result ("Term"))))))) ({taken}))', True),
            (f'(extend (telescope "d" (Pi {arrow} (x. (Pi ("At" {o}) (y. (result ("Term"))))))) ())', False),
            (f'(extend (result-sort "d" "Term") ((declared ("d") {to}) (declared ("d") {deep})))', False),
            ('(extend (telescope "e" (Pi ("Term") (n. (result ("At" n))))) ())', True),
            ('(extend (result-sort "f1" ("At" @0)) ())', False),
            ('(terms t3 1 (app "@tuple" "Term") (name 0 1) (construct "At" 2))', True), ('(extend (result-sort "f2" (of t3 3)) ())', False),
            (f"(query (type {deep} {o}))", True), (f"(query (type {bad} {o}))", False),
            (f"(query (new {deep}))", True), (f"(query (new {a}))", False),
            (f"(derive (type {deep} {o}))", True), (f"(derive (type {bad} {o}))", False),
            (f"(form-judgment (known {held(fa)}))", True), (f"(form-judgment (known {held(a)}))", False),
            (f"(read-judgment {ends(fa, o)})", True), (f"(read-judgment {ends(fa, to)})", False),
            (f'(fire see ("app" {f} {fa}))', True), (f"(fire see {bad})", False)]


def limits(runner, folder):
    """The number of operations that a budget has ended. What a budget has settled, a larger one settles, too, unless terms go
    while a question is open. Then one that is too small where they stay can be enough by chance (check_question_terms.py)."""
    asked, settled, ended = operations(), set(), Counter()
    terms_go = "CETTA_TCALC_SESSION_ROOM" in os.environ
    for budget in [*range(1, 200), 1000, 1000000]:
        said = output(runner, folder, f"(budget {budget})" + TYPES, [command + " (line end)" for command, _ in asked]).split("(line end none)\n")
        assert len(said) == len(asked) + 1, (budget, said[-1])
        for (command, holds), answer in zip(asked, said):
            if "incomplete" in answer or answer.startswith("error: ") and "the budget is too small" in answer:
                assert terms_go or command not in settled, ("a larger budget has ended", budget, command, answer)
                ended[command] += 1
            else:
                refused = re.search(r"refused|invalid", answer) or answer.startswith("error: ")
                assert "undecided" not in answer and bool(refused) != holds, (budget, command, holds, answer)
                settled.add(command)
    # what is done with the work that others had before is done with every budget
    assert len(settled) == len(asked) and len(ended) > len(asked) - 8, set(command for command, _ in asked) - set(ended)
    return sum(ended.values())


# ---- Two terms that are different at all values of their names. A collection can take another form at some of them.

APART = """(budget 1000000) (native-binder lam)
(result-sort "Proc" "Sort") (result-sort "stop" "Proc") (result-sort "go" "Proc") (result-sort "wait" "Proc")
(telescope "pair" (Pi "Proc" (x. (Pi "Proc" (y. (result "Proc"))))))
(collection "par" bag (rest (HashBag "Proc")) (sort "Proc") flatten (unit ("stop")))
(collection "some" bag (rest (HashBag "Proc")) (sort "Proc") (unit ("stop")))
(collection "many" bag (rest (HashBag "Proc")) (sort "Proc") flatten)
(collection "once" set (rest (HashSet "Proc")) (sort "Proc") flatten)
(collection "line" vec (rest (Vec "Proc")) (sort "Proc") flatten)
(collection "bag" bag (rest (HashBag "Proc")) (sort "Proc"))
(collection "set" set (rest (HashSet "Proc")) (sort "Proc"))
(collection "row" vec (rest (Vec "Proc")) (sort "Proc"))
(result-sort "par" "Proc") (result-sort "some" "Proc") (result-sort "many" "Proc") (result-sort "once" "Proc")
(result-sort "line" "Proc") (result-sort "bag" "Proc") (result-sort "set" "Proc") (result-sort "row" "Proc")
(object-signature)
(mode apart (in 0 1) (out) (sorts "Proc" "Proc"))
(infer different (($x "Proc") ($y "Proc")) (check (apart $x $y)) --- (apart $x $y))
"""
STOP, GO, WAIT = ("stop",), ("go",), ("wait",)
VALUES = [STOP, GO, WAIT, ("pair", GO, WAIT), ("par", GO, WAIT), ("bag", GO), ("line", GO, WAIT)]
# two terms, and whether they are apart at all values of the names 0 and 1
PAIRS = [(("pair", 0, 1), GO, True), (("pair", 0, GO), ("pair", 1, WAIT), True), (("pair", 0, GO), ("pair", 1, GO), False),
         (("par", 0, 1), GO, False), (GO, ("par", 0, 1), False), (("some", 0, 1), STOP, False), (("many", 0), GO, False),
         (("many", 0, 1), GO, True), (("once", 0, 1), GO, False), (("line", 0, GO, 1), ("line", GO, WAIT, 0), False),
         (("bag", 0, 1), GO, True), (("bag", 0, 1), ("set", 0, 1), True), (("bag", 0, GO), ("bag", 1, WAIT), False),
         (("set", 0, 1), ("set", GO), False), (("row", 0, GO), ("row", 1, WAIT), True), (("row", 0, 1), ("row", 1, 0), False),
         (("pair", ("par", 0, 1), GO), ("pair", GO, WAIT), True), (("pair", ("par", 0, 1), GO), ("pair", GO, GO), False),
         (("par", GO, GO), GO, True), (("pair", 0, ("par", GO, GO)), ("pair", 1, GO), True), (0, 1, False), (0, GO, False)]


def apartness(runner, folder, seed, count, pairs=15):
    """A lemma that two terms are apart is right only if they are apart at all values of its names."""
    rng = random.Random(seed)

    def term(depth):
        if not depth or rng.random() < 0.3:
            return rng.choice([0, 1, STOP, GO, WAIT])
        head = rng.choice(["pair", "pair", "par", "some", "many", "once", "line", "bag", "set", "row"])
        return (head, *(term(depth - 1) for _ in range(2 if head == "pair" else rng.randint(1, 3))))

    drawn = [(term(2), term(2), None) for _ in range(pairs)]
    # a term and what it is at some values are equal there, and with another last part they often are not
    drawn += [(left, at_values(left, {0: rng.choice(VALUES), 1: rng.choice(VALUES)}), None) for left, _, _ in drawn]
    drawn += [(left, (*right[:-1], term(1)), None) for left, right, _ in drawn[pairs:] if isinstance(right, tuple) and right[1:]]
    asked = PAIRS + drawn
    commands = []
    for number, (left, right, _) in enumerate(asked):
        says = f"{in_place(left)} {in_place(right)}"
        commands.append(f'(lemma l{number} (derivation (inference (sequent 0 (arguments {says}) (arguments) '
                        f'(context (binding @0 "Proc") (binding @1 "Proc"))) 0)))')
        for first in VALUES:
            for second in VALUES:
                values = {0: first, 1: second}
                commands.append(f"(ask q (apart {in_place(at_values(left, values))} {in_place(at_values(right, values))}))")
    said = answers(runner, folder, APART, commands)
    each = 1 + len(VALUES) ** 2
    for number, (left, right, wanted) in enumerate(asked):
        lemma, *at_all = said[number * each:(number + 1) * each]
        got, apart = verdict(lemma), [re.match(r"\(asked (\w+) ", line).group(1) for line in at_all]
        assert set(apart) <= {"answered", "refused"}, (seed, left, right, Counter(apart))
        assert got != "checked" or "refused" not in apart, ("not apart at all values", seed, left, right)
        assert wanted is None or got == ("checked" if wanted else "undecided"), (left, right, got)
        count["apart" if "refused" not in apart else "not always apart", got] += 1


# ---- What rests on an absence is right in its own context only

STATEMENTS = range(6)


class Absences:
    """A random logic whose statements have no parts. For a premise an inference can assume a statement or open a name,
    and it can ask that a statement is not assumed or not derivable. A derivation is (SAYS, WHY, PARENTS) with WHY one of
    "assumed", the number of an inference and ("line", LABEL)."""

    def __init__(self, rng):
        self.random, self.known, self.proofs, self.deeper = rng, {}, {}, {}
        some = lambda: rng.choice([None, *STATEMENTS])
        self.rules = [(1, [("empty", 0, None, False)]), (3, [("call", 0, rng.choice([1, 2]), False)])]
        for _ in range(8):
            says, premises = rng.choice(STATEMENTS[1:]), []
            for kind in rng.choices(["call", "empty", "absent"], [3, 1, 1], k=rng.randrange(3)):
                named = kind != "empty" and rng.random() < .3   # what rests on itself below a new name never ends
                premises.append((kind, rng.choice(STATEMENTS), None, False) if kind == "empty" else
                                (kind, some(), rng.randrange(says + (kind == "call" and not named)), named))
            self.rules.append((says, premises))

    def holds(self, assumed):
        """All that is derivable below these assumptions. No statement rests on the absence of a later one."""
        if assumed not in self.known:
            found = self.known[assumed] = set(assumed)
            for says in STATEMENTS:
                if any(says == rule[0] and all(self.given(premise, assumed) for premise in rule[1]) for rule in self.rules):
                    found.add(says)
        return self.known[assumed]

    def given(self, premise, assumed):
        kind, more, says, _ = premise
        if kind == "empty":
            return more not in assumed
        return (says in self.holds(assumed | {more} - {None})) == (kind == "call")

    def prove(self, says, assumed, lemma, depth=4):
        """A random derivation, None if this search finds none. One of a LEMMA uses no absence."""
        ways = ["assumed"] * 4 * (says in assumed) + [k for k, rule in enumerate(self.rules) if rule[0] == says and depth] + \
            [("line", label) for label, (_, proof) in self.proofs.items() if proof[0] == says and depth]
        self.random.shuffle(ways)
        for way in ways:
            if way == "assumed":
                return says, way, []
            line = isinstance(way, tuple)
            premises = [("call", None, h, False) for h in self.proofs[way[1]][0]] if line else self.rules[way][1]
            if any(p[0] != "call" and (lemma or not self.given(p, assumed)) for p in premises):
                continue
            parents = [self.prove(p[2], assumed | {p[1]} - {None}, lemma, depth - 1) for p in premises if p[0] == "call"]
            if None not in parents:
                return says, way, parents
        return None

    def absent(self, proof):
        """Whether a derivation rests on an absence."""
        _, why, parents = proof
        return isinstance(why, int) and any(p[0] != "call" for p in self.rules[why][1]) or any(map(self.absent, parents))

    def below(self, proof):
        """For each parent of the last step whether it can stand in a larger context."""
        _, why, parents = proof
        if isinstance(why, tuple):
            return [h in self.deeper[why[1]] for h in self.proofs[why[1]][0]]
        return [p[1] is not None or p[3] for p in self.rules[why][1] if p[0] == "call"] if parents else []

    def used_deeper(self, proof, deeper=False):
        """What is assumed where such a derivation stands."""
        says, why, parents = proof
        if why == "assumed":
            return {says} if deeper else set()
        return set().union(*(self.used_deeper(p, deeper or more) for p, more in zip(parents, self.below(proof))))

    def moved(self, proof):
        """Whether a lemma would take a derivation that rests on an absence into a larger context."""
        _, why, parents = proof
        line = isinstance(why, tuple)
        return any(line and more and self.absent(p) or self.moved(p) for p, more in zip(parents, self.below(proof)))

    def stands(self, proof, assumed, given=None):
        """Whether it is right with the proof of each lemma in its place, where a hypothesis has the proof GIVEN for it."""
        says, why, parents = proof
        if why == "assumed":
            return says in assumed or given is not None and says in given[0] and self.stands(given[0][says], assumed, given[1])
        if isinstance(why, tuple):
            hypotheses, inside = self.proofs[why[1]]
            return self.stands(inside, assumed, (dict(zip(hypotheses, parents)), given))
        rest = iter(parents)
        return all(self.stands(next(rest), assumed | {p[1]} - {None}, given) if p[0] == "call" else self.given(p, assumed)
                   for p in self.rules[why][1])

    def written(self, proof, context=()):
        """The text of a derivation. A step has the names and the assumptions that the ones around it give it."""
        steps = []

        def step(proof, context):
            says, why, parents = proof
            names, premises = sum(isinstance(e, str) for e in context), []
            opens = 0
            if isinstance(why, int):
                for kind, more, _, name in self.rules[why][1]:
                    if kind == "call":
                        inside = (*context, f'(binding @{names + opens} ("N"))') if name else context
                        premises.append(inside if more is None or more in inside else (*inside, more))
                    opens += name
            else:
                premises = [context] * len(parents)
            places = [step(p, inside) for p, inside in zip(parents, premises)]
            entries = " ".join(e if isinstance(e, str) else f'(given (s{e} ("a")))' for e in context)
            sequent = f'(sequent {says} (arguments ("a")) (context{" " * bool(entries)}{entries}))'
            if why == "assumed":
                steps.append(f"(assumption {sequent} {context.index(says) + 1})")
            else:
                name = f"(line {why[1]})" if isinstance(why, tuple) else why
                steps.append(f"(inference {sequent} {name}{f' (fresh {names} {opens})' if opens else ''}"
                             f"{' (parents ' + ' '.join(map(str, places)) + ')' if places else ''})")
            return len(steps)

        step(proof, context)
        return f"(derivation {' '.join(steps)})"

    def program(self):
        """The logic as a program."""
        def premise(k, kind, more, says, name):
            if kind == "empty":
                return f"(empty (s{more}))"
            text = f'(s{says} ("a"))' if kind == "call" else f'(absent (s{says} ("a")))'
            text = text if more is None else f'(with (s{more} ("a")) {text})'
            return f'(fresh ($y{k} ("N")) {text})' if name else text

        lines = ['(budget 1000000) (step one) (result-sort "S" "Sort") (result-sort "N" "Sort") (result-sort "a" "S")']
        lines += [f'(mode s{s} (in 0) (out) (sorts "S")) (family s{s} s{s})' for s in STATEMENTS]
        for number, (says, premises) in enumerate(self.rules):
            lines.append(f'(infer r{number} {" ".join(premise(k, *p) for k, p in enumerate(premises))} --- (s{says} ("a")))')
        return "\n".join(lines) + "\n"


def absences(runner, folder, seed, count, tries=30):
    """A lemma can use a hypothesis below more assumptions. A derivation that rests on an absence need not be right there,
    so it is no proof of this hypothesis: in a session, and where a program calls its own lemma."""
    rng = random.Random(seed)
    logic, commands, expected = Absences(rng), [], []
    for context in [frozenset(), *(frozenset([s]) for s in STATEMENTS)]:
        for says in STATEMENTS:
            around = " ".join(f'(given (s{s} ("a")))' for s in context)
            commands.append(f'(ask q (sequent (context {around}) (s{says} ("a"))))')
            expected.append(f"(asked {'answered' if says in logic.holds(context) else 'refused'} (terms q 1)")
    program, calls = logic.program(), {}
    for label in range(tries):
        hypotheses = tuple(rng.sample(STATEMENTS, rng.randint(1, 2)))
        proof = logic.prove(rng.choice(STATEMENTS), frozenset(hypotheses), True)
        if proof is None or proof[1] == "assumed":
            continue
        commands.append(f"(lemma {label} {logic.written(proof, hypotheses)})")
        expected.append(f"(lemma {label} checked)")
        if "(line " not in commands[-1]:
            around = " ".join(f'(given (s{h} ("a")))' for h in hypotheses)
            program += (f'(lemma l{label} (context {around}) {logic.written(proof, hypotheses)}) (mode u{label} (in 0) (out) (sorts "S"))\n'
                        f'(infer u{label} (by l{label} (arguments) (s{proof[0]} ("a"))) --- (u{label} ("a")))\n')
            calls[f'(ask q (u{label} ("a")))'] = hypotheses, proof[0]
        logic.proofs[label], logic.deeper[label] = (hypotheses, proof), logic.used_deeper(proof)
    for _ in range(tries):
        proof = logic.prove(rng.choice(STATEMENTS), frozenset(), False)
        if proof is None:
            continue
        moved = logic.moved(proof)
        assert moved or logic.stands(proof, frozenset()), (seed, proof)
        commands.append(f'(proof (s{proof[0]} ("a")) {logic.written(proof)})')
        expected.append(f"(proof {'undecided' if moved else 'checked'})")
        count["right" if logic.stands(proof, frozenset()) else "wrong", "by a lemma over an absence" if moved else "checked"] += 1
    for command, wanted, said in zip(commands, expected, answers(runner, folder, logic.program(), commands)):
        assert said.startswith(wanted), ("what rests on an absence", seed, command, wanted, said)
    said = output(runner, folder, program, list(calls)).splitlines()
    assert len(said) == 2 * len(calls) and all(re.fullmatch(r"\(lemma l\d+ checked\)", line) for line in said[:len(calls)]), (seed, said)
    for (call, (hypotheses, says)), answer in zip(calls.items(), said[len(calls):]):
        said, here = answer.split()[1], logic.holds(frozenset())
        assert said != "answered" or says in here, ("a lemma of a program adds a judgment", seed, call, program)
        assert said != "refused" or not set(hypotheses) <= here, (seed, call, program)
        count["a program calls its lemma", said] += 1


# ---- Entries that are given back

RELEASES = """(step one) (native-binder lam)
(result-sort "P" "Sort") (result-sort "a" "P") (result-sort "b" "P")
(telescope "s" (Pi ("P") (x. (result ("P")))))
(telescope "pair" (Pi ("P") (x. (Pi ("P") (y. (result ("P")))))))
(mode part (in 0) (out 1) (sorts "P" "P")) (mode known (in 0) (out) (sorts "P"))
(infer left (($x ("P")) ($y ("P"))) --- (part ("pair" $x $y) $x))
(infer right (($x ("P")) ($y ("P"))) --- (part ("pair" $x $y) $y))
(infer turned (($x ("P")) ($y ("P"))) --- (part ("pair" $x $y) ("pair" $y ("s" $x))))
"""


def as_text(value):
    return value if isinstance(value, str) else f"({' '.join(map(as_text, value))})"


class Entries:
    """The tables of a session: what each number stands for, None for one that was released."""

    def __init__(self):
        self.tables = {}

    def value(self, entry, table):
        """What an entry says, or None if a part of it stands for nothing."""
        if isinstance(entry, str):
            return entry if entry.startswith('"') else self.tables.get(table, {}).get(int(entry))
        if entry[0] == "of":
            return self.tables.get(entry[1], {}).get(int(entry[2]))
        parts = [self.value(part, table) for part in entry[2:]]
        return None if None in parts else tuple(parts)

    def add(self, table, first, entries):
        """The number after these entries, or None if one of them is wrong, and then none was added."""
        numbers = self.tables.get(table, {})
        if numbers and first != max(numbers) + 1:
            return None
        self.tables[table] = numbers | {}
        for number, entry in enumerate(entries, first):
            self.tables[table][number] = self.value(entry, table)
            if self.tables[table][number] is None:
                self.tables[table] = numbers
                return None
        return first + len(entries)

    def release(self, table, numbers):
        there = self.tables.get(table, {})
        if not there or len(set(numbers)) < len(numbers) or any(there.get(number) is None for number in numbers):
            return False
        there.update(dict.fromkeys(numbers))
        return True

    def standing(self):
        return {value for numbers in self.tables.values() for value in numbers.values() if value is not None}


def is_object(value):
    return value in (('"a"',), ('"b"',)) or isinstance(value, tuple) and all(map(is_object, value[1:])) and \
        (value[0], len(value)) in (('"s"', 2), ('"pair"', 3))


def releases(runner, folder, seed, count, rounds=6):
    """Entries are given back at random. From then on they stand for nothing, and no other entry gets their number. An
    answer is told by entries that stand, and by new ones only where none shows a term. What was made stays."""
    rng, model, commands, lines = random.Random(seed), Entries(), [], {}

    def reference(table, kinds=('"a"', '"b"', '"s"', '"pair"')):
        """an entry that stands, or once in a while any number"""
        name = rng.choice(["t", "u", "v", table or "t"])
        numbers = model.tables[name]
        some = [number for number, value in numbers.items() if value and value[0] in kinds]
        number = rng.choice(some) if some and rng.random() < 0.95 else rng.randint(0, max(numbers) + 1)
        return str(number) if name == table else ("of", name, str(number))

    def entry(table, depth=1):
        head = rng.choice(['"a"', '"b"', '"s"', '"s"', '"pair"', '"pair"'])
        arguments = {'"a"': 0, '"b"': 0, '"s"': 1, '"pair"': 2}[head]
        parts = [entry(table, 0) if depth and rng.random() < 0.3 else reference(table) for _ in range(arguments)]
        return ("app", '"@tuple"', head, *parts)

    def operation():
        kind, table = rng.choice(["terms", "terms", "terms", "release", "release", "given", "line"]), rng.choice("tuv")
        numbers = model.tables[table]
        if kind == "terms":
            first = max(numbers) + 1 + (rng.random() < 0.05)
            entries = [entry(table) for _ in range(rng.randint(1, 4))]
            following = model.add(table, first, entries)
            return f"(terms {table} {first} {' '.join(map(as_text, entries))})", following and f"(terms {table} {following})"
        if kind == "release":
            some = [number for number, value in numbers.items() if value is not None]
            if rng.random() < 0.8:
                some = rng.sample(some, min(len(some), rng.randint(1, 4)))
            if not some or rng.random() < 0.2:
                some.insert(rng.randint(0, len(some)), rng.randint(0, max(numbers) + 1))
            return f"(release {table} {' '.join(map(str, some))})", model.release(table, some) and f"(released {table})"
        label = f"l{rng.randint(1, 9)}"
        if kind == "line":
            says = f"(sequent (context) (known {as_text(lines[label])}))" if label in lines else "none"
            return f"(line {label})", f"(line {label} {says})"
        what = reference(table)
        value = model.value(what, table) if not isinstance(what, str) else None   # a number alone is of no table here
        if label in lines or not is_object(value):
            return f"(given {label} (known {as_text(what)}))", None
        lines[label] = value
        return f"(given {label} (known {as_text(what)}))", f"(given {label})"

    for table, first in (("t", 1), ("u", 5), ("v", 100)):
        model.add(table, first, [("app", '"@tuple"', '"a"')])
        commands.append((f'(terms {table} {first} (app "@tuple" "a"))', f"(terms {table} {first + 1})"))
    said = []
    for _ in range(rounds):
        commands += [operation() for _ in range(12)]
        asked = [(rng.choice("tuv"), reference("", ('"pair"',))) for _ in range(8)]
        earlier, said = said, answers(runner, folder, "(budget 100000)" + RELEASES,
                                      [command for command, _ in commands] +
                                      [f"(ask {table} (part {as_text(what)}))" for table, what in asked])
        assert said[:len(earlier)] == earlier, (seed, "the same operations have other answers")
        for (command, expected), got in zip(commands, said):
            assert got == expected if expected else got.startswith("error: "), (seed, command, expected, got)
        for (table, what), got in zip(asked, said[len(commands):]):
            commands.append((f"(ask {table} (part {as_text(what)}))", got))
            value = model.value(what, "")
            if not is_object(value):
                assert got.startswith("error: "), (seed, commands[-1])
                commands[-1] = commands[-1][0], None
                continue
            [(_, verdict, (_, name, first, *entries), *parts)] = forms(got)
            wanted = {value[1], value[2], ('"pair"', value[2], ('"s"', value[1]))} if value[0] == '"pair"' else set()
            standing = model.standing()
            assert model.add(table, int(first), entries) == int(first) + len(entries), (seed, commands[-1])
            assert not standing & {model.value(str(int(first) + k), table) for k in range(len(entries))}, (seed, commands[-1])
            assert (verdict, name) == ("answered" if wanted else "refused", table) and len(parts) == len(wanted) and \
                {model.value(part, table) for part, in parts} == wanted, (seed, commands[-1])
            count["parts of answers", "told by entries that stand"] += len(parts)
    for command, expected in commands:
        if command.startswith("(release"):
            count["release", "right" if expected else "wrong"] += 1


METTA = """!(import! &self tcalc)
(: ask (-> %Undefined% Atom %Undefined%))
(= (ask $s (terms $table $first $entries)) (tcalc:terms $s $table $first $entries))
(= (ask $s (lemma $label $derivation)) (tcalc:lemma $s $label $derivation))
(= (ask $s (proof $judgment $derivation)) (tcalc:prove $s $judgment $derivation))
(: answer (-> Atom %Undefined%))
(= (answer $operation) (case (ask (session) $operation) (((Error $form $message) $message) ($verdict $verdict))))
!(bind! &session (new-state none))
(= (session) (get-state &session))
"""


def in_metta(cetta, language, folder, commands):
    """What the operations of MeTTa answer to the same commands."""
    source = Path(folder) / "session.metta"
    text = METTA + f'!(change-state! &session (tcalc:open ({LOGIC}) ""))\n'
    for _, command in commands:
        table = re.match(r"\(terms t \d+ ", command)
        text += f"!(answer {f'{table[0]}({command[table.end():]})' if table else command})\n"
    source.write_text(text)
    done = subprocess.run([cetta, "--lang", language, source], capture_output=True, text=True, timeout=600)
    said = done.stdout.splitlines()[-len(commands):]
    return [re.sub(r'^"(.*)"$', r"\1", line[1:-1] if language == "he" else line) for line in said]


def examples(cetta):
    """The examples of sessions.metta in both dialects, also where values are collected and terms dropped all the time."""
    source = HERE / "sessions.metta"
    asked = len(re.findall(r"^!\((?!import! |bind! |change-state! )", source.read_text(), re.M))
    for language in ("he", "petta"):
        for collected in ({}, {"CETTA_GC": "1", "CETTA_GC_BUDGET_MB": "1", "CETTA_TCALC_SESSION_ROOM": "0"}):
            done = subprocess.run([cetta, "--lang", language, source], env={**os.environ, **collected}, capture_output=True, text=True,
                                  timeout=600)
            said = [line.strip("[]") for line in done.stdout.splitlines()]
            others = [line for line in said if line not in ("right", "true", "()") and not line.startswith("(State ")]
            assert said.count("right") == asked and not others, (language, collected, said.count("right"), asked, others[:5], done.stderr[-400:])
    return asked


def without_places(said):
    """An operation of MeTTa counts the columns of its own text."""
    return [re.sub(r"^error: \d+:\d+: ", "error: ", line) for line in said]


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("runner")
    options.add_argument("--cetta")
    options.add_argument("--seeds", type=int, default=40)
    options = options.parse_args()
    runner, cetta, seeds = options.runner, options.cetta, options.seeds
    count = Counter()
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(seeds):
            found, lines = derivations(seed)
            commands = commands_of(found)
            said = answers(runner, folder, LOGIC, [text for _, text in commands])
            session, program = judged(commands, said), in_program(found, lines, runner, folder)
            for label, steps in found.items():
                holds, asked, got = right(steps, lines), settled(steps, lines), session[label]
                where = (seed, label, got, program[label])
                assert got != "checked" or holds, ("this is wrong and was checked", *where)
                assert got == "checked" or not (holds and asked), ("this is right and was not checked", *where)
                if any(headed(entry[-1], "every", "from") for step in steps for entry in step["context"]):
                    assert program[label] == "refused", ("a program has a hypothesis that is a sequent", *where)
                    count["with a hypothesis that is a sequent", got] += 1
                else:
                    assert got in (program[label], "refused"), ("a program has another verdict", *where)
                assert holds and asked or str(label).startswith("changed"), ("this was not built right", *where)
                count["right" if holds else "wrong", got] += 1
            proofs_alone(found, lines, runner, folder, count)
            questions(runner, folder, seed, count)
            if cetta and seed < 2:
                for language in ("he", "petta"):
                    assert without_places(in_metta(cetta, language, folder, commands)) == without_places(said), (seed, language)
            constructs(seed, runner, folder, count)
            apartness(runner, folder, seed, count)
            absences(runner, folder, seed, count)
            releases(runner, folder, seed, count)
        count["under small budgets", "incomplete"] = limits(runner, folder)
    assert all(count[kind] > seeds / 2 for kind in [("right", "checked"), ("wrong", "invalid"), ("wrong", "refused"),
                                              ("right", "short term"), ("wrong", "short term"), ("release", "right"),
                                              ("release", "wrong"), ("parts of answers", "told by entries that stand")]), count
    if cetta:
        count["examples", "right"] = examples(cetta)
    print("PASS: sessions: " + ", ".join(f"{n} {holds} {got}" for (holds, got), n in sorted(count.items())))


if __name__ == "__main__":
    main()
