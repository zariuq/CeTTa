#!/usr/bin/env python3
"""Inferences with right and with wrong sorts: what they answer, and that it does not matter how much is checked.

    check_sorts_of_steps.py CETTA [FIRST COUNT] [--session RUNNER] [--show SEED]

A random page has judgments over a few sorts, of which some depend on terms. Its inferences are mostly well sorted. Now
and then a term stands where another sort is expected, a judgment does not declare its sorts, or a name is opened without
its sort. Premises can stand below a new name, below new assumptions and without some of the old ones, they can say that
something is absent, and the sort of an input can depend on an output.
The answers are compared with a search that looks at the sorts of every closed question, answer, premise and assumption.
Each page runs twice, once with CETTA_CHECK=tcalc.shortcuts=checked, and gives the same answers and verdicts.

RUNNER is tests/tcalc/tcalc_session_main.c, compiled. With it each page is also a session: some of the operations have
no declaration at first, get them one after the other, and all questions are asked before and after each of these.
"""

import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from check_changed_pages import without_proofs

# A sort is a word, or ("of", CODE) with a term of the sort "U". A term is a name $x or a tuple of an operation and its
# arguments. An operation has parameters with their sorts, in which earlier ones can stand, and the sort of its value.
SORTS = ("S", "T", "U")
CODES = (("u",), ("v",))
OPERATIONS = {
    "a": ((), "S"), "b": ((), "S"), "c": ((), "T"), "d": ((), "T"), "u": ((), "U"), "v": ((), "U"),
    "f": ((("x", "S"),), "S"), "g": ((("x", "T"),), "S"), "h": ((("x", "S"), ("y", "T")), "T"),
    "e": ((("x", "U"),), ("of", "x")),
    "i": ((("x", "U"), ("y", ("of", "x"))), ("of", "x")), "k": ((("x", "U"), ("y", ("of", "x"))), "S"),
}
SLIP = 0.05  # how often another sort is taken than the one that belongs in a place


def at(sort, values):
    """The sort with a value in the place of its parameter or unknown."""
    return ("of", values[sort[1]]) if isinstance(sort, tuple) and isinstance(sort[1], str) else sort


def written(term):
    return term if isinstance(term, str) else "(" + " ".join([f'"{term[0]}"', *map(written, term[1:])]) + ")"


def sort_text(sort):
    return written(sort) if isinstance(sort, tuple) else f'"{sort}"'


def telescope(parameters, value):
    for name, sort in reversed(parameters):
        value = f"(Pi {sort_text(sort)} ({name}. {value}))"
    return value


def declaration(head):
    parameters, value = OPERATIONS[head]
    return f'(telescope "{head}" {telescope(parameters, f"(result {sort_text(value)})")})'


class Page:
    """Judgments, inferences and questions. The places of a judgment are p0, p1 and so on."""

    def __init__(self, seed):
        self.random = random.Random(seed)
        self.declares = self.random.choice((0.9, 0.6))  # how often a judgment or an opened name has its sorts
        self.judgments = [self.judgment() for _ in range(self.random.randint(3, 6))]
        self.inferences = [self.inference(j) for j in range(len(self.judgments)) for _ in range(self.random.randint(1, 4))]
        self.questions = [(j, self.places(judgment, lambda _, sort: self.term(sort, {}, 2))[0])
                          for j, judgment in enumerate(self.judgments) for _ in range(4)]
        self.questions *= 2  # an inference is looked at when it is used again

    def judgment(self):
        pick = self.random
        if pick.random() < 0.4:
            sorts = ["U", ("of", "p0"), *([pick.choice(("S", ("of", "p0")))] if pick.random() < 0.4 else [])]
        else:
            sorts = [pick.choice(("S", "S", "T", "T", "U")) for _ in range(pick.randint(2, 3))]
        output = pick.randrange(len(sorts)) if pick.random() < 0.7 else None
        plain = all(isinstance(sort, str) for sort in sorts)
        return {"sorts": sorts, "out": output, "declared": pick.random() < self.declares,
                "telescope": not plain or pick.random() < 0.4, "first": output is not None and pick.random() < 0.2}

    @staticmethod
    def places(judgment, make):
        """The inputs and the output, each made for its place and its sort, one after the other."""
        values = {}
        for i, sort in enumerate(judgment["sorts"]):
            values[f"p{i}"] = make(i, at(sort, values))
        output = values.pop(f"p{judgment['out']}", None)
        return tuple(values.values()), output

    def sort(self, wanted):
        return self.random.choice((*SORTS, *(("of", code) for code in CODES))) if self.random.random() < SLIP else wanted

    def made(self, sort, known, depth, part):
        """An operation with a value of this sort, and arguments that `part` makes. None if there is no such term."""
        heads = []
        for head, (parameters, value) in OPERATIONS.items():
            told = {value[1]: sort[1]} if isinstance(value, tuple) and isinstance(sort, tuple) else {}  # by the sort
            if (told or value == sort) and (depth or len(told) == len(parameters)):
                heads.append((head, told))
        if not heads:
            return None
        head, values = self.random.choice(heads)
        for name, own in OPERATIONS[head][0]:
            if name not in values:
                values[name] = part(at(own, values), known, depth - 1)
        return (head, *(values[name] for name, _ in OPERATIONS[head][0]))

    def term(self, sort, known, depth):
        """A term that should have this sort, made of the known names (each with the sort that it should have)."""
        sort = self.sort(sort)
        names = [name for name, own in known.items() if own == sort]
        if sort == "U" and self.random.random() < 0.9:  # something of the sort that it stands for is known, too
            names = [name for name in names if ("of", name) in known.values()]
        if names and self.random.random() < 0.6:
            return self.random.choice(names)
        return self.made(sort, known, depth, self.term) or (self.random.choice(names) if names else self.term("S", known, 0))

    def pattern(self, sort, known, depth):
        """The same for a place that tells values: most of its names are new ones."""
        sort = self.sort(sort)
        made = self.made(sort, known, depth, self.pattern) if self.random.random() > 0.65 else None
        if made is None:
            made = f"$x{len(known)}"
            known[made] = sort
        return made

    def families(self, often):
        """The judgments about which some premises assume nothing."""
        some = range(len(self.judgments))
        return tuple(sorted(self.random.sample(some, self.random.randint(1, len(some))))) if self.random.random() < often else ()

    def ask(self, asked, known, below, assumes, absent=False):
        """What is assumed for a premise, its judgment, its input, what is expected of its answer if one is, and what is
        not assumed any more."""
        pick, judgment = self.random, self.judgments[asked]
        assumed = None
        if assumes:
            about = pick.choice((asked, pick.randrange(len(self.judgments))))
            assumed = (about, *self.places(self.judgments[about], lambda _, sort: self.term(sort, below, 1)))
        inputs, output = self.places(judgment, lambda _, sort: self.term(sort, below, 1))
        if absent:
            return assumed, asked, inputs, "absent", ()
        if output and pick.random() < 0.7:
            values = {f"p{i}": value for i, value in zip((i for i in range(len(judgment["sorts"])) if i != judgment["out"]), inputs)}
            output = self.pattern(at(judgment["sorts"][judgment["out"]], values), known, 1)
        return assumed, asked, inputs, output, self.families(0.15 if assumed else 0)

    def inference(self, number):
        pick, own, known = self.random, self.judgments[number], {}
        needed = ("of", f"p{own['out']}") in own["sorts"]  # an input has a sort that depends on the output
        inputs, output = self.places(own, lambda i, sort: self.pattern(sort, known, 1) if i != own["out"] or needed else None)
        premises = []
        for _ in range(pick.choice((0, 1, 1, 2, 3)) if number else 0):
            asked, kind = pick.randrange(number), pick.random()
            if kind < 0.12:
                premises.append(("apart", self.term(pick.choice(SORTS), known, 1), self.term(pick.choice(SORTS), known, 1)))
            elif kind > 0.96:
                premises.append(("empty", self.families(1)))
            elif kind > 0.86:
                premises.append(("below", None, [self.ask(asked, known, known, pick.random() < 0.4, True)], self.families(0.2)))
            elif kind < 0.42:  # below a name that the inference opens, or below an assumption, or both
                opened, below = None, known
                if pick.random() < 0.8:
                    sort = pick.choice(("S", "T", "U", *(("of", code) for code in CODES), *(("of", x) for x, s in known.items() if s == "U")))
                    opened = (f"$n{len(premises)}", sort if pick.random() < self.declares else None)
                    below = {**known, opened[0]: sort}
                asks = [self.ask(pick.randrange(number), known, below, pick.random() < 0.6, pick.random() < 0.15)
                        for _ in range(pick.choice((1, 1, 2)))]
                premises.append(("below", opened, asks, self.families(0.2)))
            else:
                premises.append(("below", None, [self.ask(asked, known, known, False)], self.families(0.1)))
        if own["out"] is not None and not needed:
            values = {f"p{i}": value for i, value in zip((i for i in range(len(own["sorts"])) if i != own["out"]), inputs)}
            output = self.term(at(own["sorts"][own["out"]], values), known, 1)
        declared = None
        if pick.random() < 0.8:
            declared = {name: self.sort(sort) for name, sort in known.items()}
            if any("$n" in sort_text(sort) for sort in declared.values()):
                declared = None  # a sort that is declared cannot mention a name that the inference opens
        return {"judgment": number, "in": inputs, "out": output, "premises": premises, "declared": declared}

    def queries(self):
        return "".join(f"(query j{j} {' '.join(map(written, inputs))})\n" for j, inputs in self.questions)

    def text(self, without=(), closed=True):
        """The program without the declarations of some operations. If it is closed, no operation can lack one."""
        def taken(families, premises):
            return f"(reset ({' '.join(f'F{j}' for j in families)}) {premises})" if families else premises

        def statement(j, inputs, output):
            return "(" + " ".join([f"j{j}", *map(written, inputs), *([written(output)] if output else [])]) + ")"

        lines = ["(budget 200000)", "(native-binder lam)", '(telescope "of" (Pi "U" (x. (result "Sort"))))']
        lines += [declaration(head) for head in OPERATIONS if head not in without]
        if closed:
            lines.append("(object-signature)")
        for j, judgment in enumerate(self.judgments):
            sorts, out = judgment["sorts"], judgment["out"]
            inputs = " ".join(("%d" if judgment["declared"] else "$x%d") % i for i in range(len(sorts)) if i != out)
            output = "" if out is None else f" {out}" if judgment["declared"] else " $y"
            shape = ""
            if judgment["declared"] and judgment["telescope"]:
                shape = f" (telescope {telescope([(f'p{i}', sort) for i, sort in enumerate(sorts)], '(result Claim)')})"
            elif judgment["declared"]:  # these are written for the inputs first, and a telescope in the order of the places
                order = [*(sort for i, sort in enumerate(sorts) if i != out), *([sorts[out]] if out is not None else [])]
                shape = f" (sorts {' '.join(map(sort_text, order))})"
            lines.append(f"(mode j{j} (in {inputs}) (out{output}){shape}{' (first)' if judgment['first'] else ''})")
        lines += [f"(family F{j} j{j})" for j in range(len(self.judgments))]
        for i, inference in enumerate(self.inferences):
            parts = [f"(infer r{i}"]
            if inference["declared"]:
                parts.append("(" + " ".join(f"({name} {sort_text(sort)})" for name, sort in inference["declared"].items()) + ")")
            for premise in inference["premises"]:
                if premise[0] == "apart":
                    parts.append(f"(check (apart {written(premise[1])} {written(premise[2])}))")
                elif premise[0] == "empty":
                    parts.append(f"(empty ({' '.join(f'F{j}' for j in premise[1])}))")
                else:
                    asked = []
                    for assumed, j, inputs, output, dropped in premise[2]:
                        if output == "absent":
                            unknown = "" if self.judgments[j]["out"] is None else " $_"
                            ask = f"(absent {statement(j, inputs, None)[:-1]}{unknown}))"
                        else:
                            ask = taken(dropped, statement(j, inputs, output))
                        asked.append(f"(with (F{statement(*assumed)[2:]} {ask})" if assumed else ask)
                    if premise[1]:
                        name, sort = premise[1]
                        asked = [f"(fresh {f'({name} {sort_text(sort)})' if sort else name} {' '.join(asked)})"]
                    parts.append(taken(premise[3], " ".join(asked)))
            parts.append("--- " + statement(inference["judgment"], inference["in"], inference["out"]) + ")")
            lines.append(" ".join(parts))
        return "\n".join(lines) + "\n"


class Unknown(Exception):
    """An inference needs a value that no place of it tells."""


class Search:
    """All answers of closed questions. A question, an answer, an assumption and the value of an unknown have to have
    their sorts. A name that an inference opens is a pair of its sort and the number of names around it."""

    def __init__(self, page, without=()):
        self.page, self.without, self.found = page, without, {}

    def sort(self, term):
        """The sort of a closed term, or None if it has none."""
        if term[0] in self.without:
            return None
        if term[0] not in OPERATIONS:
            return term[0][0]
        parameters, value = OPERATIONS[term[0]]
        values = {}
        for (name, sort), argument in zip(parameters, term[1:]):
            if self.sort(argument) != at(sort, values):
                return None
            values[name] = argument
        return at(value, values)

    def is_sort(self, sort):
        return isinstance(sort, str) or self.sort(sort[1]) == "U"

    def formed(self, j, inputs, output=None):
        """Whether these places have their sorts. A question has no output, and nothing is said about an input then
        if its sort depends on the output."""
        judgment = self.page.judgments[j]
        if not judgment["declared"]:
            return True
        given = iter(inputs)
        values = {f"p{i}": next(given) for i in range(len(judgment["sorts"])) if i != judgment["out"]}
        if output is not None:
            values[f"p{judgment['out']}"] = output
        return all(self.sort(values[f"p{i}"]) == at(sort, values) for i, sort in enumerate(judgment["sorts"])
                   if f"p{i}" in values and (isinstance(sort, str) or sort[1] in values))

    @staticmethod
    def match(pattern, term, values):
        if isinstance(pattern, str):
            return values if values.setdefault(pattern, term) == term else None
        if pattern[0] != term[0] or len(pattern) != len(term):
            return None
        for part, value in zip(pattern[1:], term[1:]):
            if Search.match(part, value, values) is None:
                return None
        return values

    @staticmethod
    def fill(term, values):
        if isinstance(term, str):
            if term not in values:
                raise Unknown
            return values[term]
        return (term[0], *(Search.fill(t, values) for t in term[1:]))

    @staticmethod
    def fill_sort(sort, values):
        return sort if isinstance(sort, str) else ("of", Search.fill(sort[1], values))

    def mentions(self, term, name):
        return term[0] == name or any(self.mentions(t, name) for t in term[1:])

    def answers(self, j, inputs, context=frozenset(), names=()):
        key = j, inputs, context, names
        if key not in self.found:
            self.found[key], found = None, set()  # it stays without an answer when the search below does not end
            if self.formed(j, inputs):
                found |= {output for about, given, output in context if (about, given) == (j, inputs)}
                for inference in self.page.inferences:
                    if inference["judgment"] == j:
                        values = {}
                        if all(self.match(p, t, values) is not None for p, t in zip(inference["in"], inputs)):
                            for end in self.solve(inference, 0, values, context, names):
                                output = self.fill(inference["out"], end) if inference["out"] else None
                                if self.formed(j, inputs, output) and self.declared(inference, end):
                                    found.add(output)
            self.found[key] = found
        if self.found[key] is None:
            raise Unknown
        return self.found[key]

    def declared(self, inference, values):
        return all(self.sort(self.fill(name, values)) == self.fill_sort(sort, values)
                   for name, sort in (inference["declared"] or {}).items())

    def solve(self, inference, step, values, context, names):
        if step == len(inference["premises"]):
            yield values
            return
        premise = inference["premises"][step]
        if premise[0] == "apart":
            if self.fill(premise[1], values) != self.fill(premise[2], values):
                yield from self.solve(inference, step + 1, values, context, names)
        elif premise[0] == "empty":
            if not any(about in premise[1] for about, _, _ in context):
                yield from self.solve(inference, step + 1, values, context, names)
        else:
            opened, sort = premise[1] or (None, None)
            outside = self.unknowns([inference["in"], inference["out"], inference["declared"], *inference["premises"][:step],
                                     *inference["premises"][step + 1:]])
            for sort in (None,) if not opened else (self.fill_sort(sort, values),) if sort else self.possible(names):
                own, name = values, None
                if opened:
                    if not self.is_sort(sort):
                        continue
                    name = (sort, len(names))
                    own = {**values, opened: (name,)}
                left = self.without_families(context, premise[3])
                for after in self.below(premise[2], own, left, (*names, *([name] if name else [])), name, outside):
                    yield from self.solve(inference, step + 1, {k: v for k, v in after.items() if k != opened}, context, names)

    @staticmethod
    def possible(names):
        """The sorts that a name without one can have."""
        return (*SORTS, *(("of", code) for code in CODES), *(("of", (name,)) for name in names if name[0] == "U"))

    @staticmethod
    def unknowns(part):
        """The names of unknowns that stand anywhere in this part of an inference."""
        if isinstance(part, str):
            return {part} if part.startswith("$x") else set()
        if isinstance(part, dict):
            return Search.unknowns([*part, *part.values()])
        return set().union(*map(Search.unknowns, part)) if isinstance(part, (tuple, list)) else set()

    @staticmethod
    def without_families(context, families):
        return frozenset(fact for fact in context if fact[0] not in families) if families else context

    def below(self, asks, values, context, names, name, outside):
        """The values after these premises. An unknown that also stands outside them has no value with the name that
        they stand below."""
        if not asks:
            yield values
            return
        assumed, j, inputs, output, dropped = asks[0]
        around = context
        if assumed:
            about, given, tells = assumed
            fact = about, tuple(self.fill(t, values) for t in given), self.fill(tells, values) if tells else None
            if not self.formed(*fact):
                return
            around = self.without_families(context | {fact}, dropped)
        inputs = tuple(self.fill(t, values) for t in inputs)
        if output == "absent":
            if self.formed(j, inputs) and not self.answers(j, inputs, around, names):
                yield from self.below(asks[1:], values, context, names, name, outside)
            return
        for answer in sorted(self.answers(j, inputs, around, names), key=repr):
            after = dict(values)
            if output is not None and self.match(output, answer, after) is None:
                continue
            if name and any(self.mentions(value, name) for key, value in after.items() if key not in values and key in outside):
                continue
            yield from self.below(asks[1:], after, context, names, name, outside)


def judge(page, text, without=()):
    """What is wrong with this output, or None. Also counts the questions."""
    replies = re.split(r"(?m)^\(queried j\d+ (\w+)\)$", text)
    if len(replies) != 2 * len(page.questions) + 1:
        return f"{len(replies) // 2} replies to {len(page.questions)} questions: {text[:300]}", 0
    decided = 0
    search = Search(page, without)
    for (j, inputs), answered, verdict in zip(page.questions, replies[0::2], replies[1::2]):
        try:
            expected = {written(a) if a else "" for a in search.answers(j, inputs)}
        except Unknown:
            continue
        question = f"question j{j} {' '.join(map(written, inputs))}"
        given = re.findall(r"(?m)^\(answer j\d+ (?:arguments|\(arguments (.*)\)) \(evidence \d+\)\)$", answered)
        if verdict in ("undecided", "incomplete"):
            if set(given) <= expected:
                continue
            return f"{question}: {verdict} {sorted(set(given))}, only {sorted(expected)} can be right", decided
        decided += 1
        first = page.judgments[j]["first"]
        right = set(given) <= expected and bool(given) == bool(expected) if first else set(given) == expected
        if not right or (verdict == "answered") != bool(expected):
            return f"{question}: {verdict} {sorted(set(given))}, expected {sorted(expected)}", decided
    return None, decided


class Wrong(Exception):
    """What a run did instead of an answer."""


def run(command, way):
    done = subprocess.run(command, capture_output=True, text=True, timeout=600,
                          env={**os.environ, "CETTA_CHECK": f"tcalc.shortcuts={way}"})
    if done.returncode < 0 or done.stderr:
        raise Wrong(f"ends with {done.returncode}: {done.stderr[:300]}")
    return done.stdout


def in_program(binary, page, folder, way):
    """The answers to the questions of a page, and which operations had no declaration then."""
    path = Path(folder) / "page.tcalc"
    path.write_text(page.text() + page.queries())
    return [((), run([binary, "--lang", "tcalc", str(path)], way))]


def in_session(runner, page, folder, way):
    pick = random.Random(page.text())
    late = pick.sample([head for head in OPERATIONS if (head,) not in CODES], pick.randint(1, 3))  # sorts are made with codes
    program, commands = Path(folder) / "program.tcalc", Path(folder) / "commands"
    program.write_text(page.text(late, closed=pick.random() < 0.5))
    commands.write_text(page.queries() + "".join(f"(extend {declaration(head)} ())\n" + page.queries() for head in late))
    parts = re.split(r'(?m)^\(extended "\w"\)$', run([runner, str(program), str(commands)], way))
    if len(parts) != len(late) + 1:
        raise Wrong(f"{len(parts) - 1} of {len(late)} operations are declared: {parts[-1][-300:]}")
    return [(tuple(late[done:]), text) for done, text in enumerate(parts)]


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("cetta")
    options.add_argument("first", nargs="?", type=int, default=1)
    options.add_argument("count", nargs="?", type=int, default=400)
    options.add_argument("--session")
    options.add_argument("--show", type=int)
    options = options.parse_args()
    if options.show is not None:
        page = Page(options.show)
        print(page.text() + page.queries(), end="")
        return 0
    ways = [(in_program, os.path.abspath(options.cetta))]
    if options.session:
        ways.append((in_session, os.path.abspath(options.session)))
    answers = decided = 0
    with tempfile.TemporaryDirectory() as folder:
        for seed in range(options.first, options.first + options.count):
            page = Page(seed)
            for ask, binary in ways:
                try:
                    said = [ask(binary, page, folder, way) for way in ("fast", "checked")]
                except Wrong as wrong:
                    print(f"FAIL: page {seed}, {ask.__name__}: {wrong}")
                    return 1
                for way, parts in zip(("fast", "checked"), said):
                    for without, text in parts:
                        wrong, known = judge(page, text, without)
                        if wrong:
                            print(f"FAIL: page {seed}, {ask.__name__}, {way}{', without ' + ' '.join(without) if without else ''}: {wrong}")
                            return 1
                        decided += known
                        answers += text.count("(answer ")
                fast, checked = ([(without, without_proofs(text)) for without, text in parts] for parts in said)
                if fast != checked and not any("incomplete" in text for _, text in said[1]):
                    print(f"FAIL: page {seed}, {ask.__name__}: other answers when every step is checked")
                    return 1
    if answers < options.count or decided < options.count:
        print(f"FAIL: only {answers} answers and {decided} decided questions in {options.count} pages")
        return 1
    print(f"PASS: {options.count} pages with right and wrong sorts, {decided} questions decided, {answers} answers")
    return 0


if __name__ == "__main__":
    sys.exit(main())
