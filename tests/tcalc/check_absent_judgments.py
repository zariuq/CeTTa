#!/usr/bin/env python3
"""Ask theories whose inferences, rewrites and equations say that a judgment has no answer.

The questions of absent_judgments.metta have the answers of absent_judgments.expected. After them come random
theories. Their judgments stand in strata: an inference asks judgments of its own stratum or a lower one, and not
only lower ones, also under a new name and under an assumption, and rewrites ask all of them. Each judgment and each
rewrite is asked at every constant, and the engine has to give the answers of the least model, which is computed here
stratum by stratum."""

import argparse
from dataclasses import dataclass, field
import json
from pathlib import Path
import random
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


# ---- the theories ----
# A term is a constant "C0", a declared variable "x0" or a new name "z0". The output of a judgment without one is None.

@dataclass(frozen=True)
class Ask:
    judgment: int
    term: str
    output: str | None = None
    absent: bool = False


@dataclass(frozen=True)
class Inside:
    """fresh NAME:T with ASSUMED in { BODY }, without a name or without an assumption"""
    name: str | None
    assumed: Ask | None
    body: tuple


@dataclass(frozen=True)
class Clause:
    """An inference, or a rewrite of a question about the subject to the result"""
    premises: tuple
    subject: str
    result: str | None


@dataclass
class Theory:
    constants: list
    outputs: list                               # of each judgment, whether it has an output
    strata: list                                # of each judgment
    inferences: list                            # of each judgment, a list of them
    rewrites: list = field(default_factory=list)  # Ask_i(subject) ~> Got(result), or ~> Yes() without a result
    members: list = field(default_factory=list)   # for a rewrite of a bag, what it asks about each member x


class Drawing:
    """A random theory."""

    def __init__(self, rng):
        self.rng, self.count = rng, 0
        constants = [f"C{i}" for i in range(rng.randint(2, 4))]
        strata = sorted(rng.choices(range(4), k=rng.randint(4, 7)))
        self.theory = Theory(constants, [rng.random() < 0.5 for _ in strata], strata, [[] for _ in strata])
        for judgment, stratum in enumerate(strata):
            for _ in range(rng.randint(1, 4)):
                self.theory.inferences[judgment].append(self.clause(stratum, self.theory.outputs[judgment]))
        for _ in range(rng.randint(1, 3)):
            self.theory.rewrites.append(self.clause(4, rng.random() < 0.6, plain=True))
        self.theory.members = [Ask(rng.randrange(len(strata)), "x", None, True)]

    def clause(self, stratum, has_output, plain=False):
        """A plain one, a rewrite, asks judgments and nothing else."""
        rng = self.rng
        subject = "x0" if rng.random() < 0.75 else rng.choice(self.theory.constants)
        known = [subject] if subject == "x0" else []
        self.count = len(known)
        premises = tuple(self.premise(stratum, known, plain) for _ in range(rng.choice((0, 1, 1, 2, 2, 3))))
        result = self.term(known) if has_output else None
        return Clause(premises, subject, result)

    def term(self, known):
        return self.rng.choice(known) if known and self.rng.random() < 0.8 else self.rng.choice(self.theory.constants)

    def below(self, stratum, strictly):
        return [j for j, s in enumerate(self.theory.strata) if s < stratum or s == stratum and not strictly]

    def premise(self, stratum, known, plain, inside=False):
        rng = self.rng
        lower = self.below(stratum, True)
        if lower and not plain and rng.random() < 0.3:
            return self.scope(stratum, known)
        absent = bool(lower) and rng.random() < 0.45
        judgment = rng.choice(lower if absent or inside else self.below(stratum, False))
        term = self.term(known)
        output = None
        if not absent and self.theory.outputs[judgment]:
            if not inside and rng.random() < 0.6:
                output = f"x{self.count}"
                self.count += 1
                known.append(output)
            else:
                output = self.term([x for x in known if not x.startswith("z")])
        return Ask(judgment, term, output, absent)

    def scope(self, stratum, known):
        """A new name, an assumption about a lower judgment, or both. No value is found inside."""
        rng = self.rng
        lower = self.below(stratum, True)
        name = f"z{sum(x.startswith('z') for x in known)}" if rng.random() < 0.6 else None
        seen = known + [name] * 2 if name else known
        assumed = None
        if not name or rng.random() < 0.6:
            judgment = rng.choice(lower)
            assumed = Ask(judgment, self.term(seen), self.term(known) if self.theory.outputs[judgment] else None)
        body = tuple(self.premise(stratum, list(seen), False, True) for _ in range(rng.randint(1, 2)))
        return Inside(name, assumed, body)


# ---- as a module ----

def term_text(term):
    return f"({term})" if term.startswith("C") else term


def premise_text(premise):
    if isinstance(premise, Ask):
        ports = [premise.term] + ([premise.output] if premise.output else [])
        return f"{'not ' if premise.absent else ''}p{premise.judgment}({', '.join(map(term_text, ports))})"
    name = f"fresh {premise.name}:T " if premise.name else ""
    assumed = f"with {premise_text(premise.assumed)} " if premise.assumed else ""
    return f"{name}{assumed}in {{ {', '.join(map(premise_text, premise.body))} }}"


def variables(premises):
    found = []
    for premise in premises:
        if isinstance(premise, Ask):
            found += [t for t in (premise.term, premise.output) if t and t.startswith("x")]
        else:
            found += variables(((premise.assumed,) if premise.assumed else ()) + premise.body)
    return found


def clause_text(name, clause, conclusion):
    names = sorted(set(variables(clause.premises)) | {t for t in (clause.subject, clause.result) if t and t.startswith("x")})
    declared = ", ".join(f"{x}:T" for x in names)
    premises = ", ".join(map(premise_text, clause.premises))
    return f"      {name} . {declared}{' | ' if premises else ' '}{premises} |- {conclusion};\n"


def module_text(theory):
    text = "Module Random {\n  Theory Drawn() {\n    Types { T; Q; }\n    Terms {\n"
    text += "".join(f'      {c} . |- "{c.lower()}" : T;\n' for c in theory.constants)
    text += "".join(f'      Ask{i} . x:T |- "ask{i}" x : Q;\n' for i in range(len(theory.rewrites)))
    text += "".join(f'      All{i} . xs:HashBag(T) |- "all{i}" xs : Q;\n' for i in range(len(theory.members)))
    text += '      Got . x:T |- "got" x : Q;\n      Yes . |- "yes" : Q;\n    }\n    Judgments {\n      step(Q) ~> (Q);\n'
    text += "".join(f"      p{j}(T){' -> (T)' if output else ''};\n" for j, output in enumerate(theory.outputs))
    text += "    }\n    Inferences {\n"
    for j, clauses in enumerate(theory.inferences):
        for i, clause in enumerate(clauses):
            ports = [clause.subject] + ([clause.result] if clause.result else [])
            text += clause_text(f"R{j}_{i}", clause, f"p{j}({', '.join(map(term_text, ports))})")
    text += "    }\n    Rewrites {\n"
    for i, clause in enumerate(theory.rewrites):
        result = f"(Got {term_text(clause.result)})" if clause.result else "(Yes)"
        text += clause_text(f"S{i}", clause, f"(Ask{i} {term_text(clause.subject)}) ~> {result}")
    for i, asked in enumerate(theory.members):
        text += f"      A{i} . xs:HashBag(T) | forAll(xs, x, {premise_text(asked)}) |- (All{i} xs) ~> (Yes);\n"
    return text + "    }\n  }\n}\n"


# ---- its least model ----

class Model:
    """The answers of every question (judgment, value, assumptions). A question of a stratum starts without answers and
    gets those that its inferences find with the answers so far, until no question gets more. What lower strata answer is
    known before."""

    def __init__(self, theory):
        self.theory, self.known = theory, {}

    def answers(self, question):
        if question not in self.known:
            stratum = self.theory.strata[question[0]]
            table = {question: self.assumed(question)}
            while True:
                before = sum(map(len, table.values())) + len(table)
                for asked in list(table):
                    judgment, value, facts = asked
                    for clause in self.theory.inferences[judgment]:
                        table[asked] |= self.results(clause, value, facts, stratum, table)
                if sum(map(len, table.values())) + len(table) == before:
                    break
            self.known.update(table)
        return self.known[question]

    def assumed(self, question):
        judgment, value, facts = question
        return {output for j, v, output in facts if (j, v) == (judgment, value)}

    def results(self, clause, value, facts=frozenset(), stratum=4, table=None):
        """The results at a value, {None} for a clause that only holds"""
        if clause.subject.startswith("C") and clause.subject != value:
            return set()
        start = {clause.subject: value}
        return {self.value(clause.result, found) for found in self.run(clause.premises, start, facts, stratum, table or {})}

    @staticmethod
    def value(term, found):
        return found.get(term, term)

    def run(self, premises, found, facts, stratum, table):
        if not premises:
            yield found
            return
        first, rest = premises[0], premises[1:]
        if isinstance(first, Ask):
            for more in self.ask(first, found, facts, stratum, table):
                yield from self.run(rest, more, facts, stratum, table)
            return
        inner = dict(found)
        if first.name:
            taken = {t for fact in facts for t in fact[1:]} | set(found.values())
            inner[first.name] = next(z for z in (f"new{i}" for i in range(len(taken) + 1)) if z not in taken)
        assumed = first.assumed
        if assumed:
            facts_inside = facts | {(assumed.judgment, self.value(assumed.term, inner), self.value(assumed.output, inner))}
        else:
            facts_inside = facts
        if any(True for _ in self.run(first.body, inner, facts_inside, stratum, table)):
            yield from self.run(rest, found, facts, stratum, table)

    def ask(self, asked, found, facts, stratum, table):
        question = (asked.judgment, self.value(asked.term, found), facts)
        if self.theory.strata[asked.judgment] < stratum:
            answers = self.answers(question)
        else:
            answers = table.setdefault(question, self.assumed(question))
        if asked.absent:
            if not answers:
                yield found
            return
        for answer in list(answers):
            if asked.output is None or self.value(asked.output, found) == answer:
                yield found
            elif asked.output.startswith("x") and asked.output not in found:
                yield {**found, asked.output: answer}


def questions(theory, rng):
    """Each question with its answers. None is the answer of a judgment without an output."""
    model = Model(theory)
    for j in range(len(theory.strata)):
        for c in theory.constants:
            yield f'(query p{j} ("{c}"))', {None if a is None else f'("{a}")' for a in model.answers((j, c, frozenset()))}
    for i, clause in enumerate(theory.rewrites):
        for c in theory.constants:
            yield f'(query step ("Ask{i}" ("{c}")))', {
                '("Yes")' if r is None else f'("Got" ("{r}"))' for r in model.results(clause, c)}
    for i, asked in enumerate(theory.members):
        for _ in range(3):
            members = rng.choices(theory.constants, k=rng.randint(0, 3))
            free = all(not model.answers((asked.judgment, c, frozenset())) for c in members)
            text = "".join(f' ("{c}")' for c in members)
            yield f'(query step ("All{i}"{text}))', {'("Yes")'} if free else set()


# ---- the engine ----

def run(command, **options):
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, **options)


def compiled(binary, theories, work):
    """The programs of the theories, each in a file beside its module"""
    lines = [f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_inference.metta"))})', "!(import! &self (library fs))"]
    for i, theory in enumerate(theories):
        module, program = work / f"random-{i}.module", work / f"random-{i}.tcalc"
        module.write_text(module_text(theory))
        lines.append(f'''!(case (gslt:compile-inferences {json.dumps(str(module))} "Drawn" LNil)
  (((Compiled $rules $frames $text) (let $_ (fs:write {json.dumps(str(program))} $text) (println! (made {i}))))
   ($other (println! ({i} $other)))))''')
    driver = work / "random.metta"
    driver.write_text("\n".join(lines) + "\n")
    result = run([binary, "--no-results", driver])
    said = [line for line in result.stdout.splitlines() if line not in ("", "true", "()")]
    assert result.returncode == 0 and said == [f"(made {i})" for i in range(len(theories))], (
        work, [line[:300] for line in said if not line.startswith("(made ")][:3], result.stderr[-400:])


def asked(binary, program, texts):
    """The verdict and the answers of each question"""
    result = run([binary, "--lang", "tcalc", "/dev/stdin"], input=program + "(budget 4000000)\n" + "\n".join(texts) + "\n")
    assert result.returncode == 0, (result.returncode, result.stderr[-400:])
    replies, answers = [], set()
    for line in result.stdout.splitlines():
        answer = re.match(r"\(answer \w+ (?:arguments|\(arguments (.*)\)) \(evidence \d+\)\)$", line)
        told = re.match(r"\(queried \w+ (\w+)\)$", line)
        if answer:
            answers.add(answer[1])
        elif told:
            replies.append((told[1], answers))
            answers = set()
    return replies


def check_random(binary, work, count, seed, lie):
    rng = random.Random(seed)
    theories = [Drawing(rng).theory for _ in range(count)]
    compiled(binary, theories, work)
    absent = found = 0
    for i, theory in enumerate(theories):
        expected = list(questions(theory, rng))
        if lie and i == count - 1:
            text, answers = expected[-1]
            expected[-1] = text, {'("Yes")'} - answers
        replies = asked(binary, (work / f"random-{i}.tcalc").read_text(), [text for text, _ in expected])
        assert len(replies) == len(expected), (i, len(replies), len(expected))
        for (text, answers), (verdict, given) in zip(expected, replies):
            assert (verdict, given) == ("answered" if answers else "refused", answers), (
                f"{work}/random-{i}.module", text, "expected", sorted(map(str, answers)), "but", verdict, sorted(map(str, given)))
            absent += not answers
            found += bool(answers)
    print(f"{count} random theories: {found} questions answered and {absent} refused as in the least model.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--count", type=int, default=60, help="random theories")
    parser.add_argument("--seed", type=int, default=20261226)
    parser.add_argument("--lie", action="store_true", help="expect one wrong answer, so that the check has to fail")
    options = parser.parse_args()
    binary, work = options.cetta.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    written = run([binary, "--no-results", HERE / "absent_judgments.metta"])
    (work / "absent_judgments.out").write_text(written.stdout)
    wanted = (HERE / "absent_judgments.expected").read_text()
    assert written.returncode == 0 and written.stdout == wanted, (
        [pair for pair in zip(written.stdout.splitlines(), wanted.splitlines()) if pair[0] != pair[1]][:3],
        len(written.stdout), len(wanted), written.stderr[-400:])
    print(f"absent_judgments.metta: {len(wanted.splitlines())} lines as expected.")
    check_random(binary, work, options.count, options.seed, options.lie)


if __name__ == "__main__":
    main()
