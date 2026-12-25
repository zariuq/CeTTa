#!/usr/bin/env python3
"""Random commands on one store, against a model that tries every selection.

usage: check_commands.py CETTA [CORE]

The model reads the same program and keeps the atoms in a list. A command
publishes when the selections that it can fire, each take an occurrence of its
own, have one result, has no verdict when they have several, and is refused
when there are none. A question has one proof for each selection, and one that
returns nothing ends with the first. A derivation cites an atom that it reads
by its number: the program's atoms are numbered as they are written, then those
that commands make in their order, and no number is given twice."""

from itertools import product
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from guest_derivations import forms

PROGRAM = """
(mode facts (in) (out $x))
(mode notes (in) (out $x))
(mode both (in $x) (out $y))
(mode bare (in $x))
(infer facts (read (fact $x)) --- (facts $x))
(infer notes (read (note $x)) --- (notes $x))
(infer both (read (fact $x)) (read (fact $y)) (read (note $y)) --- (both $x $y))
(infer bare (read (note $x)) (absent (facts $x)) --- (bare $x))
(admit adds (read (add $x)) --- (fact $x))
(admit marks (read (mark $x)) --- (note $x) (note $x))
(admit drops (read (drop $x)) (take (fact $x)) --- (note $x))
(admit clears (read (clear $x)) (take (note $x)) ---)
(admit keeps (read (keep $x)) (take (fact $x)) --- (fact $x))
(admit turns (read (turn $x $y)) (take (fact $x)) (take (note $y)) --- (fact $y) (note $x))
(admit joins (read (join $x)) (take (fact $x)) (take (fact $y)) --- (fact (pair $x $y)))
(admit twins (read (twins)) (take (note $x)) (take (note $x)) --- (fact $x))
(admit parts (read (part $x)) (take (fact (pair $x $y))) (read (note $y)) --- (fact $x) (fact $y))
(admit wants (read (want $x $y)) (take (fact $x)) (read (fact $y)) (read (note $y)) --- (fact $y))
(admit firsts (read (first $x)) (absent (facts $x)) --- (fact $x))
"""
VALUES = ["a", "b", "c", "(pair a b)", "(pair c c)", "1"]
COMMANDS = ["(fire add {0})", "(fire add {0})", "(fire mark {0})", "(fire drop {0})", "(fire clear {0})", "(fire keep {0})",
            "(fire turn {0} {1})", "(fire join {0})", "(fire twins)", "(fire part {0})", "(fire want {0} {1})", "(fire first {0})",
            "(query facts)", "(query notes)", "(query both {0})", "(query bare {0})",
            "(derive facts)", "(derive both {0})", "(derive bare {0})"]


def written(term):
    return term if isinstance(term, str) else "(" + " ".join(map(written, term)) + ")"


def match(pattern, term, known):
    if isinstance(pattern, str):
        if not pattern.startswith("$"):
            return known if pattern == term else None
        return known | {pattern: term} if known.get(pattern, term) == term else None
    if isinstance(term, str) or len(pattern) != len(term):
        return None
    for p, t in zip(pattern, term):
        known = match(p, t, known)
        if known is None:
            return None
    return known


def filled(pattern, known):
    return known[pattern] if isinstance(pattern, str) and pattern in known else \
        pattern if isinstance(pattern, str) else tuple(filled(p, known) for p in pattern)


class Store:
    def __init__(self, atoms, is_set):
        self.is_set, self.atoms, self.numbers, self.last = is_set, [], [], 0
        self.rules = {}
        self.ports = {}
        for form in forms(PROGRAM):
            if form[0] == "mode":
                self.ports[form[1]] = len(form[2]) - 1, len(form) > 3
            else:
                line = form.index("---")
                self.rules[form[1]] = (form[0], form[2:line], form[line + 1:])
        self.put(atoms, as_written=True)

    def put(self, atoms, as_written=False):
        """a set does not make what it has, but each atom of the program has a number"""
        for atom in atoms:
            new = not self.is_set or atom not in self.atoms
            self.last += new or as_written
            if new:
                self.atoms.append(atom)
                self.numbers.append(self.last)

    def solutions(self, premises, known, used=()):
        """what the unknowns are and which places are read or taken, for each selection"""
        if not premises:
            yield known, used
            return
        (kind, pattern), rest = premises[0], premises[1:]
        if kind == "absent":
            if not any(self.proofs(filled(pattern, known))):
                yield from self.solutions(rest, known, used)
            return
        for place, atom in enumerate(self.atoms):
            if kind == "take" and ("take", place) in used:
                continue
            found = match(pattern, atom, known)
            if found is not None:
                yield from self.solutions(rest, found, used + ((kind, place),))

    def proofs(self, question):
        """the conclusion of each proof of a question, which gives the first arguments, and the atoms it reads"""
        for kind, premises, conclusion in self.rules.values():
            if kind == "infer" and conclusion[0][0] == question[0]:
                known = match(conclusion[0][:len(question)], question, {})
                if known is not None:
                    for found, used in self.solutions(premises, known):
                        yield filled(conclusion[0], found), [self.numbers[place] for _, place in used]

    def ask(self, question):
        """derive writes every proof with its answer, and what it reads, and query one for each answer: each is one step"""
        derived, name, (inputs, returns) = question[0] == "derive", question[1], self.ports[question[1]]
        found = list(self.proofs((name,) + question[2:2 + inputs]))
        if not returns and not derived:
            found = found[:1]
        answers = [written(f[1 + inputs:]) for f, _ in found]
        answers = answers if derived else set(answers)
        return ("answered" if found else "refused", len(answers), sorted(answers), [],
                sorted(read for _, read in found) if derived else [])

    def fire(self, command):
        for kind, premises, made in self.rules.values():
            known = kind == "admit" and match(premises[0][1], command[1:], {})
            if known is False or known is None:
                continue
            effects = {}
            for found, used in self.solutions(premises[1:], known):
                effects.setdefault(tuple(filled(m, found) for m in made), used)
            if len(effects) != 1:
                return ("undecided" if effects else "refused", None, [], [], [])
            [(atoms, used)] = effects.items()
            kept = [place for place in range(len(self.atoms)) if ("take", place) not in used]
            self.atoms, self.numbers = [self.atoms[place] for place in kept], [self.numbers[place] for place in kept]
            self.put(atoms)
            return ("published", None, [], sorted(map(written, atoms)), [])
        raise AssertionError(command)


def said(text):
    """for each command and question the verdict, the number of steps, the answers and the atoms published, and what
    its derivations read"""
    out, steps, answers, atoms, reads = [], 0, [], [], []
    for form in forms(text):
        if form[0] == "evidence":
            steps += 1
        elif form[0] == "answer":
            answers.append(written(form[2][1:]) if isinstance(form[2], tuple) else "()")
        elif form[0] == "published":
            atoms.append(written(form[1]))
        elif form[0] == "derivation":
            reads += [[int(number) for number in part[1:]] for part in form[-1] if part[0] == "reads"]
        elif form[0] in ("queried", "fired"):
            asked = form[0] == "queried"
            out.append((form[2], steps if asked else None, sorted(answers) if asked else [], sorted(atoms), sorted(reads)))
            steps, answers, atoms, reads = 0, [], [], []
        else:
            raise AssertionError(form)
    return out


def cited(runners, folder):
    """A derivation that is read cites an atom by its place among those of the program, over a set by each place."""
    path = Path(folder) / "cited.tcalc"
    for store, number, runner in product(("set", "multiset"), range(1, 6), runners):
        path.write_text(f"(store {store})\n(mode facts (in) (out $x))\n(infer facts (read (fact $x)) --- (facts $x))\n"
                        "(fact a)\n(note c)\n(fact b)\n(fact a)\n(read-judgment (derivation (inference (sequent 0 arguments "
                        f"(arguments a) (context)) 0 (fresh 0 0) (parents) (reads {number}) (members))))\n")
        done = subprocess.run([*runner, str(path)], capture_output=True, text=True, timeout=600)
        expected = "(judgment-proof checked (facts arguments (arguments a)))\n" if number in (1, 4) else "(judgment-proof invalid)\n"
        assert done.stdout == expected, (runner, store, number, done.stdout, done.stderr)


def main():
    runners = [[sys.argv[1], "--lang", "tcalc"], [sys.argv[1], "--lang", "tcalc", "--space-engine", "native"],
               *([core] for core in sys.argv[2:])]
    verdicts, reads = {}, 0
    with tempfile.TemporaryDirectory() as folder:
        cited(runners, folder)
        for trial, is_set in product(range(12), (False, True)):
            rng = random.Random(trial)
            atoms = [f"({rng.choice(['fact', 'note'])} {rng.choice(VALUES)})" for _ in range(rng.randrange(8))]
            commands = [rng.choice(COMMANDS).format(rng.choice(VALUES), rng.choice(VALUES)) for _ in range(40)]
            path = Path(folder) / "commands.tcalc"
            path.write_text("\n".join(["(store set)" if is_set else "", *atoms, PROGRAM, *commands, ""]))
            store = Store([form for atom in atoms for form in forms(atom)], is_set)
            due = [store.fire(c) if c[0] == "fire" else store.ask(c) for text in commands for c in forms(text)]
            for runner in runners:
                done = subprocess.run([*runner, str(path)], capture_output=True, text=True, timeout=600)
                assert done.returncode == 0, (runner, done.stderr)
                heard = said(done.stdout)
                for number, (command, expected, given) in enumerate(zip(commands, due, heard, strict=True)):
                    assert expected == given, f"{runner} trial {trial}, set {is_set}, command {number} {command}: " \
                        f"{given} instead of {expected}\n{path.read_text()}"
                    reads += len(given[-1])
            for command, (verdict, *_) in zip(commands, due):
                verdicts[command.split()[0][1:], verdict] = verdicts.get((command.split()[0][1:], verdict), 0) + 1
    assert min(verdicts.get(("fire", v), 0) for v in ("published", "refused", "undecided")) > 20, verdicts
    assert reads > 500, reads
    print(f"PASS: {sum(verdicts.values())} random commands and questions on one store as the model says, "
          f"with the atoms that {reads} derivations read")


main()
