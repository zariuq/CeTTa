#!/usr/bin/env python3
"""A session has every term that it still needs, and takes no term for another one.

A session drops terms between two operations, and new terms get their numbers. With CETTA_TCALC_SESSION_ROOM=0 it does
that before each operation. Each part here has something that a later operation needs or could find by a number: new constructors and what the program uses as sorts, the entries of tables with their sorts and
their written forms, lines and labels, the atoms of the store, names of bound variables, and what a derivation has left
that was only read. Between the operations stands another one that makes many terms. So a term that was dropped too early
is another one by then, and the right answer and the wrong one beside it change.

Where something of one question could be found by the next one, the second question is asked again and again, each time
with one more term before its own. One of these times its term has the number that the term of the first one had.

With --memory there are many questions that make many terms, or large numbers, and nothing of them is needed later. Four
times as many of them take less than twice the memory.

usage: check_session_terms.py RUNNER [--memory]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled."""
from pathlib import Path
import os
import random
import re
import resource
import subprocess
import sys
import tempfile

from check_computed_numbers import PAGE, written as digits
from check_sessions import APART, LOGIC, SEARCHED, TYPED, TYPES

OTHERS = 150     # so many new terms and more, between two operations
FAR = 40         # so many terms stand before the one in question
DROPPING = {"CETTA_TCALC_SESSION_ROOM": "0", "CETTA_TCALC_POOL_STATS": "1"}


class Session:
    """The commands of one session, each with the answer that it has to give."""

    def __init__(self, program):
        self.program, self.commands, self.expected, self.others = program, [], [], 0
        self.binders = self.first = 1    # the next number in this table, and the first that stands for a term

    def one(self):
        """An operation that makes a few terms, which stay."""
        self.others += 1
        self.commands.append(f'(terms others {self.others} (app "@tuple" "other {self.others}"))')
        self.expected.append(f"(terms others {self.others + 1})")

    def many(self):
        first, self.others = self.others + 1, self.others + OTHERS
        entries = " ".join(f'(app "@tuple" "other {number}")' for number in range(first, self.others + 1))
        self.commands.append(f"(terms others {first} {entries})")
        self.expected.append(f"(terms others {self.others + 1})")

    def __call__(self, command, answer):
        """ANSWER is all of it, or the beginning where it ends with three points."""
        self.many()
        self.next(command, answer)

    def next(self, command, answer):
        self.commands.append(command)
        self.expected.append(answer)

    def after(self, count):
        """COUNT new terms, which stay. Each is the binder around the one before it."""
        if self.binders == self.first:
            self.next(f"(terms binders {self.binders} (bound 0))", f"(terms binders {self.binders + 1})")
            self.binders += 1
        self.next(f"(terms binders {self.binders} {' '.join(f'(lam {self.binders - 1 + i})' for i in range(count))})",
                  f"(terms binders {self.binders + count})")
        self.binders += count

    def without(self):
        """Nobody needs these terms any more."""
        self.next(f"(release binders {' '.join(map(str, range(self.first, self.binders)))})", "(released binders)")
        self.first = self.binders

    def check(self, runner, what, shortcuts="fast", settings=DROPPING):
        with tempfile.TemporaryDirectory() as folder:
            program, commands = Path(folder) / "program.tcalc", Path(folder) / "commands"
            program.write_text(self.program)
            commands.write_text("\n".join(self.commands))
            done = subprocess.run([runner, program, commands], capture_output=True, text=True, timeout=600,
                                  env={**os.environ, "CETTA_CHECK": f"tcalc.shortcuts={shortcuts}", **settings})
        dropped = re.fullmatch(r"\(TransformPool .* collections=(\d+)\)\n", done.stderr) if settings else not done.stderr
        assert dropped, (what, done.stderr[-2000:])
        assert not settings or int(dropped[1]) >= len(self.commands), (what, "terms were not dropped", dropped[0])
        said = done.stdout
        for command, answer in zip(self.commands, self.expected):
            whole = not answer.endswith("...")
            answer = answer.removesuffix("...")
            line = said[:len(answer) + 1] if whole else said[:len(answer)]
            assert line == answer + "\n" * whole, (what, shortcuts, command[:300], said[:600], answer)
            said = said[len(line):] if whole else said[len(line):].partition("\n")[2]
        assert not said, (what, said[:600])
        return len(self.commands)


def constructors():
    """A new constructor keeps its name and its type."""
    s = Session(LOGIC)
    s('(extend (telescope "new" (Pi ("T") (x. (result ("P"))))) ((ok ("p" ("new" ("p" ("a")))))))', '(extended "new")')
    s('(terms t 1 (construct "a") (construct "p" 1) (construct "new" 2))', "(terms t 4)")
    s('(terms u 1 (construct "a") (construct "new" 1))', 'error: 1:28: part 1 has the sort "P", expected "T"')
    s('(extend (result-sort "new" ("P")) ())', "error: 1:22: this constructor has a declaration")
    s('(line (said "new" 1))', '(line (said "new" 1) (sequent (context) (ok ("p" ("new" ("p" ("a")))))))')
    s('(ask q (ok ("q" ("new" ("p" ("a"))))))', "(asked answered (terms q 1))")
    s('(ask q (ok ("q" ("new" ("a")))))', "error: 1:8: the judgment is not formed")
    return s


def sorts():
    """What the program uses as sorts is found once. A term that gets the number of one of them is none."""
    s = Session(TYPES)
    s('(extend (telescope "e" (Pi ("Term") (n. (result ("At" n))))) ())', '(extended "e")')
    for number in range(OTHERS):
        s.one()
        s.commands.append(f'(extend (result-sort "h" ("app" ("a") ("app" ("a") ("e" ("a"))))) ())')
        s.expected.append('error: 1:26: ("app" ("a") ("app" ("a") ("e" ("a")))) is no sort of this program')
    s('(extend (result-sort "h" ("At" ("f"))) ())', '(extended "h")')
    s('(extend (result-sort "g" ("At" ("a"))) ())', '(extended "g")')
    s('(terms t 1 (construct "g") (construct "of" 1))', "(terms t 3)")
    return s


LEVELS = """(native-binder lam)
(result-sort "Term" "Sort") (result-sort "a" ("Term")) (result-sort "b" ("Term"))
(telescope "s" (Pi ("Term") (n. (result ("Term")))))
(telescope "Level" (Pi ("Term") (n. (result "Sort"))))
(telescope "At" (Pi ("Term") (n. (result ("Level" n)))))
(telescope "of" (Pi ("Term") (n. (result ("At" ("s" n))))))
(result-sort "one" ("At" ("s" ("a"))))
(object-signature)
(mode ok (in 0) (out) (sorts ("Term")))
(infer Ok (($x ("Term"))) --- (ok $x))
"""


def levels():
    """The sort of a sort is one that nobody has written: At(s(a)) is of the sort Level(s(a))."""
    s = Session(LEVELS)
    s.next('(extend (result-sort "two" ("At" ("s" ("a")))) ())', '(extended "two")')
    term = '("b")'
    for _ in range(FAR):
        term = f'("s" {term})'
        s.next(f'(extend (result-sort "h" {term}) ())', 'error: 1:26: ("s" ...')
    s('(extend (result-sort "h" ("At" ("s" ("b")))) ())', 'error: 1:26: ("At" ("s" ("b"))) is no sort of this program')
    s('(extend (result-sort "h" ("Level" ("s" ("a")))) ())', '(extended "h")')
    return s


FAMILY = """(native-binder lam)
(result-sort "Term" "Sort") (result-sort "a" ("Term")) (result-sort "b" ("Term"))
(telescope "At" (Pi ("Term") (n. (result "Sort"))))
(telescope "of" (Pi ("Term") (n. (result ("At" n)))))
(telescope "in" (Pi (Arrow ("Term") "Sort") (F. (Pi ("Term") (n. (Pi (@apply F n) (x. (result ("Term")))))))))
(telescope "s" (Pi ("Term") (n. (result ("Term")))))
(result-sort "one" ("At" ("a")))
(object-signature)
(mode both (in 0 1) (out) (sorts ("Term") ("Term")))
(infer Both (($x ("Term")) ($y ("Term"))) --- (both $x $y))
"""


def computed():
    """The sort of a part is a family at a term, F(n), and At(n) is what this computes to."""
    s = Session(FAMILY)
    said = '(ask q (both {} ("in" (lam ("At" ^0)) ("{}") ("of" ("{}")))))'
    for number in range(1, FAR):
        s.next(said.format(nested("s", '("a")', FAR // 2), "a", "a"), "(asked answered (terms q 1))")
        s.after(number)
        s.next(said.format('("a")', "b", "a"), "error: 1:8: the judgment is not formed")
        s.next(said.format('("a")', "b", "b"), "(asked answered (terms q 1))")
    return s


def entries():
    """An entry keeps its sort, which nothing else has, and its written form beside its value."""
    s = Session(TYPED)
    s('(terms t 1 (app "@tuple" "i") (app "@tuple" "o") (construct "c") (construct "Lam" (lam 1 (bound 0 1))))', "(terms t 5)")
    s('(terms t 5 (construct "Ap" 4 3))', "(terms t 6)")
    s('(terms t 6 (construct "Ap" 4 2))', 'error: 1:12: part 1 has the sort ("Fun" ("i") ("i")), expected ("Fun" ("Sort") _)')
    s('(terms t 6 (construct "Eq" 1))', "(terms t 7)")
    s('(terms t 7 (construct "Ap" 6 5))', "(terms t 8)")
    s('(terms t 8 (construct "Ap" 6 4))', "error: 1:12: part 1 has the sort (\"Fun\" (\"i\") (\"Fun\" (\"i\") (\"o\"))), expected (\"Fun\" (\"Fun\" (\"i\") (\"i\")) _)")
    s('(release t 5 6)', "(released t)")
    s('(terms t 8 (construct "Ap" 7 3))', "(terms t 9)")
    s('(terms t 9 (construct "Ap" 6 3))', "error: 1:28: this entry was released")
    return s


def values(first, second):
    """A set in one order only, so that nothing else has its value or its written form."""
    s = Session(APART)
    s(f'(terms t 1 (app "@tuple" "go") (app "@tuple" "wait") (app "@tuple" "set" {first} {second}))', "(terms t 4)")
    s('(ask q (apart (of t 3) ("set" ("go") ("wait"))))', "(asked refused (terms q 1))")
    s('(ask q (apart (of t 3) ("set" ("go") ("go"))))', "(asked answered (terms q 1))")
    s("(given one (apart (of t 3) (of t 1)))", "(given one)")
    s("(line one)", '(line one (sequent (context) (apart ("set" ("go") ("wait")) ("go"))))')
    return s


def written():
    """A set as it is written, and as a value."""
    s = Session(APART)
    s('(terms t 1 (app "@tuple" "go") (app "@tuple" "wait") (app "@tuple" "set" 2 1) (app "@tuple" "set" 1 2))', "(terms t 5)")
    s("(given one (apart (of t 3) (of t 1)))", "(given one)")
    s("(line one)", '(line one (sequent (context) (apart ("set" ("go") ("wait")) ("go"))))')
    for number in (3, 4):
        s(f"(proof (apart (of t {number}) (of t 1)) (derivation (inference (sequent 0 (arguments (of t 3) (of t 1)) (context)) (line one))))",
          "(proof checked)")
        s(f"(proof (apart (of t {number}) (of t 1)) (derivation (inference (sequent 0 (arguments (of t 4) (of t 1)) (context)) (line one))))",
          "(proof checked)")
        s(f"(proof (apart (of t {number}) (of t 2)) (derivation (inference (sequent 0 (arguments (of t 4) (of t 2)) (context)) (line one))))",
          "(proof invalid)")
        s(f"(ask q (apart (of t {number}) (of t 2)))", "(asked answered (terms q 1))")
    return s


STEPS = """(step one) (native-binder lam)
(result-sort x "T")
(result-sort "Abs" "T") (congruence "Abs" 0 (Arrow "T" "T") (body "T"))
(result-sort "Pair" "T") (congruence "Pair" 0 "T") (congruence "Pair" 1 "T")
(result-sort "Wrap" "T") (congruence "Wrap" 0 "T")
(result-sort "Box" "T") (congruence "Box" 0 "T")
(rewrite "Name" (at "T" ("Wrap" $p) ~> ("Pair" ("Abs" (z. z)) $p)))
(rewrite "Open" (at "T" ("Box" $p) ~> $p))
(result-sort "Give" "T")
(rewrite "Gives" (at "T" ("Give") ~> $y (when (relation "known" (sorts "T") $y))))
(mode goes (in $x) (out $y) (sorts "T" "T") (observe ~>))
(mode known (in) (out $x) (sorts "T"))
"""


def nested(name, term, depth, last=""):
    return f'("{name}" ' * depth + term + f"{last})" * depth


ONE = '("Abs" (lam ^0))'


def names():
    """The names in the answer to one question are not shown in a later one, whose step has the number that the first had. A
    value that comes from a line without names has none."""
    s = Session(STEPS)
    s('(terms t 1 (bound 0) (lam 1) (app "@tuple" "Abs" 2) (app "@tuple" "Pair" 3 3))', "(terms t 5)")
    s("(given one (known (of t 4)))", "(given one)")
    value = f'("Pair" {ONE} {ONE})'

    def asked(term, rule, shown, line=""):
        step = f'(prove "T" {term} ~> {value} (witness (rewrite "{rule}" (at) {value}{" (premises (judgment 1))" * bool(line)})))'
        s.after(1)
        s.next(f"(query goes {term})", f"(answer goes (arguments {shown}) (evidence {1 + bool(line)}))\n{line}"
               f"(evidence {1 + bool(line)} goes (parents{' 1' * bool(line)}) (proof {step}))\n(queried goes answered)")

    for _ in range(2):
        for _ in range(FAR):
            asked(f'("Wrap" {ONE})', "Name", f'("Pair" ("Abs" (z. z)) {ONE})')
        s.without()
        for _ in range(FAR):
            asked('("Give")', "Gives", value, "(evidence 1 one (parents))\n")
        s.without()
    return s


def reading():
    """What a derivation was read with is not left to the next one."""
    s = Session(STEPS)
    value = f'("Pair" {ONE} {ONE})'
    step = f'(prove "T" ("Wrap" {ONE}) ~> {value} (witness (rewrite "Name" (at) {value})))'
    derivation = f'(derivation (computed (sequent 0 (arguments ("Wrap" {ONE})) (arguments {value}) (context)) 0 {step}))'
    others = " ".join(f'"other {i}"' for i in range(OTHERS))
    for _ in range(2):
        s.next(f'(read-judgment {derivation} (instances scopes computations citations occurrences (selections "Wrap" {others})))',
               f'(judgment-proof checked (goes (arguments ("Wrap" {ONE})) (arguments {value})))\n(instances)\n(premises)\n(computations...')
        s.next(f'(proof (goes ("Wrap" {ONE}) {value}) {derivation})', "(proof checked)")
    return s


ATOMS = """(step one) (native-binder lam)
(seen (go) (@apply (z. (pair z (y. y))) (a. (b. a))))
(mode known (in) (out $x))
(infer known (read (seen go $x)) --- (known $x))
"""


def atoms():
    """An atom of the store is computed when it is read first."""
    s = Session(ATOMS)
    for _ in range(2):
        s("(query known)", "(answer known (arguments (pair (lam (lam ^1)) (lam ^0))) (evidence 1))\n(evidence 1 known (parents))\n(queried known answered)")
    return s


def shown(seed):
    """An atom is shown without names if it stands in the store in another form than in the text, a set in another order. It
    never has the names of another atom that a line has."""
    draw = random.Random(seed)
    functions = [f"f{number}" for number in range(draw.randint(1, 6))]
    sets = [" ".join(draw.sample(["go", "wait", "rest"], draw.randint(1, 3))) for _ in functions]
    s = Session('(step one) (native-binder lam)\n(collection "set" set (rest (HashSet T)) (sort T))\n' +
                "".join(f'(seen (go) (y. ({f} y)) ("set" {of}))\n' for f, of in zip(functions, sets)) + """
(mode known (in) (out $x))
(infer known (read (seen go $x $s)) --- (known $x))
(mode has (in $x) (out))
(infer has --- (has none))
""")
    answers = "\n".join([*(f"(answer known (arguments (lam ({f} ^0))) (evidence {number}))" for number, f in enumerate(functions, 1)),
                         *(f"(evidence {number} known (parents))" for number in range(1, len(functions) + 1)), "(queried known answered)"])
    s.next("(query known)", answers)
    for label in ("one", "two"):
        s.next(f"(given {label} (has (seen go (q. ({draw.choice(functions)} q)) {draw.choice(['go', 'wait', 'rest'])})))", f"(given {label})")
        s.next("(query known)", answers)
    return s


def functions():
    """What a function in one question was read as is not taken for the one in the next question."""
    s = Session(SEARCHED)
    for _ in range(FAR):
        for ask, answered, refused in (("(ask q (ok {}))", "(asked answered (terms q 1))", "(asked refused (terms q 1))"),
                                       ("(query ok {})", "(answer ok arguments (evidence 3))\n(evidence 1 REFL (parents))\n"
                                        "(evidence 2 ALL (parents 1))\n(evidence 3 IMP (parents 2))\n(queried ok answered)", "(queried ok refused)")):
            s.next(ask.format(f'("imp" ("p" {nested("s", '("a")', FAR // 2)}) ("all" (x. ("same" ("P") x x))))'), answered)
            s.after(1)
            s.next(ask.format('("imp" ("p" ("a")) ("all" (x. ("same" ("P") x ("a")))))'), refused)
    return s


def questions():
    """After a question that no inference answers comes one whose input has the number of the first, and one that is not formed."""
    s = Session(SEARCHED)
    s('(extend (telescope "none" (Pi ("P") (x. (result ("T"))))) ())', '(extended "none")')
    far = f'("none" {nested("s", '("a")', FAR // 2)})'
    for number in range(1, FAR):
        s.next(f"(query ok {far})", "(queried ok refused)")
        s.after(number)
        s.next('(query ok ("p" ("a")))', "(answer ok arguments (evidence 1))\n(evidence 1 P (parents))\n(queried ok answered)")
        s.next(f"(ask q (ok {far}))", "(asked refused (terms q 1))")
        s.next('(ask q (ok ("p" ("s" ("a")))))', "(asked answered (terms q 1))")
        s.next('(ask q (ok ("p" ("p" ("a")))))', "error: 1:8: the judgment is not formed")
    return s


def derivations():
    """After a question that no inference answers comes one whose input has the number of the first. All derivations are asked
    for, so that the queue looks for the inferences."""
    s = Session("(mode one (in $x) (out))\n" + "".join(f'(infer {name} --- (one ("{name}" $x)))\n' for name in "abcdefgh"))
    for number in range(1, FAR):
        s.next(f'(derive (one ("none" {nested("s", "(z)", FAR // 4)})))', "(queried one refused)")
        s.after(number)
        s.next('(derive (one ("c" (z))))', """(answer one arguments (evidence 1))
(derivation (inference (sequent 0 (arguments ("c" z)) arguments (context)) 2 (fresh 0 0) (parents) (reads) (members)))
(evidence 1 c (parents))
(queried one answered)""")
    return s


def lines(count):
    """A line that was taken back has left no label for another line in its place, also where its label has the number of
    the first one's."""
    s = Session(LOGIC)
    s.next('(extend (telescope "new" (Pi ("T") (x. (result ("P"))))) ((ok ("p" ("new" ("p" ("a"))))) (ok ("p" ("p" ("a"))))))',
           "error: 1:90: the judgment is not formed")
    s.after(count)
    s.next('(given one (ok ("q" ("s" ("a")))))', "(given one)")
    s.next('(line (said "new" 1))', '(line (said "new" 1) none)')
    s('(line one)', '(line one (sequent (context) (ok ("q" ("s" ("a"))))))')
    s('(ask q (ok ("q" ("s" ("a")))))', "(asked answered (terms q 1))")
    return s


GROWS = """(mode grows (in $n $x) (out))
(infer End --- (grows (z) $x))
(infer Both (grows $n (left $x)) (grows $n (right $x)) --- (grows (s $n) $x))
"""


def many_questions(count):
    """Each has 255 premises about terms of its own."""
    s = Session(GROWS)
    for number in range(count):
        s.next(f"(ask q (grows (s (s (s (s (s (s (s (z)))))))) {number}))", "(asked answered (terms q 1))")
    return s


LARGE = f"""(budget 1000000000)
{PAGE}
(mode more (in 0) (out) (sorts "Digits"))
(infer More (power {digits(3)} {digits(630000)} $x0) {" ".join(f"(sum $x{n} $n $x{n + 1})" for n in range(50))} --- (more $n))
"""


def many_numbers(count):
    """Each has fifty numbers of its own, and each of them has a million binary digits."""
    s = Session(LARGE)
    for number in range(1, count + 1): s.next(f"(ask q (more {digits(number)}))", "(asked answered (terms q 1))")
    return s


def memory(runner, asked, count):
    """The most that a session with so many of these questions has taken, in kilobytes, or one that has run before."""
    asked(count).check(runner, f"{asked.__name__} {count}", settings={})
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss


def main():
    runner = sys.argv[1]
    parts = {what.__name__: [what()] for what in (constructors, sorts, levels, computed, entries, written, atoms, names, reading,
                                                  functions, questions, derivations)}
    parts["values"] = [values(1, 2), values(2, 1)]
    parts["lines"] = [lines(count) for count in range(1, FAR)]
    parts["shown"] = [shown(seed) for seed in range(FAR)]
    count = {what: sum(s.check(runner, what, shortcuts) for s in sessions for shortcuts in ("fast", "reference"))
             for what, sessions in parts.items()}
    print("PASS: what a session needs later: " + ", ".join(f"{n} operations about {what}" for what, n in count.items()))
    if "--memory" in sys.argv[2:]:
        for asked, few in ((many_questions, 1000), (many_numbers, 15)):
            before, after = memory(runner, asked, few), memory(runner, asked, 4 * few)
            assert after < 2 * before, ("the memory of a session grows with the number of its questions", asked.__name__, before, after)
        print("PASS: four times as many questions take less than twice the memory of a session, also those about large numbers")


if __name__ == "__main__":
    main()
