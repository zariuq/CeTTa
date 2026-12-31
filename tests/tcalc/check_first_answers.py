#!/usr/bin/env python3
"""A judgment can ask for one answer, the first in the order of its inferences.

`(first)` at the end of a mode says so. Such a question has an answer that the
same question has without the word, and it is refused only if that one is. A
search that looks for something else than this answer can miss what another
inference would have given, and such a miss is undecided. A judgment that
returns nothing has no other answer, so nothing can be missed there.

With `(budget N (again M))` an undecided question is searched once more, for
every answer. The verdict is then that of the page without the word.
"""

import argparse
import random
import re

from check_derivation_contexts import run


def ask(binary, program):
    """What is said to each question of the program: its verdict and its answers."""
    said, answers = [], []
    for line in run(binary, program).splitlines():
        if answer := re.match(r"\(answer \w+ (.*) \((?:evidence|root) \d+\)\)$", line):
            answers.append(re.sub(r"^\(arguments (.*)\)$", r"\1", answer[1]))
        elif verdict := re.match(r"\((?:queried|derived) \w+ (\w+)\)$", line):
            said.append((verdict[1], answers))
            answers = []
        assert "error" not in line, line
    return said


def one(binary, program, question, again=0):
    said = ask(binary, f"(budget 100000 (again {again}))\n{program}\n{question}\n")
    assert len(said) == 1, said
    return said[0]


KIND = """(mode Kind (in $i) (out $o){first})
(mode Uses (in $i) (out $o))
{inferences}
(infer Uses (Kind $x $k) --- (Uses $x $k))"""
EMPTY = '(infer Empty --- (Kind ("nil") ("empty")))'
FULL = '(infer Full --- (Kind ("cons" $a $b) ("full")))'
OTHER = '(infer Other --- (Kind $x ("other")))'
LIST = '("cons" ("a") ("nil"))'


def check_order(binary):
    """The inferences are taken as they are written: a default can stand behind the others, and not before them."""
    def kinds(inferences, first):
        page = KIND.format(first=first, inferences="\n".join(inferences))
        return [one(binary, page, f"(query Kind {subject})") for subject in ('("nil")', LIST, '("a")')]

    assert kinds([EMPTY, FULL, OTHER], " (first)") == [
        ("answered", ['("empty")']), ("answered", ['("full")']), ("answered", ['("other")'])]
    assert kinds([OTHER, EMPTY, FULL], " (first)") == 3 * [("answered", ['("other")'])]
    assert [(verdict, sorted(answers)) for verdict, answers in kinds([EMPTY, FULL, OTHER], "")] == [
        ("answered", ['("empty")', '("other")']), ("answered", ['("full")', '("other")']), ("answered", ['("other")'])]


# Each page is asked twice: what a miss can have overlooked is there, and it is not. Everything has the first answer
# ("b"), and the question is about ("c"). Without `(first)` the verdicts are those of the third and the fourth column.
SIGNATURE = """(mode Gives (in $i) (out $o){first})
(mode Wants (in $i))
(mode Edge (in $i) (out $o))
(mode Loop (in $i))
(mode Never (in $i))
(mode With (in $i) (out $o){first})
(mode Assumes (in $i))
(family with With)
(infer Loop (Loop ("s" $x)) --- (Loop $x))
(infer Wants (Gives $x ("c")) --- (Wants $x))
"""
MISSES = [
    ("a later inference", '(infer One --- (Gives $x ("b")))\n(infer Two --- (Gives $x {}))', "Wants",
     ('("c")', "undecided", "answered"), None),
    ("no later inference", '(infer One --- (Gives $x ("b")))', "Wants", None, ("refused", "refused")),
    ("another inference that does not apply",
     '(infer One --- (Gives $x ("b")))\n(infer Two (Never $x) --- (Gives $x {}))\n(infer Never --- (Never ("else")))',
     "Wants", ('("c")', "undecided", "refused"), None),
    ("another answer of a premise",
     '(infer One --- (Edge $x ("b")))\n(infer Two --- (Edge $x {}))\n(infer Three (Edge $x $y) --- (Gives $x $y))',
     "Wants", ('("c")', "undecided", "answered"), None),
    ("one answer of a premise", '(infer One --- (Edge $x ("b")))\n(infer Three (Edge $x $y) --- (Gives $x $y))',
     "Wants", None, ("refused", "refused")),
    ("a premise that took its first answer",
     """(mode Inner (in $i) (out $o){first})
(infer One --- (Inner $x ("b")))
(infer Two --- (Inner $x {}))
(infer Three (Inner $x $y) --- (Gives $x $y))""", "Wants", ('("c")', "undecided", "answered"), None),
    ("a second assumption",
     '(infer Assumes (with (with $x ("b")) (with (with $x {}) (With $x ("c")))) --- (Assumes $x))',
     "Assumes", ('("c")', None, "answered"), ("refused", "refused")),
]


def check_misses(binary):
    """What is looked for behind an answer that was enough is not refused, unless nothing else can come."""
    for title, page, judgment, missing, complete in MISSES:
        for first in (" (first)", ""):
            program = SIGNATURE.replace("{first}", first) + page.replace("{first}", first)
            if missing:
                value, with_first, without = missing
                said = one(binary, program.replace("{}", value), f'(query {judgment} ("a"))')[0]
                expected = with_first if first else without
                assert said == expected if expected else said in ("answered", "undecided"), (title, first, said)
                said = one(binary, program.replace("{}", value), f'(query {judgment} ("a"))', again=10000)[0]
                assert said == without, (title, first, said)
            if complete:
                for again in (0, 10000):
                    said = one(binary, program.replace("{}", '("b")'), f'(query {judgment} ("a"))', again)[0]
                    assert said == complete[not first], (title, first, again, said)
    # an inference about other terms could not have answered, however many of them there are
    others = "\n".join(f'(infer Other{i} --- (Gives ("k{i}" $x) ("c")))' for i in range(60))
    program = SIGNATURE.replace("{first}", " (first)") + f'(infer One --- (Gives $x ("b")))\n{others}'
    texts = "\n".join(f'(query Wants "t{i}")' for i in range(12))
    assert ask(binary, f"(budget 100000)\n{program}\n{texts}\n") == 12 * [("refused", [])]
    assert one(binary, program, '(query Wants ("k7" "t"))')[0] == "undecided"
    # the same question asked for another reason, after it has ended
    twice = SIGNATURE.replace("{first}", " (first)") + """(mode Both (in $i))
(infer One --- (Gives $x ("b")))
(infer Two --- (Gives $x ("c")))
(infer Both (Gives $x $y) (Wants $x) --- (Both $x))"""
    assert one(binary, twice, '(query Both ("a"))')[0] == "undecided"
    assert one(binary, twice, '(query Gives ("a") (out ("c")))')[0] == "undecided"
    assert one(binary, twice, '(query Gives ("a") (out ("b")))') == ("answered", ['("b")'])


def check_absence(binary):
    """A question that missed something does not show that there is nothing."""
    page = SIGNATURE.replace("{first}", " (first)") + """(infer One --- (Gives $x ("b")))
(infer Two --- (Gives ("a") ("c")))
(mode Lacks (in $i))
(infer Lacks (absent (Wants $x)) --- (Lacks $x))"""
    assert one(binary, page, '(query Lacks ("a"))')[0] == "undecided"
    assert one(binary, page, '(query Lacks ("a"))', again=10000)[0] == "refused"
    assert one(binary, page, '(query Lacks ("d"))', again=10000)[0] == "answered"
    alone = page.replace('(infer Two --- (Gives ("a") ("c")))\n', "")
    assert one(binary, alone, '(query Lacks ("a"))')[0] == "answered"
    assert one(binary, alone.replace('("b")', '("c")'), '(query Lacks ("a"))')[0] == "refused"


CIRCLE = """(mode P (in $i){first})
(mode Q (in $i){first})
(mode R (in $i){first})
(infer Around (Q $x) --- (P $x))
(infer Good --- (P ("good")))
(infer Back (P $x) --- (Q $x))
(infer Itself (R $x) --- (R $x))
(infer Other (P $x) --- (R $x))"""


def check_circles(binary):
    """A question that comes back to itself has no answer from there. The other inferences count."""
    for first in ("", " (first)"):
        page = CIRCLE.replace("{first}", first)
        for judgment in "PQR":
            assert one(binary, page, f'(query {judgment} ("good"))') == ("answered", ["arguments"]), (first, judgment)
            assert one(binary, page, f'(query {judgment} ("bad"))') == ("refused", []), (first, judgment)


ENDLESS = """(budget {budget})
(mode Loop (in $i))
(mode Holds (in $i){first})
(mode Uses (in $i))
(infer Loop (Loop ("s" $x)) --- (Loop $x))
{inferences}
(infer Uses (Holds $x) --- (Uses $x))
"""
AT_ONCE, NEVER = "(infer Good --- (Holds $x))", "(infer Endless (Loop $x) --- (Holds $x))"


def check_endless(binary):
    """An inference without an end costs nothing behind the answer, and takes everything before it."""
    for judgment in ("Holds", "Uses"):
        question = f'(query {judgment} ("a"))\n'
        for first, inferences, budget, expected in [
                (" (first)", (AT_ONCE, NEVER), 100, "answered"), (" (first)", (NEVER, AT_ONCE), 4000, "incomplete"),
                (" (first)", (NEVER,), 4000, "incomplete"),
                # a question that returns nothing needs one answer, wherever it comes from
                ("", (AT_ONCE, NEVER), 4000, "answered"), ("", (NEVER, AT_ONCE), 4000, "answered")]:
            page = ENDLESS.format(first=first, budget=budget, inferences="\n".join(inferences))
            assert [verdict for verdict, _ in ask(binary, page + question)] == [expected], (judgment, first, inferences)


# Either is right for a name of the sort S or of the sort T. Its first inference decides nothing about a name whose
# sort is not known yet.
SORTS = """(native-binder lam)
(result-sort "S" "Sort")
(result-sort "T" "Sort")
(mode Either (in 0))
(mode Later (in 0))
(mode Done (in))
(infer First (($x "S")) --- (Either $x))
(infer Second (($x "T")) --- (Either $x))
(infer Later (($x {later})) --- (Later $x))
(infer Done (fresh $x (Either $x) (Later $x)) --- (Done))
"""


def check_names(binary):
    """An answer that holds for names of one sort only is not enough for a name of any sort."""
    for later in ('"S"', '"T"'):
        assert one(binary, SORTS.format(later=later), "(query Done)")[0] == "answered", later
    assert one(binary, SORTS.format(later='(Arrow "S" "T")'), "(query Done)")[0] == "refused"


def check_derivations(binary):
    """All derivations of an answer are printed, or the first one, and each reads back."""
    page = """(budget 100000)
(mode Edge (in $i) (out $o){first})
(infer One --- (Edge ("a") ("b")))
(infer Two --- (Edge ("a") ("b")))
(infer Three --- (Edge ("a") ("c")))
"""
    for first, expected in ((" (first)", ["0"]), ("", ["0", "1"])):
        program = page.replace("{first}", first)
        printed = [line for line in run(binary, program + '(derive (Edge ("a") ("b")) (shared))\n').splitlines()
                   if line.startswith("(derivation ")]
        assert [re.search(r"\) (\d) \(fresh", line)[1] for line in printed] == expected, printed
        for line in printed:
            assert run(binary, f"{program}(read-judgment {line})\n").startswith("(judgment-proof checked"), line


COLOURS = """(mode Colour (in) (out $c) (first))
(mode Likes (in $c))
(mode Endless (in $c) (first))
(mode Asks (in $c))
(infer Red --- (Colour ("red")))
(infer Blue --- (Colour ("blue")))
(infer Likes (Colour $c) --- (Likes $c))
(infer Endless (Endless ("s" $c)) --- (Endless $c))
(infer Asks (Likes $c) (Endless $c) --- (Asks $c))"""


def check_again(binary):
    """The second search takes every answer, with so many units at most and no more than the first one has left."""
    def verdicts(question, *settings):
        return [ask(binary, f"(budget {setting})\n{COLOURS}\n{question}\n")[0] for setting in settings]

    usual, twice, few, short = settings = "10000", "10000 (again 10000)", "10000 (again 2)", "9 (again 10000)"
    # the question itself has one answer, also in the second search
    assert verdicts("(query Colour)", *settings) == 4 * [("answered", ['("red")'])]
    assert verdicts('(query Colour (out ("blue")))', usual, twice) == [("undecided", []), ("answered", ['("blue")'])]
    assert verdicts('(query Colour (out ("green")))', usual, twice) == [("undecided", []), ("refused", [])]
    assert verdicts('(query Likes ("red"))', *settings) == 4 * [("answered", ["arguments"])]
    assert [said for said, _ in verdicts('(query Likes ("blue"))', *settings)] == [
        "undecided", "answered", "undecided", "undecided"]
    assert [said for said, _ in verdicts('(query Likes ("green"))', *settings)] == [
        "undecided", "refused", "undecided", "undecided"]
    # a first search that has met the end of the budget is not repeated, a second one that does leaves the question open
    assert [said for said, _ in verdicts('(query Asks ("red"))', usual, twice)] == 2 * ["incomplete"]
    assert [said for said, _ in verdicts('(query Asks ("blue"))', usual, twice)] == 2 * ["undecided"]
    for text, right in [("(budget 9 (again 0))", True), ("(budget 9 (again 1) (again 1))", False), ("(budget (again 9))", False),
                        ("(budget 9 (again))", False), ("(budget 9 (more 1))", False), ("(budget 9 (again -1))", False)]:
        assert ("error" not in run(binary, f"{text}\n{COLOURS}\n")) == right, text


def check_absences(binary):
    """What only the second search shows to be absent is so also when the derivation is read back or listed."""
    page = (f"{COLOURS}\n(mode Dislikes (in $c))\n(infer Dislikes (absent (Likes $c)) --- (Dislikes $c))\n"
            "(mode Rests (in $c))\n(infer Rests (absent (Asks $c)) --- (Rests $c))\n")
    step = ('(derivation (inference (sequent {} (arguments ("{}")) arguments (context)) {}'
            ' (fresh 0 0) (parents) (reads) (members)))')
    for units, decided in ((0, False), (2, False), (10000, True)):
        program = f"(budget 10000 (again {units}))\n{page}"
        for colour, holds in (("red", "invalid"), ("blue", "invalid"), ("green", "checked")):
            said = run(binary, f"{program}(read-judgment {step.format(4, colour, 5)})\n")
            wanted = holds if decided or colour == "red" else "undecided"
            assert said.startswith(f"(judgment-proof {wanted}"), (units, colour, said)
        for question in ("query Dislikes {}", "derive Dislikes {}", "derive (Dislikes {}) (proofs 1)"):
            verdict, _ = ask(binary, f"{program}({question.format('("green")')})\n")[0]
            assert verdict == ("answered" if decided else "undecided"), (units, question, verdict)
        # the second search has no end
        said = run(binary, f"{program}(read-judgment {step.format(5, 'blue', 6)})\n")
        assert said.startswith("(judgment-proof undecided"), (units, said)


# The first search finds the grey shade in many steps. What it leaves out leads to the blue one in few.
SHADES = """(mode Colour (in) (out $c) (first))
(mode Cold (in $c))
(mode Down (in $n))
(mode Shade (in) (out $c))
(infer Red --- (Colour ("red")))
(infer Blue --- (Colour ("blue")))
(infer Cold --- (Cold ("blue")))
(infer End --- (Down ("z")))
(infer Down (Down $n) --- (Down ("s" $n)))
(infer Dyed (Colour $c) (Cold $c) --- (Shade $c))
(infer Plain (Down {number}) --- (Shade ("grey")))"""


def check_kept(binary, steps=60):
    """What the first search has found stays an answer, also if the second one ends before it finds that."""
    page = SHADES.format(number=steps * '("s" ' + '("z")' + steps * ")")
    nothing_hidden = page.replace('(infer Blue --- (Colour ("blue")))\n', "")
    grey, both = ['("grey")'], ['("blue")', '("grey")']
    for word in ("query", "derive"):
        for units in (0, 1, steps, 100000):
            verdict, answers = one(binary, page, f"({word} Shade)", again=units)
            assert verdict == ("answered" if units > steps else "undecided"), (word, units, verdict)
            assert set(both if units > steps else grey) <= set(answers) <= set(both), (word, units, answers)
            assert one(binary, nothing_hidden, f"({word} Shade)", again=units) == ("answered", grey), (word, units)
        assert one(binary, page, f'({word} Shade (out ("grey")))', again=1) == ("answered", grey), word
    # With so many units the second search finds the blue shade alone. Each answer has its derivation.
    assert sorted(one(binary, page, "(derive Shade)", again=steps)[1]) == both
    program = f"(budget 100000 (again {steps}))\n{page}\n"
    listing = run(binary, f"{program}(derive Shade)\n").splitlines()
    derivations = [line for line in listing if line.startswith("(derivation ")]
    assert len(derivations) == 2, listing
    for line in derivations:
        assert run(binary, f"{program}(read-judgment {line})\n").startswith("(judgment-proof checked"), line


def check_supplied(binary):
    """A missing operand needs search. Deferring it cannot certify absence."""
    page = """(result-sort "A" "T")
(result-sort "B" "T")
(object-signature)
(mode find (in 0) (out) (sorts "T") (first supplied))
(mode item (in 0) (out) (sorts "T"))
(mode missing (in 0) (out) (sorts "T") (first supplied))
(infer Any (($x "T")) (item $x) --- (find ("A")))
(infer One --- (item ("B")))
(infer Negative (($x "T")) (absent (find $x)) --- (missing $x))
"""
    questions = '(query find ("A"))\n(query missing ("A"))\n(query missing ("B"))\n'
    for program in (page, page.replace("(first supplied)", "(first supplied (Any 900))", 1)):
        for again, expected in ((0, ["undecided", "undecided", "answered"]),
                                (10000, ["answered", "refused", "answered"])):
            results = ask(binary, f"(budget 100000 (again {again}))\n{program}{questions}")
            assert [status for status, _ in results] == expected, results
    assert one(binary, page.replace("(first supplied)", "(first)"), '(query find ("A"))')[0] == "answered"


def check_syntax(binary):
    """`(first)` stands once, at the end of the mode of a judgment that has inferences here."""
    for mode, right in [("(mode J (in $i) (out $o) (first))", True), ('(mode J (in 0) (sorts "S") (first))', True),
                        ("(mode J (in $i) (first) (out $o))", False), ("(mode J (in $i) (first) (first))", False),
                        ("(mode J (in $i) (first 1))", False), ('(mode J (in 0) (first) (sorts "S"))', False),
                        ("(host-rel J (in $i) (out $o) (first))", False)]:
        said = run(binary, f'(telescope "S" (result "Type"))\n{mode}\n')
        assert ("error" not in said) == right, (mode, said)


CONSTANTS = "abcd"


def random_page(rng):
    """Judgments with an input and perhaps an output over four constants, with recursion."""
    count = rng.randint(3, 6)
    returns = [rng.random() < .5 for _ in range(count)]
    rules = []
    for judgment in range(count):
        for _ in range(rng.randint(1, 4)):
            subject = rng.choice(CONSTANTS) if rng.random() < .35 else "$x"
            known, body = ["$x"] if subject == "$x" else [], []
            for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):
                asked, argument, value = rng.randrange(count), rng.choice([*known, *known, rng.choice(CONSTANTS)]), None
                if returns[asked]:
                    value = rng.choice([rng.choice(CONSTANTS), f"$y{len(known)}", f"$y{len(known)}", *known[:1]])
                    if value not in known and value.startswith("$"):
                        known.append(value)
                body.append((asked, argument, value))
            result = rng.choice([*known, rng.choice(CONSTANTS)]) if returns[judgment] else None
            rules.append((judgment, subject, result, body))
    return returns, rules


def table(returns, rules):
    """All facts of the page, from the inferences alone."""
    facts = [set() for _ in returns]

    def solutions(body, values):
        if not body:
            yield values
            return
        (judgment, argument, value), rest = body[0], body[1:]
        for subject, result in list(facts[judgment]):
            if subject != values.get(argument, argument):
                continue
            if value and value.startswith("$") and value not in values:
                yield from solutions(rest, {**values, value: result})
            elif value is None or values.get(value, value) == result:
                yield from solutions(rest, values)

    size = -1
    while size != sum(map(len, facts)):
        size = sum(map(len, facts))
        for judgment, subject, result, body in rules:
            for constant in CONSTANTS if subject == "$x" else subject:
                for values in solutions(body, {"$x": constant}):
                    facts[judgment].add((constant, result and values.get(result, result)))
    return facts


def written(term):
    return term if term.startswith("$") else f'("{term}")'


def page_text(returns, rules, first, again=0):
    """The page with a question for each judgment and constant. `first` has what stands at the end of a mode."""
    lines = [f"(budget 1000000 (again {again}))"]
    for judgment, returned in enumerate(returns):
        lines.append(f"(mode M{judgment} (in $i){' (out $o)' * returned}{first.get(judgment, '')})")
    for number, (judgment, subject, result, body) in enumerate(rules):
        calls = " ".join(f"(M{asked} {written(argument)}{' ' + written(value) if value else ''})"
                         for asked, argument, value in body)
        conclusion = f"(M{judgment} {written(subject)}{' ' + written(result) if result else ''})"
        lines.append(f"(infer R{number} {calls} --- {conclusion})")
    questions = [(judgment, subject) for judgment in range(len(returns)) for subject in CONSTANTS]
    lines += [f'(query M{judgment} ("{subject}"))' for judgment, subject in questions]
    return questions, "\n".join(lines) + "\n"


def check_random(binary, pages=60):
    """Against a table of all facts: no wrong answer, no wrong refusal, and nothing missing without the word."""
    rng = random.Random(1)
    for _ in range(pages):
        returns, rules = random_page(rng)
        facts = table(returns, rules)
        firsts = {judgment for judgment in range(len(returns)) if rng.random() < .6}
        for first, again in ((set(), 0), (firsts, 0), (firsts, 1000000)):
            questions, program = page_text(returns, rules, dict.fromkeys(first, " (first)"), again)
            said = ask(binary, program)
            assert len(said) == len(questions), program
            silent = not any(returns[judgment] for judgment in first)
            for (judgment, subject), (verdict, answers) in zip(questions, said):
                true = {f'("{result}")' if result else "arguments" for at, result in facts[judgment] if at == subject}
                where = f"M{judgment} {subject}, first {sorted(first)}: {verdict} {answers}, true {true}\n{program}"
                assert set(answers) <= true and len(set(answers)) == len(answers), where
                assert verdict == "answered" and answers or verdict in ("refused", "undecided") and not (
                    verdict == "refused" and true), where
                if silent or again:
                    assert verdict != "undecided", where
                if not first or silent and judgment not in first:
                    assert set(answers) == true, where
                if judgment in first:
                    assert len(answers) <= 1, where


def check_growth(binary, size=20, times=8):
    """A question that ended without an answer is not tried again, however often it is asked."""
    def enough(size, budget):
        lines = [f"(budget {budget})", "(mode Easy (in $i) (first))", f"(mode Hard{size} (in $i) (first))"]
        for i in range(size):
            lines += [f"(mode Hard{i} (in $i) (first))", f"(infer H{i} (Hard{i + 1} $x) --- (Hard{i} $x))",
                      f"(infer F{i} (Hard0 $x) --- (Easy $x))"]
        said = ask(binary, "\n".join([*lines, "(infer Last --- (Easy $x))", '(query Easy ("a"))']) + "\n")
        assert said in ([("answered", ["arguments"])], [("incomplete", [])]), said
        return said[0][0] == "answered"

    budget = size
    while not enough(size, budget):
        budget *= 2
    assert enough(times * size, 2 * times * budget), budget


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    binary = parser.parse_args().cetta
    check_order(binary)
    check_misses(binary)
    check_absence(binary)
    check_circles(binary)
    check_endless(binary)
    check_names(binary)
    check_derivations(binary)
    check_again(binary)
    check_absences(binary)
    check_kept(binary)
    check_supplied(binary)
    check_syntax(binary)
    check_random(binary)
    check_growth(binary)
    print("PASS: a first answer is one of all answers, what it hides is not refused, and a second search finds it")


if __name__ == "__main__":
    main()
