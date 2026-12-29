#!/usr/bin/env python3
"""Judgments about numbers that the machine answers, against the arithmetic of Python.

The judgments are those of computed_numbers.tcalc. Their inferences go through the digits of the numbers, and a
(compute ..) for each of them says that an operation finds the answer. That is a strategy: with it and without it the
program says the same of every number, and a changed digit must fail proof replay.

usage: check_computed_numbers.py RUNNER [--values]
where RUNNER is tests/tcalc/tcalc_main.c, compiled. With --values it does not measure how the work grows with the digits."""
from itertools import product
from pathlib import Path
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TEXT = (HERE / "computed_numbers.tcalc").read_text()
PAGE = TEXT[TEXT.index("(binary-digits"):TEXT.index("; questions\n")].replace("(budget 1000000)\n", "")
PLAIN = re.sub(r"(?m)^\(compute .*\n", "", PAGE)  # the inferences alone
DIGIT = ['("Off")', '("On")']
WAYS = ("fast", "reference")  # depth first, and through the queue


def quotient(a, b): return divmod(a, b) if b else (0, a)


def digitwise(i, j, k):
    """The digit is i where only the second number has a one, j where only the first has it, k where both have it."""
    return lambda a, b: (i * (b & ~a) | j * (a & ~b) | k * (a & b),)


# What each judgment says of its numbers: the outputs, or nothing where it does not hold.
MEANS = {
    "next": (1, lambda a: (a + 1,)),
    "previous": (1, lambda a: (a - 1,) if a else None),
    "sum": (2, lambda a, b: (a + b,)),
    "difference": (2, lambda a, b: (a - b,) if a >= b else None),
    "less": (2, lambda a, b: () if a < b else None),
    "product": (2, lambda a, b: (a * b,)),
    "power": (2, lambda a, b: (a ** b,)),
    "quotient": (2, quotient),
    "behind": (2, lambda a, b: (a >> b,)),
    "residue": (3, lambda a, b, m: (pow(a, b, m) if m else a ** b,)),
    "logarithm": (1, lambda a: (max(a.bit_length() - 1, 0),)),
}
MEANS |= {f'gives ("Digitwise" {DIGIT[i]} {DIGIT[j]} {DIGIT[k]})': (2, digitwise(i, j, k))
          for i, j, k in product((0, 1), repeat=3)}


def written(n, zeros=0):
    """The number in digits, the last digit first, with so many zeros in front."""
    digits = bin(n)[:1:-1] if n else ""
    return "".join('("Odd" ' if d == "1" else '("Even" ' for d in digits) + '("Even" ' * zeros + '("Zero")' + ")" * (len(digits) + zeros)


def read(text):
    """The number that stands there, and whether it is written without zeros in front."""
    digits = re.findall('"(Even|Odd|Zero)"', text)
    assert digits.pop() == "Zero" and "Zero" not in digits, text[:200]
    number = "".join("1" if d == "Odd" else "0" for d in reversed(digits))
    return int(number or "0", 2), not number.startswith("0")


def parts(text):
    """The lists that stand in this text one behind the other."""
    found, depth, start = [], 0, 0
    for at in re.finditer("[()]", text):
        if at[0] == "(" and not depth: start = at.start()
        depth += 1 if at[0] == "(" else -1
        if not depth: found.append(text[start:at.end()])
    return found


class Runner:
    """A program that runs a page, with the options that it needs."""

    def __init__(self, binary, directory, *options):
        self.command, self.page = [str(Path(binary).resolve()), *options], Path(directory) / "page.tcalc"

    def run(self, page, way="fast"):
        self.page.write_text(page)
        done = subprocess.run([*self.command, str(self.page)], capture_output=True, text=True, timeout=600,
                              env={**os.environ, "CETTA_CHECK": f"tcalc.shortcuts={way}"})
        return done.stdout + done.stderr, done.returncode

    def ask(self, program, questions, way="fast", budget=100_000_000):
        """The verdict of each question, and its answers as tuples of texts."""
        said, status = self.run(f"(budget {budget})\n{program}\n" + "\n".join(questions) + "\n", way)
        assert not status, said[-1000:]
        found, answers = [], []
        for line in said.splitlines():
            if line.startswith("(answer "):
                output = re.match(r"\(answer \S+ (?:\(arguments (.*)\)|arguments) \(evidence \d+\)\)$", line)
                answers.append(tuple(parts(output[1] or "")))
            elif line.startswith("(queried "):
                found.append((line[:-1].split()[2], answers))
                answers = []
        assert len(found) == len(questions), said[-1000:]
        return found


def question(judgment, inputs, outputs=None):
    call = " ".join([judgment, *map(written, inputs), *map(written, outputs or ())])
    return f"(query ({call}))" if outputs is not None else f"(query {call})"


def check_values(runner, cases, way):
    """Each question has the one answer that Python has, written without zeros in front, or none."""
    said = runner.ask(PAGE, [question(judgment, inputs) for judgment, inputs in cases], way)
    for (judgment, inputs), (verdict, answers) in zip(cases, said):
        expected = MEANS[judgment][1](*inputs)
        if expected is None: assert (verdict, answers) == ("refused", []), (judgment, inputs, verdict)
        else:
            assert verdict == "answered" and len(answers) == 1, (judgment, inputs, verdict, answers)
            assert [read(part) for part in answers[0]] == [(n, True) for n in expected], (judgment, inputs, answers)
    return len(cases)


def check_expected(runner, cases, way):
    """The right answer is found where it is expected. One with another digit, one digit more or one digit less is not."""
    questions, verdicts = [], []
    for judgment, inputs in cases:
        expected = MEANS[judgment][1](*inputs)
        if not expected: continue
        questions.append(question(judgment, inputs, expected))
        verdicts.append("answered")
        for i, n in enumerate(expected):
            for wrong in {n ^ 1, n ^ (1 << n.bit_length() // 2), n | 1 << n.bit_length(), n >> 1} - {n}:
                questions.append(question(judgment, inputs, (*expected[:i], wrong, *expected[i + 1:])))
                verdicts.append("refused")
    said = [verdict for verdict, _ in runner.ask(PAGE, questions, way)]
    for asked, verdict, right in zip(questions, said, verdicts): assert verdict == right, (asked[:300], verdict)
    return len(questions)


def check_strategy(runner, cases):
    """The inferences alone derive the answers that are computed, and no other value."""
    def values(answers): return {tuple(read(part)[0] for part in answer) for answer in answers}
    questions = [question(judgment, inputs) for judgment, inputs in cases]
    alone = runner.ask(PLAIN, questions)
    for way in WAYS:
        for asked, one, other in zip(questions, alone, runner.ask(PAGE, questions, way)):
            assert one[0] == other[0] and values(one[1]) == values(other[1]), (asked, one, other)
            assert set(other[1]) <= set(one[1]) and len(other[1]) <= 1, (asked, one, other)
    return len(questions)


def holds(judgment, step):
    """Whether the numbers of a computed step are those that Python has, none with a zero in front."""
    sequent = parts(step[step.index("(arguments"):])[0]
    numbers = [read(part) for part in parts(sequent[len("(arguments"):-1]) if "Digitwise" not in part]
    values, places = [n for n, _ in numbers], MEANS[judgment][0]
    return all(plain for _, plain in numbers) and MEANS[judgment][1](*values[:places]) == tuple(values[places:])


def check_steps(runner, cases):
    """A derivation is read back as it was given, and not with other numbers in a computed step."""
    cases = [(judgment, inputs) for judgment, inputs in cases if MEANS[judgment][1](*inputs) is not None]
    questions = [question(judgment, inputs).replace("(query", "(derive", 1) for judgment, inputs in cases]
    said, status = runner.run(f"(budget 1000000)\n{PAGE}\n" + "\n".join(questions) + "\n")
    steps = [line for line in said.splitlines() if line.startswith("(derivation ")]
    assert not status and len(steps) == len(questions), said[-1000:]

    def verdict(step, program=PAGE):
        text, code = runner.run(f"(budget 1000000)\n{program}\n(read-judgment {step})\n")
        assert not code, text
        return re.search(r"\(judgment-proof (\w+)", text)[1]
    count = 0
    for (judgment, _), step in zip(cases, steps):
        assert step.startswith("(derivation (computed "), step[:200]
        assert verdict(step) == "checked", step[:300]
        assert verdict(step, PLAIN) == "invalid", step[:300]
        # Every digit once more, as the other one, and a zero in front of the last digit.
        places = [m.start() for m in re.finditer('"(Even|Odd)"', step)]
        for at in random.sample(places, min(3, len(places))):
            changed = step[:at] + (step[at:].replace('"Even"', '"Odd"', 1) if step.startswith('"Even"', at) else
                                   step[at:].replace('"Odd"', '"Even"', 1))
            assert verdict(changed) == ("checked" if holds(judgment, changed) else "invalid"), (step[:300], changed[:300])
            count += 1
        assert verdict(step.replace('("Zero")', '("Even" ("Zero"))', 1)) == "invalid", step[:300]
        count += 3
    return count


def least_budget(runner, asked, program=PAGE):
    """Find the least budget that gives a verdict. Smaller budgets leave the question open."""
    low, high = 0, 1
    while (verdict := runner.ask(program, [asked], budget=high)[0][0]) != "answered":
        assert verdict == "incomplete", (asked[:200], verdict)
        low, high = high, 2 * high
        assert high < 1 << 40, asked[:200]
    while high - low > max(1, high // 50):
        middle = (low + high) // 2
        verdict = runner.ask(program, [asked], budget=middle)[0][0]
        assert verdict in ("answered", "incomplete"), (asked[:200], verdict)
        low, high = (low, middle) if verdict == "answered" else (middle, high)
    return high


# Two sums, one behind the other.
SUMS = '(mode sums (in 0 1) (out 2 3) (sorts "Digits" "Digits" "Digits" "Digits"))\n' \
       "(infer sums (sum $a $b $c) (sum $b $c $d) --- (sums $a $b $c $d))"

# Something is assumed about products here, so the inferences say what 0 times a number is, and no digit is looked at.
ASSUMED = '(family guess product)\n(mode nothing (in 0) (sorts "Digits"))\n' \
          '(infer nothing (with (guess ("Odd" ("Zero")) ("Zero") ("Zero")) (product ("Zero") $b $c)) --- (nothing $b))'


def check_growth(runner, chance):
    """Twice as many digits are twice the work for a sum and four times the work for a product. Two sums are twice the
    work of one. Where the inferences answer, no operation is paid."""
    def number(size): return chance.getrandbits(size) | 1 << size - 1
    lines = []
    linear, quadratic = ((1 << 15, 1 << 16, 1 << 17), 2.3), ((1 << 13, 1 << 14, 1 << 15), 4.6)
    for judgment, (sizes, most) in {"next": linear, "sum": linear, "difference": linear, "less": linear,
                                    "product": quadratic, "quotient": quadratic}.items():
        used = []
        for size in sizes:
            a, b = sorted((number(size), number(size if judgment != "quotient" else size // 2)), reverse=judgment != "less")
            inputs = (a, b)[:MEANS[judgment][0]]
            used.append(least_budget(runner, question(judgment, inputs)))
        assert all(1.7 * x <= y <= most * x for x, y in zip(used, used[1:])), (judgment, used)
        lines.append(f"{judgment} {' '.join(map(str, used))}")
    inputs = number(1 << 17), number(1 << 17)
    one = least_budget(runner, question("sum", inputs))
    two = least_budget(runner, question("sum", inputs).replace("sum", "sums"), PAGE + "\n" + SUMS)
    assert 1.7 * one <= two <= 2.3 * one, (one, two)
    few, many = (least_budget(runner, f"(query (nothing {written(number(size))}))", PAGE + "\n" + ASSUMED) for size in (1 << 7, 1 << 17))
    assert many == few, (few, many)
    return [*lines, f"two sums {two}"]


def check_long_digits(runner, chance):
    """Measure the explicit binary-digits machine on the same large arguments."""
    powers = """
(mode triple (in 0) (out 1) (sorts "Digits" "Digits"))
(infer Triple (sum $a $a $b) (sum $b $a $c) --- (triple $a $c))
(mode nine (in 0) (out 1) (sorts "Digits" "Digits"))
(infer Nine (triple $a $b) (triple $b $c) --- (nine $a $c))
"""
    a, b = (chance.getrandbits(100_000) | 1 << 99_999 for _ in range(2))
    table = f'gives ("Digitwise" {DIGIT[0]} {DIGIT[0]} {DIGIT[1]})'
    cases = [("nine", (a,)), ("sum", (a, b)), ("less", (min(a, b), max(a, b))), (table, (a, b))]
    questions = [question(judgment, inputs) for judgment, inputs in cases]
    results = runner.ask(PAGE + powers, questions, budget=20_000)
    for (judgment, inputs), (verdict, answers) in zip(cases, results, strict=True):
        expected = (9 * a,) if judgment == "nine" else MEANS[judgment][1](*inputs)
        assert verdict == "answered" and answers == [tuple(map(written, expected))], (judgment, verdict)
    alone = runner.ask(PLAIN + powers, questions, budget=20_000)
    assert alone == [("incomplete", [])] * len(questions), [verdict for verdict, _ in alone]
    return len(questions)


# A line that says something wrong of a judgment is an error, and what is wrong.
DIGITS = ' ("Off") ("On"))'
SORTS = '(sorts "Digits" "Digits" "Digits")'
INVALID_DECLARATIONS = [
    ("(compute (sum $a $b))", PAGE, "a computed judgment is"),
    ("(compute sum (sum $a $b))", PAGE, "a computed judgment is"),
    ("(compute (sum $a $b) sum)", PAGE, "a computed judgment is"),
    ("(compute (sum $a) (sum $a $a))", PAGE, "each input"),
    ("(compute (sum $a $b $c) (sum $a $b))", PAGE, "each input"),
    ("(compute (sum $a $b) (sum $a))", PAGE, "takes another number"),
    ("(compute (sum $a $b) (sum $a $b $b))", PAGE, "takes another number"),
    ("(compute (sum $a $b) (sum $a $c))", PAGE, "takes the variables"),
    ("(compute (sum $a $b) (sum $a $a))", PAGE, "takes the variables"),
    ("(compute (sum $a $_b) (sum $a $_b))", PAGE, "takes the variables"),
    ('(compute (sum $a $b) (sum $a ("Zero")))', PAGE, "takes the variables"),
    ("(compute (sum $a $b) (plus $a $b))", PAGE, "no operation"),
    ("(compute (total $a $b) (sum $a $b))", PAGE, "only what inferences derive"),
    ("(mode empty (in 0 1) (out 2) %s)\n(compute (empty $a $b) (sum $a $b))" % SORTS, PAGE, "only what inferences derive"),
    ("(compute (sum $a $b) (quotient $a $b))", PAGE, "gives another number"),
    ("(compute (sum $a $b) (less $a $b))", PAGE, "gives another number"),
    ("(compute (split $a) (quotient $a $a))", PAGE, "the sort of the numbers"),
    ('(compute (sum $a ("Even" ("Even" $b))) (sum $a $b))', PAGE, "a pattern is"),
    ("(native-binder lam)\n(compute (sum $a (@apply (n. n) $b)) (sum $a $b))", PAGE, "a pattern is"),
    ("(compute (sum $a $b) (sum $a $b))", PLAIN.replace('(binary-digits ("Zero") "Even" "Odd"' + DIGITS, ""), "binary-digits ZERO EVEN ODD)"),
    ("(compute (sum $a $b) (sum $a $b))\n(compute (gives (\"Digitwise\" $i $j $k) $a $b) (digitwise $i $j $k $a $b))",
     PLAIN.replace(DIGITS, ")"), "ZERO EVEN ODD OFF ON"),
    ("", PAGE.replace(DIGITS, ' ("Off") ("Off"))'), "two different terms"),
    ("", PAGE.replace(DIGITS, ' ("Off"))'), "the digits of numbers"),
]
# One that says it in another way is none.
TAKEN = [
    "(mode turned (in 0 1) (out 2) %s)\n(infer t (sum $a $b $c) --- (turned $a $b $c))\n"
    "(compute (turned $x $y) (sum $y $x))\n(query turned %s %s)" % (SORTS, "(\"Zero\")", "(\"Zero\")"),
    "(mode same (in 0 1) (out 2) %s)\n(infer s --- (same $a $b $a))\n(compute (same $a $_) (sum $a $a))" % SORTS,
    "(mode by-one (in 0 1) (out 2) %s)\n(infer o (sum $a ("  '"Odd" ("Zero")) $c) --- (by-one $a ("Odd" ("Zero")) $c))\n'
    '(compute (by-one $a ("Odd" ("Zero"))) (next $a))' % SORTS,
]


def check_declarations(runner):
    for line, page, words in INVALID_DECLARATIONS:
        said, status = runner.run(f"{page}\n{line}\n(query next {written(3)})\n")
        assert status and re.match(rf"error: \d+:\d+: .*{re.escape(words)}", said) and "(queried" not in said, (line, said[-300:])
    for line in TAKEN:
        said, status = runner.run(f"{PAGE}\n{line}\n(query next {written(3)})\n")
        assert not status and "(queried next answered)" in said, (line, said[-300:])
    return len(INVALID_DECLARATIONS) + len(TAKEN)


def main():
    chance = random.Random(20)
    small = [(judgment, inputs) for judgment, (places, _) in MEANS.items() for inputs in
             product(range({1: 300, 2: 41, 3: 9}[places]), repeat=places)]
    # Numbers whose digits end near the border of a word, or are all alike.
    edges = [n for size in (1, 2, 63, 64, 65, 127, 128, 129, 192) for n in
             (1 << size - 1, (1 << size) - 1, chance.getrandbits(size) | 1 << size - 1)] + [0]
    large = [(judgment, inputs) for judgment, (places, _) in MEANS.items() if places < 3 and judgment not in ("power", "behind")
             for inputs in (product(edges, repeat=places) if places == 1 else [tuple(chance.choices(edges, k=2)) for _ in range(300)])]
    large += [("power", (a, b)) for a in edges for b in (0, 1, 2, 3, 7)]
    large += [("power", (a, chance.choice(edges))) for a in (0, 1)]
    large += [("behind", (a, b)) for a in edges for b in (0, 1, 63, 64, 65, 127, 128, 129, 1 << 64, 1 << 70)]
    large += [("residue", (a, chance.choice(edges), m)) for a in edges for m in chance.sample(edges[:-1], 4)]
    large += [("quotient", (a, b)) for a in edges for b in (0, 1, a, a + 1)]
    digits = [(judgment, inputs) for judgment, (places, _) in MEANS.items() for inputs in
              product(range({1: 12, 2: 6, 3: 4}[places]), repeat=places)]
    with tempfile.TemporaryDirectory() as directory:
        runner = Runner(sys.argv[1], directory)
        values = sum(check_values(runner, cases, way) for cases in (small, large) for way in WAYS)
        expected = sum(check_expected(runner, cases, way) for cases in (chance.sample(small, 600), large) for way in WAYS)
        both = check_strategy(runner, digits)
        steps = check_steps(runner, chance.sample(digits, 40) + chance.sample(large, 25))
        growth = check_growth(runner, chance) if "--values" not in sys.argv[2:] else []
        long = check_long_digits(runner, chance) if growth else 0
        lines = check_declarations(runner)
    print(f"PASS: {values} computed answers and {expected} expected ones are those of Python, {both} those of the inferences; "
          f"{steps} steps read back; {lines} declarations" +
          (f"; {long} 100,000-bit questions and units with twice as many digits {', '.join(growth)}" if growth else ""))


if __name__ == "__main__": main()
