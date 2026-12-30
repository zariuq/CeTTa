"""Compare the generated Dedukti checker with finite sets of reducts.

An observation (#CHECK) can finish with either answer. Use positive and
negative assertions instead. The small fixed systems also invert one
assertion of each kind, to ensure that a mismatched claim fails at the
right place. The optional random systems use the same generator as the
native tests.
"""

import argparse
from collections import Counter
import itertools
from pathlib import Path
import random
import subprocess
import tempfile

import check_random_systems as oracle
from compare_dk import ROOT, StringLiteral, Symbol, derived_status, parse_sexprs


def constant_system(first):
    """Ask every ordered pair, once directly and once under a constructor."""
    atoms = "a b f k g".split()
    steps = dict(c="a b f", p="k f", q="c p", r="g a", m="r b", aa="g", j="m k")
    reached = {x: {x} for x in atoms}
    lines = ["N : Type.", "S : N -> N.", *(x + " : N." for x in atoms)]
    for name, rights in steps.items():
        lines.append(f"def {name} : N.")
        choices = rights.split()
        lines.extend(f"[] {name} --> {x}." for x in choices)
        reached[name] = {name}.union(*(reached[x] for x in (choices[:1] if first else choices)))
    pairs = [(a, b, bool(reached[a] & reached[b])) for a, b in itertools.product(reached, repeat=2)]
    header = "\n".join(lines) + "\n"
    yield "Roots", header, pairs
    yield "Inside", header, [("S " + a, "S " + b, same) for a, b, same in pairs]


def repeated_capture(first):
    """A repeated variable can keep its original value after the comparison.

    With both rules, c and b meet at b. In p (g c) b the stored value
    of x is still c, so the result can also reach a. This differs from
    requiring identical syntax at the time of matching. A pair of
    different irreducible arguments cannot establish the same premise.
    """
    header = ("S : Type. a : S. b : S. d : S. g : S -> S. "
              "def c : S. [] c --> a. [] c --> b. "
              "def e : S. [] e --> b. [] e --> d. "
              "defac p [S]. [x] p (g x) x --> x.\n")
    # Each part has a nonempty finite set of normal forms. Only one
    # part can match g x, in either written order. The other part
    # constrains the match but cannot contribute a new result for x.
    ends = {x: {x} for x in "abd"}
    ends["c"] = set("a" if first else "ab")
    ends["e"] = set("b" if first else "bd")
    pairs = []
    for x, y, target in itertools.product(ends, ends, "abd"):
        answer = bool(ends[x] & ends[y]) and target in ends[x]
        pairs.append((f"p (g {x}) {y}", target, answer))
        pairs.append((f"p {y} (g {x})", target, answer))
    return "Repeated", header, pairs


def grouped_capture(first):
    """A repeated variable can stand for three summands, with both copies of b."""
    a, b, x = oracle.A, oracle.B, oracle.X
    c, e = ("c",), ("e",)
    triple = oracle.total([a, b, b])
    constants = {"c": [a, triple], "e": [("g", oracle.total([c, b, b])), a]}
    full = oracle.Theory(constants, [], [((("g", x), x), a)])
    theory = full._replace(constants={k: v[:1] for k, v in constants.items()}) if first else full
    # e -> a. In the other branch, c and the argument of g in e can
    # both become a + b + b, so their sum also reduces to a.
    cases = [(e, oracle.total([c, e]), not first)]
    for copies in (1, 2, 3):
        source = oracle.total([("g", triple), a, *([b] * copies)])
        cases.append((source, a, copies == 2))
        cases.append((source, oracle.total([a, b]), copies == 3))
    known = {}
    simple = [(u, v, bool(oracle.reachable(u, theory, known) & oracle.reachable(v, theory, known)))
              for u, v, _ in cases]
    if oracle.repeated_reducts(theory, simple) != cases:
        raise ValueError("the sum reference lost a group or a repeated part")
    return "Grouped", oracle.theory_text(full, True), [
        (oracle.written(u), oracle.written(v), same) for u, v, same in cases]


def split_choices(first):
    """Only reductions authorized under the current root policy may be reused."""
    header = ("S : Type. a : S. b : S. d : S. g : S -> S. defac p [S]. "
              "def c : S. [] c --> a. [] c --> (g a). [] c --> b.\n")
    return "ThreeChoices", header, [
        ("g c", "g d", False),
        ("g c", "g a", True),
        ("g c", "g b", not first),
        ("g c", "g (g a)", not first),
        ("g c", "g d", False),
    ]


def alternate_result():
    """Equal sums reached through two non-first reduction choices.

    Choose k b -> p c1 (p c1 c2) and c2 -> c0. Keep one c0 and
    expand the other two. Three pairs of a become three b, in
    addition to the two b and both copies of h a a already present.
    """
    header = ("S : Type. a : S. b : S. g : S -> S. h : S -> S -> S. defac p [S].\n"
              "def c0 : S. [] c0 --> p a (p a (p a (p b (h a a)))). [] c0 --> a.\n"
              "def c1 : S. [] c1 --> c0.\n"
              "def c2 : S. [] c2 --> g c0. [] c2 --> c0.\n"
              "def k : S -> S. [] k a --> b. [] k b --> c0. [] k b --> p c1 (p c1 c2).\n"
              "[] p a a --> b.\n")
    right = "g (g (p b (p b (p b (p b (p b (p c0 (p (h a a) (h a a)))))))))"
    return "Alternatives", header, [
        ("g (g (k b))", right, True),
        ("g (k a)", "g a", False),
        ("g (k a)", "g b", True),
    ]


def generated(seed, number, sums, first):
    rng = random.Random(f"{seed} {number} {sums}")
    theory, count = oracle.random_theory(rng, sums)
    pairs = oracle.questions(rng, theory, count, sums)
    # First takes just the first rule of each bare constant. All rules
    # with arguments remain available, including competing applications.
    if first:
        filtered = theory._replace(constants={k: v[:1] for k, v in theory.constants.items()})
        known = {}
        pairs = [(a, b, bool(oracle.reachable(a, filtered, known) & oracle.reachable(b, filtered, known)))
                 for a, b, _ in pairs]
    if not pairs:
        raise ValueError(f"no finite observations for system {number}")
    pairs = oracle.repeated_reducts(filtered if first else theory, pairs)
    return ("Sums" if sums else "Terms") + str(number), oracle.theory_text(theory, sums), [
        (oracle.written(a), oracle.written(b), answer) for a, b, answer in pairs]


def assertion(a, b, same):
    word = "ASSERT" if same else "ASSERTNOT"
    return f"#{word} {a} == {b}.\n"


def invoke(cmd, path, text):
    path.write_text(text)
    proc = subprocess.run([*cmd, path], cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    label = derived_status(path, proc.stdout, proc.returncode)
    if proc.stderr or label not in ("Accepted", "Refused"):
        raise ValueError(f"{path.name} returned {label} {proc.stderr} {proc.stdout}")
    return parse_sexprs(proc.stdout)[0][1][1]


def verify(cmd, path, header, pairs, invert):
    """Count complete answers, and expose any disagreement as an explicit judgment."""
    statements = [assertion(*pair) for pair in pairs]
    # These generators use only unqualified names. Every period ends
    # exactly one entry, so a dropped question cannot look like success.
    offset = header.count(".")
    verdict = invoke(cmd, path, header + "".join(statements))
    match verdict:
        case (Symbol("Accepted"), int(end)) if end == offset + len(pairs):
            pass
        case (Symbol("Refused"), _, int(index), _):
            i = index - offset
            if not 0 <= i < len(statements):
                raise ValueError(f"{path.name} refused at an unexpected record {verdict}")
            raise ValueError(f"{path.name} disagrees at question {i+1} {statements[i]}{header}{verdict}")
        case _:
            raise ValueError(f"{path.name} missing judgments {verdict}")
    if invert:
        for sign in (True, False):
            i = next(i for i, (_, _, same) in enumerate(pairs) if same == sign)
            a, b, _ = pairs[i]
            bad = header + "".join(statements[:i]) + assertion(a, b, not sign)
            result = invoke(cmd, path, bad)
            what = "the negation of an assertion" if sign else "an assertion"
            if result != (Symbol("Refused"), StringLiteral(path.stem), offset + i,
                          (Symbol("NotAdmitted"), StringLiteral(what))):
                raise ValueError(f"{path.name} expected the inverted claim at {i+1} to fail, got {result}")
    return Counter(positive=sum(row[2] for row in pairs),
                   negative=sum(not row[2] for row in pairs), inverted=2 * int(invert))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("program", type=Path)
    parser.add_argument("--reader", choices=("parser", "transform", "both"), default="both")
    parser.add_argument("--roots", choices=("first", "all", "both"), default="both")
    parser.add_argument("--systems", type=int, default=0, help="ordinary random systems")
    parser.add_argument("--sums", type=int, default=0, help="random systems with sums")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--start", type=int, default=0, help="first index of each random series")
    parser.add_argument("--random-only", action="store_true")
    parser.add_argument("--budget", type=int, help="total allowance per question")
    parser.add_argument("--retry-budget", type=int, help="allowance for looking at all answers")
    args = parser.parse_args()
    if min(args.systems, args.sums, args.start) < 0 or (args.random_only and args.systems + args.sums == 0):
        parser.error("choose nonnegative counts and at least one test")
    base = [args.binary.resolve(), "--no-results", "--lang", "petta", "tools/check_dedukti.metta"]
    if args.budget is not None:
        if args.budget < 1:
            parser.error("--budget must be positive")
        base.extend(["--budget", str(args.budget)])
    if args.retry_budget is not None:
        if args.retry_budget < 0:
            parser.error("--retry-budget cannot be negative")
        base.extend(["--retry-budget", str(args.retry_budget)])
    with tempfile.TemporaryDirectory() as path:
        for roots in (["all", "first"] if args.roots == "both" else [args.roots]):
            for reader in (["parser", "transform"] if args.reader == "both" else [args.reader]):
                cmd = [*base, "--reader", reader, "--roots", roots, args.program.resolve()]
                counts = Counter()
                if not args.random_only:
                    first = roots == "first"
                    fixed = [*constant_system(first), repeated_capture(first), grouped_capture(first),
                             split_choices(first)]
                    if not first:
                        fixed.append(alternate_result())
                    for name, header, pairs in fixed:
                        counts += verify(cmd, Path(path) / (name + ".dk"), header, pairs, True)
                for sums, n in [(False, args.systems), (True, args.sums)]:
                    for index in range(args.start, args.start + n):
                        name, header, pairs = generated(args.seed, index, sums, roots == "first")
                        counts += verify(cmd, Path(path) / (name + ".dk"), header, pairs, False)
                print(roots, reader, dict(counts), flush=True)


if __name__ == "__main__":
    main()
