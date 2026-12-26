#!/usr/bin/env python3
"""Developments: the statement is the one that was written, and nothing false is accepted.

The checker judges full terms. That the short form was read correctly is a separate
question, so the statements are compared with types written out by hand, and random
equations are compared with their values on small numbers.
"""
import argparse
from itertools import product
from pathlib import Path
import random
import subprocess

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/developments.metta"
EXPECTED = [
    "[((plus Accepted) (plus-zero Accepted) (plus-succ Accepted) (plus-comm Accepted) "
    "(plus-assoc Accepted) (times Accepted) (times-over-plus Accepted))]",
    "[(Normal Nat (succ (succ (succ (succ (succ (succ zero)))))))]",
    "[((append Accepted) (append-nil Accepted) (append-assoc Accepted) (turn Accepted) "
    "(turn-append Accepted) (turn-turn Accepted))]",
    "[(cons apple (cons pear (cons fig nil)))]",
    "[(cons 3 (cons 2 (cons 1 nil)))]",
    "[(Page ((Join nil (cons 1 (cons 2 nil))) (Join (cons 1 nil) (cons 2 nil)) "
    "(Join (cons 1 (cons 2 nil)) nil)) complete)]",
    "[((then Accepted) (supplied Accepted) (by-name Accepted) (by-need Accepted) "
    "(name-on-value Accepted) (need-on-value Accepted))]",
    "[((double Accepted) (nothing-changes (Left ((one (to-show (sum (one y.1) (one y.1)) (one y.1)))))))]",
]

NAT, LISTS = "Nat", "(List A)"
FAMILY = "(Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi X (Sort 0) (Pi A (Sort 0) (Pi x X (Pi c (Client X A) {}))))))"
STATEMENTS = [
    ("plus-comm", "(Pi m Nat (Pi n Nat (Id Nat (Ref plus m n) (Ref plus {}))))", "n m", "m n"),
    ("times-over-plus", "(Pi k Nat (Pi m Nat (Pi n Nat (Id Nat (Ref times (Ref plus k m) n) "
     "(Ref plus (Ref times k n) (Ref times {}))))))", "m n", "k n"),
    ("append-assoc", "(Pi A (Sort 0) (Pi a (List A) (Pi b (List A) (Pi c (List A) (Id (List A) "
     "(Ref append A (Ref append A a b) c) (Ref append A a (Ref append A {})))))))", "b c", "c b"),
    ("turn-turn", "(Pi A (Sort 0) (Pi a (List A) (Id (List A) (Ref turn A (Ref turn A a)) {})))",
     "a", "(Ref turn A a)"),
    ("name-on-value", FAMILY.format("(Id (Asking Q R A) (Ref by-name Q R X A {} c) (Ref supplied Q R X A x c))"),
     "(return Q R X x)", "(stop Q R X)"),
    ("need-on-value", FAMILY.format("(Id (Asking Q R A) (Ref by-need Q R X A {} c) (Ref supplied Q R X A x c))"),
     "(return Q R X x)", "(stop Q R X)"),
]

ARITHMETIC = """(known Nat zero (succ Nat))
  (: plus (-> Nat Nat Nat)) (= (plus zero $n) $n) (= (plus (succ $m) $n) (succ (plus $m $n)))
  (theorem plus-zero (: m Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (: m Nat) (: n Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
  (theorem plus-assoc (: k Nat) (: m Nat) (: n Nat) (== (plus (plus k m) n) (plus k (plus m n))) (induction k))
  (: times (-> Nat Nat Nat)) (= (times zero $n) zero) (= (times (succ $m) $n) (plus $n (times $m $n)))"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--equations", type=int, default=80)
    options = parser.parse_args()
    binary = options.binary.resolve(strict=True)

    def ask(source):
        run = subprocess.run([binary, "--quiet", "--lang", "relay", "/dev/stdin"], input=source,
                             text=True, capture_output=True, timeout=60)
        if run.returncode or run.stderr:
            raise AssertionError((run.returncode, run.stderr[:300], source[:300]))
        return run.stdout.splitlines()

    text = EXAMPLE.read_text()
    if (got := ask(text)) != EXPECTED:
        raise AssertionError(got)

    # The theorem has the type written by hand, and not its neighbour.
    questions = "\n".join(f"!(type:check (Ref {name}) {shape.format(which)})"
                          for name, shape, right, wrong in STATEMENTS for which in (right, wrong))
    verdicts = ask(text + questions)[len(EXPECTED):]
    for (name, *_), right, wrong in zip(STATEMENTS, verdicts[::2], verdicts[1::2], strict=True):
        if not right.startswith("[(Checked") or not wrong.startswith("[(Rejected"):
            raise AssertionError((name, right[:200], wrong[:200]))

    # Both notations of types and binders give the same declarations.
    short = ("(given (A : Type)) (data (Box (T : Type)) (box T T) (deep (T -> Box T))) "
             "(swap : (A -> Box A) -> Box A -> Box A) (= (swap $f (box $a $b)) (box $b $a)) "
             "(= (swap $f (deep $g)) (deep $f)) (theorem same (f : A -> Box A) (x y : A) "
             "(== (swap f (box x y)) (box y x)))")
    plain = ("(given (: A Type)) (data (Box (: T Type)) (box T T) (deep (-> T (Box T)))) "
             "(: swap (-> (-> A (Box A)) (Box A) (Box A))) (= (swap $f (box $a $b)) (box $b $a)) "
             "(= (swap $f (deep $g)) (deep $f)) (theorem same (: f (-> A (Box A))) (: x A) (: y A) "
             "(== (swap f (box x y)) (box y x)))")
    readings = [ask(f"!(import! &self develop (develop))\n!(develop &self (quote ({items})))\n"
                    "!(match &self (: Box $d) $d) !(match &self (: swap $d) $d) !(match &self (: same $d) $d)")
                for items in (short, plain)]
    if readings[0] != readings[1] or readings[0][0] != "[((swap Accepted) (same Accepted))]" or len(readings[0]) != 4:
        raise AssertionError(readings)

    # A function that runs as written gives what its checked definition computes.
    def numeral(n):
        return "zero" if n == 0 else f"(succ {numeral(n - 1)})"
    calls = [(f, m, n) for f in ("plus", "times") for m, n in product(range(4), repeat=2)]
    ran = ask(f"!(import! &self develop (develop))\n!(develop &self (quote ({ARITHMETIC})))\n" + "\n".join(
        f"!({f} {numeral(m)} {numeral(n)})\n!(type:normal (Ref {f} {numeral(m)} {numeral(n)}))" for f, m, n in calls))[1:]
    for (f, m, n), run, normal in zip(calls, ran[::2], ran[1::2], strict=True):
        result = numeral(m + n if f == "plus" else m * n)
        if run != f"[{result}]" or normal != f"[(Normal Nat {result})]":
            raise AssertionError((f, m, n, run, normal))

    # A case without an equation, and a call on something that is not smaller.
    for equations in ("(= (f zero) zero)", "(= (f zero) zero) (= (f (succ $n)) (f (succ $n)))",
                      "(= (f zero) zero) (= (f (succ $n)) (f (succ (succ $n))))"):
        got = ask("!(import! &self develop (develop))\n!(develop &self (quote ((known Nat zero (succ Nat)) "
                  f"(: f (-> Nat Nat)) {equations} (theorem t (: n Nat) (== (f n) zero) (induction n)))))")
        if got != ["[((f NoDefinition))]"]:
            raise AssertionError((equations, got))

    # Random equations. Every accepted one holds on small numbers.
    rng = random.Random(20261226)

    def term(depth):
        if depth == 0 or rng.random() < .25:
            return rng.choice(["k", "m", "n", "zero"])
        head = rng.choice(["plus", "plus", "times", "succ"])
        return (head, *(term(depth - 1) for _ in range(1 if head == "succ" else 2)))

    def show(t):
        return t if isinstance(t, str) else f"({' '.join(map(show, t))})"

    def value(t, at):
        match t:
            case "zero":
                return 0
            case str():
                return at[t]
            case ("succ", a):
                return value(a, at) + 1
            case ("plus", a, b):
                return value(a, at) + value(b, at)
            case ("times", a, b):
                return value(a, at) * value(b, at)

    worlds = [dict(zip("kmn", v)) for v in product(range(4), repeat=3)]
    pairs = []
    while len(pairs) < options.equations:
        a, b = term(3), term(3)
        true = all(value(a, w) == value(b, w) for w in worlds)
        # Most random equations are false. Keep the true ones and as many false ones.
        if a != b and (true or sum(not p[2] for p in pairs) < options.equations // 2):
            pairs.append((a, b, true))
    # Every equation is a development of its own, in a fresh Space.
    source = "!(import! &self develop (develop))\n" + "\n".join(
        f"!(let $s (new-space) (develop $s (quote ({ARITHMETIC} (theorem t (: k Nat) (: m Nat) (: n Nat) "
        f"(== {show(a)} {show(b)}) (induction {'kmn'[i % 3]}) (using plus-zero plus-succ plus-assoc))))))"
        for i, (a, b, _) in enumerate(pairs))
    accepted = 0
    for (a, b, true), line in zip(pairs, ask(source), strict=True):
        if line.endswith("(t Accepted))]"):
            accepted += 1
            if not true:
                raise AssertionError(("a false equation was accepted", show(a), show(b)))
    truths = sum(p[2] for p in pairs)
    if not accepted:
        raise AssertionError("no random equation was proved, so nothing was tested")
    print(f"PASS: {len(EXPECTED)} developments, {2 * len(STATEMENTS)} statements compared, "
          f"{len(calls)} calls run and computed, "
          f"{len(pairs)} random equations: {truths} true, {accepted} of them proved, no false one")


if __name__ == "__main__":
    main()
