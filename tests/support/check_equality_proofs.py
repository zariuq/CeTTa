#!/usr/bin/env python3
"""Replay equality DAGs independently and exercise scope-local congruence."""
import argparse
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from check_scoped_equational_compounds import partition, show

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import forms


def execute(binary, directory, mode, text, *, atp=False):
    source = ROOT / ("examples/atp/equality.metta" if atp else "lib/egraph.metta")
    program = directory / "check.metta"
    program.write_text(f"!(import! &self {json.dumps(str(source))})\n" + text)
    p = subprocess.run([binary, "--lang", mode, "--profile", "extended", program],
                       text=True, capture_output=True, cwd=ROOT, check=True)
    if p.stderr:
        raise RuntimeError(p.stderr[:200])
    answers = []
    for line in p.stdout.splitlines():
        if mode == "he":
            if not line.startswith("[") or not line.endswith("]"):
                raise RuntimeError(line[:200])
            line = line[1:-1]
        if line in ("()", "true"):
            continue
        [answer] = forms(line)
        if not isinstance(answer, tuple) or answer[0] != "Report":
            raise RuntimeError(line[:200])
        answers.append(answer[1:])
    return answers


def replay(proof, aliases, hypotheses):
    tag, steps, last = proof
    if tag != "EqProof" or int(last) != len(steps) - 1:
        raise ValueError(proof)
    rows, support = [], []

    def ref(i):
        if not i.isdigit() or int(i) >= len(rows):
            raise ValueError(i)
        return rows[int(i)]

    for op, *args in steps:
        if op == "eq-occ":
            source, position, a, b = args
            index = int(position) + 1
            if aliases[int(source)][index:index + 2] != (a, b):
                raise ValueError(args)
            support.append((a, b))
        elif op == "hyp":
            name, a, b = args
            if hypotheses[name] != (a, b):
                raise ValueError(args)
            support.append((a, b))
        elif op == "refl":
            [t] = args
            a = b = t
        elif op == "sym":
            [i] = args
            b, a = ref(i)
        elif op == "trans":
            a, x = ref(args[0])
            y, b = ref(args[1])
            if x != y:
                raise ValueError((x, y))
        elif op == "cong":
            [children] = args
            a, b = zip(*(ref(i) for i in children))
        else:
            raise ValueError(op)
        rows.append((a, b))
    return rows[-1], support


def branch_test(binary, work, mode):
    rng = random.Random(1903)
    terms = ["a", "b", "c", "d", "f", "g", ("f", "a"), ("f", "b"), ("g", "c")]
    terms += [("pair", x, y) for x in terms[:4] for y in terms[:4]]
    terms += [("f", t) for t in terms]
    aliases = [("=e", "a", "b", "c"), ("=e>", "k", ("f", "b")), ("=e<", "g", "f")]
    terms += ["k"]
    base = [(a, b) for _, *members in aliases for a, b in zip(members, members[1:])]
    script, expected = [], []
    active = {}

    def ask(op, a, b):
        script.append((op, a, b))
        cc = partition(terms, base + list(active.values()))
        expected.append((a, b, cc[a] == cc[b], dict(active), op == "Core"))

    for i in range(24):
        script.append("Push")
        x, y = rng.sample(terms, 2)
        script.append(("Assume", "outer", x, y))
        active["outer"] = (x, y)
        ask("Explain", x, y)
        script.extend(["Push", ("Assume", "inner", "c", "d")])
        active["inner"] = ("c", "d")
        ask("Core", ("f", ("pair", "d", "a")), ("f", ("pair", "a", "c")))
        for _ in range(5):
            ask("Core", *rng.sample(terms, 2))
        script.append("Pop")
        del active["inner"]
        ask("Explain", "a", "d")
        script.append("Pop")
        del active["outer"]
        ask("Explain", x, y)
    source = "!(bind! &s (new-space))\n" + "".join(f"!(add-atom &s {show(a)})\n" for a in aliases)
    source += f"!(Report (eq:batch &s {show(tuple(script))}))\n"
    [((tag, results),)] = execute(binary, work, mode, source)
    if tag != "Answers" or len(results) != len(expected):
        raise AssertionError(tag)
    checked = 0
    for (a, b, equal, context, core), answer in zip(expected, results):
        if not equal:
            if answer != "NoEquality":
                raise ValueError((a, b, context, answer))
            continue
        result, support = replay(answer, aliases, context)
        if result != (a, b):
            raise AssertionError((a, b, answer))
        if core:
            for j in range(len(support)):
                smaller = partition(terms, support[:j] + support[j+1:])
                if smaller[a] == smaller[b]:
                    raise AssertionError(("redundant premise", answer))
        checked += 1
    print(f"PASS: {mode} {len(results)} scoped queries, {checked} independent derivations")


def held_terms(binary, work, mode):
    source = r"""
!(bind! &s (new-space))
!(let (Answers ($p)) (eq:batch &s ((Explain (+ 3 4) (+ 3 4))))
    (Report (eq:batch &s ((Check (+ 3 4) (+ 3 4) $p) (Check 7 7 $p)))))
!(let $p (eq:explain &s (+ 3 4) (+ 3 4))
    (Report (eq:check &s (+ 3 4) (+ 3 4) $p) (eq:check &s 7 7 $p)))
!(let $p (eq:core &s (+ 3 4) (+ 3 4))
    (Report (eq:check &s (+ 3 4) (+ 3 4) $p) (eq:check &s 7 7 $p)))
!(Report (eq:same &s (+ 3 4) 7) (eq:explain &s (+ 3 4) 7))
!(let $live (new-space)
    (Report (eq:batch &s ((Explain $live $live)))
            (eq:batch &s ((Explain (box $live) (box $live))))))
"""
    (batch,), explain, core, comparison, live = execute(binary, work, mode, source)
    if batch != ("Answers", ("EqVerified", "EqRejected")):
        raise AssertionError(batch)
    for pair in (explain, core):
        if [v.lower() for v in pair] != ["true", "false"]:
            raise AssertionError(pair)
    if comparison[0].lower() != "true" or comparison[1] != "NoEquality":
        raise AssertionError(comparison)
    if live != ("InvalidCommand", "InvalidCommand"):
        raise AssertionError(live)
    print(f"PASS: {mode} proofs retain the written application through replay")


def mutations(binary, work, mode):
    source = r"""
!(bind! &s (new-space))
!(add-atom &s (=e a b c))
!(add-atom &s (=e> (f a) k))
!(Report (eq:check &s b a (EqProof ((eq-occ 0 0 a b) (sym 0)) 1))
         (eq:check &s a b (EqProof ((eq-occ 0 1 a b)) 0))
         (eq:check &s a b (EqProof ((eq-occ 0 0 b a)) 0))
         (eq:check &s a b (EqProof ((sym 1) (eq-occ 0 0 a b)) 1))
         (eq:check &s a c (EqProof ((eq-occ 0 0 a b) (refl c) (trans 0 1)) 2))
         (eq:check &s (g a) (f b) (EqProof ((refl f) (eq-occ 0 0 a b) (cong (0 1))) 2))
         (eq:check &s a a (EqProof ((refl b) (refl a)) 1))
         (eq:check &s a b (EqProof ((hyp branch a b)) 0)))
!(Report (eq:batch &s (Push (Assume local c d)
           (Check c d (EqProof ((hyp local c d)) 0)) Pop
           (Check c d (EqProof ((hyp local c d)) 0))))
         (eq:batch &s (Pop)) (eq:batch &s ((Assume t a c) (Assume t b d))))
!(let* (($proof (eq:explain &s k (f c)))
        ($_extra (add-atom &s (unrelated z)))
        ($same (eq:check &s k (f c) $proof))
        ($_drop (remove-atom &s (=e a b c))))
    (Report $same (eq:check &s k (f c) $proof) (eq:explain &s k (f c))))
!(bind! &m (new-space))
!(add-atom &m (=e (f a) c))
!(add-atom &m (=e (f b) c))
!(add-atom &m (row c c))
!(add-atom &m (row c c))
!(add-atom &m (row c (f a)))
!(Report (collapse (match &m (row (f $x) (f $x)) $x))
         (collapse (let (Match $raw $instance $x $proof)
                     (eq:ematch &m (row (f $x) (f $x)) $x)
                     (Pair $x (eq:check &m $instance $raw $proof)))))
!(bind! &law (new-space))
!(add-atom &law (=e (f $x) (g $x)))
!(add-atom &law (=e (h (g $x)) (u $x)))
!(add-atom &law (=e a b))
!(let* (($short (eq:derive &law (h (f a)) (u b) 1))
        ($proof (eq:derive &law (h (f a)) (u b) 2))
        ($yes (eq:verify &law (h (f a)) (u b) $proof))
        ($no (eq:verify &law (h (f a)) (u c) $proof))
        ($_cut (remove-atom &law (=e (f $y) (g $y)))))
    (Report $short $yes $no (eq:verify &law (h (f a)) (u b) $proof)
       (eq:same &law (h (f a)) (u b))))
"""
    outcomes = execute(binary, work, mode, source)
    def truth(values):
        return [v.lower() for v in values]
    first, scope, edit, (raw, matched), derived = outcomes
    if truth(first) != ["true"] + ["false"] * 7:
        raise ValueError(first)
    if scope != (("Answers", ("EqVerified", "EqRejected")), "UnbalancedScope", "DuplicateAssumption"):
        raise ValueError(scope)
    if truth(edit) != ["true", "false", "noequality"]:
        raise ValueError(edit)
    if raw or sorted((v, ok.lower()) for tag, v, ok in matched if tag == "Pair") != [
            (v, "true") for v in "aaabbb"] or len(matched) != 6:
        raise ValueError((raw, matched))
    if derived[0] != ("NoDerivation", "Limited") or truth(derived[1:]) != ["true", "false", "false", "false"]:
        raise ValueError(derived)
    print(f"PASS: {mode} forged proofs, popped assumptions, edits and compound e-matches")


def order_and_numbers(binary, work, mode):
    source = r"""
!(bind! &s (new-space))
!(add-atom &s (=e 1 a))
!(add-atom &s (=e (f 2) b))
!(let* (($p (eq:explain &s (f 2.0) b)) ($q (eq:explain &s 1.0 a)))
    (Report (eq:same &s (f 2.0) b) (eq:check &s (f 2.0) b $p)
            (eq:same &s 1.0 a) (eq:check &s 1.0 a $q)))
!(let* (($kb (gc:start oldest (((pos (eq (f a) a))))))
        ($e (new-space))
        ($_rule (add-atom $e (=e> (gc:c a) (gc:t f ((gc:c a))))))
        ((Decrease $best $proof) (eu:decrease $kb $e (gc:t f ((gc:c a))))))
   (Report (eq:norm $e (gc:c a)) $best
           (eq:check $e (gc:t f ((gc:c a))) $best $proof)
           (eu:decrease $kb $e $best)))
!(bind! &law (new-space))
!(add-atom &law (=e (u $x) (v $y)))
!(let* (($p (eq:derive &law (u a) (v b) 1))
        ($one (eq:derive &law (u a) c 1)))
   (Report (eq:verify &law (u a) (v b) $p) $one (eq:closure &law ((u $open)) 1)))
!(bind! &joint (new-space))
!(add-atom &joint (=e (s $x $y) (t $y $z)))
!(let* (($bad (eq:derive &joint (s a b) (t c d) 1))
        ($_edit (add-atom &joint (=e b c)))
        ($good (eq:derive &joint (s a b) (t c d) 1)))
    (Report $bad (eq:verify &joint (s a b) (t c d) $good)))
"""
    numeric, (preferred, best, ok, answer), joint, shared = execute(binary, work, mode, source, atp=True)
    expected = "true" if mode == "he" else "false"
    if [v.lower() for v in numeric] != [expected] * 4:
        raise AssertionError(numeric)
    if (preferred != ("gc:t", "f", (("gc:c", "a"),)) or best != ("gc:c", "a")
            or ok.lower() != "true" or answer != "Unchanged"):
        raise AssertionError((preferred, best, ok, answer))
    if (joint[0].lower() != "true" or joint[1:] != (("NoDerivation", "Fixed"), "OutsideGrounding")
            or shared[0] != ("NoDerivation", "Fixed") or shared[1].lower() != "true"):
        raise AssertionError((joint, shared))
    print(f"PASS: {mode} numeric classes, KBO extraction and joined trigger variables")


def units(binary, work, mode, root):
    files = [(ROOT / "tests/atp/problems" / (f + ".p"), expected)
             for f, expected in (("superposition_unit", True),
                                 ("superposition_unit_satisfiable", False),
                                 ("equality_transitivity", True),
                                 ("equality_transitivity_satisfiable", False))]
    if root:
        files += [(root / "Problems" / n[:3] / (n + ".p"), True)
                  for n in ("COL002-4", "HEN001-5", "LDA007-3", "SYN080-1", "SYN083-1", "TOP049-1")]
    library = f"(TPTP:LibraryRoot {json.dumps(str(root))})" if root else "TPTP:NoLibraryRoot"
    lines = []
    for path, _ in files:
        args = f"{json.dumps(str(path))} {library}"
        lines.append(f'''!(let $p (eu:prove {args} 3)
          (case $p
            (((UnitRefutation $_s $_n $_t) (Report (eu:check {args} $p)))
             ($miss (Report $miss)))))''')
    results = execute(binary, work, mode, "\n".join(lines), atp=True)
    for (path, expected), (outcome,) in zip(files, results, strict=True):
        if expected and outcome.lower() != "true":
            raise ValueError((path, outcome))
        if not expected and outcome != ("NoUnitRefutation", "Fixed"):
            raise ValueError((path, outcome))
    print(f"PASS: {mode} {len(files)} unit proofs and controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--tptp", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cetta-equality-") as directory:
        for lane in ("petta", "he"):
            for test in (branch_test, held_terms, mutations, order_and_numbers):
                test(args.binary.resolve(), Path(directory), lane)
            units(args.binary.resolve(), Path(directory), lane, args.tptp.resolve() if args.tptp else None)
