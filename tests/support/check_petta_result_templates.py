#!/usr/bin/env python3
"""Exercise automatic result reuse against independent freshening and effect controls."""

import argparse
import os
from pathlib import Path
import re
import subprocess


SOURCE = """!(bind! &events (new-space))
(= (fresh) $v)
(= (expand $t) (walk () $t))
(= (walk $env $t)
    (if (== (get-metatype $t) Expression)
        (let (bind $name $body) $t
            (let $local (fresh)
              (binder $local (walk (cons-atom ($name $local) $env) $body))))
        (read-local $env $t)))
(= (read-local $env $key)
    (if (== $env ()) $key
        (let (($name $local) $rest) ((car-atom $env) (cdr-atom $env))
            (if (== $name $key) $local (read-local $rest $key)))))
"""
CALL = "(expand (quote (bind red (bind blue red))))"
WRITE = "(= (red $v) (let $_ (add-atom &events (called red)) (changed $v)))"
REFERENCE = "CETTA_PETTA_RESULT_TEMPLATE_REFERENCE"


def program(steps, definitions=SOURCE):
    bindings = " ".join(f"($x{i} {step})" for i, step in enumerate(steps))
    answers = " ".join(f"$x{i}" for i, step in enumerate(steps) if step.startswith("(expand "))
    return (definitions + f"\n!(let* ({bindings}) (batch {answers}))\n"
            "!(collapse (match &events (called $x) $x))\n")


def batch(indices):
    # Every call makes two binders with distinct identities despite their
    # identical source spelling. An index selects the bound occurrence.
    parts = []
    for i, index in enumerate(indices):
        name = f"$V{2 * i + index}" if isinstance(index, int) else index
        parts.append(f"(binder $V{2 * i} (binder $V{2 * i + 1} {name}))")
    return "(batch " + " ".join(parts) + ")"


def run(binary, profile, source, stats, reference=False, stress=False, fuel=None):
    cmd = [binary, "--lang", *profile]
    if stats:
        cmd.append("--emit-runtime-stats")
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    env = dict(os.environ, **{REFERENCE: str(int(reference))})
    if stress:
        env["CETTA_PETTA_COLLECT_STRESS"] = "1"
    result = subprocess.run(cmd + ["-e", source], capture_output=True, text=True,
                            timeout=45, env=env)
    counters = {key: int(count) for key, count in
                re.findall(r"^runtime-counter petta-result-(\S+) (\d+)$", result.stderr, re.M)}
    errors = re.sub(r"^runtime-counter .*\n", "", result.stderr, flags=re.M)
    return (result.returncode, result.stdout.splitlines(), errors), counters


def check_order(binary, profile, stats):
    # The second created variable occurs first in the answer. An observer
    # can also compare variables belonging to distinct returns. Recovering
    # the operator from a Space must respect the same boundary.
    definitions = SOURCE.replace("(= (expand $t) (walk () $t))", """
(= (expand $t) (build $t))
(= (build $t)
    (let $dummy (walk () $t)
        (let $a (fresh)
            (let $b (fresh) (cons-atom $b (cons-atom $a ()))))))""")
    calls = " ".join(f"($x{i} {CALL})" for i in range(5))
    joined = "(append $x0 (append $x1 (append $x2 (append $x3 $x4))))"
    count = 0
    for extra, operands, operation in (
        ("", "$x4", "(msort $items)"),
        ("", joined, "(msort $items)"),
        ("(= (ordered $xs) (msort $xs))", joined, "(ordered $items)"),
        ("", joined, '(let $op (sread "msort") ($op $items))'),
        ('(= (operator) (sread "msort"))', joined, "(let $op (operator) ($op $items))"),
        ("!(bind! &ops (new-space))\n!(add-atom &ops (op msort))", joined,
         "(let $op (match &ops (op $k) $k) ($op $items))"),
    ):
        source = (definitions + extra + f"\n!(let* ({calls} ($items {operands}) "
                  f"($sorted {operation})) (out $items $sorted))")
        for stress in (False, True):
            oracle, _ = run(binary, profile, source, stats, reference=True, stress=stress)
            actual, counts = run(binary, profile, source, stats, stress=stress)
            if oracle[0] or oracle[2] or not oracle[1] or actual != oracle:
                raise AssertionError((profile, stress, operation, oracle, actual))
            if operands == "$x4" and oracle[1][-1] != "(out ($V0 $V1) ($V1 $V0))":
                raise AssertionError((profile, stress, oracle))
            if stats and (counts["reuse"] or not counts["family-decline"]):
                raise AssertionError((profile, "observable term order", counts))
            count += 1
    return count


def check_declined_path(binary, profile, stats):
    # The column name in operator position is determined during execution.
    # A refused recording carries no information about the record itself.
    root = Path(__file__).resolve().parents[2]
    source = (root / "benchmarks/inference_cost_axes/record_cells.metta").read_text()
    for ref in (True, False):
        actual, counts = run(binary, profile, source, stats, reference=ref)
        if actual != (0, ["done"], ""):
            raise AssertionError((profile, "column aliases", actual))
        if stats and not ref:
            if counts["observe"] != 1 or counts["path-decline"] != 1 or counts["reuse"]:
                raise AssertionError((profile, "repeated path refusal", counts))
    return 2


def check_replacement(binary, profile, stats):
    # Exercise more distinct keys than there are cache lines. Bind the
    # local of one ordinary and one reused answer to different symbols,
    # then read the two aliases through the original syntax.
    count = 650
    keys = " ".join(f"k{i}" for i in range(count))
    source = SOURCE + """
(= (round $k)
   (let* (($t (bind $k (bind blue $k)))
          ($a (expand $t))
          ($b (expand $t))
          ($c (expand $t))
          ((binder $x (binder $y $u)) $b)
          ((binder $m (binder $n $v)) $c)
          ($x before) ($m after))
     (if (== $u before) (if (== $v after) 1 0) 0)))
(= (scan $names $acc)
    (if (== $names ()) $acc
       (let $one (round (car-atom $names)) (scan (cdr-atom $names) (+ $acc $one)))))
""" + f"!(scan (quote ({keys})) 0)"
    for reference in (False, True):
        actual, counts = run(binary, profile, source, stats, reference=reference, stress=True)
        if actual != (0, [str(count)], ""):
            raise AssertionError((profile, "replacement", actual))
        if stats and not reference and counts["reuse"] < count:
            raise AssertionError((profile, "no turnover", counts))
    return 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--stats", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    total = 0
    for profile in (["petta"], ["petta", "--profile", "extended"], ["petta@1.0.6"]):
        def check(name, steps, expected, definitions=SOURCE, *, positive=(), negative=(),
                  fuel=None):
            nonlocal total
            source = program(steps, definitions)
            oracle, off = run(binary, profile, source, args.stats, reference=True, fuel=fuel)
            if any(off.values()):
                raise AssertionError((profile, name, "reference observed a call", off))
            if expected is not None and oracle != (0, expected, ""):
                raise AssertionError((profile, name, "independent answer", oracle, expected))
            for stress in (False, True):
                actual, counts = run(binary, profile, source, args.stats, stress=stress, fuel=fuel)
                if actual != oracle:
                    raise AssertionError((profile, name, stress, oracle, actual))
                if args.stats:
                    for key in positive:
                        if not counts.get(key):
                            raise AssertionError((profile, name, stress, key, counts))
                    for key in negative:
                        if counts.get(key):
                            raise AssertionError((profile, name, stress, key, counts))
                total += 1
            return oracle

        check("distinct binders", [CALL] * 5, [batch([0] * 5), "()"],
              positive=("observe", "save", "reuse"))
        inner = CALL.replace("blue red", "blue blue")
        shadow = CALL.replace("blue red", "red red")
        check("key and shadowing", [CALL, inner, shadow] * 4,
              [batch([0, 1, 1] * 4), "()"], positive=("reuse",))
        # These integers collide in atom_hash_leaf_compute. An alternating
        # stream can trigger attempts but cannot obtain the other key's answer.
        lo, hi = "1", "150323855362"
        first, second = [CALL.replace("blue red", f"blue {v}") for v in (lo, hi)]
        check("colliding calls", [first, second] * 3, [batch([lo, hi] * 3), "()"],
              positive=("save",), negative=("reuse",))
        check("replace colliding keys", [first] * 3 + [second] * 2 + [first] * 2,
              [batch([lo] * 3 + [hi] * 2 + [lo] * 2), "()"], positive=("save", "reuse"))
        check("negative call becomes effectful",
              [CALL] * 4 + [f"(add-atom &self {WRITE})"] + [CALL] * 3 +
              [f"(remove-atom &self {WRITE})"] + [CALL] * 4,
              [batch([0] * 4 + ["red"] * 3 + [0] * 4), "(red red red)"],
              positive=("invalidate", "path-decline", "reuse"))
        check("effect at computed head", [CALL] * 5,
              [batch(["red"] * 5), "(red red red red red)"], SOURCE + WRITE,
              positive=("path-decline",), negative=("reuse", "save"))
        check("effect in callee", [CALL] * 4,
              [batch([0] * 4), "(fresh fresh fresh fresh fresh fresh fresh fresh)"],
              SOURCE.replace("(= (fresh) $v)",
                             "(= (fresh) (let $_ (add-atom &events (called fresh)) $v))"),
              positive=("family-decline",), negative=("reuse",))
        check("independent publication", [CALL] * 4 + ["(add-atom &events (called other))"] +
              [CALL] * 4, [batch([0] * 8), "(other)"], positive=("reuse",),
              negative=("invalidate",))
        check("caller variable", [CALL.replace("blue", "$outside")] * 4,
              [batch([0] * 4), "()"], negative=("reuse",))
        check("empty", [CALL] * 4, ["()"], SOURCE.replace("(= (fresh) $v)", "(= (fresh) (empty))"),
              negative=("reuse",))
        multiple = check("new alternative", [CALL] * 4 + ["(add-atom &self (= (expand $x) another))"] +
                         [CALL] * 2, None, positive=("reuse",))
        if (multiple[0] or multiple[2] or len(multiple[1]) != 5 or
                [s.count("another") for s in multiple[1]] != [0, 1, 1, 2, 0]):
            raise AssertionError((profile, "product of choices", multiple))
        total += check_order(binary, profile, args.stats)
        total += check_replacement(binary, profile, args.stats)
        total += check_declined_path(binary, profile, args.stats)
        for fuel in (1, 16, 200, 10000):
            check("metered", [CALL] * 4, None, negative=("observe", "reuse"), fuel=fuel)
    print(f"PASS: {total} result-template checks with fresh scopes, edits, choices, effects and fuel")


if __name__ == "__main__":
    main()
