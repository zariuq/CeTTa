#!/usr/bin/env python3
"""Verify answers and prior effects of a private counted match."""

import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile


SETUP = """(item 4)
(item 5)
(= (receiver) (let $ignored (add-atom &self (event recv)) &self))
(= (wrap $x) (W $x))
(= (emit $x) (let $ignored (add-atom &self (event $x)) $x))
(= (get-items $ignored) (collapse (match &self (item $x) $x)))
(= (get-more $ignored) (collapse (match (receiver) (item $x) (wrap $x))))
(= (relay $x) (get-items $x))
(= (nested) (get-items (emit inner)))
"""


def cases():
    yield "(collapse (match (receiver) (item $x) (wrap $x)))", [2], "recv"
    yield "(collapse (match (receiver) (item $x) (emit $x)))", [2], "recv 4 5"
    yield "(collapse (match (receiver) (missing $x) (emit $x)))", [0], "recv"
    yield "(collapse (match &self (item $x) (wrap $x)))", [2], ""
    yield "(collapse (match &self (item $x) $x))", [2], ""
    yield "(get-items ok)", [2], ""
    yield "(get-items (emit arg))", [2], "arg"
    yield "(get-more (emit arg))", [2], "arg recv"
    yield "(get-more (empty))", [], ""
    yield "(get-more (superpose (a b)))", [2, 2], "recv recv"
    yield "(relay (superpose (a a b)))", [2, 2, 2], ""
    yield "(nested)", [2], "inner"


def run(binary, profile, source, reference, fuel=None):
    cmd = [binary, "--lang", *profile.split()]
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    result = subprocess.run(cmd + ["/dev/stdin"], text=True, input=source, capture_output=True,
                            env={**os.environ, "CETTA_MATCH_COUNT_REFERENCE": str(int(reference))})
    return result.returncode, result.stdout.splitlines(), result.stderr


LEXICAL = """(edge a 1) (edge a 2) (edge b 2) (edge b 2)
(color a red) (color b blue)
!(let $k a (let $r (collapse (match &self (edge $k $v) $v)) (size-atom $r)))
!(let $v 2 (let $r (collapse (match &self (edge $k $v) $k)) (size-atom $r)))
!(let $k missing (let $r (collapse (match &self (edge $k $v) $v)) (size-atom $r)))
!(let* (($k b) ($v 2) ($r (collapse (match &self (edge $k $v) $v)))) (size-atom $r))
!(let $v 1 (let $r (collapse (match &self (, (edge $k $v) (color $k $c)) $c)) (size-atom $r)))
!(let $space &self (let $v 1 (let $r (collapse (match $space (edge $x $v) $x)) (size-atom $r))))
!(let $n 2 (let $r (collapse (match &self (edge $k $n) $n)) (sort-atom $r)))
!(let $r (collapse (match &self (edge $k $v) $v)) (size-atom $r))
"""


def compare_he(binary, rust):
    facts = ["", "(item ok)", "(item ok)\n(item ok)", "(item (emit data))",
             "(item (empty))", "(item (superpose (a b)))"]
    inputs = ["ready", "(emit before)", "(superpose (x y))", "(empty)"]
    spaces = ["&self", "(receiver)", "(emit bad)"]
    templates = ["$x", "(wrap $x)", "(emit value)", "(empty)", "(superpose (1 2))"]
    comparisons = 0
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "count.metta"
        for rows, space, template, arg in product(facts, spaces, templates, inputs):
            program = f"""{rows}
(= (receiver) (let $ignored (println! recv) &self))
(= (wrap $x) (W $x))
(= (emit $x) (let $ignored (println! $x) $x))
(= (answers $arg) (collapse (match {space} (item $x) {template})))
!(let $r (answers {arg}) (size-atom $r))
"""
            path.write_text(program)
            reference = subprocess.run([rust, path], text=True, capture_output=True, check=True)
            if reference.stderr or not reference.stdout.strip():
                raise AssertionError((program, reference.stdout, reference.stderr))
            for profile in ("he", "he --profile he-dtt"):
                lines = reference.stdout.splitlines()
                # Ordinary HE suppresses the printed empty answer packet.
                if profile == "he" and lines[-1:] == ["[]"]:
                    lines = lines[:-1]
                for disabled in (False, True):
                    result = run(binary, profile, program, disabled)
                    if result != (0, lines, ""):
                        raise AssertionError((profile, disabled, program, lines, result))
                    comparisons += 1
    print(f"PASS: {comparisons} ordered direct effect and answer comparisons against Rust HE")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--rust-he", type=Path, help="also run generated comparisons against Rust HE")
    args = parser.parse_args()
    args.binary = args.binary.resolve()
    if args.rust_he:
        compare_he(args.binary, args.rust_he.resolve())
    checks = 0
    for profile in ("he", "he --profile he-dtt", "petta"):
        he = profile.startswith("he")
        if he:
            # A count must see the same outer bindings as materialization.
            # The last query leaves both variables genuinely unbound.
            expected = ["[2]", "[3]", "[0]", "[2]", "[1]", "[1]", "[(2 2 2)]", "[4]"]
            for reference in (False, True):
                result = run(args.binary, profile, LEXICAL, reference)
                if result != (0, expected, ""):
                    raise AssertionError((profile, "lexical bindings", reference, result))
                checks += 1
        specific = [
            ("(collapse (match (emit bad) (item $x) $x))", [int(he)], "bad"),
            ("(collapse (match &missing (item $x) $x))", [int(he)], ""),
        ]
        if he:
            specific.extend([("(get-items Empty)", [], ""),
                             ("(get-items (box Empty))", [], "")])
        for producer, expected, events in [*cases(), *specific]:
            src = SETUP + f"!(let $xs {producer} (size-atom $xs))\n"
            src += "!(collapse (match &self (event $x) $x))\n"
            lines = list(map(str, expected))
            if he:
                lines = ["[" + ", ".join(lines) + "]"] if lines or "dtt" in profile else []
            event_list = f"({events})"
            lines.append(f"[{event_list}]" if he else event_list)
            for reference in (False, True):
                result = run(args.binary, profile, src, reference)
                if result != (0, lines, ""):
                    raise AssertionError((profile, producer, reference, lines, result))
                checks += 1
        if he:
            trace = """(only ok)
(= (observed) (let $v (println! receiver) &self))
(= (emit-value $x) (let $v (println! visit) $x))
(= (produce $ignored) (collapse (match (observed) (only $x) (emit-value $x))))
!(let $r (produce (superpose (a b))) (size-atom $r))
"""
            # Observe the order directly. Reading back identically labelled
            # events from a bag can group equal facts together.
            for reference in (False, True):
                result = run(args.binary, profile, trace, reference)
                exact = (0, ["receiver", "visit", "receiver", "visit", "[1, 1]"], "")
                if result != exact:
                    raise AssertionError((profile, "effect order", result))
                recorded = trace.replace("(println! receiver)", "(add-atom &self (event recv))")
                recorded = recorded.replace("(println! visit)", "(add-atom &self (event value))")
                recorded += "!(collapse (match &self (event $e) $e))"
                readback = run(args.binary, profile, recorded, reference)
                if readback != (0, ["[1, 1]", "[(recv value recv value)]"], ""):
                    raise AssertionError((profile, "stored event order", readback))
                checks += 1
                error_call = SETUP + "!(let $r (get-items (Error e oops)) (size-atom $r))"
                error = run(args.binary, profile, error_call, reference)
                if error != (0, ["[(Error e oops)]"], ""):
                    raise AssertionError((profile, "argument error", error))
                checks += 2
            src = SETUP + "!(let $xs (get-more (emit arg)) (size-atom $xs))\n"
            src += "!(collapse (match &self (event $x) $x))\n"
            # Both ways of counting spend alike: with too little fuel nothing is
            # printed, and from the first that suffices on the whole answer.
            least = None
            for fuel in (*range(1, 65), 128, 256):
                x = run(args.binary, profile, src, False, fuel)
                y = run(args.binary, profile, src, True, fuel)
                if least is None and x[0] == 0:
                    least = fuel
                expected = ((0, ["[2]", "[(arg recv)]"], "") if least else
                            (1, [], "error: observation incomplete: fuel-exhausted\n"))
                if not x == y == expected:
                    raise AssertionError((profile, fuel, x, y, expected))
                checks += 1
            # Each of the first expression's eleven calls (three lets, two
            # add-atoms, get-more, emit, collapse, match, receiver, size-atom)
            # costs a step or more, and all together no more than they do now.
            if not 11 <= least <= 41:
                raise AssertionError((profile, "least fuel", least))
    print(f"PASS: {checks} counted match checks preserve strict inputs, effects and duplicate calls")


if __name__ == "__main__":
    main()
