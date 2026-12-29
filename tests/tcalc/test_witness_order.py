#!/usr/bin/env python3
"""Check witness-only exchange hints, the original fallback and proof receivers."""
import argparse
import json
from pathlib import Path
import tempfile

from check_transform_corpus import COMPILER, FIXTURES, order_projection
from direct_observations import Exhausted, Incomplete, Probe, no_answer, one
from guest_transform import render
from test_gslt_diagnostics import invoke
from test_proof_families import METHODS
from transform_program import check_program


def compile_images(options, folder):
    source = folder / "methods.module"
    source.write_text(METHODS.replace("same(S,S);", "same(S,S); found(S); through(S);")
                      .replace("Match .", 'Known . |- found("A");\n'
                               '      Via . p:S,q:S | found(p), [S] p == q |- through(q);\n'
                               '      Match .'))
    args = f'{json.dumps(str(source))} "" LNil'
    commands = {"ordinary": f"(gslt:compile-transform {args})",
                "discovery": f"(gslt:compile-recording {args})",
                "statement": f"(corpus:proof-file {args} check-statement () none)",
                "receiver": f"(gslt:compile-with-proofs {args})"}
    script = [f'!(import! &self "{COMPILER}")', f'!(import! &self "{FIXTURES / "direct_probes.metta"}")']
    paths = {}
    for key, command in commands.items():
        path = folder / (key + ".tcalc")
        paths[key] = path
        script.append(f'''!(println! (case {command}
  (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(path))} $text) (+ $rules $n)))
   ($other $other))))''')
    counts = invoke(options.binary, "--lang", options.language, "--profile", "extended",
                    "--no-results", "-e", "\n".join(script)).splitlines()
    result = {}
    for (key, path), count in zip(paths.items(), counts, strict=True):
        page = path.read_text()
        check_program(page, source, key, int(count))
        assert "witness.exchange" not in page
        result[key] = page
    return result


def compare(options, folder):
    pages = compile_images(options, folder)
    # Force selection of a fresh shortcut label without hiding any
    # original transform. The ordinary order must add no occurrences.
    original = pages["ordinary"] + '(transform "witness.exchange" (take (unused)) (make (untouched)))\n'
    base = folder / "methods.tcalc"
    plain = order_projection(options, base, original)
    search = order_projection(options, base, original, witness=True)
    assert '"witness.exchange_"' in search and '"witness.exchange_"' not in plain
    probe = Probe(options.binary, base, 10000, 15, None, "Match", "first")
    value = '("A")'
    redex = '("Ap" ("S") ("S") ("Lam" ("S") ("S") (v. v)) ("A"))'
    reverse = f'(goal (same {value} {redex}) (@ (answer yes)))'
    found = probe.witness("reverse", search, reverse)
    assert '"witness.exchange_"' in found.steps and "forward.0.Beta" in found.steps
    probe.invalid("forged", search, reverse, found.steps.replace('"witness.exchange_"', '"witness.exchange"'))
    early = probe.witness("early", search, f'(goal (through {redex}) (@ (answer yes)))')
    assert '"witness.exchange_.before"' in early.steps and '"Known"' in early.steps
    probe.selection = "shortest"
    forward = f'(goal (same {redex} {value}) (@ (answer yes)))'
    natural = probe.witness("forward", search, forward)
    assert '"witness.exchange_"' not in natural.steps and "equality.next" in natural.steps

    recorder = order_projection(options, base, pages["discovery"], witness=True)
    reader = order_projection(options, base, pages["statement"], witness=True)
    proof = probe.witness("record", recorder, f'(goal (same {value} {redex} $p) (@ (answer $p)))', None)
    root, a, b = one(proof.answer)
    assert root == '"proof:Match"' and render(a) == value and render(b) == redex
    request = f'(goal (same {proof.answer} {value} {redex}) (@ (answer yes)))'
    probe.witness("read", reader, request)
    probe.require("wrong", pages["statement"], request.replace("proof:Match", "proof:Other"), False)
    probe.require("changed", pages["statement"], f'(goal (same {proof.answer} {value} {value}) (@ (answer yes)))', False)
    # The unmodified proof-only reader can synthesize both statement
    # fields of a forward witness without an orientation hint.
    query = f'(goal (same ("proof:Match" {redex} {value}) $x $y) (@ (answer ($x $y))))'
    probe.witness("synthesize", pages["receiver"], query, f'({redex} {value})')
    return pages, search


def incomplete(binary):
    # A non-pattern input asks for an unavailable unification decision.
    program = '(step one) (transform "open" (take (test (x. (@apply $f ("App" x))))) (make (answer yes)))'
    no_answer(binary, program, '(other)', 1000, 5)
    for budget, exception in [(1000, Incomplete), (1, Exhausted)]:
        try:
            no_answer(binary, program, '(test (x. ("A")))', budget, 5)
        except exception:
            continue
        raise AssertionError("an open decision counted as finite absence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--timeout", type=float, default=75)
    options = parser.parse_args()
    options.binary = options.binary.resolve(strict=True)
    options.work.mkdir(exist_ok=True, parents=True)
    incomplete(options.binary)
    with tempfile.TemporaryDirectory(dir=options.work.resolve()) as directory:
        previous = None
        for options.language in ("petta", "he"):
            folder = Path(directory) / options.language
            folder.mkdir()
            result = compare(options, folder)
            assert previous is None or previous == result
            previous = result
    print("Both hosts agreed on the witness strategy, fallbacks and statement controls.")


if __name__ == "__main__":
    main()
