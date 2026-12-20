#!/usr/bin/env python3
"""Check all choices of a bag reply and their continuations in an authored rule."""

import argparse
import json
import re
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import write_goal


def reading(target, witness):
    """Project the ordered rewrite citations, including repeated uses."""
    citations = re.findall(r'\(rewrite "([^"]+)" \(at(?: \d+)*\)', witness)
    return target + ":" + ",".join(citations)


def compare_replies(path, observed):
    """Lean enumerates proofs. CeTTa's successor observation selects one per target."""
    rows = {}
    for line in path.read_text().splitlines():
        if not line.startswith("reply\t"):
            continue
        _, name, count, text = line.split("\t")
        proofs = text.split("|") if text else []
        assert name not in rows and len(proofs) == int(count), line
        if name == "duplicate":
            assert len(proofs) == 2 and proofs[0] == proofs[1], proofs
        if name == "vector-first":
            # The direct compiler turns First into a context port. Its
            # proof contains the child citation at that position.
            assert len(proofs) == 1 and ":First," in proofs[0], proofs
            proofs = [proofs[0].replace(":First,", ":", 1)]
        rows[name] = list(dict.fromkeys(proofs))
    assert rows == observed, (rows, observed)
    print(f"{len(rows)} Lean/CeTTa readings agree on targets and ordered rewrite citations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-output", type=Path, help="output of scripts/CheckScopedReplies.lean")
    opts = parser.parse_args()
    binary, work = opts.cetta.resolve(strict=True), opts.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    src = Path(__file__).with_name("reply_matching.module").resolve(strict=True)
    compiler = src.parents[2] / "lib/tcalc_gslt_transform.metta"
    def compile_source(source, name):
        driver = work / f"{name}.metta"
        dest = work / f"{name}.tcalc"
        driver.write_text(f'!(import! &self {json.dumps(str(compiler))})\n{compile_theory(source, "", dest)}\n')
        output = run(binary, driver).splitlines()
        assert output == ["true", '(compiled "" 6 4)'], output
        return dest.read_text()

    def repeated(member):
        # Change the source once, so every formation of the bare bag
        # gives the same two occurrences.
        variant = work / f"menu-{member}.module"
        text = src.read_text()
        assert text.count('{"A","B"}') == 1
        variant.write_text(text.replace('{"A","B"}', f'{{"{member}","{member}"}}'))
        return compile_source(variant, f"menu-{member}")

    theory = compile_source(src, "rules")
    assert '(context "Tape" 0)' in theory and '(context (Vec "Term") 0)' in theory
    observed = {}

    def ask(name, statement, proof=None, declarations=theory):
        path = write_goal(work, name, declarations, statement, proof)
        return run(binary, "--lang", "tcalc", path).splitlines()

    def choices(tag, head, result, declarations=theory):
        source = f'("{head}")'
        *observations, end = ask(tag, f'(successors "Term" {source})', declarations=declarations)
        assert end.startswith("(successors complete "), end
        assert len(observations) == len(result), observations
        observed[tag] = []
        for entry in observations:
            [expected] = [name for name in result if entry.startswith(f'(successor ("{name}") ')]
            target = f'("{expected}")'
            prefix = f"(successor {target} "
            proof = entry[len(prefix):-1]
            assert '"Offer" (at' in proof
            claim = f'(prove "Term" {source} ~> {target})'
            [checked] = ask(f"{tag}-{expected}", claim, proof, declarations)
            assert checked.startswith("(proof checked "), checked
            observed[tag].append(reading(expected + "()", proof))
        assert {o.split(":", 1)[0] for o in observed[tag]} == {x + "()" for x in result}

    choices("alternatives", "Choose", {"A", "B"})
    choices("later", "Eligible", {"B"})
    choices("neither", "Eligible", set(), repeated("A"))
    # The successor observer reports distinct endpoints. Both bag members
    # still occur in the claim of the cited Offer.
    choices("duplicate", "Eligible", {"B"}, repeated("B"))

    first = '("Tape" ("Test" ("B")) ("A"))'
    later = '("Tape" ("A") ("Test" ("B")))'
    target = '("Tape" ("Ok") ("A"))'
    entry, end = ask("vector-first", f'(successors "Sequence" {first})')
    prefix = f"(successor {target} "
    assert entry.startswith(prefix) and end.startswith("(successors complete "), (entry, end)
    proof = entry[len(prefix):-1]
    assert '(rewrite "Pass" (at 0)' in proof
    [checked] = ask("vector-replay", f'(prove "Sequence" {first} ~> {target})', proof)
    assert checked.startswith("(proof checked "), checked
    observed["vector-first"] = [reading("{Ok(); A()}", proof)]
    # The unqualified vector on both sides of First denotes one
    # operation throughout the update. Each frame keeps its carrier.
    raw_first = first.replace('"Tape"', '(Vec "Term")')
    raw_target = target.replace('"Tape"', '(Vec "Term")')
    raw = f'(prove (Vec "Term") {raw_first} ~> {raw_target})'
    raw_proof, result = ask("vector-raw", raw)
    assert result.startswith("(proof proved ") and '(rewrite "Pass" (at 0)' in raw_proof
    [valid] = ask("vector-raw-replay", raw, raw_proof)
    assert valid.startswith("(proof checked "), valid
    for key, a, b, x, y in (
            ("out", '"Sequence"', '(Vec "Term")', first, target.replace('"Tape"', '(Vec "Term")')),
            ("in", '(Vec "Term")', '"Sequence"', first.replace('"Tape"', '(Vec "Term")'), target)):
        claim = f'(prove (sorts {a} {b}) {x} ~> {y})'
        [result] = ask(f"vector-{key}", claim)
        assert result.startswith("(proof refused "), (key, result)
        for label, witness in (("tape", proof), ("raw", raw_proof)):
            [invalid] = ask(f"vector-{key}-{label}", claim, witness)
            assert invalid.startswith("(proof invalid-witness "), (key, label, invalid)
    [end] = ask("vector-later", f'(successors "Sequence" {later})')
    assert end.startswith("(successors complete "), end
    observed["vector-later"] = []
    wrong = '("Tape" ("A") ("Ok"))'
    forged = proof.replace("(at 0)", "(at 1)").replace(target, wrong)
    [rejected] = ask("vector-wrong-port", f'(prove "Sequence" {later} ~> {wrong})', forged)
    assert rejected.startswith("(proof invalid-witness "), rejected

    allowed = '(relation-table "allowed" (sorts "Term") (tuple ("B")))'
    licensed = theory + allowed
    source = '("Permit" ((Free "Term") "a") ((Free "Term") "b"))'
    goal = f'(prove "Term" {source} ~> ("Result" ("B")))'
    witness, status = ask("combined", goal, declarations=licensed)
    assert status.startswith("(proof proved "), status
    expected = ['(fresh-proof)', '"Offer" (at', '(fact "allowed"', '(scope (sorts "Term")',
                '("Result" ^0)', '(each-proof ', '("Result" ("A"))']
    positions = [witness.index(item) for item in expected]
    assert positions == sorted(positions), witness
    [checked] = ask("combined-replay", goal, witness, licensed)
    assert checked.startswith("(proof checked "), checked
    observed["combined"] = [reading("Result(B())", witness)]
    [not_fresh] = ask("same-name", goal.replace('"b"', '"a"'), declarations=licensed)
    assert not_fresh.startswith("(proof refused "), not_fresh
    observed["same-name"] = []
    empty = theory + '(relation-table "allowed" (sorts "Term"))'
    [no_return] = ask("empty", goal, declarations=empty)
    assert no_return.startswith("(proof refused "), no_return
    observed["empty"] = []
    [missing] = ask("uninterpreted", goal)
    assert missing.startswith("(proof unfinished "), missing
    for name, old, new in (("bad-fact", '(tuple ("B"))', '(tuple ("A"))'),
                           ("wrong-member", '("Result" ("A"))', '("Result" ("B"))'),
                           ("wrong-binder", '("Result" ^0)', '("Result" ("B"))')):
        assert old in witness
        [refused] = ask(name, goal, witness.replace(old, new), licensed)
        assert refused.startswith("(proof invalid-witness "), (name, refused)
    if opts.lean_output:
        compare_replies(opts.lean_output, observed)
    print("All five premise forms compose. Later matches resume and altered evidence fails replay.")


if __name__ == "__main__":
    main()
