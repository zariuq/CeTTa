#!/usr/bin/env python3
"""Dependent judgment alternatives, ordered repeated citations, and relocated replay."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run
from guest_derivations import display, forms


PREFIX = """  Theory FreshPrefix() {
    Types { Marker; Token; }
    Terms { Stamp . |- "stamp" : Token; }
    Judgments { marked(Token); stamped(); }
    Inferences {
      Marked . |- marked("Stamp"());
      Stamped . | with marked("Stamp"()) in {marked("Stamp"())} |- stamped();
    }
  }
  Theory Relocate(base:Data) {
    (FreshPrefix() \\/ (Prelude() \\/ base))"""


def make_variant(source, destination):
    base = source.read_text()
    make = '      Make[n : Nat] |- view(n, "Tag"(n), "Cert"(n, "Tag"(n)));'
    join = "  Theory Relocate(base:Data) {\n    (Prelude() \\/ base)"
    assert make in base and join in base
    added = (
        f'{make}\n      MakeAgain[n : Nat] |- view(n, "Tag"(n), "Cert"(n, "Tag"(n)));'
        '\n      MakeOther[n : Nat] |- view(n, "OtherTag"(n), "Cert"(n, "OtherTag"(n)));'
    )
    destination.write_text(base.replace(make, added, 1).replace(join, PREFIX, 1))


def citation_pair(receipt, view_id, copied_id, copy_rule, expected_args):
    [(kind, *entries)] = forms(receipt)
    assert kind == "derivation" and len(entries) in (2, 3), receipt
    nodes = []
    for entry in entries:
        tag, (sequent, j, args, context), r, fresh, (link, *parents), reads, members = entry
        assert (tag, sequent, link) == ("inference", "sequent", "parents"), entry
        assert (context, fresh, reads, members) == (("context",), ("fresh", "0", "0"), ("reads",), ("members",)), entry
        nodes.append((int(j), display(args), int(r), [int(p) for p in parents]))
    root_j, root_args, root_rule, parents = nodes[-1]
    assert (root_j, root_args, root_rule) == (copied_id, expected_args, copy_rule), nodes
    assert len(parents) == 2 and set(parents) == set(range(1, len(nodes))), nodes
    left, right = nodes[parents[0] - 1], nodes[parents[1] - 1]
    assert left[:2] == (view_id, expected_args) and right[:2] == (view_id, expected_args), nodes
    assert not left[3] and not right[3] and (parents == [1, 1]) == (left[2] == right[2]), nodes
    return left[2], right[2]


def check_theory(binary, work, label, program, zero_name, view_id, copied_id, rules):
    make, make_again, make_other, copy_rule = rules
    zero, one = f'("{zero_name}")', f'("Succ" ("{zero_name}"))'
    def node(j, a, r, p=""):
        return f"(inference (sequent {j} {a} (context)) {r} (fresh 0 0) (parents{p}) (reads) (members))"

    all_proofs = {}
    for idx, n, other_n in (("zero", zero, one), ("one", one, zero)):
        tag, other_tag = f'("Tag" {n})', f'("OtherTag" {n})'
        cert_tag, cert_other = f'("Cert" {n} {tag})', f'("Cert" {n} {other_tag})'
        args_tag, args_other = f"(arguments {n} {tag} {cert_tag})", f"(arguments {n} {other_tag} {cert_other})"

        statuses, trace = query(
            binary, work, f"{label}-{idx}-answers", program, f"(query copied {n})",
            f"(query copied {n} (out {tag} {cert_other}))", f"(query copied {n} (out {other_tag} {cert_tag}))",
        )
        assert statuses == ["(queried copied answered)", "(queried copied refused)", "(queried copied refused)"], trace
        answers = [line.split(" (evidence ")[0] for line in trace if line.startswith("(answer ")]
        assert answers == [f"(answer copied (arguments {tag} {cert_tag})",
                           f"(answer copied (arguments {other_tag} {cert_other})"], trace
        steps = {}
        for line in trace:
            if line.startswith("(evidence "):
                [(_, number, inference, (_, *parents))] = forms(line)
                steps[number] = (inference, parents)
        copies = [parents for inference, parents in steps.values() if inference == "Copy"]
        assert all(left == right for left, right in copies), trace
        assert sorted(steps[left][0] for left, _ in copies) == ["Make", "MakeOther"], trace

        statuses, trace = query(binary, work, f"{label}-{idx}-unbounded", program, f"(derive copied {n})")
        assert statuses == ["(queried copied answered)"], trace
        assert sum(line.startswith("(answer ") for line in trace) == 2 and sum(line.startswith("(derivation ") for line in trace) == 2, trace

        proofs_here = []
        for rank in (2, 3):
            statuses, trace = query(
                binary, work, f"{label}-{idx}-rank{rank}", program,
                f"(derive (copied {n} {tag} {cert_tag}) (proofs {rank}))",
                f"(derive (copied {n} {other_tag} {cert_other}) (proofs {rank}))",
                f"(derive (copied {n} {tag} {cert_other}) (proofs {rank}))",
                f"(derive (copied {n} {other_tag} {cert_tag}) (proofs {rank}))",
            )
            assert statuses == ["(queried copied answered)"] * 2 + ["(queried copied refused)"] * 2, trace
            assert [line for line in trace if line.startswith("(proofs ")] == [
                f"(proofs copied complete (rank {rank}) (count 4))", f"(proofs copied complete (rank {rank}) (count 1))"
            ], trace
            derivs = [line for line in trace if line.startswith("(derivation ")]
            assert len(derivs) == 5 and len(set(derivs)) == 5, trace
            assert {citation_pair(d, view_id, copied_id, copy_rule, args_tag) for d in derivs[:4]} == {
                (make, make), (make, make_again), (make_again, make), (make_again, make_again)
            }, derivs[:4]
            assert citation_pair(derivs[4], view_id, copied_id, copy_rule, args_other) == (make_other, make_other)
            if rank == 2:
                proofs_here = derivs
            else:
                assert sorted(derivs) == sorted(proofs_here), (derivs, proofs_here)

        claims = [f"(copied (arguments {n}) (arguments {tag} {cert_tag}))"] * 4 + [
            f"(copied (arguments {n}) (arguments {other_tag} {cert_other}))"
        ]
        for i, (receipt, claim) in enumerate(zip(proofs_here, claims, strict=True)):
            _, replay = query(binary, work, f"{label}-{idx}-replay-{i}", program, f"(read-judgment {receipt})")
            assert replay == [f"(judgment-proof checked {claim})"], replay

        other_args = f'(arguments {other_n} ("Tag" {other_n}) ("Cert" {other_n} ("Tag" {other_n})))'
        bad_args = f"(arguments {n} {tag} {cert_other})"
        for i, bad in enumerate((
            f"(derivation {node(view_id, args_tag, make)} {node(view_id, args_other, make_other)} {node(copied_id, args_tag, copy_rule, ' 1 2')})",
            f"(derivation {node(view_id, args_tag, make)} {node(copied_id, args_other, copy_rule, ' 1 1')})",
            f"(derivation {node(view_id, bad_args, make)} {node(copied_id, bad_args, copy_rule, ' 1 1')})",
            f"(derivation {node(view_id, args_tag, make)} {node(view_id, other_args, make)} {node(copied_id, args_tag, copy_rule, ' 1 2')})",
        )):
            _, rejected = query(binary, work, f"{label}-{idx}-bad-{i}", program, f"(read-judgment {bad})")
            assert rejected == ["(judgment-proof invalid)"], (i, rejected)

        for name, rule_text, expected_pub, expected_fire in (
            ("unique", "(admit Record (read (submit $n)) (copied $n $v $c) --- (Result $n))",
             [f"(published (Result {n}))"], "(fired submit published)"),
            ("pinned", '(admit Record (read (submit $n)) (copied $n ("Tag" $n) $c) --- (Result $n $c))',
             [f"(published (Result {n} {cert_tag}))"], "(fired submit published)"),
            ("mismatch", '(admit Record (read (submit $n)) (copied $n ("Tag" $n) ("Cert" $n ("OtherTag" $n))) --- (Result $n))',
             [], "(fired submit refused)"),
            ("ambiguous", "(admit Record (read (submit $n)) (copied $n $v $c) --- (Result $n $v $c))",
             [], "(fired submit undecided)"),
        ):
            _, trace = query(binary, work, f"{label}-{idx}-admit-{name}", f"{program}\n{rule_text}\n", f"(fire submit {n})")
            assert [l for l in trace if l.startswith("(published ")] == expected_pub, trace
            assert [l for l in trace if l.startswith("(fired ")] == [expected_fire], trace
        all_proofs[idx] = proofs_here
    return all_proofs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("judgment_telescopes.module").resolve(strict=True)
    library = source.parents[2] / "lib/tcalc_gslt_transform.metta"
    variant, data_path, reloc_path = work / "indexed_alternatives.module", work / "data.tcalc", work / "relocated.tcalc"
    make_variant(source, variant)

    driver = work / "compile-alternatives.metta"
    driver.write_text("\n".join([f"!(import! &self {json.dumps(str(library))})",
                                 compile_theory(variant, "Data", data_path),
                                 compile_theory(variant, "Relocated", reloc_path), ""]))
    assert run(binary, driver).splitlines() == ["true", '(compiled "Data" 7 0)', '(compiled "Relocated" 11 0)']
    data_prog, reloc_prog = data_path.read_text(), reloc_path.read_text()
    assert '(Pi ("Payload" n) (v. (Pi ("Certificate" n v)' in reloc_prog and "(stamped)" in reloc_prog
    assert '(result-sort "Origin" "Index")' in reloc_prog
    data_proofs = check_theory(binary, work, "data", data_prog, "Zero", 0, 1, (0, 1, 2, 3))
    reloc_proofs = check_theory(binary, work, "relocated", reloc_prog, "Origin", 4, 5, (4, 5, 6, 7))

    ordered_data = data_proofs["zero"] + data_proofs["one"]
    ordered_reloc = reloc_proofs["zero"] + reloc_proofs["one"]
    transport = work / "transport-alternatives.metta"
    transport.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library.with_name("tcalc_gslt_transport.metta")))})',
        f'(= (route) (gslt:compile-transform-route {json.dumps(str(variant))} "Data" "Relocate" LNil))',
        *(f'!(gslt:transport-transform-proof (route) {receipt} "")' for receipt in ordered_data), "",
    ]))
    loaded, *images = run(binary, transport).splitlines()
    assert loaded == "true", loaded
    assert len(images) == 10 and all(line.startswith("(Transported ") for line in images), images
    assert sorted(line.removeprefix("(Transported ")[:-1] for line in images) == sorted(ordered_reloc)
    print("Indexed judgment alternatives, ordered repeated citations, and relocated replay passed.")


if __name__ == "__main__":
    main()
