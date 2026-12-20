#!/usr/bin/env python3
"""Move a shared checked proof through a theory interpretation and an extension."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def graph_claim(depth):
    terms = ['("Zero")']
    for _ in range(depth):
        terms.append(f'("Next" {terms[-1]})')

    def endpoints(n):
        return f'("Wait" {terms[n]})', f'("Done" {terms[n]})'

    def witness(n):
        _, end = endpoints(n)
        if n == 0:
            return f'(witness (rewrite "Leaf" (at) {end}))'
        return f'(witness (rewrite "Fork" (at) {end} (premises (proof-ref {n - 1}) (proof-ref {n - 1}))))'

    definitions = "LNil"
    for n in reversed(range(depth)):
        start, end = endpoints(n)
        step = f'(step "Term" {start} {end} {witness(n)})'
        definitions = f'(LCons (ProofDefinition {n} {step}) {definitions})'
    start, end = endpoints(depth)
    return f'(gslt:bind-proof-reading {definitions} (prove "Term" {start} ~> {end} {witness(depth)}))'


def mixed_claim():
    return '''(gslt:bind-proof-reading
  (LCons (ProofDefinition 0 (step "Term" ("Wait" ("Zero")) ("Done" ("Zero"))
    (witness (rewrite "Leaf" (at) ("Done" ("Zero")))))) LNil)
  (prove "Term" ("Begin" ("Zero")) ~>* ("End" ("Zero"))
    (witness
      (prove "Term" ("Begin" ("Zero")) ~> ("Middle" ("Zero"))
        (witness (rewrite "Pass" (at) ("Middle" ("Zero")) (premises (proof-ref 0)))))
      (prove "Term" ("Middle" ("Zero")) ~> ("End" ("Zero"))
        (witness (rewrite "Finish" (at) ("End" ("Zero")) (premises (proof-ref 0))))))))'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    module = here / "proof_graph.module"
    library = here.parents[1] / "lib/tcalc_gslt_theory_maps.metta"
    opening = f"!(import! &self {json.dumps(str(library))})"
    names = ("Source", "Target", "Extended")
    files = {name: work / f"{name}.tcalc" for name in names}
    driver = work / "compile.metta"
    driver.write_text("\n".join((opening, *(compile_theory(module, name, files[name]) for name in names), "")))
    assert run(binary, driver).splitlines()[1:] == [f'(compiled "{name}" 5 0)' for name in names]
    source, target, extended = (files[name].read_text() for name in names)
    depth = 16
    driver = work / "claims.metta"
    driver.write_text("\n".join((opening, f"!{graph_claim(6)}", f"!{graph_claim(depth)}", f"!{mixed_claim()}", "")))
    small, deep, mixed = run(binary, driver).splitlines()[1:]

    _, raw = query(binary, work, "small-expanded", source, f"(read-proof {small})")
    assert raw[-1].startswith("(proof checked ") and raw[0].count('(rewrite "Leaf"') == 64, raw[-1]
    _, sharing = query(binary, work, "small-shared", source, f"(read-proof {small} (citations))")
    assert sharing[-1].startswith("(proof checked ") and len(sharing[0]) < len(raw[0]), sharing[-1]
    _, deep_graph = query(binary, work, "deep-shared", source, f"(read-proof {deep} (citations))")
    assert deep_graph[-1].startswith("(proof checked "), deep_graph[-1]
    assert deep_graph[0].startswith("(proof-reading (proof-graph (citations "), deep_graph[0][:180]
    assert deep_graph[0].count('(rewrite "Leaf"') == 1 and deep_graph[0].count('(rewrite "Fork"') == depth
    assert deep_graph[0].count("(proof-ref ") == depth * 2
    reading = deep_graph[0].removeprefix("(proof-reading ")[:-1]
    _, bare_view = query(binary, work, "reading-as-certificate", source, f"(check-proof {reading})")
    assert bare_view[-1].startswith("(proof invalid-witness "), bare_view[-1]
    _, mixed_graph = query(binary, work, "mixed-shared", source, f"(read-proof {mixed} (citations))")
    assert mixed_graph[-1].startswith("(proof checked ") and mixed_graph[0].count("(proof-ref 0)") == 2, mixed_graph
    _, exemplar = query(binary, work, "typed-site", source, '(derive checkedRoute ("Zero"))')
    [receipt_shape] = [line for line in exemplar if line.startswith("(derivation ")]

    location = json.dumps(str(module))
    driver = work / "map.metta"
    driver.write_text(f'''{opening}
(= (mapping) (gslt:check-transform-path-map ({location} "Source") ({location} "Target") LNil
     (interpret (sorts) (operators) (judgments)) "budget=6000"))
(= (image) (gslt:transport-theory-path (mapping) {deep} ""))
(= (typed-source)
   (let* (((derivation
             (computed (sequent $mode $inputs $out $context) $site $evidence)
             (inference (sequent $judgment $goal-in $goal-out $goal-context) $rule $fresh $parents $reads $members))
           (parse {json.dumps(receipt_shape)}))
          ((prove $sort ("Wait" $n) ~> $done $witness) {deep})
          ($from ("Wait" $n)))
     (derivation
       (computed (sequent $mode (arguments $sort $from ~>* $done) $out $context) $site
         (witness (prove $sort $from ~> $done $witness)))
       (inference (sequent $judgment (arguments $n) $goal-out $goal-context) $rule $fresh $parents $reads $members))))
(= (typed-image) (gslt:transport-theory-proof (mapping) (typed-source) ""))
!(image)
!(let (Transported $proof) (image)
   (gslt:transport-transform-proof (gslt:compile-transform-route {location} "Target" "Later" LNil) $proof ""))
!(gslt:transport-theory-path (mapping) {mixed} "budget=6000")
!(typed-source)
!(typed-image)
!(let (Transported $proof) (typed-image)
   (gslt:transport-transform-proof (gslt:compile-transform-route {location} "Target" "Later" LNil) $proof ""))
''')
    mapped, carried, grades, typed, mapped_type, carried_type = run(binary, driver).splitlines()[1:]
    for name, result, program in (("mapped", mapped, target), ("carried", carried, extended), ("grades", grades, target)):
        assert result.startswith("(Transported "), result[:300]
        claim = result.removeprefix("(Transported ")[:-1]
        _, replay = query(binary, work, name, program, f"(check-proof {claim})")
        assert replay[-1].startswith("(proof checked "), replay
        if name != "grades":
            assert claim.count('(rewrite "Prime"') == 1 and claim.count('(rewrite "Merge"') == depth
            assert claim.count("(premises ^") == depth
        else:
            assert '(premises (step "Term" ("Wait" ("Zero"))' in claim, claim
            assert '(premises (prove "Term" ("Wait" ("Zero")) ~>*' in claim, claim
    assert '"Value"' in carried and '("Ready"' in carried
    for label, receipt, program, seed_rule, repeated_rule in (
        ("typed-source", typed, source, "Leaf", "Fork"),
        ("typed-image", mapped_type.removeprefix("(Transported ")[:-1], target, "Prime", "Merge"),
        ("typed-later", carried_type.removeprefix("(Transported ")[:-1], extended, "Prime", "Merge"),
    ):
        assert receipt.startswith("(derivation "), receipt[:330]
        assert receipt.count(f'(rewrite "{seed_rule}"') == 1 and receipt.count(f'(rewrite "{repeated_rule}"') == depth
        _, readings = query(binary, work, f"replay-{label}", program,
                            f"(read-judgment {receipt} (instances scopes computations citations))")
        assert readings[0].startswith("(judgment-proof checked (checkedRoute "), readings[0]
        assert "(proof-graph (citations " in readings[-1] and readings[-1].count("(proof-ref ") == depth * 2
    print(f"Shared reading of {depth} duplicated levels is {len(deep_graph[0])} characters. "
          f"At six levels, the shared and expanded readings are {len(sharing[0])} and {len(raw[0])} characters.")


if __name__ == "__main__":
    main()
