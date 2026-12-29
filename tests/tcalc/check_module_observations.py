#!/usr/bin/env python3
"""Read path judgments on both hosts and check their proofs after reordering fields."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_computed_judgments import answers, claims
from check_contextual_gslt import run
from guest_derivations import execute


def change(text, before, after):
    assert before != after and before in text, before
    return text.replace(before, after, 1)


def compile_examples(binary, root, source, work):
    text = source.read_text()
    variants = [
        ("Incoming", "[1,0] Edge", "[0,0] Edge", "permutation"),
        ("Incoming", "[1,0] Edge", "[2,0] Edge", "permutation"),
        ("Incoming", "[1,0] Edge", "[1] Edge", "permutation"),
        ("Incoming", "Edge . State =>", "Edge . Ticket =>", "source sort"),
        ("Incoming", "[1,0] Save", "[0,1] Save", "argument typing"),
        ("Incoming", "start:State", "start:Ticket", "argument typing"),
        ("Incoming", "start:State", "end:State", "repeats a field name"),
        ("Outgoing", "Depart . start:State, end:State", "Depart . from:State, to:State", "cannot map"),
        ("Outgoing", "Await . current:State", "Await . at:State", "cannot map"),
        ("Outgoing", "Await . current:State", "Await . current:Ticket", "argument typing"),
        ("Incoming", 'end:State, start:State |- end "from" start : State',
         'State ::= end:State "from" start:State ![context 1]', "cannot introduce context steps"),
        ("Outgoing", 'start:State, end:State |- start "toward" end : State',
         'State ::= start:State "toward" end:State ![context]', "cannot introduce context steps"),
        ("Incompatible", "  -- Lexical", r'''  Theory Rename(q:Queue) {
    q Replacements { [0,1] Edge . State => Edge . src:State, dst:State |- src "to" dst : State; }
  }
  Theory Incompatible() { let q = Queue() in Rename(q) \/ q }
  -- Lexical''', "join of declarations that collide"),
        ("Collision", "  -- Lexical",
         r'''  Theory Collision() { let q = Queue() in Reverse(q) \/ Forward(q) }
  -- Lexical''', "join of declarations that collide"),
        ("Queue", "visit(State)", "visit(State,State)", "a computed judgment"),
        ("Queue", "via[S,T](S) ~>* (T)", "via[S,T](S) ~>* (T,T)", "a computed judgment"),
        ("Notation", 'layout continue', 'layout sometimes', 'unknown lexical directive'),
        ("Notation", 'interpolation "raw"', 'invent "raw"', 'unknown lexical directive'),
        ("Notation", '"match" ends', '"match" around', 'unknown soft keyword condition'),
    ]
    outputs = {}
    for host in ("petta", "he"):
        folder = work / host
        folder.mkdir(parents=True, exist_ok=True)
        driver = folder / "compile.metta"
        probes = [f'!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_transform.metta"))})']
        targets = {name: folder / f"{name}.tcalc" for name in ("Queue", "Incoming", "Outgoing", "Notation")}
        for name, output in targets.items():
            probes.append(compile_theory(source, name, output))
        # Exercises the abbreviated constructor, a single-block chain,
        # and a shared diamond from the same application occurrence.
        alternate = folder / "legal.module"
        inserted = r'''  Theory Joined() { let q = Queue() in Reverse(q) \/ Reverse(q) }
  Theory Chain() { Queue() Replacements {
    [1,0] Edge . State => Arrived . State ::= end:State "from" start:State;
    Arrived => Depart . State ::= start:State "toward" end:State;
  } }
  -- Lexical'''
        alternate.write_text(change(text, "  -- Lexical", inserted))
        for name in ("Joined", "Chain"):
            targets[name] = folder / f"{name}.tcalc"
            probes.append(compile_theory(alternate, name, targets[name]))
        for i, (name, before, after, _) in enumerate(variants):
            path = folder / f"bad{i}.module"
            path.write_text(change(text, before, after))
            probes.append(compile_theory(path, name, path.with_suffix(".tcalc")))
        driver.write_text("\n".join(probes) + "\n")
        rows = run(binary, "--lang", host, "--profile", "extended", driver).splitlines()[1:]
        assert len(rows) == len(targets) + len(variants), rows
        for row, name in zip(rows, targets):
            assert f'(compiled "{name}" ' in row, (host, row)
        for row, case in zip(rows[len(targets):], variants, strict=True):
            assert case[-1] in row and "(compiled " not in row, (host, case, row)
        outputs[host] = {name: path.read_text() for name, path in targets.items()}
    assert outputs["he"] == outputs["petta"]
    programs = outputs["petta"]
    for field in ("Middle", "Close", "Line", "Indent", "Dedent"):
        assert f'"{field}"' in programs["Notation"]
    assert programs["Joined"] == programs["Incoming"]
    assert '("Depart" ("Sent") ("Done"))' in programs["Chain"]
    return programs["Queue"], programs["Incoming"], programs["Outgoing"]


def ask(binary, program, request, budget=60000):
    return execute(binary, program, f"({request})", budget)


def derived(binary, program, goal):
    result = ask(binary, program, "derive " + goal)
    [proof] = [row for row in result if row.startswith("(derivation ")]
    assert ask(binary, program, "read-judgment " + proof)[0].startswith("(judgment-proof checked ")
    [witness] = claims(result, goal.split()[0])
    return proof, witness


def rejects(binary, program, proof, *changes):
    for before, after in changes:
        altered = change(proof, before, after)
        assert ask(binary, program, "read-judgment " + altered) == ["(judgment-proof invalid)"], altered


def check_paths(binary, program):
    immediate = ask(binary, program, 'query move ("Sent")')
    assert answers(immediate, "move") == {'(arguments ("Held"))'}
    # A cycle gives no further destinations. Each endpoint occurs once.
    cyclic = program + '\n(rewrite "Again" (at "State" ("Done") ~> ("Sent")))'
    for system in (program, cyclic):
        replies = ask(binary, system, 'query visit ("Sent")')
        assert answers(replies, "visit") == {f'(arguments ("{v}"))' for v in ("Sent", "Held", "Done")}
        assert sorted(row.count("(rewrite ") for row in claims(replies, "visit")) == [0, 1, 2]
    for name, goal in (("move", '("Sent") (out ("Done"))'), ("visit", '("Done") (out ("Held"))'),
                       ("via", '("Ticket") ("State") ("Sent") (out ("Done"))'),
                       ("via", '("State") ("Ticket") ("Sent") (out ("Sent"))')):
        assert ask(binary, program, f"derive {name} {goal}") == [f"(queried {name} refused)"]
    assert ask(binary, program, 'query visit ("Sent")', 1) == ["(queried visit incomplete)"]
    proof, witness = derived(binary, program, 'via ("State") ("Ticket") ("Sent") (out ("Receipt"))')
    assert witness.count("(rewrite ") == 3
    rejects(binary, program, proof,
            ('"Ticket"', '"State"'), ('"Complete"', '"Submit"'), ("~>*", "~>"),
            ('("Held") ~> ("Done")', '("Sent") ~> ("Done")'))
    proof, _ = derived(binary, program, 'visit ("Done") (out ("Done"))')
    rejects(binary, program, proof, ('(arguments ("Done"))', '(arguments ("Sent"))'), ("~>*", "~>"))
    # The same sequent number and sorts can occur in an edited presentation.
    single = change(program, "(observe ~>*)", "(observe ~>)")
    assert ask(binary, single, "read-judgment " + proof) == ["(judgment-proof invalid)"]
    # Conversion alone reaches a new spelling. It is not a proper rewrite.
    converted = program + '''
(result-sort "Copy" "State")
(equation "Same" (at "State" ("Done") = ("Copy")))
'''
    proof, witness = derived(binary, converted, 'visit ("Done") (out ("Copy"))')
    assert '(forward "Same" ' in witness and "(rewrite " not in witness
    assert ask(binary, converted, 'query move ("Done")') == ["(queried move refused)"]
    rejects(binary, converted, proof, ("~>*", "~>"))
    # Reversing the equation still permits a path from the copy across sorts.
    _, chain = derived(binary, converted, 'via ("State") ("Ticket") ("Copy") (out ("Receipt"))')
    assert '(reverse "Same" ' in chain and '(rewrite "Confirm" ' in chain
    derived(binary, program, 'visit ("Offer") (out ("Arrived" ("Done") ("Sent")))')


def check_binders(binary, root, module, work, source, target, final):
    _, before = derived(binary, source,
                        'visit ("Save" ("Held") (x. ("Wait" ("Wait" x)))) (out ("Save" ("Held") (y. y)))')
    proof, after = derived(binary, target,
                           'visit ("Resume" (x. ("Wait" ("Wait" x))) ("Held")) (out ("Resume" (y. y) ("Held")))')
    assert before.count("(at 1 0)") == after.count("(at 0 0)") == 2
    rejects(binary, target, proof, ("(at 0 0)", "(at 1 0)"), ("^0", '("Held")'))
    padded = change(proof, "^0", "^" + "0" * 24)
    assert ask(binary, target, "read-judgment " + padded)[0].startswith("(judgment-proof checked ")
    for index, message in (("1", "outside its binder"), ("4294967295", "outside its binder"),
                           ("4294967296", "invalid bound variable"), ("00000001x", "invalid bound variable")):
        try:
            ask(binary, target, "read-judgment " + change(proof, "^0", "^" + index))
        except RuntimeError as err:
            assert message in str(err), err
        else:
            raise AssertionError(f"reader should refuse the bound variable ^{index}")
    _, again = derived(binary, final,
                       'visit ("Await" ("Held") (x. ("Wait" ("Wait" x)))) (out ("Await" ("Held") (y. y)))')
    assert again.count("(at 1 0)") == 2
    _, left = derived(binary, source, 'visit ("Offer") (out ("Edge" ("Sent") ("Done")))')
    _, right = derived(binary, final, 'visit ("Offer") (out ("Depart" ("Sent") ("Done")))')
    assert ask(binary, final, 'derive visit ("Offer") (out ("Depart" ("Done") ("Sent")))') == [
        "(queried visit refused)"]
    driver = work / "move.metta"
    library = root / "lib/tcalc_gslt_transport.metta"
    tests = [("Reverse", before, after), ("Forward", before, again), ("Forward", left, right)]
    lines = [f'!(import! &self {json.dumps(str(library))})']
    for route, witness, _ in tests:
        lines.append(f'''!(let $route (gslt:compile-transform-route {json.dumps(str(module))} "Queue" "{route}" LNil)
   (gslt:transport-transform-proof $route (parse {json.dumps(witness)}) ""))''')
    driver.write_text("\n".join(lines) + "\n")
    for host in ("petta", "he"):
        moved = run(binary, "--lang", host, "--profile", "extended", driver).splitlines()[1:]
        expected = [f"(Transported {target})" for _, _, target in tests]
        if host == "he":
            expected = [f"[{answer}]" for answer in expected]
        assert moved == expected, (host, moved)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    root = Path(__file__).resolve().parents[2]
    source = root / "examples/RequestPaths.module"
    work = options.work.resolve()
    queue, incoming, outgoing = compile_examples(binary, root, source, work)
    check_paths(binary, incoming)
    check_binders(binary, root, source, work, queue, incoming, outgoing)
    print("Both hosts agree on paths, sorts and permutations. Bound paths replay at their new positions.")


if __name__ == "__main__":
    main()
