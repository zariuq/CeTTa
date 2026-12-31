#!/usr/bin/env python3
"""Read path judgments on both hosts and check their proofs after reordering fields."""

import argparse
import json
from pathlib import Path

from check_authored_judgments import compile_theory
from check_transform_steps import alpha
from check_contextual_gslt import run
from direct_observations import Probe, native, require_complete
from guest_derivations import forms, display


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
    edited = {
        "Cyclic": change(text, "    Rewrites {", '    Rewrites { Again . |- "Done" ~> "Sent";'),
        "Single": change(text, "visit(State) ~>*", "visit(State) ~>"),
        "Converted": change(change(text, "    Terms {", '    Terms { Copy . |- "copy" : State;'),
                            "    Rewrites {", '    Equations { Same . |- "Done" = "Copy"; } Rewrites {'),
    }
    outputs = {}
    for host in ("petta", "he"):
        folder = work / host
        folder.mkdir(parents=True, exist_ok=True)
        driver = folder / "compile.metta"
        probes = [f'!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_transform.metta"))})']
        targets = {name: folder / f"{name}.tcalc" for name in ("Queue", "Incoming", "Outgoing", "Notation")}
        for name, output in targets.items():
            probes.append(compile_theory(source, name, output, firings=True))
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
            probes.append(compile_theory(alternate, name, targets[name], firings=True))
        for key, body in edited.items():
            path = folder / f"{key}.module"
            path.write_text(body)
            targets[key] = folder / f"{key}.tcalc"
            probes.append(compile_theory(path, "Incoming", targets[key], firings=True))
        for i, (name, before, after, _) in enumerate(variants):
            path = folder / f"bad{i}.module"
            path.write_text(change(text, before, after))
            probes.append(compile_theory(path, name, path.with_suffix(".tcalc"), firings=True))
        # A syntax-only theory need not emit a runtime transformation.
        # Read all its actual constructor ports through the checked signature.
        probes.append(f'!(import! &self {json.dumps(str(Path(__file__).with_name("short_forms_projection.metta")))})')
        probes.append(f'!(case (short:review {json.dumps(str(source))} "Notation") '
                      '(((Reviewed $_ $_1 $_2 $_3 $terms) $terms) ($bad $bad)))')
        driver.write_text("\n".join(probes) + "\n")
        rows = run(binary, "--lang", host, "--profile", "extended", driver).splitlines()[1:]
        *rows, loaded, terms = rows
        assert loaded in ("true", "[()]"), loaded
        [tree] = forms(terms.strip("[]"))
        assert tree[:1] == ("LCons",) and tree[2] == "LNil", terms
        _, constructor, result, arguments, *_ = tree[1]
        assert (constructor, result) == ('"Message"', '"Text"')
        for field in ("Open", "Middle", "Close", "Line", "Indent", "Dedent"):
            cons, parameter, arguments = arguments
            assert cons == "LCons" and parameter[2] == ("tbase", json.dumps(field)), parameter
        assert arguments == "LNil" and len(rows) == len(targets) + len(variants), rows
        for row, name in zip(rows, targets):
            theory = "Incoming" if name in edited else name
            assert f'(compiled "{theory}" ' in row, (host, row)
        for row, case in zip(rows[len(targets):], variants, strict=True):
            assert case[-1] in row and "(gslt:invalid " in row and "(compiled " not in row, (host, case, row)
        outputs[host] = {name: path.read_text() for name, path in targets.items()}
    assert outputs["he"] == outputs["petta"]
    programs = outputs["petta"]
    assert programs["Joined"] == programs["Incoming"]
    assert '("Depart" ("Sent") ("Done"))' in programs["Chain"]
    return programs


def read(text):
    [value] = forms(text)
    return value


def goal(question):
    return f'(goal ({question}) (@ (answer yes)))'


def check_paths(binary, programs, work):
    """Enumerate all destinations. A cyclic graph can have a finite set of vertices."""
    incoming = programs["Incoming"]
    probe = Probe(binary, work / "visit", 60000, 25, None, "path")

    def answers(image, name):
        lines, status = native(binary, image, f'(goal ({name} ("Sent") $to) (@ (answer $to)))', 60000, 25)
        require_complete(status, 60000)
        return sorted(display(read(line)[1][1]) for line in lines if line.startswith("(outcome (answer "))

    assert answers(incoming, "move") == ['("Held")']
    for key in ("Incoming", "Cyclic"):
        assert answers(programs[key], "visit") == ['("Done")', '("Held")', '("Sent")']
        for n, value in enumerate(("Sent", "Held", "Done")):
            job = goal(f'visit ("Sent") ("{value}")')
            proof = probe.witness(f"{key}-{n}", programs[key], job)
            assert proof.used["Submit"] == int(n >= 1) and proof.used["Complete"] == int(n >= 2)
            assert not proof.used["Again"]
    for i, query in enumerate(['move ("Sent") ("Done")', 'visit ("Done") ("Held")',
                               'via ("Ticket") ("State") ("Sent") ("Done")',
                               'via ("State") ("Ticket") ("Sent") ("Sent")']):
        probe.require(f"absent-{i}", incoming, goal(query), False)
    lines, status = native(binary, incoming, '(goal (visit ("Sent") $x) (@ (answer $x)))', 1, 25, "first")
    assert not lines and status["finished"] == "false" and status["work"] == "1", status

    question = goal('via ("State") ("Ticket") ("Sent") ("Receipt")')
    proof = probe.witness("via", incoming, question)
    assert [name for _, name in read(proof.steps)[1:] if name in ('"Submit"', '"Complete"', '"Confirm"')] == [
        '"Submit"', '"Complete"', '"Confirm"']
    probe.invalid("wrong-sort", incoming, change(question, '"Ticket"', '"State"'), proof.steps)
    probe.invalid("wrong-site", incoming, question, change(proof.steps, '"Complete"', '"Submit"'))
    probe.invalid("wrong-relation", incoming, goal('move ("Sent") ("Receipt")'), proof.steps)
    # Mutate the intermediate operand while keeping the citation and both endpoints.
    mutated = []
    for line in incoming.splitlines():
        if line.startswith('(transform "Complete" '):
            line = change(line, '("Held")', '("Sent")')
        mutated.append(line)
    probe.invalid("wrong-source", "\n".join(mutated), question, proof.steps)

    identity = goal('visit ("Done") ("Done")')
    zero = probe.witness("stay", incoming, identity)
    probe.invalid("wrong-input", incoming, change(identity, '("Done")', '("Sent")'), zero.steps)
    probe.invalid("wrong-move", incoming, change(identity, "visit", "move"), zero.steps)
    probe.invalid("wrong-reading", programs["Single"], identity, zero.steps)

    converted = programs["Converted"]
    conversion = goal('visit ("Done") ("Copy")')
    first = probe.witness("convert", converted, conversion)
    assert any(".forward." in s and s.endswith(".Same") for s in first.used)
    assert not first.used["Confirm"]
    probe.invalid("changed-conversion", converted, change(conversion, "visit", "move"), first.steps)
    probe.require("no-move", converted, '(goal (move ("Done") $x) (@ (answer $x)))', False)
    mixed = probe.witness("across", converted, goal('via ("State") ("Ticket") ("Copy") ("Receipt")'))
    assert any(".reverse." in s and s.endswith(".Same") for s in mixed.used)
    assert mixed.used["Confirm"] == 1
    probe.witness("arrive", incoming, goal('visit ("Offer") ("Arrived" ("Done") ("Sent"))'))


def scoped(head, position, depth, binder="x"):
    body = binder
    for _ in range(depth):
        body = f'("Wait" {body})'
    args = ['("Held")']
    args.insert(position, f'(x. {body})')
    return f'("{head}" {" ".join(args)})'


ROUTE = """
(= (probe:path (StageActions $code $language $page $rows) (prove $s $x $op $y))
   (let* (($claim (prove $s $x $op $y))
          ((Found reached $proof $n) (stage:search $code $rows $claim "budget=60000")))
      ((prove $s $x $op $y $proof)
       (stage:inspect (StageActions $code $language $page $rows) $claim $proof "budget=60000"))))
(= (probe:report (CompiledRoute $map $left $right) $before $after)
   (let* ((($source $start) (probe:path $left $before))
          (($target $end) (probe:path $right $after))
          ($arrived (gslt:transport-transform-proof (CompiledRoute $map $left $right) $source "budget=60000")))
      (Report $source $start $target $end $arrived)))
"""


def check_binders(binary, root, module, work, programs):
    probe = Probe(binary, work / "fields", 60000, 25, None, "fields")
    points = {}
    for key, name, position in (("Queue", "Save", 1), ("Incoming", "Resume", 0), ("Outgoing", "Await", 1)):
        start, middle, end = [scoped(name, position, n) for n in (2, 1, 0)]
        points[key] = [start, middle, end]
        job = goal(f"visit {start} {end}")
        witness = probe.witness(key, programs[key], job)
        assert witness.used["InRecord"] == witness.used["Release"] == 2, witness
        wrong = scoped(name, 1 - position, 2)
        probe.invalid(key + "-position", programs[key], change(job, start, wrong), witness.steps)
        if key == "Incoming":
            changed = goal(f'visit {start} {scoped(name, position, 0, """("Held")""")}')
            probe.invalid("free", programs[key], changed, witness.steps)
            indexed = goal(f'visit {start} {scoped(name, position, 0, "^0")}')
            padded = change(indexed, "^0", "^" + "0" * 24)
            probe.require("indices", programs[key], padded, replay=witness.steps)
            for index, message in (("1", "outside its binder"), ("4294967295", "outside its binder"),
                                   ("4294967296", "invalid bound variable"), ("00000001x", "invalid bound variable")):
                try:
                    native(binary, programs[key], change(indexed, "^0", "^" + index), 60000, 25)
                except ValueError as err:
                    assert message in str(err), err
                else:
                    raise AssertionError(f"reader accepted malformed index ^{index}")

    before = ['("Offer")', '("Edge" ("Sent") ("Done"))']
    after = ['("Offer")', '("Depart" ("Sent") ("Done"))']
    for key, (x, y) in (("Queue", before), ("Outgoing", after)):
        probe.witness("offer-" + key, programs[key], goal(f"visit {x} {y}"))
    probe.require("swapped", programs["Outgoing"], goal('visit ("Offer") ("Depart" ("Done") ("Sent"))'), False)
    # The direct target and transported receipt must yield the entire path
    # at its new field positions, including each intermediate bound body.
    routes = [("Reverse", points["Queue"], points["Incoming"]),
              ("Forward", points["Queue"], points["Outgoing"]), ("Forward", before, after)]
    lines = [f'!(import! &self {json.dumps(str(root / "lib/tcalc_gslt_transport.metta"))})', ROUTE]
    for route, start, end in routes:
        lines.append(f'''!(println! (probe:report (gslt:compile-transform-route {json.dumps(str(module))} "Queue" "{route}" LNil)
   (prove "State" {start[0]} ~>* {start[-1]}) (prove "State" {end[0]} ~>* {end[-1]})))''')
    driver = work / "move.metta"
    driver.write_text("\n".join(lines) + "\n")
    for host in ("petta", "he"):
        moved = run(binary, "--lang", host, "--profile", "extended", "--no-results", driver).splitlines()
        for row, (_, start, end) in zip(moved, routes, strict=True):
            tag, original, source, target, destination, result = read(row)
            assert tag == "Report" and alpha(result) == alpha(("Transported", target)), row
            for claim, visited, expected in ((original, source, start), (target, destination, end)):
                assert alpha(claim[:5]) == alpha(read(f'(prove "State" {expected[0]} ~>* {expected[-1]})'))
                assert claim[5][0] == "recorded"
                vertices = "origin"
                for value in expected:
                    vertices = f'(path "State" {value} {vertices})'
                assert alpha(visited) == alpha(read(f'(Ok {vertices})')), row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    root = Path(__file__).resolve().parents[2]
    source = root / "examples/RequestPaths.module"
    work = options.work.resolve()
    programs = compile_examples(binary, root, source, work)
    check_paths(binary, programs, work)
    check_binders(binary, root, source, work, programs)
    print("Both hosts agree on paths, sorts and permutations. Bound paths replay at their new positions.")


if __name__ == "__main__":
    main()
