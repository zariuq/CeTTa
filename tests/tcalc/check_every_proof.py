#!/usr/bin/env python3
"""Observe every proof of a question with a resumable cursor.

Each published proof is replayed here with the ordinary reader. A bounded
run that publishes nothing remains open until the cursor has checked
all candidates of a closed search or saturated family.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_contextual_gslt import refuses_calls
from direct_observations import labels as program_labels, one
from guest_transform import render
from judgment_probes import Harness, alpha, checked, derivation, group, invalid, proof, same
from test_gslt_diagnostics import invoke

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[1] / "lib/tcalc_gslt_every_proof.metta"
MODULE = HERE / "stage_search.module"


def run(binary, path, *options):
    """Run one interpreter process."""
    done = subprocess.run([binary, *options, path], text=True, capture_output=True, timeout=360)
    path.with_suffix(".out").write_text(done.stdout)
    assert done.returncode == 0 and not done.stderr, (path.name, done.returncode, done.stderr[-400:])
    return done.stdout


def atoms(text):
    """Split printed results into top-level atoms. A printed string may
    contain line breaks, so lines are not results."""
    items, depth, start, quote, escape = [], 0, None, False, False
    for i, ch in enumerate(text):
        if quote:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                quote = False
        elif ch == '"':
            quote = True
            start = i if depth == 0 and start is None else start
        elif ch == "(":
            start = i if depth == 0 and start is None else start
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                items.append(text[start:i + 1])
                start = None
        elif ch.isspace():
            if depth == 0 and start is not None:
                items.append(text[start:i])
                start = None
        elif depth == 0 and start is None:
            start = i
    if start is not None:
        items.append(text[start:])
    return items


def metta(binary, work, name, body):
    path = work / f"{name}.metta"
    path.write_text(f"!(import! &self {json.dumps(str(LIBRARY))})\n{body}\n")
    results = atoms(run(binary, path))
    assert results and results[0] == "true", results
    return results[1:]


def submit(binary, work, name, setup, request, record, part):
    refuses_calls(binary, work / f"{name}.metta", f"!(import! &self {json.dumps(str(LIBRARY))})\n{setup}",
                  request, record, part)


LANGUAGE = """Module AllProofs {
  Theory Points() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
      D . |- "d" : T;
      X . |- "x" : T;
    }
  }
  Theory Two() {
    Points()
    Rewrites {
      R1 . |- (A) ~> (B);
      R2 . |- (A) ~> (B);
      R3 . |- (B) ~> (C);
    }
  }
  Theory Chain() {
    Points()
    Rewrites { R0 . |- (A) ~> (B); R1 . |- (B) ~> (C); }
  }
  Theory Converts() {
    Points()
    Rewrites { R1 . |- (A) ~> (B); R3 . |- (C) ~> (D); }
    Equations { E1 . |- "B"() = "C"(); }
  }
  Theory Many() {
    Converts()
    Equations {
      E2 . |- "B"() = "C"();
      E3 . |- "B"() = "X"();
      E4 . |- "X"() = "C"();
    }
  }
  Theory Guarded() {
    Points()
    Judgments { ok(T); }
    Inferences { Yes . |- ok("A"()); Agreed . |- ok("A"()); }
    Equations { E . | ok("A"()) |- "A"() = "B"(); }
    Rewrites { R . |- (B) ~> (C); }
  }
  Theory Loop() {
    Points()
    Rewrites { Stay . |- (A) ~> (A); Leave . |- (A) ~> (B); }
  }
  Theory Dense() {
    Points()
    Rewrites {
      AA . |- (A) ~> (A); AB . |- (A) ~> (B); AC . |- (A) ~> (C);
      BA . |- (B) ~> (A); BB . |- (B) ~> (B); BC . |- (B) ~> (C);
      CA . |- (C) ~> (A); CB . |- (C) ~> (B); CC . |- (C) ~> (C);
    }
  }
  Theory Words() {
    Points()
    Judgments { letter(T); word(T); }
    Inferences {
      First . |- letter("A"());
      Second . |- letter("A"());
      Repeat . x:T | letter(x), letter(x) |- word(x);
    }
  }
  Theory Choices() {
    Points()
    Judgments { leaf(T); choice(); }
    Inferences {
      E . |- leaf("A"());
      F . |- leaf("B"());
      Choice . x:T | leaf(x) |- choice();
    }
  }
  Theory Unknown() {
    Types { T; }
    Terms { A . |- "a" : T; B . |- "b" : T; }
    Judgments { seen(T); picked(T); }
    Inferences {
      Fact . |- seen("A"());
      Choose . f:T -> T -> T | seen(?f["A"(),"B"()]) |- picked(?f["B"(),"A"()]);
    }
  }
  Theory GuardedFunction() {
    Unknown()
    Judgments { forbidden(); chosen(T); through(); }
    Inferences {
      Select . f:T -> T -> T | not forbidden(), seen(?f["A"(),"B"()]) |- chosen(?f["B"(),"A"()]);
      Outer . | fresh u:T in { chosen("B"()) } |- through();
    }
  }
  Theory BlockedFunction() {
    GuardedFunction()
    Judgments { gate(T); }
    Inferences {
      Inner . | fresh v:T in { gate(v) } |- forbidden();
      Nested . y:T |- gate(y);
    }
  }
  theory Two()
}
"""


def receipts(line):
    """Split a printed tuple of receipts into its members."""
    assert line.startswith("(") and line.endswith(")"), line
    inner, items, depth, start, quote = line[1:-1], [], 0, None, False
    for i, ch in enumerate(inner):
        if quote:
            if ch == "\\":
                continue
            quote = ch != '"'
        elif ch == '"':
            quote = True
        elif ch == "(":
            depth, start = depth + 1, i if depth == 0 else start
        elif ch == ")":
            depth -= 1
            if depth == 0:
                items.append(inner[start:i + 1])
    return items


def claim_of(receipt):
    """The last field of a receipt: its proof."""
    claim = receipts(receipt)[-1]
    assert claim.startswith(("(prove ", "(derivation ")), receipt
    return claim



def language(work):
    return json.dumps(str(work / "AllProofs.module"))


def local(binary, work, name, page, *requests, source=None):
    """Compile the selected stage once and run each request against that image."""
    file = json.dumps(str(source)) if source else language(work)
    calls = "\n".join(requests)
    report, = metta(binary, work, name, f"""
(= (in-rounds $cursor) ((every:published $cursor) (every:status $cursor)))
!(case (gslt:compile-probe-stage (stage {file} "{page}") LNil)
   (((Ok (StageProgram $_ $_1 $program)) (Results {calls}))
    ($bad $bad)))
""")
    tag, *items = atoms(report[1:-1])
    assert tag == "Results" and len(items) == len(requests), (name, report[:360])
    return items


def cursor(start, end, rounds, unit, sort="T"):
    return f'''(in-rounds (every:run (local-paths $program "{sort}" {start} {end})
                                   (every:settings {unit} diagonal) {rounds}))'''


def paths(result):
    published, status = atoms(result[1:-1])
    rows = receipts(published)
    assert len(set(map(claim_of, rows))) == len(rows), result
    return rows, status


def word(claim):
    tag, _, _, _, _, (recorded, steps) = one(claim)
    assert tag == "prove" and recorded == "recorded" and steps[0] == "steps", claim
    assert all(len(entry) in (2, 3) and entry[0].isdigit() and
               (len(entry) == 2 or entry[2].isdigit()) for entry in steps[1:]), steps
    return steps[1:]


def labels(claim):
    return [json.loads(row[1]) for row in word(claim)]


def replay(binary, work, page, claims, source=None, budget=40000):
    assert claims
    checks = local(binary, work, "replay-" + page, page, *[
        f'(gslt:run-stage-goal $program (check-proof {claim}) "budget={budget}")'
        for claim in claims], source=source)
    for result in checks:
        assert re.fullmatch(r'\(\(proof checked \(work [0-9]+\)\)\)', result), result


def typed_edges(binary, work, page, theory, sort, expression):
    """Build the independent proof-term projection, including its reader."""
    earlier = None
    for dialect in ("petta", "he"):
        target = work / f"{theory}-{dialect}.tcalc"
        request = f'(at "{sort}" (derivations {json.dumps(expression)}))'
        script = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
!(println! (case (gslt:compile-claim {json.dumps(str(page))} "{theory}" LNil {request})
   (((Compiled $rules $n $text)
     (let () (fs:write {json.dumps(str(target))} $text) (+ $rules $n)))
    ($bad $bad))))'''
        count = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results", "-e", script).strip()
        assert count.isdecimal() and target.is_file(), (theory, dialect, count)
        written = target.read_text().rstrip()
        image, goal = written.rsplit("\n", 1)
        assert program_labels(image, int(count))
        assert earlier is None or earlier == written
        earlier = written
    return image, goal


def check_paths(binary, work):
    early, late, empty, unformed, wrong_sort = local(binary, work, "paths", "Two",
        cursor('("A")', '("C")', 1, 100), cursor('("A")', '("C")', 3, 100),
        cursor('("C")', '("A")', 2, 100),
        cursor('("Missing")', '("Missing")', 1, 1000),
        cursor('("A")', '("A")', 1, 1000, sort="Absent"))
    assert paths(early) == ([], "(open)"), early
    found, status = paths(late)
    assert len(found) == 2 and status == "(exhausted (closed-search 3))", late
    claims = list(map(claim_of, found))
    assert [[name for name in labels(claim) if name.startswith("R")] for claim in claims] == [
        ["R1", "R3"], ["R2", "R3"]], claims
    assert all(one(claim)[1:5] == ['"T"', ['"A"'], "~>*", ['"C"']] for claim in claims)
    replay(binary, work, "Two", claims)
    assert paths(empty) == ([], "(exhausted (closed-search 2))"), empty
    for malformed in (unformed, wrong_sort):
        hits, reason = paths(malformed)
        assert hits == []
        invalid(reason)
        assert "the endpoint is not formed at its stage" in reason, reason


def check_pending_replay(binary, work):
    """Retry enumeration and proof checking when a first allowance ran out."""
    query = '(local-paths $program "T" ("A") ("C"))'
    [result] = local(binary, work, "pending-replay", "Chain", f'''
        (let* (($early (every:run {query} (every:settings 6 diagonal) 3))
               ($late (every:resume $early 4)))
          (((every:published $early) (every:status $early))
           ((every:published $late) (every:status $late))))''')
    early, late = atoms(result[1:-1])
    assert paths(early) == ([], "(open)"), early
    [receipt], status = paths(late)
    assert status.startswith("(exhausted ") and '"R0"' in receipt and '"R1"' in receipt, late
    claim = claim_of(receipt)
    replay(binary, work, "Chain", [claim])
    [short] = local(binary, work, "pending-read", "Chain",
                    f'(gslt:run-stage-goal $program (check-proof {claim}) "budget=1")')
    assert short.startswith("((proof unfinished "), short


def check_conversions(binary, work):
    directed, equality = local(binary, work, "conversions", "Converts",
        cursor('("A")', '("D")', 3, 1500), cursor('("B")', '("C")', 4, 1500))
    [through], closed = paths(directed)
    [only], settled = paths(equality)
    assert closed == "(exhausted (closed-search 3))" and settled.startswith("(exhausted "), (closed, settled)
    # A single word retains the three primitive moves independent of
    # how the middle equality is grouped with its neighbouring rewrites.
    claims = [claim_of(through), claim_of(only)]
    uses = [[s for s in labels(p) if not s.startswith("stage.")] for p in claims]
    assert len(uses[0]) == 3 and uses[0][0] == "R1" and uses[0][2] == "R3"
    assert uses[1] == [uses[0][1]] and ".forward." in uses[1][0] and uses[1][0].endswith(".E1")
    assert "stage.move" not in labels(claims[1])
    replay(binary, work, "Converts", claims)


def check_fixed_endpoints(binary, work):
    """Keep distinct simple conversions and paths, with evidence for each use."""
    questions = [("B", "=", "C", 3), ("C", "=", "B", 3), ("A", "=", "D", 0), ("B", "=", "B", 1),
                 ("A", "~>", "D", 0), ("A", "~>", "C", 3), ("A", "~>*", "D", 3)]
    requests = [f'(every:walks $program (prove "T" ("{left}") {op} ("{right}")) 8 100 "budget=200000")'
                for left, op, right, _ in questions]
    early, late, *reports = local(binary, work, "between", "Many",
        cursor('("B")', '("C")', 1, 1), cursor('("B")', '("C")', 3, 15000), *requests)
    expected = {("E1",), ("E2",), ("E3", "E4")}

    def laws(results):
        return {tuple(label.split(".")[-1] for label in labels(p)
                      if label.split(".")[-1] in {"E1", "E2", "E3", "E4"}) for p in results}

    claims = []
    for (x, op, y, count), report in zip(questions, reports, strict=True):
        family = group(report, 8, "complete")
        assert len(family) == count and all(v[1:5] == ['"T"', [f'"{x}"'], op, [f'"{y}"']] for v in family)
        answers = list(map(render, family))
        if count == 3:
            assert laws(answers) == (expected if x != "C" else {tuple(reversed(p)) for p in expected})
        claims.extend(answers)
    assert paths(early) == ([], "(open)"), early
    proofs, status = paths(late)
    members = list(map(claim_of, proofs))
    assert status.startswith("(exhausted ") and len(proofs) == 3 and laws(members) == expected
    replay(binary, work, "Many", claims + members)
    # At rank one either direct equality can follow R1. The detour
    # through X consumes two exchanges and first appears at rank two.
    for relation, subject in [("=", "B"), ("~>", "A")]:
        one_move, two_moves = local(binary, work, "ranked-" + subject, "Many", *[
            f'(every:walks $program (prove "T" ("{subject}") {relation} ("C")) {n} 20 "budget=200000")'
            for n in (1, 2)])
        small = list(map(render, group(one_move, 1, "pending")))
        larger = list(map(render, group(two_moves, 2, "complete")))
        assert len(small) == 2 and laws(small) == {("E1",), ("E2",)}
        assert len(larger) == 3 and laws(larger) == expected


def check_guarded_paths(binary, work):
    """Judgments used by an equation belong to the proof of the whole path."""
    equation, path, retries = local(binary, work, "guarded", "Guarded",
        cursor('("A")', '("B")', 2, 2500), cursor('("A")', '("C")', 2, 2500),
        "((every:retry 1) (every:retry 2) (every:retry 3) (every:retry 4) (every:retry 8) (every:retry 12))")
    assert retries == "(1 2 1 3 4 3)", retries
    for target, result in (("B", equation), ("C", path)):
        found, status = paths(result)
        assert len(found) == 2 and status.startswith("(exhausted "), result
        claims = list(map(claim_of, found))
        assert {tuple(s for s in labels(claim) if s in {"Yes", "Agreed"}) for claim in claims} == {
            ("Yes",), ("Agreed",)}
        for claim in claims:
            assert one(claim)[4] == [f'"{target}"'] and ("R" in labels(claim)) == (target == "C")
        replay(binary, work, "Guarded", claims)
    early, late = local(binary, work, "cut", "Two", *[
        f'(every:walks $program (prove "T" ("A") ~>* ("C")) {rank} 8 "budget=3000")' for rank in [1, 2]])
    assert not group(early, 1, "pending") and len(group(late, 2, "complete")) == 2
    # The independent indexed derivation projection must distinguish
    # exactly the same two premise choices and receive each complete tree.
    code, _ = typed_edges(binary, work, work / "AllProofs.module", "Guarded", "T", "(A)")
    checks = Harness(binary, HERE, work)
    alternatives = checks.exhaust("guarded-trees", code, '(record-step exchange "T" ("A"))')
    expected = [proof("Proof_edge_forward_E", proof("Proof_rule_" + name)) for name in ("Yes", "Agreed")]
    assert len(alternatives) == 2 and {alpha(e[6]) for e in alternatives} == set(map(alpha, expected))
    for i, edge in enumerate(alternatives):
        assert edge[:6] == one('(edge exchange "T" ("A") "T" ("B"))')
        reader = checks.probe(f"guarded-{i}")
        reader.witness("typed", code, f"(read-step {render(edge)})", "checked")
        altered = [*edge[:6], proof("Proof_edge_forward_E", proof("Proof_rule_Missing"))]
        reader.require("altered", code, f"(read-step {render(altered)})", False)
    direct, = checks.exhaust("direct-tree", code, '(record-step redex "T" ("B"))')
    assert direct == one('(edge redex "T" ("B") "T" ("C") ("proof:Proof_edge_step_R"))')
    checks.probe("direct-tree").witness("typed", code, f"(read-step {render(direct)})", "checked")


def check_dense(binary, work):
    """A closed vertex set can exclude D and admit infinitely many walks to C."""
    negative, reachable, interrupted = local(binary, work, "dense", "Dense",
        cursor('("A")', '("D")', 40, 100), cursor('("A")', '("C")', 12, 1000),
        '(walk:bounded $program (prove "T" ("A") ~>* ("D")) 400 400 "budget=1")')
    assert paths(negative)[0] == [] and paths(negative)[1].startswith("(exhausted "), negative
    proofs, status = paths(reachable)
    lengths = [labels(claim_of(p)).count("stage.move") for p in proofs]
    assert status == "(open)" and min(lengths) == 1 and max(lengths) > 3, (status, lengths)
    assert not group(interrupted, 400, "incomplete"), interrupted


def check_loop(binary, work):
    [line] = local(binary, work, "loop", "Loop", cursor('("A")', '("B")', 4, 200))
    found, status = paths(line)
    assert [labels(claim_of(p)).count("Stay") for p in found] == [0, 1, 2, 3] and status == "(open)", line


def check_judgments(binary, work):
    requests = [
        f'(in-rounds (every:run (local-judgment $program (word ("A"))) (every:settings 100 diagonal) {rank}))'
        for rank in (1, 2)]
    early, late = local(binary, work, "judgments", "Words", *requests)
    assert paths(early) == ([], "(open)"), early
    found, status = paths(late)
    assert len(found) == 4 and status == "(exhausted (saturated 2 4))", late
    terms = [derivation(p)[1] for p in found]
    assert sum(t[1] == t[2] for t in terms) == 2
    assert {alpha(t) for t in terms} == {alpha(proof("Repeat", proof(a), proof(b)))
                                       for a in ["First", "Second"] for b in ["First", "Second"]}
    calls = [f'(gslt:replay-claim $program (word ("A")) {claim_of(p)} "budget=1000")' for p in found]
    for reply in local(binary, work, "read-letters", "Words", *calls):
        checked(reply, "word")
    [line] = local(binary, work, "choices", "Choices",
        '(every:published (every:run (local-judgment $program (choice)) (every:settings 250 diagonal) 3))')
    picked = [derivation(item)[1] for item in receipts(line)]
    assert len(picked) == 2 and {alpha(p) for p in picked} == {
        alpha(proof("Choice", proof("E"))), alpha(proof("Choice", proof("F")))}
    checks = Harness(binary, HERE, work)
    [reader] = checks.images("choice-reader", "", [
        f'(gslt:compile-with-proofs {language(work)} "Choices" LNil)'])
    values = {checks.probe("leaf-" + str(i)).witness("inferred", reader,
              f'(goal (leaf {render(term[1])} $x) (@ (answer $x)))', None).answer for i, term in enumerate(picked)}
    assert values == {'("A")', '("B")'}


def check_unknown(binary, work):
    supply = '(supply (every:abstractions (x y) (("A") ("B"))))'
    offers, family, exposed, erased, later = local(binary, work, "unknown", "Unknown",
        '(every:abstractions (x y) (("A") ("B")))',
        '(every:published (every:run (local-judgment $program (picked ("B"))) (every:settings 5000 diagonal) 6))',
        *[f'(every:published (every:run (local-judgment $program (picked ("{value}")) {supply}) '
          f'(every:settings 5000 diagonal) 2))' for value in ("B", "A")],
        '(every:ranked $program (picked ("B")) () 128 none "budget=120000")')
    assert offers == '((x. (y. x)) (x. (y. y)) (x. (y. ("A"))) (x. (y. ("B"))))', offers
    assert family == "()", family
    [generated] = group(later, 128, "pending")
    first, = receipts(exposed)
    second, = receipts(erased)
    same(derivation(generated)[1], derivation(first)[1])
    for receipt, argument in [(first, "x"), (second, ['"A"'])]:
        same(derivation(receipt)[1], proof("Choose", ["x.", ["y.", argument]], proof("Fact")))
    for name, row, opposite in [("B", first, "A"), ("A", second, "B")]:
        result, forged = local(binary, work, "picked-" + name, "Unknown", *[
            f'(gslt:replay-claim $program (picked ("{v}")) {claim_of(row)} "budget=1000")'
            for v in (name, opposite)])
        checked(result, "picked")
        invalid(forged)


def check_guarded_function(binary, work):
    """Keep lexical inputs across a positive trial and the whole negative test."""
    location = language(work)
    test = f'''!(import! &self "lib/tcalc_gslt_every_proof.metta")
(= (observe-function $page)
   (let* (((Ok (StageProgram $_origin $_source $actions))
             (gslt:compile-probe-stage (stage {location} $page) LNil))
          ($supply (supply (every:abstractions (x y) (("A") ("B"))))))
     (Results (every:ranked $actions (chosen ("B")) () 2 $supply "budget=40000")
              (every:ranked $actions (through) () 3 $supply "budget=40000"))))
!(println! (observe-function "GuardedFunction"))
!(println! (observe-function "BlockedFunction"))'''
    expected = proof("Select", ["x.", ["y.", "x"]], proof("Fact"))
    for dialect in ("petta", "he"):
        observed = invoke(binary, "--lang", dialect, "--profile", "extended", "--no-results", "-e", test)
        enabled, blocked = map(one, observed.splitlines())
        assert enabled[0] == blocked[0] == "Results"
        verified = []
        for i, rank in enumerate((2, 3), start=1):
            item, = group(render(enabled[i]), rank, "pending")
            assert not group(render(blocked[i]), rank, "pending")
            desired = expected if rank == 2 else proof("Outer", ["u.", expected])
            same(derivation(item)[1], desired)
            verified.append(item)
        # A finite prefix cannot establish impossibility. Submit the
        # actual positive certificates to each independent proof reader.
        commands = [f'(gslt:replay-claim $program {render(derivation(row)[0])} {render(row)} "budget=40000")'
                    for row in verified]
        for page in ("GuardedFunction", "BlockedFunction"):
            answers = local(binary, work, f"guard-{dialect}-{page}", page, *commands)
            for predicate, verdict in zip(("chosen", "through"), answers, strict=True):
                if page == "GuardedFunction":
                    checked(verdict, predicate)
                else:
                    invalid(verdict)
    # The unbounded positive search also accepts a supplied assignment.
    # The private search for the forbidden predicate must remain independent.
    rows = metta(binary, work, "guarded-discovery", f'''
(= (here $stage 0) (some (visit $stage (via))))
(= (offer $stage $q $r) (lam (lam ^1)))
(= (discover $name $claim)
   (let $s (stage {location} $name)
     (gslt:derive-transform-stages (with-argument here $s) (at $s $claim) offer LNil (rounds 0 0 30000))))
!(discover "GuardedFunction" (chosen ("B")))
!(discover "GuardedFunction" (through))
!(discover "BlockedFunction" (chosen ("B")))
!(discover "BlockedFunction" (through))
''')
    assert rows[2:] == ["(not-yet 1)", "(not-yet 1)"], rows
    for row, tree in zip(rows[:2], verified, strict=True):
        same(list(derivation(row)), list(derivation(tree)))


def check_collections(binary, work):
    """Two equal bag entries admit four partitions and just one endpoint."""
    source = HERE / "argument_partitions.module"
    subject = '("Use" ("Items" ("A") ("A")))'
    report, reached = local(binary, work, "collections", "BagEntry",
        cursor(subject, '("Done")', 2, 100000),
        f'(gslt:run-stage-goal $program (reachable "T" {subject}) "budget=120000")', source=source)
    proofs, status = paths(report)
    assert len(proofs) == 4 and status == "(exhausted (closed-search 2))", report
    claims = list(map(claim_of, proofs))
    addresses = []
    for claim in claims:
        [row] = [step for step in word(claim) if step[1] == '"Forget"']
        addresses.append(row)
    assert addresses == [["0", '"Forget"', str(i)] for i in range(4)], addresses
    replay(binary, work, "BagEntry", claims, source=source, budget=100000)
    assert reached.count('(outcome (answer (at "T" ("Done"))))') == 1 and "(steps " not in reached, reached
    assert "(finished true)" in reached, reached
    requests = []
    mutations = ['(0 "Forget" 4)', '(1 "Forget" 0)', '(0 "Missing" 0)']
    for changed in mutations:
        forged = claims[0].replace('(0 "Forget" 0)', changed)
        assert forged != claims[0]
        requests.append(f'(gslt:run-stage-goal $program (check-proof {forged}) "budget=100000")')
    for answer in local(binary, work, "collection-forgeries", "BagEntry", *requests, source=source):
        assert answer.startswith("((proof invalid-witness "), answer

    # Test the prefix observer independently of the cursor and the
    # checked-path entry. Equal successor states have four members.
    prefix = ' '.join(map(render, word(claims[0])[:2]))
    request = render(one(claims[0])[:5])
    calls = '\n'.join(f"(step-options $body (steps {prefix} {mutation}))" for mutation in ["", *mutations])
    [line] = metta(binary, work, "member-choices", f"""
(= (step-options $body $steps)
   (let $trial (gslt:format "{{}}\\n{{}}\\n" $body (repr $steps))
     (tcalc:outcomes $trial "budget=25000,first=answer,extend=steps")))
!(let* (((Ok (StageProgram $_ $_1 (StageActions $raw $lang $page $rows)))
          (gslt:compile-probe-stage (stage {json.dumps(str(source))} "BagEntry") LNil))
         ((Ok $text) (stage:using $raw $lang $page "budget=25000"))
         ($code (stage:with-operands $text $lang $page {request}))
         ($body (stage:program $code $rows {request})))
   (Results {calls}))
""")
    tag, observed, *invalid = one(line)
    assert tag == "Results" and len(invalid) == 3
    assert observed[1] == ["extensions", *addresses] and ["finished", "true"] in observed[2], observed
    for answer in invalid:
        assert answer[1] == ["invalid", "steps"] and ["finished", "false"] in answer[2], answer


DENSE_FIRST = """Module DenseFirst {
  Theory Signature() {
    Types { Term; }
    Terms {
      Seed . |- "seed" : Term;
      Start . x:Term |- "start" x : Term;
      Begin . x:Term |- "begin" x : Term;
      Middle . x:Term |- "middle" x : Term;
      Goal . x:Term |- "goal" x : Term;
    }
  }
  Theory Dense() {
    Signature()
    Rewrites {
      Left . x:Term |- "Start"(x) ~> "Start"("Begin"(x));
      Right . x:Term |- "Start"(x) ~> "Start"("Middle"(x));
      Deeper . x:Term |- "Start"(x) ~> "Start"("Start"(x));
    }
  }
  Theory Easy() {
    Dense()
    Rewrites { Direct : "Start"("Seed") ~> "Goal"("Seed"); }
  }
}
"""


def check_dense_first(binary, work):
    """A dense first description, whose walks triple at every step, must not hold up an easy one
    listed twelve ranks later."""
    module = work / "dense_first.module"
    module.write_text(DENSE_FIRST)
    location = json.dumps(str(module))
    body = f"""(= (dense) (stage {location} "Dense"))
(= (easy) (stage {location} "Easy"))
(= (start) (at (dense) "Term" ("Start" ("Seed"))))
(= (goal) (at (dense) "Term" ("Goal" ("Seed"))))
(= (into-easy) (to (easy) (interpret (sorts) (operators) (judgments))))
(= (listed 0) (some (probe (dense) (via) (via))))
(= (listed 12) (some (probe (easy) (via (into-easy)) (via (into-easy)))))
(= (listed $n) (if (or (== $n 0) (== $n 12)) (empty) none))
!(every:published (every:run (stage-paths listed (start) (goal) LNil) (every:settings 1000 diagonal) 14))
"""
    [published] = metta(binary, work, "dense-first", body)
    [receipt] = receipts(published)
    assert receipt.startswith("(found (probe-at 12 ") and "Direct" in labels(claim_of(receipt)), receipt


def stage_setup():
    location = json.dumps(str(MODULE))
    return f"""(= (left) (at (stage {location} "Left") "Term" ("Box" (lam ("Start" ^0)))))
(= (right) (at (stage {location} "Right") "Term" ("Box" (lam ("Goal" ^0)))))
(= (early) (stage {location} "Early"))
(= (joined) (stage {location} "Joined" (relations (relation-table "Enabled" (sorts "Value") (tuple ("Seed"))))))
(= (left-map) (to (early) (interpret (sorts) (operators ("Start" "\\"Begin\\"(x)")) (judgments))))
(= (right-map) (to (early) (interpret (sorts) (operators) (judgments))))
(= (later) (to (joined) (extend "Grow")))
(= (early-probe) (probe (early) (via (left-map)) (via (right-map))))
(= (joined-probe) (probe (joined) (via (left-map) (later)) (via (right-map) (later))))
(= (probes 0) (some (early-probe)))
(= (probes 1) none)
(= (probes 2) (some (probe (joined) (via) (via))))
(= (probes 2) (some (joined-probe)))
(= (settings) (every:settings 1000 diagonal))
(= (question) (stage-paths probes (left) (right) LNil))
"""


def check_stages(binary, work):
    setup = stage_setup()
    body = setup + """!(every:published (every:run (question) (settings) 4))
!(every:published (every:run (question) (settings) 5))
!(every:status (every:run (question) (settings) 5))
!(gslt:search-transform-stages probes (left) (right) LNil (rounds 0 4 1000))
"""
    before, after, status, first = metta(binary, work, "stages", body)
    # The probe at the first stage never contributes; the proof needs the later stage.
    assert before == "()" and status == "(open)", (before, status)
    [receipt] = receipts(after)
    assert receipt.startswith("(found (probe-at 2 3000)") and receipt.count('(extend "Grow")') == 2, receipt
    proof = claim_of(receipt)
    fired = labels(proof)
    assert [s for s in fired if s in {"Open", "Arrive", "Finish"}] == ["Open", "Arrive", "Finish"], proof
    assert fired.count("Beneath") == 3, proof
    assert any(s.endswith(".supply") for s in fired), proof
    # One-proof callers keep the first-success diagonal: same probe, same proof.
    assert first.startswith("(found (probe-at 2 ") and claim_of(first) == proof, first
    assert first[first.index("(probe (stage"):] == receipt[receipt.index("(probe (stage"):], (first, receipt)
    # The ordinary stage reader replays the receipt at its listed probe.
    replay = setup + f"!(gslt:check-transform-stages probes (left) (right) {receipt} LNil 3000)\n"
    [checked] = metta(binary, work, "stages-replay", replay)
    assert checked == f"(Ok {proof})", checked


def check_pending_route(binary, work):
    """The first turn cannot publish. Later visits must recover the path."""
    setup = stage_setup() + """(= (only 0) (some (joined-probe)))
(= (q) (stage-paths only (left) (right) LNil))
(= (first) (every:run (q) (every:settings 180 diagonal) 1))
"""
    [line] = metta(binary, work, "pending-route", setup + """
!(let* (($early (first)) ($again (every:resume $early 2)) ($late (every:resume $again 5)))
   ((every:published $early) (every:status $early)
    (every:published $again) (every:status $again) (every:published $late)))
""")
    early, status, middle, ongoing, out = atoms(line[1:-1])
    assert early == "()" and status == ongoing == "(open)", line
    [proof] = receipts(out)
    assert middle == out, line
    assert proof.startswith("(found (probe-at 0 540)") and '"Finish"' in proof, proof


def check_divergent(binary, work):
    location = json.dumps(str(MODULE))
    body = f"""(= (growing) (stage {location} "Growing"))
(= (inspecting) (stage {location} "Inspecting"))
(= (start) (at (growing) "Term" ("Start" ("Seed"))))
(= (seed) (at (growing) "Term" ("Seed")))
(= (same) (to (inspecting) (interpret (sorts) (operators) (judgments))))
(= (choices 0) (some (probe (growing) (via) (via))))
(= (choices 1) (some (probe (inspecting) (via (same)) (via (same)))))
!(every:published (every:run (stage-paths choices (start) (seed) LNil) (every:settings 1000 sequential) 6))
!(every:published (every:run (stage-paths choices (start) (seed) LNil) (every:settings 1000 diagonal) 3))
"""
    starved, found = metta(binary, work, "divergent", body)
    # Depth-first service of the first probe follows Once forever.
    assert starved == "()", starved
    [receipt] = receipts(found)
    assert receipt.startswith("(found (probe-at 1 ") and "Branch" in labels(claim_of(receipt)), receipt


def check_equation_family(binary, work):
    location = json.dumps(str(MODULE))
    body = f"""(= (payload) (stage {location} "PayloadChanges"))
(= (here 0) (some (probe (payload) (via) (via))))
(= (ready) (at (payload) "Term" ("Ready" ("Seed"))))
(= (seed) (at (payload) "Term" ("Seed")))
!(let $c (every:run (stage-paths here (ready) (seed) LNil) (every:settings 1000 diagonal) 1) ((every:published $c) (every:status $c)))
"""
    [line] = metta(binary, work, "equations", body)
    published, status = atoms(line[1:-1])
    proofs = receipts(published)
    # Seed = Next(Seed) gives infinitely many representatives; the direct proof is published at once.
    first = labels(claim_of(proofs[0]))
    assert "Halt" in first and "stage.exchange" not in first, proofs
    assert status == "(open)", status


def check_premise_input(binary, work):
    location = json.dumps(str(MODULE))
    body = f"""(= (where) (stage {location} "Requests"))
(= (sites 0) (some (probe (where) (via) (via))))
(= (start) (at (where) "Result" ("Ask")))
(= (finish) (at (where) "Result" ("Pick" ("Wrap" ("Key")))))
!(every:published (every:run (stage-paths sites (start) (finish) LNil) (every:settings 20000 diagonal) 2))
"""
    [line] = metta(binary, work, "requests", body)
    [receipt] = receipts(line)
    # x of Select occurs only in its premise; the native supply generates Wrap(Key) without hints.
    fired = labels(claim_of(receipt))
    assert "Select" in fired and "Echo" in fired and "suggest" not in receipt, receipt
    assert one(claim_of(receipt))[4] == one('("Pick" ("Wrap" ("Key")))'), receipt
    image, request = typed_edges(binary, work, MODULE, "Requests", "Result", "(Ask)")
    assert request == '(record-step ordinary "Result" ("Ask"))'
    # Keep every generator, consuming only answers for other targets.
    observe = image + '''
(transform "elsewhere" (take (answer (edge ordinary "Result" ("Ask") "Result" $y $p)))
  (check (/= $y ("Pick" ("Wrap" ("Key"))))) (make (other)))
'''
    probe = Harness(binary, HERE, work).probe("hidden-input")
    answer = probe.witness("discover", observe, request, None)
    edge = one(answer.answer)
    assert edge[:6] == one('(edge ordinary "Result" ("Ask") "Result" ("Pick" ("Wrap" ("Key"))))')
    assert edge[6] == proof("Proof_edge_step_Select", proof("Proof_edge_step_Echo", one('("Wrap" ("Key"))')))
    probe.witness("read", image, f"(read-step {answer.answer})", "checked")
    for label, wrong in [("changed-value", ['"Key"']), ("unbound-name", "@0"), ("wrong-type", ['"Ask"'])]:
        forged = [*edge[:6], proof("Proof_edge_step_Select", proof("Proof_edge_step_Echo", wrong))]
        probe.require(label, image, f"(read-step {render(forged)})", False)


def check_diagram(binary, work):
    """A genuine negative needs a certificate; a bounded miss gives none."""
    location = json.dumps(str(MODULE))
    setup = f"""(= (old) (stage {location} "Growing"))
(= (begin) (at (old) "Term" ("Start" ("Seed"))))
(= (ready) (at (old) "Term" ("Ready" ("Seed"))))
(= (ext) (arrow (old) (grow "NewEdge")))
(= (settings) (every:settings 1000 diagonal))
"""
    body = setup + """!(let $c (every:run (diagram-paths (arrows) (begin) (ready) LNil) (settings) 3) ((every:published $c) (every:status $c)))
!(let $c (every:run (diagram-paths (arrows (ext)) (begin) (ready) LNil) (settings) 4) ((every:published $c) (every:status $c)))
!(every:published (every:run (diagram-paths (arrows (ext)) (begin) (ready) LNil) (settings) 5))
"""
    closed, missed, found = metta(binary, work, "diagram", body)
    published, status = atoms(closed[1:-1])
    # Growing alone: the Start-headed and Ready-headed regions never meet.
    assert published == "()" and status.startswith("(exhausted (separation (from "), closed
    certificate = status[len("(exhausted "):-1]
    # One more arrow: four rounds publish nothing, and nothing is claimed.
    assert missed == "(() (open))", missed
    [receipt] = receipts(found)
    assert receipt.startswith("(found (probe-at 4 ") and '("NewEdge" "Growing")' in receipt, receipt
    assert [s for s in labels(claim_of(receipt)) if not s.startswith("stage.")] == ["Choose"], receipt
    checked, separated, rejected = metta(binary, work, "diagram-replay", setup + f"""
!(gslt:check-transform-diagram (arrows (ext)) (begin) (ready) {receipt} LNil 1000)
!(gslt:check-transform-diagram (arrows) (begin) (ready) {certificate} LNil 1000)
!(gslt:check-transform-diagram (arrows (ext)) (begin) (ready) {certificate} LNil 1000)
""")
    assert checked == f"(Ok {claim_of(receipt)})", checked
    assert separated == "(paths absent)", separated
    # The same receipt does not close the larger diagram.
    assert rejected.startswith("(gslt:invalid "), rejected


def check_stage_judgment(binary, work):
    maps = json.dumps(str(HERE / "theory_maps.module"))
    setup = f"""(= (small) (stage {maps} "EmptyStep"))
(= (large) (stage {maps} "Steps"))
(= (ask-next) (at (small) (nat ("Step" ("Nil")))))
(= (advance 0 $s) (to (large) (interpret (sorts) (operators) (judgments))))
(= (advance 1 $s) stay)
(= (successive) (gslt:sequence-visits advance (ask-next) LNil))
"""
    # The listing is a value: evaluate it before it enters the question.
    body = setup + """!(let $v (successive) (every:published (every:run (stage-judgment $v (ask-next) LNil) (every:settings 5000 diagonal) 1)))
!(let $v (successive) (every:published (every:run (stage-judgment $v (ask-next) LNil) (every:settings 5000 diagonal) 3)))
"""
    early, later = metta(binary, work, "stage-judgment", body)
    # The first stage lacks the rule; the derivation needs the visit at the later stage.
    assert early == "()", early
    found = receipts(later)
    assert found and all(r.startswith("(found (probe-at 1 ") for r in found), later
    submit(binary, work, "derivation-call", setup,
           "(gslt:check-transform-derivation (successive) (ask-next) $record LNil 10000)", found[0], '("Nil")')
    for receipt in found:
        [checked] = metta(binary, work, "stage-judgment-replay", setup +
                          f"!(gslt:check-transform-derivation (successive) (ask-next) {receipt} LNil 10000)")
        assert checked.startswith('(Ok (nat (arguments ("Step" ("Nil")))'), checked


def check_meeting(binary, work):
    """Two probes can have the same proof at a stage neither searched."""
    loc = json.dumps(str(MODULE))
    setup = f"""(= (d $i) (stage-at $i (stage {loc} "Growing")))
(= (toD $i) (to (d $i) (interpret (sorts) (operators) (judgments))))
(= (start) (at (d 0) "Term" ("Ready" ("Seed"))))
(= (end) (at (d 0) "Term" ("Seed")))
(= (sites 0) (some (probe (d 0) (via) (via))))
(= (sites 1) (some (probe (d 1) (via (toD 1)) (via (toD 1)))))
(= (sites $i) (if (< $i 2) (empty) none))
(= (q) (stage-paths sites (start) (end) LNil))
(= (tip) (diagram (stages (d 0) (d 1) (d 2)) (arrows (arrow (d 0) (toD 1)) (arrow (d 1) (toD 2)))
                 (cone (d 2) (routes (word 0 1) (word 1) (word)))))
"""
    [out] = metta(binary, work, "matching-paths", setup +
                  "!(every:published (every:run (q) (every:settings 1000 diagonal) 3))")
    a, b = receipts(out)
    assert a.startswith("(found (probe-at 0 ") and b.startswith("(found (probe-at 1 "), out
    assert "(stage-at 2 " not in out, out
    shifted = b.replace("(probe-at 1 ", "(probe-at 2 ", 1)
    other = b.replace('"Halt"', '"Missing"', 1)
    assert b != other
    meeting, wrong_index, wrong_rule = metta(binary, work, "compare-paths", setup + f"""
!(every:meet-at (((q) {a} {b})) (tip) 10000)
!(every:meet-at (((q) {a} {shifted})) (tip) 10000)
!(every:meet-at (((q) {a} {other})) (tip) 10000)
""")
    assert meeting.startswith("(meeting (((probe (stage-at 2 ") and claim_of(a) in meeting, meeting
    assert wrong_index.startswith('(gslt:invalid "the probe is absent'), wrong_index
    assert wrong_rule.startswith("(gslt:invalid "), wrong_rule


def check_meeting_judgments(binary, work):
    """An inference expands under a native binder. Its parent cites it twice."""
    maps = json.dumps(str(HERE / 'theory_maps.module'))
    setup = f"""(= (old) (stage {maps} "UnderBinder"))
(= (new) (stage {maps} "UnderTargetBinder"))
""" + r'''(= (f) (to (new) (interpret (sorts ("Even" "Nat") ("Body" "Scope"))
    (operators ("Zero" "\"Nil\"()") ("Twice" "\"Step\"(\"Step\"(x))") ("Pack" "\"Bind\"(^x.?f[x])"))
    (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped")))))
(= (js 0) (some (visit (old) (via))))
(= (js 1) (some (visit (new) (via (f)))))
(= (js $i) (if (< $i 2) (empty) none))
(= (q) (stage-judgment js (at (old) (copied ("Pack" (lam ("Twice" ("Zero")))))) LNil))
(= (shape) (diagram (stages (old) (new)) (arrows (arrow (old) (f)))))
'''
    [out] = metta(binary, work, "meeting-source", setup +
                  "!(every:published (every:run (q) (every:settings 20000 diagonal) 7))")
    a, b = receipts(out)
    source = proof("PackTwice", proof("EvenZero"))
    target = proof("ScopeTerm", proof("NatStep", proof("NatStep", proof("NatNil"))))
    duplicate = proof("CopyScope", target, target)
    same(derivation(a)[1], proof("CopyPack", source, source))
    same(derivation(b)[1], duplicate)
    early, found = metta(binary, work, "meeting-search", setup + f"""
!(every:find-meeting (((q) {a} {b})) (shape) (rounds 0 0 20000))
!(every:find-meeting (((q) {a} {b})) (shape) (rounds 1 4 20000))
""")
    assert early == "(not-yet 1)" and found.startswith("(found (cone "), (early, found)
    assert '(routes (word 0) (word))' in found and render(duplicate) in found, found
    # Keep one citation intact and cite its child's derivation for the other.
    damaged = found.replace(render(duplicate), render(proof("CopyScope", target, target[1])), 1)
    assert damaged != found
    checked, bad = metta(binary, work, "meeting-replay", setup + f"""
!(every:check-meeting (((q) {b} {a})) (shape) {found} 30000)
!(every:check-meeting (((q) {a} {b})) (shape) {damaged} 30000)
""")
    assert checked.startswith("(Ok (meeting (((visit ") and render(duplicate) in checked, checked
    assert bad.startswith("(gslt:invalid "), bad


COMMON_PROOF = """Module CommonProof {
  Theory Facts() {
    Types { T; }
    Terms { A . |- "a" : T; }
    Judgments { seed(T); verified(T); }
    Inferences { Start . x:T |- seed(x); Direct . x:T |- verified(x); }
  }
  Theory Both() {
    Facts()
    Inferences { Lift . x:T | seed(x) |- verified(x); }
  }
  theory Both()
}
"""


def check_coalescence(binary, work):
    """Two distinct source derivations have the same root after interpretation."""
    module = work / "CommonProof.module"
    module.write_text(COMMON_PROOF)
    loc = json.dumps(str(module))
    setup = f"""(= (old) (stage {loc} "Both"))
(= (new) (stage {loc} "Facts"))
(= (j 0) (some (visit (old) (via))))
(= (j $n) (if (== $n 0) (empty) none))
(= (q) (stage-judgment j (at (old) (verified ("A"))) LNil))
(= (there) (to (new) (interpret (sorts) (operators) (judgments))))
(= (shape) (diagram (stages (old) (new)) (arrows (arrow (old) (there)))))
(= (start) (diagram (stages (old)) (arrows) (cone (old) (routes (word)))))
"""
    [out] = metta(binary, work, "initial-trees", setup +
                  "!(every:published (every:run (q) (every:settings 5000 diagonal) 2))")
    a, b = receipts(out)
    direct = proof("Direct", ['"A"'])
    via_seed = proof("Lift", proof("Start", ['"A"']))
    same(derivation(a)[1], direct)
    same(derivation(b)[1], via_seed)
    pairs = f"(((q) {a} {b}))"
    original, found = metta(binary, work, "meet-later", setup + f"""
!(every:meet-at {pairs} (start) 10000)
!(every:find-meeting {pairs} (shape) (rounds 0 3 10000))
""")
    assert original.startswith("(different-at "), original
    assert found.startswith("(found (cone ") and render(direct) in found, found
    # The mapped proof no longer uses Seed. Even so, an altered Seed
    # citation at the source must fail before comparing proof images.
    altered_seed = b.replace('"proof:Start"', '"proof:Direct"', 1)
    assert altered_seed != b
    bad_seed, = metta(binary, work, "coalescence-source", setup +
        f"!(every:check-meeting (((q) {a} {altered_seed})) (shape) {found} 20000)")
    invalid(bad_seed)
    submit(binary, work, "meeting-call", setup, f"(every:check-meeting {pairs} (shape) $record 20000)",
           found, "(word 0)")
    altered = found.replace('"proof:Direct"', '"proof:Start"', 1)
    assert altered != found
    replayed, rejected = metta(binary, work, "replay-root", setup + f"""
!(every:check-meeting {pairs} (shape) {found} 20000)
!(every:check-meeting {pairs} (shape) {altered} 20000)
""")
    assert replayed.startswith("(Ok (meeting ") and rejected.startswith("(gslt:invalid "), (replayed, rejected)


def check_distinct_at_stage(binary, work):
    """The empty path and one trip round a loop still differ here."""
    ch = json.dumps(str(MODULE))
    setup = f"""(= (loop) (stage {ch} "Loops"))
(= (stuck) (at (loop) "Term" ("Start" ("Seed"))))
(= (one 0) (some (probe (loop) (via) (via))))
(= (one $n) (if (== $n 0) (empty) none))
(= (q) (stage-paths one (stuck) (stuck) LNil))
(= (shape) (diagram (stages (loop)) (arrows)))
(= (tip) (ind:attach (shape) (cone (loop) (routes (word)))))
"""
    [out] = metta(binary, work, "common-endpoints", setup +
                  "!(every:published (every:run (q) (every:settings 1000 diagonal) 2))")
    empty, loop, *_ = receipts(out)
    together, different, pending = metta(binary, work, "compare-loop", setup + f"""
!(every:meet-at (((q) {empty} {empty}) ((q) {loop} {loop})) (tip) 1000)
!(every:meet-at (((q) {empty} {empty}) ((q) {empty} {loop})) (tip) 1000)
!(every:find-meeting (((q) {empty} {loop})) (shape) (rounds 0 1 1000))
""")
    assert together.startswith("(meeting ") and together.count("(probe ") == 2, together
    assert together.count('"Repeat"') == 1, together
    assert different.startswith("(different-at ") and '"Repeat"' in different, different
    assert pending == "(not-yet 2)", pending


def check_resume(binary, work):
    setup = stage_setup() + f"""
(= (two)
   (let (Ok (StageProgram $_ $_1 $program))
        (gslt:compile-probe-stage (stage {language(work)} "Two") LNil) $program))
"""
    paused = metta(binary, work, "pause", setup + """!(every:run (question) (settings) 3)
!(every:run (local-paths (two) "T" ("A") ("C")) (every:settings 100 diagonal) 1)
""")
    stage_cursor, local_cursor = paused
    assert stage_cursor.startswith("(every:cursor 3 ") and local_cursor.startswith("(every:cursor 1 "), paused
    resumed = metta(binary, work, "resume", setup + f"""!(every:published (every:resume {stage_cursor} 2))
!(every:published (every:run (question) (settings) 5))
!(every:advance {local_cursor})
!(every:published (every:run (local-paths (two) "T" ("A") ("C")) (every:settings 100 diagonal) 2))
""")
    later, straight, step, two_rounds = resumed
    # A cursor printed by one process and resumed by another is the uninterrupted run.
    assert later == straight and receipts(later), (later, straight)
    assert step.startswith("(every:advanced ((found (local 200) ") and receipts(two_rounds), step
    new = step[len("(every:advanced "):step.index(") (every:cursor ") + 1]
    assert new == two_rounds, (new, two_rounds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "AllProofs.module").write_text(LANGUAGE)
    for check in (check_paths, check_pending_replay, check_conversions, check_fixed_endpoints, check_guarded_paths,
                  check_loop, check_dense, check_dense_first, check_judgments, check_unknown, check_guarded_function,
                  check_collections,
                  check_stages, check_pending_route, check_divergent, check_equation_family, check_premise_input,
                  check_diagram, check_stage_judgment, check_meeting, check_meeting_judgments,
                  check_coalescence, check_distinct_at_stage, check_resume):
        check(binary, work)
        print(f"ok {check.__name__}")
    print("Checked local and staged proofs, fair scheduling, and resumption after unfinished work.")


if __name__ == "__main__":
    main()
