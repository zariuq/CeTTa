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

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[1] / "lib/tcalc_gslt_every_proof.metta"
MODULE = HERE / "stage_search.module"


def run(binary, path, *options):
    """Run one interpreter process."""
    done = subprocess.run([binary, *options, path], text=True, capture_output=True, timeout=600, check=True)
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


def tcalc(binary, work, name, program, goal):
    path = work / f"{name}.tcalc"
    path.write_text(program + goal + "\n")
    return run(binary, path, "--lang", "tcalc").splitlines()


def program(*lines):
    return "".join(line + "\n" for line in lines)


def quoted(text):
    return json.dumps(text)


TWO = program("(step one)", "(result-sort A T)", "(result-sort B T)", "(result-sort C T)",
              "(rewrite R1 (at T (A) ~> (B)))", "(rewrite R2 (at T (A) ~> (B)))",
              "(rewrite R3 (at T (B) ~> (C)))")
CONVERTS = program("(step one)", "(result-sort A T)", "(result-sort B T)", "(result-sort C T)",
                   "(result-sort D T)", "(rewrite R1 (at T (A) ~> (B)))",
                   "(equation E1 (at T (B) = (C)))", "(rewrite R3 (at T (C) ~> (D)))")
LOOP = program("(step one)", "(result-sort A T)", "(result-sort B T)",
               "(rewrite Stay (at T (A) ~> (A)))", "(rewrite Leave (at T (A) ~> (B)))")
WORDS = program("(mode letter (in $v))", "(mode word (in $v))", "(infer First --- (letter A))",
                "(infer Second --- (letter A))", "(infer Repeat (letter $x) (letter $x) --- (word $x))")
CHOICE = program("(store set)", "(native-binder lam)", "(telescope A (result T))", "(telescope B (result T))",
                 "(mode leaf (in $x) (sorts T))", "(mode choice (in))", "(infer E --- (leaf A))",
                 "(infer F --- (leaf B))", "(infer Choice (($x T)) (leaf $x) --- (choice))")
UNKNOWN = program("(native-binder lam)", "(telescope A (result T))", "(telescope B (result T))",
                  "(mode seen (in $x) (sorts T))", "(mode picked (in $x) (sorts T))",
                  "(infer Fact --- (seen A))",
                  "(infer Choose (($f (Arrow T (Arrow T T)))) (seen ($f A B)) --- (picked ($f B A)))")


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


def check_paths(binary, work):
    body = f"""(= (two) {quoted(TWO)})
(= (settings) (every:settings 100 diagonal))
!(every:published (every:run (local-paths (two) T (A) (C)) (settings) 1))
!(every:status (every:run (local-paths (two) T (A) (C)) (settings) 1))
!(every:published (every:run (local-paths (two) T (A) (C)) (settings) 3))
!(every:status (every:run (local-paths (two) T (A) (C)) (settings) 3))
!(every:published (every:run (local-paths (two) T (C) (A)) (settings) 2))
!(every:status (every:run (local-paths (two) T (C) (A)) (settings) 2))
"""
    early, early_status, found, status, none, closed = metta(binary, work, "paths", body)
    # A bounded miss: the first round has seen no path and claims nothing.
    assert early == "()" and early_status == "(open)", (early, early_status)
    proofs = receipts(found)
    assert len(proofs) == 2 and status == "(exhausted (closed-search 3))", (found, status)
    assert ['"R1"' in p for p in proofs] == [True, False] and all('"R3"' in p for p in proofs), proofs
    # Two proofs, one endpoint: the rule occurrence distinguishes them.
    assert all(" ~>* (C) " in p for p in proofs), proofs
    for p in proofs:
        assert tcalc(binary, work, "replay-path", TWO, f"(check-proof {claim_of(p)})")[-1].startswith(
            "(proof checked "), p
    # A genuine negative: every subject seen has a complete listing and no walk continues.
    assert none == "()" and closed == "(exhausted (closed-search 2))", (none, closed)


def check_pending_replay(binary, work):
    """A closed edge table can still have an unfinished replay."""
    chain = program("(step one)", "(result-sort A0 T)", "(result-sort A1 T)", "(result-sort A2 T)",
                    "(rewrite R0 (at T (A0) ~> (A1)))", "(rewrite R1 (at T (A1) ~> (A2)))")
    body = f"""(= (p) {quoted(chain)})
(= (paused) (every:run (local-paths (p) T (A0) (A2)) (every:settings 6 diagonal) 3))
!(every:published (paused))
!(every:status (paused))
!(every:published (every:resume (paused) 4))
!(every:status (every:resume (paused) 4))
"""
    early, status, found, complete = metta(binary, work, "pending-replay", body)
    assert early != "()" or status == "(open)", (early, status)
    [proof] = receipts(found)
    assert complete.startswith("(exhausted ") and ('"R0"' in proof and '"R1"' in proof), (complete, proof)
    replayed = tcalc(binary, work, "continued", chain, f"(check-proof {claim_of(proof)})")
    assert replayed[-1].startswith("(proof checked "), replayed


def check_conversions(binary, work):
    body = f"""(= (converts) {quoted(CONVERTS)})
(= (settings) (every:settings 100 diagonal))
!(every:published (every:run (local-paths (converts) T (A) (D)) (settings) 3))
!(every:published (every:run (local-paths (converts) T (B) (C)) (settings) 2))
!(every:status (every:run (local-paths (converts) T (A) (D)) (settings) 3))
!(every:status (every:run (local-paths (converts) T (B) (C)) (settings) 4))
"""
    through, conversion, closed, settled = metta(binary, work, "conversions", body)
    assert closed == "(exhausted (closed-search 3))" and settled.startswith("(exhausted "), (closed, settled)
    # Two ways of cutting R1, E1, R3 into edges present one proof.
    [proof] = receipts(through)
    assert re.findall(r'\((rewrite|forward|reverse) "([^"]+)"', proof) == [
        ("rewrite", "R1"), ("forward", "E1"), ("rewrite", "R3")], proof
    [only] = receipts(conversion)
    assert "(prove T (B) = (C)" in only, only
    for p in (proof, only):
        assert tcalc(binary, work, "replay-conversion", CONVERTS, f"(check-proof {claim_of(p)})")[-1].startswith(
            "(proof checked "), p


def check_fixed_endpoints(binary, work):
    """Keep distinct simple conversions and paths, with evidence for each use."""
    many = CONVERTS + program("(equation E2 (at T (B) = (C)))", "(result-sort X T)",
                             "(equation E3 (at T (B) = (X)))", "(equation E4 (at T (X) = (C)))")

    def listing(question, count, source=many):
        *results, status = tcalc(binary, work, "between", source, f"(derivations T {question})")
        assert status.startswith("(derivations complete "), (question, results, status)
        assert len(set(results)) == len(results) == count, (question, results)
        for item in results:
            assert item.startswith(("(edge (prove ", "(reached (prove ")), item
            claim = item[item.index("(prove "):-1]
            done = tcalc(binary, work, "check-between", source, f"(check-proof {claim})")
            assert done[-1].startswith("(proof checked "), done
        return results

    def laws(results):
        return {tuple(re.findall(r'\((?:forward|reverse) "(E[1-4])"', p)) for p in results}

    expected = {("E1",), ("E2",), ("E3", "E4")}
    assert laws(listing("(B) = (C)", 3)) == expected
    assert laws(listing("(C) = (B)", 3)) == {tuple(reversed(p)) for p in expected}
    listing("(A) = (D)", 0)
    listing("(B) = (B)", 1)
    listing("(A) ~> (D)", 0)
    assert laws(listing("(A) ~> (C)", 3)) == expected
    assert laws(listing("(A) ~>* (D)", 3)) == expected

    body = f"""(= (program) {quoted(many)})
(= (find) (local-paths (program) T (B) (C)))
!(let $c (every:run (find) (every:settings 1 diagonal) 1) ((every:published $c) (every:status $c)))
!(let $c (every:run (find) (every:settings 1000 diagonal) 3) ((every:published $c) (every:status $c)))
"""
    early, late = metta(binary, work, "conversion-choices", body)
    assert early == "(() (open))", early
    results, status = atoms(late[1:-1])
    proofs = receipts(results)
    assert status.startswith("(exhausted ") and len(proofs) == 3 and laws(proofs) == expected, late
    for p in proofs:
        done = tcalc(binary, work, "check-conversion-path", many, f"(check-proof {claim_of(p)})")
        assert done[-1].startswith("(proof checked "), done


def check_guarded_paths(binary, work):
    """Judgments used by an equation belong to the proof of the whole path."""
    guest = program("(step one)", "(result-sort A T)", "(result-sort B T)", "(result-sort C T)",
                    "(mode ok (in $v) (sorts T))", "(infer Yes --- (ok (A)))", "(infer Agreed --- (ok (A)))",
                    "(equation E (at T (A) = (B) (when (relation ok (sorts T) (A)))))",
                    "(rewrite R (at T (B) ~> (C)))")
    body = f"""(= (guest) {quoted(guest)})
(= (settings) (every:settings 2000 diagonal))
!(let $c (every:run (local-paths (guest) T (A) (B)) (settings) 2) ((every:published $c) (every:status $c)))
!(let $c (every:run (local-paths (guest) T (A) (C)) (settings) 2) ((every:published $c) (every:status $c)))
!((every:retry 1) (every:retry 2) (every:retry 3) (every:retry 4) (every:retry 8) (every:retry 12))
"""
    equation, path, retries = metta(binary, work, "guarded", body)
    assert retries == "(1 2 1 3 4 3)", retries
    for target, answer in (("B", equation), ("C", path)):
        found, status = atoms(answer[1:-1])
        choices = receipts(found)
        assert len(choices) == 2 and status.startswith("(exhausted "), answer
        assert {re.search(r'\(context\)\) (\d+) \(fresh', item).group(1) for item in choices} == {"0", "1"}
        for item in choices:
            claim = claim_of(item)
            assert f"~>* ({target}) (derivation " in claim and "(parents 1)" in claim, claim
            done = tcalc(binary, work, "guarded-replay", guest, f"(check-proof {claim})")
            assert done[-1].startswith("(proof checked "), done
    # Rank is an observation bound. Cutting off a genuine longer path leaves the question open.
    for rank in (1, 2):
        *answers, status = tcalc(binary, work, "cut", TWO, f"(derivations T (A) ~>* (C) (proofs {rank}))")
        if rank == 1:
            assert not answers and status.startswith("(derivations unfinished "), status
        else:
            assert len(answers) == 2 and status.startswith("(derivations complete "), (answers, status)


def check_dense(binary, work):
    """The same closed vertex set can exclude D and admit infinitely many walks to C."""
    graph = program("(step one)", "(result-sort A T)", "(result-sort B T)", "(result-sort C T)",
                    "(result-sort D T)",
                    *(f"(rewrite {a}{b} (at T ({a}) ~> ({b})))" for a in "ABC" for b in "ABC"))
    body = f"""(= (dense) {quoted(graph)})
(= (settings) (every:settings 100 diagonal))
!(let $c (every:run (local-paths (dense) T (A) (D)) (settings) 40) ((every:published $c) (every:status $c)))
!(let $c (every:run (local-paths (dense) T (A) (C)) (settings) 12) ((every:published $c) (every:status $c)))
"""
    negative, reachable = metta(binary, work, "dense", body)
    assert negative.startswith("(() (exhausted "), negative
    published, status = atoms(reachable[1:-1])
    proofs = receipts(published)
    lengths = [p.count("(rewrite ") for p in proofs]
    assert status == "(open)" and min(lengths) == 1 and max(lengths) > 3, (status, lengths)
    assert len(set(map(claim_of, proofs))) == len(proofs), lengths
    # Without a rank the work allowance alone must interrupt an infinite path listing.
    path = work / "dense-unranked.tcalc"
    path.write_text(graph + "(derivations T (A) ~>* (D))\n")
    output = run(binary, path, "--lang", "tcalc", "--profile", "budget=400").splitlines()
    assert output == ["(derivations unfinished (work 400))"], output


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
    assert receipt.startswith("(found (probe-at 12 ") and '(rewrite "Direct"' in receipt, receipt


def check_loop(binary, work):
    body = f"""(= (loop) {quoted(LOOP)})
(= (settings) (every:settings 100 diagonal))
!(let $c (every:run (local-paths (loop) T (A) (B)) (settings) 4) ((every:published $c) (every:status $c)))
"""
    [line] = metta(binary, work, "loop", body)
    published, status = atoms(line[1:-1])
    proofs = receipts(published)
    # Infinitely many proofs of one endpoint: one more each round, never exhausted.
    assert [p.count('"Stay"') for p in proofs] == [0, 1, 2, 3] and status == "(open)", line


def check_judgments(binary, work):
    body = f"""(= (words) {quoted(WORDS)})
(= (choice-program) {quoted(CHOICE)})
(= (settings) (every:settings 100 diagonal))
!(every:published (every:run (local-judgment (words) (word A)) (settings) 1))
!(every:status (every:run (local-judgment (words) (word A)) (settings) 1))
!(every:published (every:run (local-judgment (words) (word A)) (settings) 2))
!(every:status (every:run (local-judgment (words) (word A)) (settings) 2))
!(every:published (every:run (local-judgment (choice-program) (choice)) (settings) 3))
"""
    miss, open_, found, saturated, choices = metta(binary, work, "judgments", body)
    assert miss == "()" and open_ == "(open)", (miss, open_)
    proofs = receipts(found)
    assert len(proofs) == 4 and saturated == "(exhausted (saturated 2 4))", (found, saturated)
    # A shared subproof: one letter proof cited twice.
    assert sum("(parents 1 1)" in p for p in proofs) == 2, proofs
    for p in proofs:
        checked = tcalc(binary, work, "replay-word", WORDS, f"(read-judgment {claim_of(p)} (conclusion (word A)))")
        assert checked[0].startswith("(judgment-proof checked "), (p, checked)
    # An input introduced only by a premise: both values of x are found.
    picked = receipts(choices)
    assert len(picked) == 2 and any('("x" A)' in p for p in picked) and any('("x" B)' in p for p in picked), picked


def check_unknown(binary, work):
    supply = "(supply (every:abstractions (x y) (A B)))"
    body = f"""(= (unknown) {quoted(UNKNOWN)})
(= (settings) (every:settings 1000 diagonal))
!(every:abstractions (x y) (A B))
!(every:published (every:run (local-judgment (unknown) (picked B)) (settings) 6))
!(every:published (every:run (local-judgment (unknown) (picked B) {supply}) (settings) 2))
!(every:published (every:run (local-judgment (unknown) (picked A) {supply}) (settings) 2))
"""
    offers, family, exposed, erased = metta(binary, work, "unknown", body)
    assert offers == "((x. (y. x)) (x. (y. y)) (x. (y. A)) (x. (y. B)))", offers
    # Six ranks do not suffice. The native grammar stream reaches the projection later.
    assert family == "()", family
    native = tcalc(binary, work, "later-projection", UNKNOWN, "(derive (picked B) (proofs 128))")
    assert any('("f" (lam (lam ^1)))' in item for item in native), native
    # seen(f A B) is seen(A) for both solutions; picked(f B A) separates them.
    [first] = receipts(exposed)
    [second] = receipts(erased)
    assert '("f" (lam (lam ^1)))' in first and '("f" (lam (lam A)))' in second, (first, second)
    for p, goal in ((first, "(picked B)"), (second, "(picked A)")):
        checked = tcalc(binary, work, "replay-unknown", UNKNOWN, f"(read-judgment {claim_of(p)} (conclusion {goal}))")
        assert checked[0].startswith("(judgment-proof checked "), (p, checked)


def check_collections(binary, work):
    """Equal members of a bag keep separate positions: four matches, one endpoint."""
    output = work / "bag.tcalc"
    driver = work / "bag-compile.metta"
    stage_library = HERE.parents[1] / "lib/tcalc_gslt_stage_search.metta"
    source, entry, destination = (json.dumps(str(x)) for x in (HERE / "argument_partitions.module", "BagEntry", output))
    driver.write_text(f"""!(import! &self {json.dumps(str(stage_library))})
!(case (gslt:compile-transform {source} {entry} LNil)
  (((Compiled $rules $frames $text) (let $written (fs:write {destination} $text) (compiled $rules $frames)))
   ($error $error)))
""")
    assert atoms(run(binary, driver))[1].startswith("(compiled "), driver
    bag = output.read_text()
    body = f"""(= (bag) {quoted(bag)})
!(let $c (every:run (local-paths (bag) "T" ("Use" ("Items" ("A") ("A"))) ("Done")) (every:settings 3000 diagonal) 2)
   ((every:published $c) (every:status $c)))
"""
    [line] = metta(binary, work, "collections", body)
    published, status = atoms(line[1:-1])
    proofs = receipts(published)
    addresses = sorted(re.findall(r"\(choose [0-9 ]+\)", p)[0] for p in proofs)
    assert addresses == ["(choose 0 0 1 1)", "(choose 0 1 1)", "(choose 1 0 1)", "(choose 1 1)"], proofs
    assert status == "(exhausted (closed-search 2))", status
    for p in proofs:
        assert tcalc(binary, work, "replay-bag", bag, f"(check-proof {claim_of(p)})")[-1].startswith(
            "(proof checked "), p
    # The reachability observation keeps one path per endpoint and no address.
    reached = [s for s in tcalc(binary, work, "reach-bag", bag, '(reachable "T" ("Use" ("Items" ("A") ("A"))))')
               if s.startswith('(reached (prove "T" ("Use" ("Items" ("A") ("A"))) ~>* ("Done")')]
    assert len(reached) == 1 and "(choose" not in reached[0], reached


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
    assert re.findall(r'\(rewrite "([^"]+)"', proof) == ["Open", "Arrive", "Finish"], proof
    assert proof.count("(at 0 0)") == 3 and '(fact "Enabled"' in proof, proof
    # One-proof callers keep the first-success diagonal: same probe, same proof.
    assert first.startswith("(found (probe-at 2 ") and claim_of(first) == proof, first
    assert first[first.index("(probe (stage"):] == receipt[receipt.index("(probe (stage"):], (first, receipt)
    # The ordinary stage reader replays the receipt at its listed probe.
    replay = setup + f"!(gslt:check-transform-stages probes (left) (right) {receipt} LNil 3000)\n"
    [checked] = metta(binary, work, "stages-replay", replay)
    assert checked == f"(Ok {proof})", checked


def check_pending_route(binary, work):
    """Retry a listed map when formation needed more work on its first turn."""
    setup = stage_setup() + """(= (only 0) (some (joined-probe)))
(= (q) (stage-paths only (left) (right) LNil))
(= (first) (every:run (q) (every:settings 180 diagonal) 1))
"""
    [out] = metta(binary, work, "pending-route", setup + "!(every:published (every:resume (first) 2))")
    [proof] = receipts(out)
    assert proof.startswith("(found (probe-at 0 ") and '"Finish"' in proof, proof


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
    assert receipt.startswith("(found (probe-at 1 ") and '(rewrite "Branch"' in receipt, receipt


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
    assert proofs and re.findall(r'\((?:rewrite|forward) "([^"]+)"', claim_of(proofs[0])) == ["Halt"], proofs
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
    assert '(rewrite "Select"' in receipt and '(step "Result" ("Look" ("Wrap" ("Key")))' in receipt, receipt
    assert "(suggest" not in receipt, receipt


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
    assert re.findall(r'\(rewrite "([^"]+)"', claim_of(receipt)) == ["Choose"], receipt
    checked, separated, refused = metta(binary, work, "diagram-replay", setup + f"""
!(gslt:check-transform-diagram (arrows (ext)) (begin) (ready) {receipt} LNil 1000)
!(gslt:check-transform-diagram (arrows) (begin) (ready) {certificate} LNil 1000)
!(gslt:check-transform-diagram (arrows (ext)) (begin) (ready) {certificate} LNil 1000)
""")
    assert checked == f"(Ok {claim_of(receipt)})", checked
    assert separated == "(paths absent)", separated
    # The same receipt does not close the larger diagram.
    assert refused.startswith("(gslt:refused "), refused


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
    other = b.replace('(rewrite "Halt"', '(rewrite "Missing"', 1)
    assert b != other
    meeting, wrong_index, wrong_rule = metta(binary, work, "compare-paths", setup + f"""
!(every:meet-at (((q) {a} {b})) (tip) 10000)
!(every:meet-at (((q) {a} {shifted})) (tip) 10000)
!(every:meet-at (((q) {a} {other})) (tip) 10000)
""")
    assert meeting.startswith("(meeting (((probe (stage-at 2 ") and claim_of(a) in meeting, meeting
    assert wrong_index.startswith('(gslt:refused "the probe is absent'), wrong_index
    assert wrong_rule.startswith("(gslt:refused "), wrong_rule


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
    assert a.count("(inference ") == 3 and "(parents 2 2)" in a, a
    assert b.count("(inference ") == 5 and "(parents 4 4)" in b, b
    early, found = metta(binary, work, "meeting-search", setup + f"""
!(every:find-meeting (((q) {a} {b})) (shape) (rounds 0 0 20000))
!(every:find-meeting (((q) {a} {b})) (shape) (rounds 1 4 20000))
""")
    assert early == "(not-yet 1)" and found.startswith("(found (cone "), (early, found)
    assert '(routes (word 0) (word))' in found and '(parents 4 4)' in found, found
    damaged = found.replace("(parents 4 4)", "(parents 4 3)")
    checked, bad = metta(binary, work, "meeting-replay", setup + f"""
!(every:check-meeting (((q) {b} {a})) (shape) {found} 30000)
!(every:check-meeting (((q) {a} {b})) (shape) {damaged} 30000)
""")
    assert checked.startswith("(Ok (meeting (((visit ") and "(parents 4 4)" in checked, checked
    assert bad.startswith("(gslt:refused "), bad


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
    assert a.count("(inference ") == 1 and b.count("(inference ") == 2, out
    pairs = f"(((q) {a} {b}))"
    original, found = metta(binary, work, "meet-later", setup + f"""
!(every:meet-at {pairs} (start) 10000)
!(every:find-meeting {pairs} (shape) (rounds 0 3 10000))
""")
    assert original.startswith("(different-at "), original
    assert found.startswith("(found (cone ") and "(same-tree " in found, found
    # The second proof table contains the now unused seed. Both tables
    # are checked in full. Only the reachable tree determines agreement.
    assert found.count("(derivation ") == 2 and found.count("(inference ") == 3, found
    submit(binary, work, "meeting-call", setup, f"(every:check-meeting {pairs} (shape) $record 20000)",
           found, "(word 0)")
    altered = found.replace("(context)) 0 (fresh", "(context)) 1 (fresh")
    assert altered != found
    replayed, rejected = metta(binary, work, "replay-root", setup + f"""
!(every:check-meeting {pairs} (shape) {found} 20000)
!(every:check-meeting {pairs} (shape) {altered} 20000)
""")
    assert replayed.startswith("(Ok (meeting ") and rejected.startswith("(gslt:refused "), (replayed, rejected)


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
    setup = stage_setup() + f"(= (two) {quoted(TWO)})\n"
    paused = metta(binary, work, "pause", setup + """!(every:run (question) (settings) 3)
!(every:run (local-paths (two) T (A) (C)) (every:settings 100 diagonal) 1)
""")
    stage_cursor, local_cursor = paused
    assert stage_cursor.startswith("(every:cursor 3 ") and local_cursor.startswith("(every:cursor 1 "), paused
    resumed = metta(binary, work, "resume", setup + f"""!(every:published (every:resume {stage_cursor} 2))
!(every:published (every:run (question) (settings) 5))
!(every:advance {local_cursor})
!(every:published (every:run (local-paths (two) T (A) (C)) (every:settings 100 diagonal) 2))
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
    for check in (check_paths, check_pending_replay, check_conversions, check_fixed_endpoints, check_guarded_paths,
                  check_loop, check_dense, check_dense_first, check_judgments, check_unknown, check_collections,
                  check_stages, check_pending_route, check_divergent, check_equation_family, check_premise_input,
                  check_diagram, check_stage_judgment, check_meeting, check_meeting_judgments,
                  check_coalescence, check_distinct_at_stage, check_resume):
        check(binary, work)
        print(f"ok {check.__name__}")
    print("Checked local and staged proofs, fair scheduling, and resumption after unfinished work.")


if __name__ == "__main__":
    main()
