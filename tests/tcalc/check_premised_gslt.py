#!/usr/bin/env python3
"""Check ordered calls of the authored step in plain CeTTa."""

import argparse
from itertools import product
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from check_declared_equations import Goal, lower_goal, write_goal


GOALS = (
    Goal("union", "RegexCore", "~>",
         '"rx:nullable"("rx:union"("rx:zero","rx:epsilon"))', '"rx:true"', 0,
         ("NULL-UNION", "NULL-ZERO", "NULL-EPSILON", "OR-FT"), sort="Bool"),
    Goal("repeat", "RegexCore", "~>",
         '"rx:nullable"("rx:union"("rx:epsilon","rx:epsilon"))', '"rx:true"', 0,
         ("NULL-UNION", "NULL-EPSILON", "OR-TT"), sort="Bool"),
    Goal("domain", "Peano", "~>",
         '"Pi"("App"("Lam"("Srt"("SortType"),^x.x),"Con"("c:zero")),^y.y)',
         '"Pi"("Con"("c:zero"),^y.y)', 0, ("PiDomain", "Beta"), sort="LFTerm"),
    Goal("body", "Peano", "~>",
         '"Pi"("Srt"("SortType"),^x."App"("Lam"("Srt"("SortType"),^y.y),x))',
         '"Pi"("Srt"("SortType"),^x.x)', 0, ("Beta",), sort="LFTerm"),
)
METTA = Goal(
    "if", "MeTTaCore", "~>",
    '"mc.eval"("mp.nil","nat.s"("nat.s"("nat.z")),"ma.if"("ma.bool"("bool.t"),'
    '"ma.nat"("nat.z"),"ma.nat"("nat.s"("nat.z"))))',
    '"mvs.cons"("ma.nat"("nat.z"),"mvs.nil")',
    0, ("EVAL-IF", "EVAL-BOOL", "EVAL-IF-T", "EVAL-NAT", "EVAL-IF-NIL", "VALS-APP-CONS"), sort="MVals",
)


def check_open_inputs(binary, work):
    declarations = """(result-sort A T)
(result-sort B T)
(result-sort Ok T)
(result-sort Query T)
(result-sort Eq T)
(result-sort Look T)
(result-sort Got T)
(congruence Eq 0 T)
(congruence Eq 1 T)
(congruence Look 0 T)
(congruence Got 0 T)
(rewrite Identity (at T (Eq $a $a) ~> (Ok)))
(rewrite Lookup (at T (Look $x) ~> (Got $x)))
"""

    def observe(label, body, result="(Got $y)", listing="", expected="proved", source=declarations,
                suggest=None, target=None):
        program = f"{source}\n{listing}\n(rewrite Ask (at T (Query) ~> {result} (when {body})))"
        question = f"(prove T (Query) ~> {target or result.replace('$y', '(A)')})"
        profile = ["--profile", "internal=presented"] if listing else []

        def ask(proof=None):
            name = "input-" + label + ("-replay" if proof else "")
            # A suggestion is available only to discovery. Replay sees just the proof.
            where = write_goal(work, name, program, question, proof or suggest)
            return run(binary, "--lang", "tcalc", *profile, where).splitlines()

        trace = ask()
        assert trace[-1].startswith(f"(proof {expected} "), (label, trace)
        if expected == "proved":
            [proof, _] = trace
            [status] = ask(proof)
            assert status.startswith("(proof checked "), (label, status)
            return proof

    observe("nonlinear", "(step T (Eq (A) $y) (Ok))")
    observe("result-fixes-input", "(step T (Look $y) (Got (A)))")
    observe("unconstrained", "(step T (Look $y) (Got $z))")
    open_request = "(step T (Look $y) (Got $z))"
    values = "(suggest (B) (A))"
    found = observe("suggest", open_request, suggest=values)
    assert "(Look (A))" in found and "suggest" not in found
    found = observe("suggest-miss", open_request, suggest="(suggest (B))")
    assert "(Look (A))" in found and "suggest" not in found
    observe("suggest-conflict", "(step T (Eq (A) (B)) (Ok))", "(Ok)",
            expected="refused", suggest=values)
    paired = observe("suggest-pair", "(step T (Look (Eq $y $w)) (Got $z))",
                     "(Eq $y $w)", target="(Eq (A) (B))", suggest=values)
    assert "(Look (Eq (A) (B)))" in paired
    observe("suggest-repeat", "(step T (Look (Eq $y $y)) (Got $z))", "(Eq $y $y)",
            target="(Eq (A) (B))", suggest=values, expected="unfinished")
    observe("private", "(scope (sorts T) (x. (step T (Eq x $y) (Ok))))", "(Ok)", expected="refused")
    observe("suggest-private", "(scope (sorts T) (x. (step T (Eq x $y) (Ok))))", "(Ok)",
            expected="refused", suggest=values)
    observe("suggest-closed", "(scope (sorts T) (x. (step T (Look $y) (Got $z))))", suggest=values)
    scoped = observe("closed", "(scope (sorts T) (x. (step T (Eq (A) $y) (Ok))))")
    assert "(scope (sorts T) (lam " in scoped
    observe("same", "(step T (Eq (A) $y) (Ok))", listing="(presentations same)")
    observe("directed", "(step T (Look $y) (Ok))",
            listing="(presentations same (show T (Look (A)) (Eq (B) (B))))")
    observe("literal", '(step T (Eq (A) ((Free T) "y")) (Ok))', "(Ok)", expected="refused")
    # An open cycle has no first proof. Adding a seed to the second
    # relation makes both relations productive.
    cycle = """(result-sort A T)
(result-sort Query T)
(result-sort Ok T)
(result-sort P T)
(result-sort Q T)
(congruence P 0 T)
(congruence Q 0 T)
(rewrite One (at T (P $a) ~> (Ok) (when (step T (Q $a) (Ok)))))
(rewrite Two (at T (Q $a) ~> (Ok) (when (step T (P $a) (Ok)))))
"""
    observe("cycle", "(step T (P $y) (Ok))", "(Ok)", expected="refused", source=cycle)
    grounded = cycle + "(rewrite Base (at T (Q (A)) ~> (Ok)))"
    observe("seed", "(step T (Q $y) (Ok))", "(Ok)", source=grounded)
    inherited = observe("through-child", "(step T (P $y) (Ok))", "(Ok)", source=grounded)
    assert '"One" (at' in inherited and '"Base" (at' in inherited, inherited


def check_shared_parameters(binary, work, lib):
    """Keep the original endpoints and citations for independent source replay."""
    source = Path(__file__).parent / "modules/logic/RelationalLogic.module"
    program = work / "path.tcalc"
    driver = work / "path.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(lib / "tcalc_gslt_transform.metta"))})\n'
                      + compile_theory(source.resolve(), "Rel", program) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Rel" 25 0)']
    declarations = program.read_text()
    assert declarations.count('(rewrite "PathStep" ') == 1
    assertions = []

    def replay(label, statement, proof, expected):
        test = write_goal(work, f"path-{label}-replay", declarations, statement, proof)
        verdict = run(binary, "--lang", "tcalc", test)
        status = "invalid-witness" if expected == "0/0" else "checked"
        assert verdict.startswith(f"(proof {status} "), (label, verdict)
        assertions.append("\t".join((label, expected, test.read_text().splitlines()[-1])))

    def prove(label, term, expected):
        statement = f'(prove "Prop" {term} ~> ("Yes"))'
        test = write_goal(work, f"path-{label}", declarations, statement)
        proof, verdict = run(binary, "--lang", "tcalc", test).splitlines()
        assert verdict.startswith("(proof proved "), (label, verdict)
        replay(label, statement, proof, expected)
        return statement, proof

    prove("edge", '("Edge" ("A") ("B"))', "1/1")
    prove("base", '("Path" ("B") ("C"))', "1/1")
    statement, proof = prove("two", '("Path" ("A") ("C"))', "1/0")
    assert '"EdgeAB" (at' in proof and '"EdgeBC" (at' in proof, proof
    # Both children of this altered proof are true. They disagree on y.
    different = proof.replace('("Edge" ("A") ("B"))', '("Edge" ("A") ("D"))', 1)
    replay("disconnected", statement, different.replace('"EdgeAB"', '"EdgeAD"', 1), "0/0")
    replay("wrong-citation", statement, proof.replace('"EdgeBC"', '"EdgeAB"', 1), "0/0")
    replay("wrong-endpoint", statement.replace('("C")', '("D")'), proof, "0/0")
    prove("cycle", '("Path" ("X") ("X"))', "1/0")
    _, chain = prove("three", '("Path" ("A") ("E"))', "1/0")
    assert chain.count('"PathStep" (at') == 2
    prove("diagonal", '("ExistsSame" ("C"))', "1/0")
    # scripts/CheckStepInputs.lean reads these with the module's own grammar.
    (work / "proofs.tsv").write_text("\n".join(assertions) + "\n")


def check_return_scope(binary, work, lib):
    """The two zeros in the private reply refer to different binders."""
    module = Path(__file__).with_name("scoped_premises.module").resolve()
    program = work / "replies.tcalc"
    driver = work / "replies.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(lib / "tcalc_gslt_transform.metta"))})\n'
                      + compile_theory(module, "Replies", program) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Replies" 4 1)']
    rules = program.read_text()
    statement = '(prove "Term" ("Box" (a. ("Ask" a))) ~> ("Box" (b. ("Yes"))))'
    private = statement.replace('"Ask"', '"AskPrivate"')

    def observe(label, goal, proof=None):
        test = write_goal(work, f"reply-{label}", rules, goal, proof)
        return run(binary, "--lang", "tcalc", test).splitlines()

    proof, verdict = observe("outer", statement)
    assert verdict.startswith("(proof proved ") and '("Echo" ^0) ("Box" (lam ^1))' in proof, proof
    assert observe("replay", statement, proof)[0].startswith("(proof checked ")
    assert observe("private", private)[0].startswith("(proof refused ")
    captured = (proof.replace('"Receive"', '"ReceivePrivate"').replace('"Echo"', '"Identity"')
                .replace('"EchoRule"', '"IdentityRule"').replace('(lam ^1)', '(lam ^0)'))
    assert observe("capture", private, captured)[0].startswith("(proof invalid-witness ")

    # A variable introduced in the response may depend on the response's
    # own binder. It may be used at a fresh copy of the same scope.
    driver.write_text(f'!(import! &self {json.dumps(str(lib / "tcalc_gslt_transform.metta"))})\n'
                      + compile_theory(module, "ReturnedBodies", program) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "ReturnedBodies" 9 1)']
    rules = program.read_text()
    assert '("Box" (w. (@apply $y w)))' in rules and '("Box" (v. (@apply $y v)))' in rules

    def returned(label, subject, result):
        question = f'(prove "Term" ("Box" (a. {subject})) ~> ("Box" (b. {result})))'
        proof, verdict = observe(label, question)
        assert verdict.startswith("(proof proved "), (label, verdict)
        assert observe(label + "-replay", question, proof)[0].startswith("(proof checked ")
        return question, proof

    goal, proof = returned("rename", '("Unpack" a)', '("Box" (renamed. renamed))')
    assert '"Identity" (at)' in proof
    assert observe("changed-binder", goal, proof.replace('(lam ^0)', '(lam ^1)'))[0].startswith(
        "(proof invalid-witness ")
    assert observe("leave", '(prove "Term" ("Box" (a. ("Leave" a))) ~> ("Box" (b. b)))')[0].startswith(
        "(proof refused ")
    # The same variable occurs inside and outside the inner binder in
    # both field orders. It must still denote the enclosing variable.
    for label in ("First", "Second"):
        goal, proof = returned(label, f'("{label}" a)', 'b')
        assert '(lam ^1)' in proof
        assert observe(label + "-capture", goal, proof.replace('(lam ^1)', '(lam ^0)'))[0].startswith(
            "(proof invalid-witness ")
    returned("independent", '("Request" ("Yes"))', '("Yes")')
    assert observe("depends", '(prove "Term" ("Box" (a. ("Request" a))) ~> ("Box" (b. ("Yes"))))')[
        0].startswith("(proof refused ")


def check_argument_search(binary, work, lib):
    """Discover missing arguments and functions. Replay is independent of the search."""
    module = Path(__file__).with_name("argument_search.module").resolve()
    lowered = work / "arguments.tcalc"
    driver = work / "arguments.metta"
    driver.write_text(f'!(import! &self {json.dumps(str(lib / "tcalc_gslt_transform.metta"))})\n'
                      + compile_theory(module, "Bare", lowered) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Bare" 12 1)']
    rules = lowered.read_text()
    for label, inner in (("Choose", "DeepWrap"), ("Argument", "Beta"), ("Function", "Beta"),
                         ("Abstract", "ApplyBeta"), ("Later", "NeedsApp"), ("SomeInput", "IdStep")):
        question = f'(prove "Prop" ("Under" (a. ("{label}" a))) ~> ("Under" (b. ("Yes"))))'
        path = write_goal(work, f"search-{label}", rules, question)
        lines = run(binary, "--lang", "tcalc", path).splitlines()
        assert len(lines) == 2 and lines[-1].startswith("(proof proved "), (label, lines)
        proof = lines[0]
        assert f'"{inner}" (at' in proof and "suggest" not in proof
        replay = write_goal(work, f"replay-{label}", rules, question, proof)
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked "), label
        forged = proof.replace(f'"{inner}" (at', '"Body" (at', 1)
        tamper = write_goal(work, f"tamper-{label}", rules, question, forged)
        assert run(binary, "--lang", "tcalc", tamper).startswith("(proof invalid-witness "), label
        if label == "Choose":
            assert '("Deep" ("Wrap" ^0))' in proof and '("Same" ("Wrap" ^0) ("Wrap" ^0))' in proof
            cut = run(binary, "--lang", "tcalc", "--profile", "budget=50", path)
            assert cut.startswith("(proof unfinished "), cut
        if label == "Function":
            # The constant function returning Wrap(a) also works, but
            # the closed constant Wrap(C) has a different result.
            spelling = '("Lam" (lam ("Wrap" ^0)))'
            assert spelling in proof
            for name, argument, status in (("constant", "^1", "checked"), ("closed", '("C")', "invalid-witness")):
                alternative = proof.replace(spelling, spelling.replace("^0", argument))
                other = write_goal(work, "function-" + name, rules, question, alternative)
                assert run(binary, "--lang", "tcalc", other).startswith(f"(proof {status} ")

    answers = derivations(binary, work, "functions", rules,
                          '(derivations "Prop" ("Under" (a. ("Function" a))))', complete=False)
    assert any('("Lam" (lam ("Wrap" ^0)))' in proof for proof in answers)
    assert any('("Lam" (lam ("Wrap" ^1)))' in proof for proof in answers)

    driver.write_text(f'!(import! &self {json.dumps(str(lib / "tcalc_gslt_transform.metta"))})\n'
                      + compile_theory(module, "Private", lowered) + "\n")
    assert run(binary, driver).splitlines() == ["true", '(compiled "Private" 14 1)']
    rules = lowered.read_text()
    closed = '(prove "Prop" ("Closed") ~> ("Yes"))'
    outer = '(prove "Prop" ("Under" (a. ("Outer" a))) ~> ("Under" (z. ("Yes"))))'
    for label, question, payload in (("abstract", closed, '(lam ("Wrap" ^0))'),
                                      ("weaken", outer, '(lam ^2)')):
        filename = write_goal(work, f"local-{label}", rules, question)
        proof, verdict = run(binary, "--lang", "tcalc", filename).splitlines()
        assert verdict.startswith("(proof proved ") and payload in proof, proof
        replay = write_goal(work, f"local-{label}-replay", rules, question, proof)
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")
    # A finite miss on this open family is not evidence that no proof exists.
    escape = '(prove "Prop" ("Escape") ~> ("Yes"))'
    path = write_goal(work, "local-escape", rules, escape)
    assert run(binary, "--lang", "tcalc", "--profile", "budget=5000", path).startswith("(proof unfinished ")
    forged = ('(witness (rewrite "NoEscape" (at) ("Yes") (premises (scope (sorts "Term") '
              '(lam (step "Term" ("App" ("Lam" (lam ^1)) ("C")) ^0 (witness (rewrite "Beta" (at) ^0))))))))')
    replay = write_goal(work, "local-escape-replay", rules, escape, forged)
    assert run(binary, "--lang", "tcalc", replay).startswith("(proof invalid-witness ")


def derivations(binary, work, name, rules, goal, complete=True, profile="", budget=7500):
    source = write_goal(work, name, rules, goal)
    options = ["--profile", f"{profile}budget={budget}"]
    lines = run(binary, "--lang", "tcalc", *options, source).splitlines()
    status = "complete" if complete else "unfinished"
    assert lines[-1].startswith(f"(derivations {status} "), (name, lines[-1:])
    claims = []
    for i, line in enumerate(lines[:-1]):
        assert line.startswith("(edge (prove ") and line.endswith("))"), line
        claim = line[6:-1]
        replay = write_goal(work, f"{name}-check-{i}", rules, f"(check-proof {claim})")
        assert run(binary, "--lang", "tcalc", *options, replay).startswith("(proof checked "), claim
        claims.append(claim)
    assert len(set(claims)) == len(claims), name
    return claims


def check_compatible(binary, work):
    """The same subject can be requested at two different sets of places."""
    base = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort Prize T)
(result-sort Box T)
(congruence Box 0 T)
(rewrite Change (at T (A) ~> (B)))
(rewrite Amplify (at T (Box (A)) ~> (Prize)
                   (when (step T (Box (A)) (Box (B))))))
"""
    extended = base + "(context Box 0)\n"

    def ask(tag, command, source=base, budget=250000):
        query = write_goal(work, f"compatible-{tag}", source, command)
        return run(binary, "--lang", "tcalc", "--profile", f"budget={budget}", query).splitlines()

    cases = "(derivations T (Box (A)))"
    assert ask("declared", cases)[0].startswith("(derivations complete ")
    edge, done = ask("all", f"(compatible {cases})")
    assert done.startswith("(compatible-derivations complete ")
    assert edge.startswith('(edge (compatible (prove T (Box (A)) ~> (Box (B)) '), edge
    receipt = edge[len("(edge "):-1]
    assert ask("replay", f"(check-proof {receipt})")[0].startswith("(compatible-proof checked ")
    ordinary = receipt[len("(compatible "):-1]
    assert ask("raw", ordinary)[0].startswith("(proof invalid-witness ")
    assert ask("declared-place", ordinary, extended)[0].startswith("(proof checked ")
    assert ask("limit", f"(compatible {cases})", budget=1)[-1].startswith("(compatible-derivations unfinished ")

    # The outer query can see the inner redex. The source rule asks for
    # a step of the original language, even at the identical term.
    prize = "(prove T (Box (A)) ~> (Prize))"
    assert ask("premise", f"(compatible {prize})")[0].startswith("(compatible-proof refused ")
    good, verdict = ask("allow", prize, extended)
    assert verdict.startswith("(proof proved ") and '(rewrite "Amplify"' in good
    copied = f"(compatible {prize[:-1]} {good}))"
    assert ask("separation", copied)[0].startswith("(compatible-proof invalid-witness ")
    assert ask("present", copied, extended)[0].startswith("(compatible-proof checked ")

    # A path retains the reading of every segment, including in readback.
    path = "(prove T (Box (A)) ~>* (Box (B)))"
    trace, ok = ask("path", f"(compatible {path})")
    assert ok.startswith("(compatible-proof proved ") and "(compatible (prove " in trace
    full = f"(compatible {path[:-1]} {trace}))"
    assert ask("path-replay", full)[0].startswith("(compatible-proof checked ")
    assert ask("path-raw", full[len("(compatible "):-1])[0].startswith("(proof invalid-witness ")
    assert ask("path-read", f"(read-proof {full})")[0].startswith("(compatible-reading ")
    # A closure may inspect all typed positions without adding context declarations.
    listing = ask("all-paths", "(compatible (reachable T (Box (A))))")
    assert len(listing) == 3 and listing[-1].startswith("(compatible-reachable complete ")
    for i, line in enumerate(listing[:-1]):
        claim = line[len("(reached "):-1]
        assert ask(f"walk-{i}", f"(check-proof {claim})")[0].startswith("(compatible-proof checked ")


def check_proof_choices(binary, work):
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort P T)
(result-sort Q T)
(rewrite Left (at T (A) ~> (B)))
(rewrite Right (at T (A) ~> (B)))
(rewrite Both (at T (P) ~> (Q) (when (step T (A) (B)) (step T (A) (B)))))
(native-binder lam)
(result-sort Check T)
(congruence Check 0 (HashBag T))
(rewrite All (at T (Check $xs) ~> (Q) (when (each (HashBag T) $xs (x. (step T x (B)))))))
"""
    def parents(claims):
        return {tuple(re.findall(r'\(rewrite "(Left|Right)"', claim)) for claim in claims}

    choices = {"Left", "Right"}
    expected = set(product(choices, repeat=2))
    direct = derivations(binary, work, "distinct", rules, "(derivations T (A))")
    assert len(direct) == 2 and parents(direct) == {(x,) for x in choices}
    for name, argument in (("ordered", "(P)"), ("members", "(Check ((HashBag T) (A) (A)))")):
        proofs = derivations(binary, work, name, rules, f"(derivations T {argument})")
        assert len(proofs) == 4 and parents(proofs) == expected
        listing = write_goal(work, name + "-values", rules, f"(outgoing T {argument})")
        values = run(binary, "--lang", "tcalc", listing).splitlines()
        assert len(values) == 2 and values[-1].startswith("(outgoing complete "), values
    empty = derivations(binary, work, "nil", rules, "(derivations T (Check ((HashBag T))))")
    assert len(empty) == 1 and "(each-proof)" in empty[0]
    assert not derivations(binary, work, "no-member", rules, "(derivations T (Check ((HashBag T) (B))))")
    alias = rules + "(result-sort X T)\n(equation Alias (at T (X) = (B)))\n"
    proofs = derivations(binary, work, "alias", alias, "(derivations T (A))")
    assert len(proofs) == 4
    for endpoint in ("B", "X"):
        assert parents(p for p in proofs if f"~> ({endpoint})" in p) == {(x,) for x in choices}
    cyclic = rules + "(rewrite Again (at T (A) ~> (B) (when (step T (A) (B)))))\n"
    initial = derivations(binary, work, "cycle-proofs", cyclic, "(derivations T (A))",
                          complete=False, budget=900)
    assert any('"Again"' in proof for proof in initial)
    parallel = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort X T)
(result-sort P T)
(result-sort Q T)
(equation Eq1 (at T (A) = (B)))
(equation Eq2 (at T (A) = (B)))
(rewrite Fire (at T (B) ~> (C)))
"""
    both = parallel + "(equation X1 (at T (C) = (X)))\n(equation X2 (at T (C) = (X)))\n"
    proofs = derivations(binary, work, "parallel", both, "(derivations T (A))")
    assert len(proofs) == 6
    laws = {tuple(re.findall(r'\(forward "(\w+)"', p)) for p in proofs}
    assert laws == {("Eq1",), ("Eq2",)} | set(product(("Eq1", "Eq2"), ("X1", "X2")))
    guarded = parallel + "(rewrite Gate (at T (P) ~> (Q) (when (step T (A) (C)))))\n"
    assert not derivations(binary, work, "strict", guarded, "(derivations T (P))")
    inside = derivations(binary, work, "converted", guarded, "(derivations T (P))", profile="internal=equational,")
    assert len(inside) == 2 and {re.search(r'\(forward "(\w+)"', p)[1] for p in inside} == {"Eq1", "Eq2"}
    conditional = rules + """(result-sort X T)
(result-sort C T)
(equation E (at T (X) = (C) (when (step T (A) (B)))))
(rewrite F (at T (C) ~> (P)))
"""
    enabled = derivations(binary, work, "conditional", conditional, "(derivations T (X))")
    assert len(enabled) == 2 and parents(enabled) == {(x,) for x in choices}


def check_collection_proofs(binary, work):
    """Equal outputs need not have used the same occurrence."""
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort K T)
(result-sort P T)
(result-sort Pick T)
(congruence Pick 0 (HashBag T))
(rewrite Drop (at T (Pick ((HashBag T) $x (@rest $rest))) ~> (K)))
(rewrite Inspect (at T (P) ~> (B) (when (step T (Pick ((HashBag T) (A) (B) (A))) (K)))))
(result-sort Take T)
(congruence Take 0 (HashBag T))
(rewrite Reveal (at T (Take ((HashBag T) $x (@rest $rest))) ~> $x))
(result-sort Pair T)
(congruence Pair 0 (HashBag T))
(rewrite Two (at T (Pair ((HashBag T) $x $y (@rest $rest))) ~> $x))
(result-sort Set T)
(congruence Set 0 (HashSet T))
(rewrite From (at T (Set ((HashSet T) $x (@rest $rest))) ~> $x))
"""
    bag = "((HashBag T) (A) (B) (A))"

    def choices(tag, subject):
        proofs = derivations(binary, work, tag, rules, f"(derivations T {subject})")
        return {tuple(map(int, re.search(r"\(choose ([0-9 ]+)\)", proof)[1].split())): proof
                for proof in proofs}

    one = {(i,) for i in range(3)}
    assert choices("dropped", f"(Pick {bag})").keys() == one
    nested = choices("returned-choice", "(P)")
    assert nested.keys() == one
    listing = write_goal(work, "one-state", rules, "(outgoing T (P))")
    assert len(run(binary, "--lang", "tcalc", listing).splitlines()) == 2

    # Occurrence addresses use canonical order. The second choice ranges
    # over the residual bag. A set offers consume or retain per class.
    seen = choices("visible", f"(Take {bag})")
    assert seen.keys() == one
    assert all(f"~> ({item})" in seen[i,] for i, item in enumerate("AAB"))
    pairs = choices("two-members", f"(Pair {bag})")
    assert pairs.keys() == set(product(range(3), range(2)))
    unique = choices("set", "(Set ((HashSet T) (A) (B) (A)))")
    assert unique.keys() == {(i,) for i in range(4)}

    for i, (proof, bad) in enumerate(((seen[0,], "2"), (seen[0,], "0 0"),
                                      (nested[0,], "-1"), (nested[0,], "3"),
                                      (pairs[0, 0], "0"), (pairs[0, 0], "0 2"),
                                      (pairs[0, 0], "a b"))):
        changed = re.sub(r"\(choose [0-9 ]+\)", f"(choose {bad})", proof)
        assert changed != proof
        query = write_goal(work, f"invalid-choice-{i}", rules, f"(check-proof {changed})")
        assert run(binary, "--lang", "tcalc", query).startswith("(proof invalid-witness "), changed


def check_input_choices(binary, work):
    """Supplying an unordered argument and matching one are different uses."""
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort K T)
(result-sort P T)
(result-sort Pick T)
(congruence Pick 0 (HashBag T))
(rewrite Drop (at T (Pick ((HashBag T) $x (@rest $rest))) ~> (K)))
(rewrite Inspect (at T (P) ~> (B) (when (step T (Pick ((HashBag T) (A) (B) (A))) (K)))))
(result-sort Known T)
(congruence Known 0 T)
(result-sort Open T)
(rewrite KnownArg (at T (Known $x) ~> (K) (when (step T (Pick ((HashBag T) (A) $x)) (K)))))
(rewrite OpenArg (at T (Open) ~> $x (when (step T (Pick ((HashBag T) $x (A))) (K)))))
"""
    # Supplying x at the head determines the complete input. The two
    # selections belong to the invoked rule alone.
    for arg in ("A", "B"):
        proofs = derivations(binary, work, f"known-{arg}", rules, f"(derivations T (Known ({arg})))")
        assert len(proofs) == 2 and all("(matched " not in p for p in proofs)
    normal = proofs[0]
    assert "(A) (B)" in normal
    for name, pair, expected in (("canonical", "(A) (B)", "checked"),
                                  ("reordered", "(B) (A)", "checked"),
                                  ("changed", "(A) (A)", "invalid-witness")):
        selected = normal.replace("(A) (B)", pair)
        replay = write_goal(work, name, rules, f"(check-proof {selected})")
        assert run(binary, "--lang", "tcalc", replay).startswith(f"(proof {expected} "), selected

    # A positional mismatch against a rest is inconclusive. The grammar
    # stream must find x = B even when only A is suggested.
    goal = "(prove T (Open) ~> (B))"
    for i, query in enumerate((goal, goal[:-1] + " (suggest (A)))")):
        path = write_goal(work, f"open-input-{i}", rules, query)
        witness, result = run(binary, "--lang", "tcalc", path).splitlines()
        assert result.startswith("(proof proved ") and '(rewrite "Drop"' in witness
        replay = write_goal(work, f"open-return-{i}", rules, goal, witness)
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")
    proofs = derivations(binary, work, "open-all", rules, "(derivations T (Open))", complete=False)
    assert any("~> (B)" in p for p in proofs)
    assert any("~> (A)" in p for p in proofs)


def check_reply_choices(binary, work):
    """Distinguish the proof being cited from the caller's use of its result."""
    from guest_derivations import display, execute, forms

    def implicit(term):
        if isinstance(term, str):
            return term
        if term and term[0] == "matched":
            return implicit(term[2])
        return tuple(implicit(x) for x in term if not (isinstance(x, tuple) and x and x[0] == "choose"))

    rules = """(step one)
(native-binder lam)
(result-sort A T)
(result-sort B T)
(result-sort Box T)
(congruence Box 0 (HashBag T))
(result-sort P T)
(result-sort K T)
(result-sort Rec T)
(congruence Rec 0 (HashBag T))
(result-sort Same T)
(result-sort Ask T)
(result-sort Both T)
(congruence Both 0 (HashBag T))
(rewrite Bag (at T (A) ~> (Box ((HashBag T) (A) (A)))))
(rewrite Diff (at T (B) ~> (Box ((HashBag T) (A) (B)))))
(rewrite Read (at T (P) ~> (K) (when (step T (A) (Box ((HashBag T) $x (@rest $rs)))))))
(rewrite Show (at T (Ask) ~> $x (when (step T (B) (Box ((HashBag T) $x (@rest $rs)))))))
(rewrite Independent (at T (Rec $args) ~> (K)
  (when (each (HashBag T) $args (x. (step T x (Box ((HashBag T) $y (@rest $rs)))))))))
(rewrite Combine (at T (Both ((HashBag T) $x (@rest $r))) ~> (K)
  (when (step T $x (Box ((HashBag T) $z (@rest $s)))))))
(relation-table Names (sorts (HashBag T)) (tuple ((HashBag T) (A) (A))))
(rewrite Equal (at T (Same) ~> (K) (when (relation Names (sorts (HashBag T)) ((HashBag T) $x (@rest $r))))))
(result-sort Member T)
(collection-members Has (sorts (HashBag (HashBag T)) (HashBag T)))
(rewrite ReadMember (at T (Member) ~> (K) (when
  (relation Has (sorts (HashBag (HashBag T)) (HashBag T))
    ((HashBag (HashBag T)) ((HashBag T) (A) (A))) ((HashBag T) $x (@rest $r))))))
"""

    def check(name, claim, outcome, op="check-proof"):
        path = write_goal(work, f"reply-{name}", rules, f"({op} {claim})")
        result = run(binary, "--lang", "tcalc", path)
        assert outcome in result, (name, claim, result)
        return result

    seen = {}
    for name, argument, arity in (
        ("step", "(P)", 1), ("table", "(Same)", 1), ("member", "(Member)", 1),
        ("show", "(Ask)", 1), ("each", "(Rec ((HashBag T) (A) (A)))", 2),
        ("combined", "(Both ((HashBag T) (A) (A)))", 2),
    ):
        proofs = derivations(binary, work, f"reply-{name}", rules, f"(derivations T {argument})")
        paths = {tuple(re.findall(r"\(choose ([01])\)", claim)) for claim in proofs}
        assert paths == set(product("01", repeat=arity)) and len(proofs) == len(paths), proofs
        seen[name] = proofs[0]
        check(f"{name}-read", proofs[0], "(matched (choose 0)", "read-proof")
        # A compact proof leaves the selection to the checker. Reading
        # occurrences recovers the choices at the individual uses.
        [claim] = forms(proofs[0])
        compact = display(implicit(claim))
        assert "(choose " not in compact
        read = f"(read-proof {compact} (citations occurrences))"
        graph, verdict = execute(binary, rules, read, 50000)
        assert verdict.startswith("(proof checked ") and graph.count("(choose ") == arity, graph
        assert graph.count("(matched ") == arity - int(name == "combined"), graph
        if name == "each":
            assert graph.count("(proof-ref 0)") == 2, graph
        wrong = proofs[0].replace("(matched (choose 0)", "(matched (choose 2)", 1)
        check(f"{name}-invalid", wrong, "(proof invalid-witness ")
    # The child's written target can present exactly the same checked
    # bag in either order. The caller addresses its canonical result.
    before = "((HashBag T) (A) (B))"
    for written in (before, "((HashBag T) (B) (A))"):
        claim = seen["show"].replace(before, written, 1)
        for select in (0, 1):
            attempt = claim.replace("(choose 0)", f"(choose {select})")
            expected = "checked" if select == 0 else "invalid-witness"
            for request in (f"(check-proof {attempt})", f"(read-proof {attempt})",
                            f"(read-proof {attempt} (citations))", f"(read-proof {attempt} (citations selections))"):
                reply = execute(binary, rules, request, 50000)
                assert reply[-1].startswith(f"(proof {expected} "), (request, reply)

    check("more", seen["step"].replace("(choose 0)", "(choose 0 0)"), "(proof invalid-witness ")

    # Here only the second side of the equation supplies $y. The source
    # choice does not consume any choices that the opposite side needs.
    rules = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort K T)
(result-sort Wrap T)
(congruence Wrap 0 (HashBag T))
(result-sort Tag T)
(congruence Tag 0 T)
(congruence Tag 1 T)
(congruence Tag 2 (HashBag T))
(result-sort Pair T)
(congruence Pair 0 T)
(congruence Pair 1 (HashBag T))
(equation ExpandOnly (at T (Wrap ((HashBag T) $x (@rest $rs))) = (Tag $x $y $rs)))
(equation DropEq (at T (Pair $y ((HashBag T) $x (@rest $rs))) = (Wrap ((HashBag T) $x (@rest $rs)))))
"""
    bag = "((HashBag T) (A) (A))"
    for direction, label, target in (
        ("forward", "ExpandOnly", "(Tag (A) (K) ((HashBag T) (A)))"),
        ("reverse", "DropEq", f"(Pair (K) {bag})"),
    ):
        for index in range(3):
            place = f"(at (choose {index}))"
            edge = f'({direction} "{label}" {place} {target})'
            proof = f"(prove T (Wrap {bag}) = {target} (witness {edge}))"
            check(f"{label}-{index}", proof, "(proof checked " if index < 2 else "(proof invalid-witness ")
            if index < 2:
                check(f"{label}-reading-{index}", proof, place, "read-proof")
            if direction == "forward":
                # Matching the other endpoint supplies $y but is still
                # required to agree with the selected $x.
                varied = proof.replace(bag, "((HashBag T) (A) (B))").replace(
                    "(Tag (A) (K) ((HashBag T) (A)))", "(Tag (A) (K) ((HashBag T) (B)))")
                check(f"varied-{index}", varied, "(proof checked " if index == 0 else "(proof invalid-witness ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--metta-core", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    modules = options.modules.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    lib = Path(__file__).resolve().parents[2] / "lib"
    imports = [f'!(import! &self {json.dumps(str(lib / name))})' for name in (
        "tcalc_gslt.metta", "tcalc_gslt_transform.metta",
    )]
    goals = (*GOALS, METTA) if options.metta_core else GOALS
    counts = {"RegexCore": 26, "Peano": 5, "MeTTaCore": 356}
    paths = {goal.name: work / f"{goal.name}.tcalc" for goal in goals}
    driver = work / "lower-premises.metta"
    driver.write_text("\n".join(imports + [
        lower_goal(goal, modules, paths[goal.name],
                   module_path=options.metta_core.resolve(strict=True) if goal == METTA else None)
        for goal in goals
    ]) + "\n")
    lowered = [line for line in run(binary, driver).splitlines() if line.startswith("(lowered ")]
    assert lowered == [f'(lowered "{goal.name}")' for goal in goals], lowered
    witnesses = {}
    for goal in goals:
        declarations, statement = paths[goal.name].read_text().rstrip().rsplit("\n", 1)
        assert declarations.count("(rewrite ") == counts[goal.module]
        result = run(binary, "--lang", "tcalc", "--profile", "budget=1000000", paths[goal.name]).splitlines()
        assert len(result) == 2 and result[-1].startswith("(proof proved "), (goal.name, result)
        offset = 0
        for label in goal.labels:
            offset = result[0].index(f'"{label}" (at', offset) + len(label)
        replay = write_goal(work, f"{goal.name}-replay", declarations, statement, result[0])
        assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked "), goal.name
        witnesses[goal.name] = (declarations, statement, result[0])

    declarations, statement, witness = witnesses["union"]
    evaluation = write_goal(work, "evaluate-union", declarations, '("rx:nullable" ("rx:union" ("rx:zero") ("rx:epsilon")))')
    answers = run(binary, "--lang", "tcalc", evaluation).splitlines()
    assert '(outcome ("rx:true"))' in answers and "(finished true)" in answers[-1], answers
    wrong = write_goal(work, "wrong-outcome", declarations, statement.replace('~> ("rx:true")', '~> ("rx:false")'))
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof refused ")
    assert witnesses["repeat"][2].count('"NULL-EPSILON" (at') == 2
    forged = write_goal(work, "forged-premise", declarations, statement,
                        witness.replace('"OR-FT" (at', '"OR-FF" (at'))
    assert run(binary, "--lang", "tcalc", forged).startswith("(proof invalid-witness ")
    example = '(step "Bool" ("rx:nullable" ("rx:zero")) ("rx:false") (witness (rewrite "NULL-ZERO" (at) ("rx:false"))))'
    other = '(step "Bool" ("rx:nullable" ("rx:epsilon")) ("rx:true") (witness (rewrite "NULL-EPSILON" (at) ("rx:true"))))'
    premise = witness.index("(premises ")
    assert example in witness[premise:], witness
    omitted = write_goal(work, "omitted-premise", declarations, statement, witness.replace(example, "", 1))
    assert run(binary, "--lang", "tcalc", omitted).startswith("(proof invalid-witness ")
    reordered = write_goal(work, "reordered-premises", declarations, statement,
                           witness.replace(f"{example} {other}", f"{other} {example}", 1))
    assert run(binary, "--lang", "tcalc", reordered).startswith("(proof invalid-witness ")
    assert run(binary, "--lang", "tcalc", "--profile", "budget=20", paths["union"]).startswith("(proof unfinished ")
    with_open = declarations + """
(rewrite Alternative
  (at "Bool" ("rx:nullable" ("rx:union" ("rx:zero") ("rx:epsilon"))) ~> ("rx:false") (when (relation Missing (sorts)))))
"""
    positive = write_goal(work, "partial-positive", with_open, statement)
    undecided = write_goal(work, "partial-unresolved", with_open,
                           statement.replace('~> ("rx:true")', '~> ("rx:false")'))
    assert "(proof proved " in run(binary, "--lang", "tcalc", positive)
    assert run(binary, "--lang", "tcalc", undecided).startswith("(proof unfinished ")

    choices = """(result-sort Pick T)
(result-sort A T)
(result-sort B T)
(result-sort Start T)
(result-sort Answer T)
(result-sort Need T)
(congruence Need 0 T)
(rewrite First (at T (Pick) ~> (A)))
(rewrite Second (at T (Pick) ~> (B)))
(rewrite Supply (at T (Need (B)) ~> (Answer)))
(rewrite Both (at T (Start) ~> $answer (when (step T (Pick) $x) (step T (Need $x) $answer))))
"""
    branch = write_goal(work, "backtrack", choices, "(prove T (Start) ~> (Answer))")
    result = run(binary, "--lang", "tcalc", branch).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Second" (at' in result[0], result
    replay = write_goal(work, "backtrack-replay", choices, "(prove T (Start) ~> (Answer))", result[0])
    assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")
    reverse = choices.replace(
        "(step T (Pick) $x) (step T (Need $x) $answer)", "(step T (Need $x) $answer) (step T (Pick) $x)",
    )
    goal = "(prove T (Start) ~> (Answer))"
    unordered = write_goal(work, "open-input", reverse, goal)
    witness, status = run(binary, "--lang", "tcalc", unordered).splitlines()
    assert status.startswith("(proof proved ") and witness.index('"Supply"') < witness.index('"Second"'), witness
    checked = write_goal(work, "open-replay", reverse, goal, witness)
    assert run(binary, "--lang", "tcalc", checked).startswith("(proof checked ")
    # Both child proofs are individually valid. Their common variable disagrees.
    changed = witness.replace('(Pick) (B) (witness (rewrite "Second" (at) (B)))',
                              '(Pick) (A) (witness (rewrite "First" (at) (A)))')
    assert changed != witness, witness
    wrong = write_goal(work, "open-conflict", reverse, goal, changed)
    assert run(binary, "--lang", "tcalc", wrong).startswith("(proof invalid-witness ")
    unproved = write_goal(work, "open-unsatisfied", reverse.replace(
        '(rewrite Second (at T (Pick) ~> (B)))', ''), goal)
    assert run(binary, "--lang", "tcalc", unproved).startswith("(proof refused ")

    recursion = """(result-sort Request T)
(result-sort Seed T)
(result-sort Derived T)
(rewrite Recursive (at T (Request) ~> (Derived) (when (step T (Request) (Seed)))))
"""
    claim = "(prove T (Request) ~> (Derived))"
    cycle = write_goal(work, "unsupported-cycle", recursion, claim)
    assert run(binary, "--lang", "tcalc", cycle).startswith("(proof refused ")
    grounded = write_goal(work, "grounded-recursion", recursion + "(rewrite Base (at T (Request) ~> (Seed)))", claim)
    result = run(binary, "--lang", "tcalc", grounded).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Base" (at' in result[0], result

    unbounded = """(result-sort Begin T)
(result-sort Ready T)
(result-sort Wait T)
(result-sort Next T)
(result-sort Z T)
(congruence Wait 0 T)
(congruence Next 0 T)
(rewrite Answer (at T (Begin) ~> (Ready)))
(rewrite Await (at T (Begin) ~> (Wait (Z)) (when (step T (Wait (Z)) (Ready)))))
(rewrite Grow (at T (Wait $x) ~> (Ready) (when (step T (Wait (Next $x)) (Ready)))))
"""
    positive = write_goal(work, "unbounded-positive", unbounded, "(prove T (Begin) ~> (Ready))")
    pending = write_goal(work, "unbounded-pending", unbounded, "(prove T (Begin) ~> (Wait (Z)))")
    assert "(proof proved " in run(binary, "--lang", "tcalc", "--profile", "budget=2000", positive)
    assert run(binary, "--lang", "tcalc", "--profile", "budget=2000", pending).startswith("(proof unfinished ")

    # A finite conversion can expose a firing while another premise keeps growing.
    converted_input = unbounded.replace("(rewrite Answer (at T (Begin) ~> (Ready)))", """
(result-sort Alternate T)
(equation Alias (at T (Begin) = (Alternate)))
(rewrite Answer (at T (Alternate) ~> (Ready)))
""")
    claim = "(prove T (Begin) ~> (Ready))"
    conversion = write_goal(work, "growing-premise-and-conversion", converted_input, claim)
    result = run(binary, "--lang", "tcalc", "--profile", "budget=2000", conversion).splitlines()
    assert result[-1].startswith("(proof proved ") and '"Alias" (at' in result[0], result
    replay = write_goal(work, "growing-premise-conversion-replay", converted_input, claim, result[0])
    assert run(binary, "--lang", "tcalc", replay).startswith("(proof checked ")

    raw = """(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort Entry T)
(result-sort Pass T)
(equation Alias (at T (A) = (B)))
(rewrite Fire (at T (B) ~> (C)))
(rewrite Gate (at T (Entry) ~> (Pass) (when (step T (A) (C)))))
"""
    claim = "(prove T (Entry) ~> (Pass))"
    response = write_goal(work, "converted-observation", raw, "(prove T (A) ~> (C))")
    assert "(proof proved " in run(binary, "--lang", "tcalc", response)
    unsatisfied = write_goal(work, "raw-premise", raw, claim)
    assert run(binary, "--lang", "tcalc", unsatisfied).startswith("(proof refused ")
    converted = write_goal(work, "converted-premise", raw, claim,
                           '(witness (rewrite "Gate" (at) (Pass) (premises (step T (A) (C) '
                           '(witness (forward "Alias" (at) (B)) (rewrite "Fire" (at) (C)))))))')
    assert run(binary, "--lang", "tcalc", converted).startswith("(proof invalid-witness ")

    check_open_inputs(binary, work)
    check_shared_parameters(binary, work, lib)
    check_return_scope(binary, work, lib)
    check_argument_search(binary, work, lib)
    check_proof_choices(binary, work)
    check_collection_proofs(binary, work)
    check_input_choices(binary, work)
    check_reply_choices(binary, work)
    check_compatible(binary, work)
    print("Authored ordered calls, open inputs, native binders, recursion and witness refusal passed.")


if __name__ == "__main__":
    main()
