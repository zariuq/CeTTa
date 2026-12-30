#!/usr/bin/env python3
"""Check whole scoped judgment derivations in a fresh interpreter."""

import argparse
import json
from pathlib import Path
import re

from check_authored_judgments import compile_theory
from check_contextual_gslt import run


def relation_answers(binary, work, replay):
    """The same authored rules have both set and proof observations."""
    source = Path(__file__).with_name("judgment_search.module")
    target = work / "triangle.tcalc"
    compiler = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_transform.metta"
    driver = work / "triangle.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(compiler))})
!(case (gslt:compile-inferences-observing {json.dumps(str(source))} "Triangle" LNil
         (("edge" ()) ("reach" ()) ("pick" ()) ("late" ())))
   (((Compiled $rules $frames $text)
     (let $saved (fs:write {json.dumps(str(target))} $text) (compiled $rules $frames)))
    ($bad $bad)))
''')
    assert run(binary, driver).splitlines()[-1] == "(compiled 8 0)"
    program = target.read_text()

    def ask(goal, *options):
        request = work / "triangle-query.tcalc"
        request.write_text(f"{program}\n({goal})\n")
        return run(binary, "--lang", "tcalc", *options, request).splitlines()

    def tuples(lines):
        return sorted(re.findall(r'\(answer reach \(arguments \("([ABC])"\) \("([ABC])"\)\)', "\n".join(lines)))

    plain = ask("query reach")
    assert plain[-1] == "(queried reach answered)" and tuples(plain) == [
        ("A", "B"), ("A", "C"), ("B", "C"),
    ], plain
    detailed = ask("derive reach")
    assert tuples(detailed) == [("A", "B"), ("A", "C"), ("A", "C"), ("B", "C")], detailed
    witnesses = [line for line in detailed if line.startswith("(derivation ")]
    assert len(set(witnesses)) == len(witnesses) == 4, detailed
    for i, proof in enumerate(witnesses):
        replay(f"triangle-{i}", program, proof, "checked")
    # Two distinct citations must still connect when the endpoints are equal.
    transitive = next(p for p in witnesses if p.count("(inference ") == 4)
    bad, n = re.subn(r"\(parents (\d+) (\d+)\)", r"(parents \2 \1)", transitive)
    assert n == 1
    replay("triangle-swapped", program, bad, "invalid")
    assert ask("query reach", "--profile", "budget=2")[-1] == "(queried reach incomplete)"
    # The premise-free answer may arrive before the first rule has its premise.
    # This relation specifies no depth-first clause order.
    pick = ask("query pick")
    assert sorted(re.findall(r'\(answer pick \(arguments \("([AB])"\)\)', "\n".join(pick))) == ["A", "B"]
    print("Three relation tuples, four replayed proofs and a refused citation exchange.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parents[2]
    library = root / "lib/tcalc_gslt_transform.metta"
    dependent = root / "tests/tcalc/logical_framework/dependent.module"
    guarded = root / "tests/tcalc/guarded_equations.module"
    driver = work / "compile-judgments.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(dependent, "ComputingLF", work / "lf.tcalc"),
        compile_theory(dependent, "AnswersLF", work / "answers.tcalc"),
        compile_theory(guarded, "Checked", work / "guarded.tcalc"),
        "",
    ]))
    compiled = run(binary, driver).splitlines()
    assert compiled[1:] == ['(compiled "ComputingLF" 23 0)', '(compiled "AnswersLF" 35 0)',
                            '(compiled "Checked" 10 0)'], compiled
    lf = (work / "lf.tcalc").read_text()
    answers_program = (work / "answers.tcalc").read_text()
    checked = (work / "guarded.tcalc").read_text()

    def derive(name, program, request):
        path = work / f"derive-{name}.tcalc"
        path.write_text(program + f"\n(derive {request})\n")
        trace = run(binary, "--lang", "tcalc", path).splitlines()
        return [line for line in trace if line.startswith("(derivation ")], trace

    def replay(name, program, derivation, result, *options_, scopes=False):
        path = work / f"replay-{name}.tcalc"
        observation = " (instances scopes)" if scopes else ""
        path.write_text(program + f"\n(read-judgment {derivation}{observation})\n")
        output = run(binary, "--lang", "tcalc", *options_, path).strip()
        assert output.startswith(f"(judgment-proof {result}"), (name, output)
        return output

    relation_answers(binary, work, replay)
    # A fresh variable can have an object from a parameter as its domain.
    # The context writes the name of this sort, and the argument of the
    # conclusion stays the term that was asked.
    domains = """(step one)
(native-binder lam)
(result-sort "Prop" "Sort")
(result-sort "True" "Prop")
(object-signature)
(mode theorem (in $p) (out) (sorts "Prop"))
(infer ByTrue --- (theorem ("True")))
(telescope "One" (Pi "Sort" (A. (result ("Prop")))))
(infer Open (($A "Sort")) (fresh ($x $A) (theorem ("True"))) --- (theorem ("One" $A)))
"""
    [body], _ = derive("applied-domain", domains, 'theorem ("One" ("Prop"))')
    local = '(binding @0 "Prop")'
    assert local in body and '(arguments ("One" ("Prop")))' in body, body
    replay("domain-bare", domains, body, "checked")
    # The spelling change is permitted precisely in the sort field.
    replay("applied-domain", domains, body.replace(local, '(binding @0 ("Prop"))'), "checked")
    replay("domain-term", domains, body.replace(local, '(binding @0 ("True"))'), "invalid")

    bindings = """(step one)
(native-binder lam)
(result-sort "Zero" "Nat")
(result-sort "Nat" "Type")
(telescope "Fin" (Pi "Nat" (n. (result "Type"))))
(object-signature)
(mode view (in $x) (out) (sorts SORT))
(mode scoped (in) (out) (sorts))
(infer Make (($n SORT)) --- (view $n))
(infer Scoped (fresh ($n SORT) (view $n)) --- (scoped))
"""
    simple = bindings.replace("SORT", '"Nat"')
    [body], _ = derive("simple-domain", simple, "scoped")
    plain = '(binding @0 "Nat")'
    assert plain in body, body
    replay("domain-applied", simple, body.replace(plain, '(binding @0 ("Nat"))'), "checked")
    replay("domain-name", simple, body.replace(plain, '(binding @1 "Nat")'), "invalid")
    replay("domain-wrong", simple, body.replace(plain, '(binding @0 "Type")'), "invalid")

    # A user family's index is an object. Its nullary application is
    # distinct from a string even when the head has the same spelling.
    indexed = bindings.replace("SORT", '("Fin" ("Zero"))')
    [body], _ = derive("indexed-domain", indexed, "scoped")
    index = '(binding @0 ("Fin" ("Zero")))'
    assert index in body, body
    replay("domain-index", indexed, body, "checked")
    replay("domain-index-term", indexed, body.replace(index, '(binding @0 ("Fin" "Zero"))'), "invalid")

    nat = '("Const" ("Nat"))'
    one = '("Const" ("One"))'
    lambda_ = f'("Lam" {nat} (x. x))'
    [typing], _ = derive("typing", lf, f'typing {lambda_}')
    assert '(assumption ' in typing and '(hypothesis ' in typing, typing
    assert '(typing ' in replay("typing", lf, typing, "checked"), typing
    replay("typing-native", lf, typing, "checked", "--space-engine", "native")
    replay("typing-budget", lf, typing, "incomplete", "--profile", "budget=2")
    rules = re.findall(r'^\(infer (\S+) ', lf, re.MULTILINE)
    wrong_rule, changes = re.subn(rf'\b{rules.index("Abstraction")} \(fresh (\d+) 1\)',
                                  rf'{rules.index("Application")} (fresh \1 1)', typing)
    assert changes == 1, typing
    replay("wrong-rule-site", lf, wrong_rule, "invalid")

    before = f'("Pi" {nat} (a. ("AliasFamily" a)))'
    after = f'("Pi" {nat} (b. ("App" ("Const" ("Family")) b)))'
    [conversion], trace = derive("product", lf, f'productConversion {before} {after}')
    assert '(computed ' in conversion and '(scope (sorts "Expr")' in conversion, conversion
    assert '(productConversion ' in replay("product", lf, conversion, "checked"), conversion
    old_claim, = [match[1] for line in trace if
                  (match := re.fullmatch(r"\(evidence \d+ prove \(parents\) \(proof (.+)\)\)", line))]
    reflexivity = '(scope (sorts "Expr") (lam (prove "Expr" ("AliasFamily" ^0) = ("AliasFamily" ^0) (witness))))'
    valid_other = work / "valid-other.tcalc"
    valid_other.write_text(lf + f"\n(read-proof {reflexivity})\n")
    assert run(binary, "--lang", "tcalc", valid_other).splitlines()[-1].startswith("(proof checked ")
    replay("other-computation", lf, conversion.replace(old_claim, reflexivity, 1), "invalid")

    name, = re.findall(r'\(assumption \(sequent \d+ \(arguments (@\d+)\)', typing)
    family = re.findall(r'^\(family (\S+) ', lf, re.MULTILINE).index("typing")
    mode = re.findall(r'^\(mode (\S+) ', lf, re.MULTILINE).index("typing")
    hypothesis = f'(hypothesis {family} {mode} (arguments {name}) (arguments {nat}))'
    assert f'(context {hypothesis} (binding {name} "Expr"))' in typing, typing
    extra = f'{hypothesis} {hypothesis.replace(nat, one)}'
    replay("wrong-local-context", lf, typing.replace(hypothesis, extra, 1), "invalid")
    illicit = f'(hypothesis {family} {mode} (arguments {nat}) (arguments {nat}))'
    outside = f'(derivation (assumption (sequent {mode} (arguments {nat}) (arguments {nat}) (context {illicit})) 1))'
    replay("root-assumption", lf, outside, "invalid")

    [repeated], _ = derive("repeated", checked, 'repeatedProof ("Open") ("Hidden" ("A"))')
    assert '(parents 1 1)' in repeated, repeated
    assert '(repeatedProof ' in replay("repeated", checked, repeated, "checked"), repeated
    replay("missing-parent", checked, repeated.replace('(parents 1 1)', '(parents 1)'), "invalid")

    under, _ = derive("open-answers", answers_program, f'underAnswer ("Lam" {nat} (x. ("Choice" x)))')
    assert len(under) == 2, under
    for i, derivation in enumerate(under):
        replay(f"open-answer-{i}", answers_program, derivation, "checked")

    store = '''(put (Item A))
(mode present (in $x))
(infer Present (read (Item $x)) --- (present $x))
(mode missing (in $x))
(infer Missing (absent (present $x)) --- (missing $x))
(signature (carrier args Items))
(mode select (in $xs) (out $x))
(infer Select (read $x :in $xs) --- (select $xs $x))
'''
    [present], _ = derive("present", store, "present A")
    replay("present", store, present, "checked")
    replay("lost-occurrence", store.replace('(put (Item A))', ''), present, "invalid")
    [missing], _ = derive("missing", store, "missing B")
    replay("missing", store, missing, "checked")
    replay("restored-occurrence", store + "(put (Item B))\n", missing, "invalid")
    [selected], _ = derive("select", store, "select (Items A B) (out B)")
    assert '(members 1)' in selected, selected
    replay("select", store, selected, "checked")
    replay("wrong-member", store, selected.replace('(members 1)', '(members 0)'), "invalid")

    scopes = '''(mode seen (in $value))
(family local seen)
(mode ready (in))
(infer Ready --- (ready))
(mode finished (in))
(infer Finish
  (fresh $left (with (local $left) (reset (local) (ready))))
  (fresh $right (with (local $right) (seen $right) (seen $right)))
  --- (finished))
'''
    [scoped], _ = derive("fresh-citations", scopes, "finished")
    assert '(parents 1 2 2)' in scoped, scoped
    observed = replay("fresh-citations", scopes, scoped, "checked", scopes=True).splitlines()
    assert observed[-1] == ('(premises (premise 3 1 1 (openings @0) (changes (with (hypothesis 0 0 '
                            '(arguments @0) arguments)) (reset 0))) '
                            '(premise 3 2 2 (openings @1) (changes (with (hypothesis 0 0 (arguments @1) arguments)))) '
                            '(premise 3 3 2 (openings @1) (changes (with (hypothesis 0 0 (arguments @1) arguments)))))'), observed
    bad_scope = scoped.replace('(parents 1 2 2)', '(parents 1 2 1)')
    assert replay("wrong-fresh-citation", scopes, bad_scope, "invalid", scopes=True) == '(judgment-proof invalid)'

    typed_openings = '''(mode inside (in) (out))
(mode wrong-result (in) (out))
(mode wrong-argument (in) (out))
(family local (prove))
(infer Observe
  (fresh ($function (Arrow Left Right))
    (fresh ($argument Left)
      (empty (local))
      (reset (local)
        (prove Right (@apply $function $argument) = (@apply $function $argument))
        (prove Right (@apply $function $argument) = (@apply $function $argument)))))
  --- (inside))
(infer WrongCodomain
  (fresh ($function (Arrow Left Right))
    (fresh ($argument Left)
      (prove Left (@apply $function $argument) = (@apply $function $argument))))
  --- (wrong-result))
(infer WrongDomain
  (fresh ($function (Arrow Left Right))
    (fresh ($argument Right)
      (prove Right (@apply $function $argument) = (@apply $function $argument))))
  --- (wrong-argument))
'''
    [higher_order], trace = derive("typed-opening", typed_openings + "(query wrong-result)\n(query wrong-argument)\n", "inside")
    assert [line for line in trace if line.startswith("(queried ")] == [
        "(queried wrong-result refused)", "(queried wrong-argument refused)", "(queried inside answered)"], trace
    assert higher_order.count("(computed ") == 1 and "(parents 1 1)" in higher_order, higher_order
    binding = "(binding @0 (Arrow Left Right))"
    assert binding in higher_order, higher_order
    scope_trace = replay("typed-opening", typed_openings, higher_order, "checked", scopes=True)
    assert scope_trace.count(f"(with {binding})") == 2, scope_trace
    replay("changed-binding-sort", typed_openings,
           higher_order.replace("(binding @1 Left)", "(binding @1 Right)", 1), "invalid")
    replay("changed-binding-name", typed_openings,
           higher_order.replace(binding, "(binding @1 (Arrow Left Right))", 1), "invalid")
    replay("missing-function-binding", typed_openings, higher_order.replace(binding, "", 1), "undecided")

    dependent_scope = '''(mode given (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode doubled (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode packed (in))
(mode bad-index (in))
(family local given)
(infer Twice
  (given $n $v)
  (prove (Tagged $n) $v = $v)
  (given $n $v)
  --- (doubled $n $v))
(infer Pack
  (fresh ($n Nat)
    (fresh ($v (Tagged $n))
      (with (local $n $v) (doubled $n $v))))
  --- (packed))
(infer WrongIndex
  (fresh ($n Nat)
    (fresh ($i Nat)
      (fresh ($v (Tagged $n)) (prove (Tagged $i) $v = $v))))
  --- (bad-index))
'''
    [packed], trace = derive("dependent-scope", dependent_scope + "(query bad-index)\n", "packed")
    assert "(queried bad-index refused)" in trace, trace
    annotation = "(Pi (Tagged ^0) (lam ()))"
    assert annotation in packed and "(parents 1 2 1)" in packed, packed
    replay("dependent-scope", dependent_scope, packed, "checked")
    replay("wrong-closure-type", dependent_scope,
           packed.replace(annotation, "(Pi (Other ^0) (lam ()))", 1), "invalid")

    # Specialize the replay to the proof of the inner sequent, with the
    # typed variables and the hypothesis explicitly supplied by its caller.
    body, last, _ = packed.rpartition(" (inference ")
    assert last, packed
    body += ")"
    index = "(binding @0 Nat)"
    value = "(binding @1 (Tagged @0))"
    hypothesis = "(hypothesis 0 0 (arguments @0 @1))"
    for label, scope, status in (
        ("declared", f"{index} {value} {hypothesis}", "checked"),
        ("no-hypothesis", f"{index} {value}", "invalid"),
        ("forward-reference", f"{value} {index} {hypothesis}", "invalid"),
        ("different-index", f"{index} (binding @1 (Tagged @1)) {hypothesis}", "invalid"),
    ):
        path = work / f"sequent-{label}.tcalc"
        path.write_text(dependent_scope + f"\n(read-sequent (context {scope}) {body})\n")
        trace = run(binary, "--lang", "tcalc", path).strip()
        assert trace.startswith(f"(sequent-proof {status}"), (label, trace)
        if status == "checked":
            assert "(sequent 1 (arguments @0 @1)" in trace, trace
    reopened = (f"(read-sequent (context {index} {value} {hypothesis}) {body})"
                .replace("@0", "@3").replace("@1", "@4"))
    assert annotation in reopened, reopened
    path = work / "sequent-renamed.tcalc"
    path.write_text(dependent_scope + reopened + "\n")
    trace = run(binary, "--lang", "tcalc", path).strip()
    assert trace.startswith("(sequent-proof checked (sequent 1 (arguments @3 @4)"), trace
    replay("conditional-body-as-closed", dependent_scope, body, "invalid")

    lemma_source = '''(result-sort Zero Nat)
(result-sort One Nat)
(result-sort Two Nat)
(result-sort Alias Nat)
(congruence Alias 0 Nat)
(equation Unfold (at Nat (Alias $n) = $n))
(telescope Tag (Pi Nat (n. (result (Tagged n)))))
(mode given (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode doubled (in 0 1) (telescope (Pi Nat (n. (Pi (Tagged n) (v. (result Claim)))))))
(mode packed (in))
(mode deliver (in $n $v $extra))
(family local given)
(put (permit (One)))
(infer GivenZero --- (given (Zero) (Tag (Zero))))
(infer GivenOne (read (permit (One))) --- (given (One) (Tag (One))))
(infer Twice
  (given $n $v) (prove Nat (Alias $n) = $n) (given $n $v)
  --- (doubled $n $v))
(infer Pack
  (fresh ($n Nat)
    (fresh ($v (Tagged $n))
      (fresh ($extra (Tagged $n))
        (with (local $n $v) (doubled $n $v)))))
  --- (packed))
(infer Deliver (doubled $n $v) (doubled $n $v) --- (deliver $n $v $extra))
'''
    [abstract_proof], _ = derive("abstract-body", lemma_source, "packed")
    [store_proof], _ = derive("store-body", lemma_source, "given (One) (Tag (One))")
    open_body, _, _ = abstract_proof.rpartition(" (inference ")
    assert "(parents 1 2 1)" in open_body and '"Unfold"' in open_body, open_body
    lemma_context = (f"(context {index} {value} (binding @2 (Tagged @0)) {hypothesis})")
    declaration = f"(lemma L {lemma_context} {open_body}))\n"
    use = "(by L (arguments $n $v $extra) (doubled $n $v))"
    old_site = "(infer Deliver (doubled $n $v) (doubled $n $v)"
    old_pack = "(with (local $n $v) (doubled $n $v))"
    program = (lemma_source.replace(old_site, f"(infer Deliver {use} {use}", 1)
               .replace(old_pack, f"(with (local $n $v) {use})", 1) + declaration)
    path = work / "lemma-uses.tcalc"
    path.write_text(program + '''(derive deliver (Zero) (Tag (Zero)) (Tag (Zero)))
(derive deliver (One) (Tag (One)) (Tag (One)))
(query deliver (Zero) (Tag (Zero)) (Tag (One)))
(query deliver (Two) (Tag (Two)) (Tag (Two)))
(derive packed)
''')
    trace = run(binary, "--lang", "tcalc", path).splitlines()
    assert [line for line in trace if line.startswith("(lemma ")] == ["(lemma L checked)"], trace
    assert [line for line in trace if line.startswith("(queried ")] == [
        "(queried deliver answered)", "(queried deliver answered)",
        "(queried deliver refused)", "(queried deliver refused)", "(queried packed answered)"], trace
    zero_use, one_use, scoped_use = [line for line in trace if line.startswith("(derivation ")]
    assert all("(parents 2 2)" in proof and "(computed " not in proof for proof in (zero_use, one_use)), trace
    assert "(reads 1)" in one_use, one_use
    assert "(arguments @0 @1 @2)" in scoped_use and "(computed " not in scoped_use, scoped_use

    def replay_lemma_case(name, prelude, proof, status):
        path = work / f"lemma-{name}.tcalc"
        path.write_text(prelude + f"(read-judgment {proof} (instances scopes))\n")
        trace = run(binary, "--lang", "tcalc", path).splitlines()
        assert trace[0] == "(lemma L checked)" and trace[1].startswith(f"(judgment-proof {status}"), trace

    replay_lemma_case("replayed", program, one_use, "checked")
    replay_lemma_case("scoped", program, scoped_use, "checked")
    replay_lemma_case("revoked", program.replace("(put (permit (One)))", ""), one_use, "invalid")
    wrong_type = zero_use.replace("(arguments Zero (Tag Zero) (Tag Zero))", "(arguments Zero (Tag Zero) (Tag One))")
    replay_lemma_case("wrong-unused-argument", program, wrong_type, "invalid")
    path = work / "lemma-forged.tcalc"
    path.write_text(program.replace("(parents 1 2 1)", "(parents 1 2)", 1))
    assert run(binary, "--lang", "tcalc", path).strip() == "(lemma L invalid)"
    path = work / "lemma-store-read.tcalc"
    path.write_text(lemma_source + f"(lemma Frozen (context) {store_proof})\n")
    assert run(binary, "--lang", "tcalc", path).strip() == "(lemma Frozen needs-obligations)"
    exact_body, _, _ = open_body.rpartition(" (inference ")
    exact_use = "(by L (arguments $n $v $extra) (prove Nat (Alias $n) = $n))"
    exact_program = (lemma_source.replace(old_site, f"(infer Deliver {exact_use}", 1) +
                     f"(lemma L {lemma_context} {exact_body}))\n")
    path = work / "lemma-exact.tcalc"
    path.write_text(exact_program + "(derive deliver (Zero) (Tag (Zero)) (Tag (Zero)))\n")
    trace = run(binary, "--lang", "tcalc", path).splitlines()
    assert trace[0] == "(lemma L checked)" and trace[-1] == "(queried deliver answered)", trace
    [exact_proof] = [line for line in trace if line.startswith("(derivation ")]
    replay_lemma_case("replayed-exact", exact_program, exact_proof, "checked")
    supplied = exact_program.replace(f"(lemma L {lemma_context}", f"(parameter L 1 {lemma_context} (prove Nat (Alias @0) = @0)", 1)
    path = work / "filled-parameter.tcalc"
    path.write_text(supplied + "(derive deliver (Zero) (Tag (Zero)) (Tag (Zero)))\n")
    trace = run(binary, "--lang", "tcalc", path).splitlines()
    assert trace[0] == "(parameter L checked)" and trace[-1] == "(queried deliver answered)", trace
    heading = f"(parameter L 1 {lemma_context} (prove Nat (Alias @0) = @0))\n"
    abstract = exact_program.split("(lemma L ", 1)[0] + heading
    for label, capture, status in (
        ("bound", "$n", "answered"),
        ("wrong-capture", "(Two)", "refused"),
        ("unbound", None, "refused"),
    ):
        prefix = abstract if capture is None else abstract.replace(exact_use, f"(with (L {capture}) {exact_use})", 1)
        path = work / f"parameter-{label}.tcalc"
        path.write_text(prefix + "(derive deliver (Zero) (Tag (Zero)) (Tag (Zero)))\n")
        trace = run(binary, "--lang", "tcalc", path).splitlines()
        assert trace[0] == "(parameter L assumed)" and trace[-1] == f"(queried deliver {status})", trace

    # The body of a lemma can use the free names that its own sequent has.
    # The sort Empty has no object, so that ("some") does not hold, and a
    # lemma that says it cannot rest on a free name of this sort.
    objects = '''(native-binder lam)
(result-sort "Empty" "Sort")
(result-sort "Claim" "Sort")
(telescope "of" (Pi ("Empty") (x. (result ("Claim")))))
(result-sort "some" "Claim")
(mode holds (in 0) (out) (sorts "Claim"))
(infer Of (($x ("Empty"))) --- (holds ("of" $x)))
(infer Some (($x ("Empty"))) (holds ("of" $x)) --- (holds ("some")))
'''
    of_free, some = '("of" ((Free "Empty") "x"))', '("some")'

    def body(context, *claims):
        steps = [f"(inference (sequent 0 (arguments {claim}) {context}) {i} (fresh 0 0) "
                 f"(parents{' 1' if i else ''}) (reads) (members))" for i, claim in enumerate(claims)]
        return f"(derivation {' '.join(steps)})"

    variable = '(context (binding @0 ("Empty")))'
    for label, context, claims, status in (
        ("named", "(context)", (of_free,), "checked"),
        ("hidden", "(context)", (of_free, some), "invalid"),
        ("variable", variable, ('("of" @0)', some), "checked"),
    ):
        proof = body(context, *claims)
        for kind, declaration in (("lemma", f"(lemma L {context} {proof})"),
                                  ("parameter", f"(parameter L 0 {context} (holds {claims[-1]}) {proof})")):
            path = work / f"{kind}-free-name-{label}.tcalc"
            path.write_text(f"{objects}{declaration}\n(query (holds {some}))\n")
            assert run(binary, "--lang", "tcalc", path).splitlines()[0] == f"({kind} L {status})", (kind, label)
    # A derivation can bring its own lemmas, and they are checked in the same
    # way. This one holds as soon as the sort has an object.
    member = '(result-sort "one" "Empty")\n'
    holding, hidden = (f"(parameter L 0 (context) (holds {some}) {body('(context)', claim, some)})"
                       for claim in ('("of" ("one"))', of_free))
    path = work / "citation.tcalc"
    path.write_text(f"{objects}{member}{holding}\n(derive (holds {some}))\n")
    citing = next(line for line in run(binary, "--lang", "tcalc", path).splitlines()
                  if line.startswith("(derivation ") and "proof-arguments" in line)
    for label, theory, lemma, answer in (
        ("holding", objects + member, holding, "(judgment-proof checked"),
        ("hidden", objects, hidden, "(parameter L invalid)"),
    ):
        path = work / f"supplied-{label}.tcalc"
        path.write_text(f"{theory}(read-judgment (with-lemmas {lemma} {citing}))\n")
        assert run(binary, "--lang", "tcalc", path).splitlines()[-1].startswith(answer), label

    print("Whole judgment derivations replay with their actual scopes, rule occurrences and cited computations.")


if __name__ == "__main__":
    main()
