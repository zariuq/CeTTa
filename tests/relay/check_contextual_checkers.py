"""Scoped source judgments and their computed checkers on the common compiler."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_firing_observations import alpha
from check_core_proofs import GROUP_SIZE, PROOF_GROUPS, path_cases
from check_theories import QUESTIONS, ROOT, check, run
from conformance import Relay, paired_presentations
from gslt2parse_schema_v1 import Symbol, parse_sexprs, render

sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import display, forms


SOURCE = ROOT / "langdef/relay/Dependent.module"
EXAMPLES = ROOT / "tests/tcalc/modules/gslt/LocalFacts.module"
FIXTURES = {
    "After": [
        (True, '(same ("Off") ("On"))'),
        (False, '(same ("Off") ("Off"))'),
        (True, '(other ("Off") ("Off"))'),
        (False, '(other ("Off") ("On"))'),
        (True, '(back ("On") ("On"))'),
        (False, '(back ("On") ("Off"))'),
    ],
    "AfterProofs": [
        (True, '(same ("proof:Is" ("On") ("proof:TurnOn")) ("Off") ("On"))'),
        (False, '(same ("proof:Is" ("Off") ("proof:TurnOn")) ("Off") ("Off"))'),
        (True, '(back ("proof:Twice" ("proof:TurnOn") ("proof:TurnOff")) ("Off") ("Off"))'),
        (False, '(back ("proof:Twice" ("proof:TurnOn") ("proof:TurnOn")) ("Off") ("On"))'),
    ],
    "PureBinder": [
        (True, '(has ("Lam" ("Nat") (x. x)) ("Pi" ("Nat") (x. ("Nat"))))'),
        (False, '(has ("Lam" ("Nat") (x. x)) ("Pi" ("Nat") (x. ("Bool"))))'),
        (True, '(has ("Lam" ("Nat") (x. ("Lam" ("Bool") (y. x)))) ("Pi" ("Nat") (x. ("Pi" ("Bool") (y. ("Nat"))))))'),
        (False, '(has ("Zero") ("Nat"))'),
    ],
    "PureBinderProofs": [
        (True, '(has ("proof:Abstract" ("Nat") (x. (h. h))) ("Lam" ("Nat") (x. x)) ("Pi" ("Nat") (x. ("Nat"))))'),
        (False, '(has ("proof:Abstract" ("Nat") (x. (h. h))) ("Lam" ("Nat") (x. x)) ("Pi" ("Nat") (x. ("Bool"))))'),
    ],
    "HigherFact": [
        (True, '(test ("Box" ("A") (x. x)) ("Box" ("A") (z. z)))'),
        (False, '(test ("Box" ("A") (x. x)) ("Box" ("A") (z. ("A"))))'),
        (False, '(rel ("A") (x. x))'),
    ],
    "HigherFactProofs": [
        (True, '(test ("proof:Use" ("A") (x. x) (h. h)) ("Box" ("A") (x. x)) ("Box" ("A") (z. z)))'),
        (False, '(test ("proof:Use" ("A") (x. x) (h. h)) ("Box" ("A") (x. x)) ("Box" ("A") (z. ("A"))))'),
    ],
    "ScopeChoice": [
        (True, '(both ("A") ("Pair" ("A") ("B")))'),
        (False, '(both ("A") ("Pair" ("A") ("A")))'),
        (False, '(leak ("A") ("Pair" ("A") ("A")))'),
        (True, '(choice ("A") ("A"))'),
        (True, '(choice ("A") ("B"))'),
        (False, '(note ("A") ("A"))'),
    ],
    "ScopeChoiceProofs": [
        (True, '(choice ("proof:Inner" ("A") (ha. (hb. ("proof:Read" ha)))) ("A") ("A"))'),
        (False, '(choice ("proof:Inner" ("A") (ha. (hb. ("proof:Read" ha)))) ("A") ("B"))'),
        (True, '(choice ("proof:Inner" ("A") (ha. (hb. ("proof:Read" hb)))) ("A") ("B"))'),
        (True, '(both ("proof:PairOf" ("A") (ha. ("proof:Read" ha)) (hb. ("proof:Read" hb))) ("A") ("Pair" ("A") ("B")))'),
    ],
    "NoAssumption": [
        (True, '(ok ("A"))'),
    ],
    "NoAssumptionProofs": [
        (True, '(ok ("proof:Base") ("A"))'),
    ],
}


def reconstruction(closed, opened):
    # Only the proof and fresh variables go to the receiver. Verify
    # the number and order of fields against the separate closed request.
    [(_, full, _)] = forms(closed)
    [(_, query, (_, reply))] = forms(opened)
    slots = query[2:]
    assert query[:2] == full[:2] and reply == ("answer", *slots)
    assert len(set(slots)) == len(slots) == len(full) - 2
    assert all(isinstance(s, str) and s.startswith("$") for s in slots)
    return full[2:]


def path_requests(binary):
    for rows in path_cases(binary):
        [line] = run(binary, """!(import! &self syntax)
!(let (Ready $send) (syntax:goals ExplicitPathsProofs)
   (map-atom (quote CASES) (Pair $full $bad)
     (let* ((($head $fields) (decons-atom $full)) ($proof (car-atom $fields)))
       (Job ($send (quote (For $full 500000)))
            ($send (quote (Infer ($head $proof) 500000)))
            ($send (quote (For $bad 500000)))))))
""".replace("CASES", render(rows)))
        [blocks] = parse_sexprs(line[1:-1])
        assert len(blocks) == len(rows)
        for label, good, proof, bad in blocks:
            assert label == Symbol("Job")
            for result in (good, proof, bad):
                assert result[:2] == (Symbol("Goal"), Symbol("ExplicitPathsProofs")), str(result)[:140]
            yield True, good[2].text
            yield reconstruction(good[2].text, proof[2].text), proof[2].text
            yield False, bad[2].text


def requests(binary):
    jobs = {}
    groups = [(p, g) for p, stages in PROOF_GROUPS.items() for g in stages]
    for page, group in [*groups, ("SimpleFunctions", "SimpleFunctions")]:
        checker = page + "Proofs"
        prefix = QUESTIONS + """
!(import! &self syntax)
!(import! &self article)
"""
        if page == "SimpleFunctions":
            body = """!(let (Ready $send) (syntax:goals PROFILE)
    (map-atom (across GROUP) $q (Job ($send (quote (For $q 60000))))))"""
            pages = [page]
        else:
            body = """!(let* (((Ready $send) (syntax:goals PROFILE))
        ((Ready $check) (syntax:goals CHECKER)))
   (map-atom (across GROUP) $q
     (let* (((Certified CHECKER $full) (article:certify PROFILE $q 60000))
            (($head $fields) (decons-atom $full)) ($proof (car-atom $fields)))
        (Job ($send (quote (For $q 60000))) ($check (quote (For $full 60000)))
             ($check (quote (Infer ($head $proof) 60000)))))))"""
            pages = [page, checker, checker]
        [row] = run(binary, prefix + body.replace("PROFILE", page).replace("CHECKER", checker)
                    .replace("GROUP", group))
        [blocks] = parse_sexprs(row[1:-1])
        assert len(blocks) == GROUP_SIZE[group], (page, group, len(blocks))
        for label, *pair in blocks:
            assert label == Symbol("Job")
            for i, (name, result) in enumerate(zip(pages, pair, strict=True)):
                assert result[:2] == (Symbol("Goal"), Symbol(name)), (page, result)
                text = result[2].text
                expected = reconstruction(pair[1][2].text, text) if i == 2 else True
                jobs.setdefault(name, []).append((expected, text))

        if group == "ScopeJudgments":
            [row] = run(binary, prefix + """
!(let (Ready $send) (syntax:goals PROFILE)
    (map-atom (scope-judgments) ($good $bad) ($send (quote (For $bad 60000)))))
""".replace("PROFILE", page))
            [negatives] = parse_sexprs(row[1:-1])
            assert len(negatives) == GROUP_SIZE[group]
            for tag, name, text in negatives:
                assert tag == Symbol("Goal") and name == Symbol(page)
                jobs[page].append((False, text.text))
    # These are well-formed questions. A sort check must leave them to the logic.
    for name, claim in (
        ("Dependent", "(has zero Bool)"),
        ("Dependent", "(has (fn x Nat (quote x)) (Pi y Nat (Code Nat)))"),
        ("DependentProofs", "(has (proof:AtHome (proof:Initial Here)) zero Bool)"),
        ("DependentProofs", "(has (proof:AtHome (proof:Initial Here)) (succ zero) Nat)"),
        ("ExplicitPathsProofs", "(has (proof:AtHome (proof:Initial Here)) zero Bool)"),
    ):
        [row] = run(binary, f"""!(import! &self syntax)
!(let (Ready $send) (syntax:goals {name}) ($send (quote (For {claim} 60000))))
""")
        [(tag, profile, text)] = parse_sexprs(row[1:-1])
        assert (tag, profile) == (Symbol("Goal"), Symbol(name)), (name, row)
        jobs[name].append((False, text.text))
    jobs["ExplicitPathsProofs"].extend(path_requests(binary))
    for page, cases in FIXTURES.items():
        jobs[page] = [(allowed, f"(goal {q} (@ (accepted)))\n") for allowed, q in cases]
    return jobs


def boundaries(binary):
    return check(binary, """!(import! &self syntax)
(= (ask $name $q $b)
   (let (Ready $emit) (syntax:goals $name)
       ($emit (quote (For $q $b)))))
!(ask Dependent (quote (widens Local_Empty Local_Empty)) 5000)
!(ask DependentProofs (quote (widens (proof:AtHomeInclusion (proof:SameShape Here Bogus)) Bogus Bogus)) 5000)
!(ask DependentProofs (quote (has (proof:AtHome (proof:Initial Here)) zero Local_Empty)) 5000)
!(ask DependentProofs (quote (has (proof:AtHome (proof:Initial Here)) zero Nat)) 1)
!(ask Dependent (quote (has zero Nat)) 0)
!(ask Dependent (quote (has $open Nat)) 2000)
!(ask Dependent (quote (Local_call_has Local_Empty zero Nat)) 2000)
!(ask Dependent (quote (has zero)) 2000)
!(syntax:goals Unknown)
!(let (Ready $send) (syntax:goals DependentProofs) ($send (quote (Infer (has $input) 5000))))
!(let (Ready $send) (syntax:goals DependentProofs) ($send (quote (Infer (has zero Nat) 5000))))
""", '(Rejected (Scope widens 0 "Term"))', '(Rejected (Scope widens 0 "Proof"))',
          '(Rejected (Scope has 2 "Term"))', '(Pending (Scope has 0 "Proof" search))',
          '(Pending budget)', '(Outside open)', '(Outside judgment)', '(Outside judgment)', '(Outside theory)',
          '(Outside open)', '(Outside judgment)')


def invalid_pages(folder, script, request):
    # Check the source signature before adding context constructors.
    text = EXAMPLES.read_text().replace("Local_Tag; }", "Local_Tag; Other; }").replace(
        '      A . |- "a" : Local_Tag;', '      A . |- "a" : Local_Tag; Wrong . |- "w" : Other;')
    for i, (replacement, reason) in enumerate((
        ('missing(a,"A")', "an inference calls an undeclared judgment"),
        ('note(a)', "an inference call has the wrong number of arguments"),
        ('note(a,"Wrong")', "a judgment argument has the wrong sort"),
    )):
        path = folder / f"bad{i}.module"
        path.write_text(text.replace('with note(a,"A")', "with " + replacement, 1))
        for mode in ("declared", "proofs"):
            script.append(f"""!(case {request(path, "ScopeChoice", mode)}
  (((gslt:refused "{reason}" $detail) ExpectedRefusal)
   ($bad (Mismatch {i} {mode}))))""")


def compile_pages(machine, folder, pages, lang="petta", *, direct=False):
    base = machine.parent.parent if machine.parent.name == "runtime" else machine.parent

    def request(path, entry, mode):
        args = f'{json.dumps(str(path))} "{entry}" LNil'
        if not direct:
            return f"(gslt:compile-contexts {args} {mode})"
        operation = "compile-with-proofs" if mode == "proofs" else "compile-transform"
        return f"(gslt:{operation} {args} Firings)"

    script = ['!(import! &self "lib/tcalc_gslt_proofs.metta")']
    invalid_pages(folder, script, request)
    images = {}
    for page in pages:
        source = EXAMPLES if page in FIXTURES else SOURCE
        entry = page.removesuffix("Proofs")
        if entry == "Dependent":
            entry = "Core"
        mode = "proofs" if page.endswith("Proofs") else "declared"
        dest = folder / f"{page}-{lang}.tcalc"
        script.append(f"""!(case {request(source, entry, mode)}
  (((Compiled $rules $frames $text) (fs:write {json.dumps(str(dest))} $text))
   ($bad (Refused "{page}" $bad))))""")
        images[page] = dest
    result = subprocess.run([machine, "--lang", lang, "-e", "\n".join(script)], cwd=base,
                            text=True, capture_output=True, timeout=300)
    if (result.returncode or result.stderr or not all(p.is_file() for p in images.values())
            or result.stdout.count("ExpectedRefusal") != 6):
        raise AssertionError((result.returncode, result.stdout[:600], result.stderr[:250]))
    return images


def local(binary, program, cases):
    queries = []
    for want, job in cases:
        [(tag, claim, continuation)] = forms(job)
        assert tag == "goal"
        if isinstance(want, tuple):
            queries.append(f"(query {claim[0]} {display(claim[1])})")
        else:
            assert continuation == ("@", ("accepted",))
            queries.append(f"(query {display(claim)})")
    result = subprocess.run([binary, "--lang", "tcalc", "--profile", "budget=250000", "/dev/stdin"],
                            cwd=ROOT, input=program + "\n" + "\n".join(queries) + "\n",
                            capture_output=True, text=True, timeout=90)
    if result.returncode or result.stderr:
        raise AssertionError((result.returncode, result.stderr[:300]))
    outputs, n = [], 0
    for row in forms(result.stdout):
        if row[0] == "answer":
            outputs.append(row[2][1:])
        if row[0] == "queried":
            want = cases[n][0]
            assert row[2] == ("refused" if want is False else "answered"), (n, row, queries[n][:170])
            if isinstance(want, tuple):
                assert list(map(alpha, outputs)) == [alpha(want)], (n, str(outputs)[:180])
            outputs = []
            n += 1
    assert n == len(cases) and not outputs


def judge(machine, image, job, budget, work=None):
    code = ('!(transform:outcomes (str:concat (document:text &image) '
            + json.dumps(job) + f') "budget={budget}")')
    p = subprocess.run([machine, "--quiet", "--lang", "relay", "--relay-text", "image", image, "-e", code],
                       cwd=ROOT, text=True, capture_output=True, timeout=90)
    if p.returncode or p.stderr:
        raise AssertionError((image.name, p.returncode, p.stderr[:300]))
    [trace] = forms(p.stdout.strip()[1:-1])
    summary = trace[-1]
    assert summary[0] == "explored", (image.name, job[:85], str(summary)[:90])
    if ("finished", "true") not in summary or ("cycle", "false") not in summary:
        return None
    if work is not None:
        work.append(int(dict(summary[1:])["work"]))
    replies = [r[1][1:] for r in trace if r[0] == "outcome" and len(r) == 2 and r[1][0] == "answer"]
    if replies:
        assert len(replies) == 1, (image.name, len(replies), job[:85])
        return replies[0]
    hits = trace.count(("outcome", ("accepted",)))
    assert hits <= 1, (image.name, job[:85], hits)
    return bool(hits)


def installed(machine):
    cert = "(proof:AtHome (proof:Initial Here))"
    first = f"(Inferred DependentProofs (has {cert} zero Nat))"
    check(machine, """
!(import! &self checker)
!(checker:open Missing)
!(checker:open $page)
!(checker:open Dependent)
!(checker:open (Image DependentProofs "(answer ok)"))
!(checker:infer DependentProofs (quote (has (proof:AtHome (proof:Initial Here)))) 5000)
!(checker:check ExplicitPathsProofs (quote (has (proof:AtHome (proof:Initial Here)) zero Bool)) 5000)
!(let (Ready $ask) (checker:open DependentProofs)
   (map-atom (quote (
      (Infer (has (proof:AtHome (proof:Initial Here))) 5000)
      (For (has (proof:AtHome (proof:Initial Here)) zero Bool) 5000)
      (For (has (proof:AtHome (proof:Initial Here)) zero Nat) 5000)
      (Infer (has (proof:AtHome (proof:Initial Here))) 0)
      (Infer (has (proof:AtHome (proof:Initial Here))) 1)
      (Infer (has $input) 5000)
      (For (unknown turn) 5000)
      (Infer (has Bogus) 5000)
      (For (has (proof:AtHome (proof:Initial Here)) zero Bogus) 5000)
      (For (has (proof:AtHome (proof:Initial Here)) zero Nat) -1)
      (Infer (has (proof:AtHome (proof:Initial Here))) 5000)))
     $q ($ask $q)))
""", "(Outside theory)", "(Outside open)", "(Outside theory)", "(Outside theory)",
          first, "(NotDerived ExplicitPathsProofs)",
          f'({first} (NotDerived DependentProofs) (Checked DependentProofs) (Pending budget) '
          '(Pending (Scope has 0 "Proof" search)) (Outside open) (Outside judgment) '
          '(Rejected (Scope has 0 "Proof")) (Rejected (Scope has 2 "Term")) '
          f'(Outside budget) {first})')
    examples = ROOT / "examples/relay/observations"
    reader = Relay(machine)
    paired_presentations(reader, examples, "received_proofs",
        "(Result (Pending budget) (Has (Lam Nat (Lam Nat (Refl (idx 1)))) "
        "(Pi Nat (Pi Nat (Id Nat (idx 1) (idx 1))))) (SameProof True) "
        "(NotDerived DependentProofs))", args=("--quiet",))
    paired_presentations(reader, examples, "proof_after_edit",
        "(Page ((Typed Nat)) more)", "(Page ((Typed Nat)) more)",
        "(Extended invalidated (Typed Nat) (Page ((Elaborated Nat (Ann Nat zero))) complete) "
        "(Checked DependentProofs))",
        "(Revised (Stored (Ann Nat zero)) (Recovered True True True) (Now (Ann Nat (succ zero))) "
        "(SameType True) (OldProof (NotDerived DependentProofs)) (NewProof (Checked DependentProofs)))",
        args=("--quiet",))
    print("PASS: prepared checkers, changed endpoint, bad fields, cuts, restored work, edits and both syntaxes")


def field_order(machine):
    # The first and last fields of Up straddle position 10 in the input.
    # A textual sort can separate them or put 10 before 2.
    heads = ['(result-sort "Up" "T")', '(result-sort "A" "T")', '(result-sort "Zero" "T")']
    chain = [f'(congruence "A" {i} "T")' for i in range(12)]
    args = ['(congruence "Up" 0 "T")', *chain, '(congruence "Up" 1 "T")']
    rows = heads + args
    programs = [rows, rows + [heads[0]], rows + [args[-1]], rows + ['(congruence "Missing" 0 "T")'],
                heads + args[1:], heads + [args[-1], *chain, args[0]], heads + [*chain[1:], chain[0]]]
    script = ["!(import! &self syntax)"]
    for fields in programs:
        script.append(f'!(syntax:describe (Vocabulary ({" ".join(fields)})) ())')
    read, *bad = run(machine, "\n".join(script))
    [(tag, _, _, ctors, _)] = forms(read[1:-1])
    assert tag == "Signature" and [c[1] for c in ctors] == ['"Up"', '"A"', '"Zero"'], read
    assert [[int(p[1]) for p in c[3]] for c in ctors] == [[0, 1], list(range(12)), []], ctors
    assert bad == ["[(Outside signature)]"] * (len(programs) - 1), bad
    check(machine, """
!(import! &self syntax)
!(car-atom (syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 (Arrow "T" "V") (body "T")))) (("K" 0))))
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 (Arrow "T" "V") (body "V")))) ())
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 "T" (body "T")))) ())
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 (Arrow "T" Unknown)))) ())
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 "FieldStage"))) ())
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 "T"))) (("K" 1)))
!(syntax:describe (Vocabulary ((result-sort "K" "T") (congruence "K" 0 "T"))) (("K" 0) ("K" 0)))
""", "Signature", *(["(Outside signature)"] * 4), "(Outside resets)", "(Outside resets)")
    print("PASS: interleaved declarations, numeric order, binder sorts, resets and 12 negative cases")


def same_image(machine, name, image):
    script = f"""!(import! &self checker)
!(let (Image $page $text) (checker:image {name})
    (Same $page (== $text (document:text &emitted))))"""
    p = subprocess.run([machine, "--quiet", "--lang", "relay", "--relay-text", "emitted", image, "-e", script],
                       cwd=ROOT, text=True, capture_output=True, timeout=45)
    if p.returncode or p.stderr or p.stdout.splitlines() != [f"[(Same {name} True)]"]:
        raise AssertionError((name, p.returncode, p.stdout[:100], p.stderr[:180]))


def exercise(machine, cases, require_direct, from_source=False):
    base = machine.parent.parent if machine.parent.name == "runtime" else machine.parent
    sources = [machine, SOURCE, EXAMPLES, base / "lib/tcalc_gslt_transform.metta",
               *(base / "lib" / f"relay_{name}.metta" for name in
                 ("checker", "proof_programs", "syntax", "theory", "guest", "theories")),
               base / "lib/tcalc_gslt_proofs.metta",
               base / "langdef/parsers/module_v1.cf", *sorted((base / "lib/gslt").rglob("*.metta"))]

    def stamps():
        return {p: sha256(p.read_bytes()).digest() for p in sources}
    before = stamps()
    with tempfile.TemporaryDirectory() as work:
        images = compile_pages(machine, Path(work), cases, direct=require_direct)
        second = compile_pages(machine, Path(work), FIXTURES, "he", direct=require_direct)
        for name, other in second.items():
            assert images[name].read_bytes() == other.read_bytes(), name
        for page, image in images.items():
            program = image.read_text()
            if require_direct and page in ("DependentProofs", "ExplicitPathsProofs"):
                same_image(machine, page, image)
            if "Local_" in program and page.startswith("NoAssumption"):
                raise AssertionError("an assumption-free page gained a context")
            rules = forms(program)
            n_rules = sum(r[0] == "infer" for r in rules)
            if not require_direct:
                assert n_rules and not any(r[0] == "transform" for r in rules), page
                local(machine, program, cases[page])
                count = n_rules
                kind = "inferences"
            else:
                assert rules[:2] == [("step", "one"), ("native-binder", "lam")], page
                start = rules.index(("object-signature",)) + 1
                assert all(row[0] in ("result-sort", "congruence") for row in rules[2:start-1]), page
                assert all(row[0] == "transform" for row in rules[start:]), page
                count = len(rules) - start
                assert count > 0 and len({row[1] for row in rules[start:]}) == count, page
                kind = "transforms"
                if page == "DependentProofs":
                    assert judge(machine, image, cases[page][0][1], 1) is None
                closed, inferred = [], []
                for i, (expected, job) in enumerate(cases[page]):
                    charges = closed if expected is True else inferred if isinstance(expected, tuple) else None
                    got = judge(machine, image, job, 250000, charges)
                    if alpha(got) != alpha(expected):
                        raise AssertionError((page, i, expected, got, job[:170]))
                if page not in FIXTURES:
                    print(f"{page} work for successful queries, closed {sum(closed)}, "
                          f"from proof {sum(inferred)}", flush=True)
            recovered = sum(isinstance(want, tuple) for want, _ in cases[page])
            print(f"{page} {count} {kind}, {len(cases[page]) - recovered} decisions, "
                  f"{recovered} statements inferred", flush=True)
        if from_source:
            implicit_certificate(machine, images["ExplicitPathsProofs"])
            library_certificate(machine)
    after = stamps()
    assert before == after, [p.name for p in before if before[p] != after[p]]
    print(f"PASS: {sum(map(len, cases.values()))} requests, machine {before[machine].hex()[:16]}")


def implicit_certificate(machine, image):
    """The receiver never imports the two functions or the sender's conclusion."""
    name = "forget"
    notes = ROOT / "examples/relay/observations/expected_arguments.metta"
    rows = run(machine, notes.read_text() + f"""
!(import! &self article)
!(let $q (article:question &self (quote (Ref {name})) 5)
    (article:certify ExplicitPaths $q 250000))
""")
    [(tag, page, (head, proof, term, typ))] = forms(rows[-1][1:-1])
    assert (tag, page, head) == ("Certified", "ExplicitPathsProofs", "has")
    question = f"""
!(import! &self guest)
!(import! &self syntax)
!(import! &self theory)
!(let* (((Ready $send) (syntax:goals ExplicitPathsProofs))
        ($proof (quote {display(proof)}))
        ($job ($send (quote (Infer (has $proof) 250000))))
        ($reply (guest:replies (document:text &image) $job 2000000)))
   (case $reply
     (((Report ((answer $t $a)) (Unproved $n) (Withheld 0) (Waiting 0))
       (let* (($x (theory:read-result $t)) ($y (theory:read-result $a)))
          (let* (($bad (quote (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Bool True False))))))
                 ($changed ($send (quote (For (has $proof $x $bad) 250000)))))
             (case (guest:replies (document:text &image) $changed 2000000)
                (((Report () (Unproved $blocked) (Withheld 0) (Waiting 0))
                  (if (> $blocked 0) (Claim $x $y (car-atom (type:check $x $y))) NoAttempts))
                 ($wrong UnexpectedAnswer))))))
      ($other $other))))
"""
    got = subprocess.run([machine, "--quiet", "--lang", "relay", "--relay-text", "image", image, "-e", question],
                         cwd=ROOT, timeout=180, capture_output=True, text=True)
    if got.returncode or got.stderr:
        raise AssertionError((name, got.returncode, got.stderr[:300]))
    assert forms(got.stdout.strip()[1:-1]) == [("Claim", term, typ, "Checked")], (name, got.stdout[-270:])

    installed_receiver(machine, name, proof, term, typ, "$x",
                       "(Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Bool True False))))")
    print(f"PASS: {name} recovered by fresh receivers with supplied and installed rules, "
          "changed endpoint refused", flush=True)


def library_certificate(machine):
    """Circle uses J under binders. Reflexivity at the same type is a different term."""
    header = '!(include "examples/relay/observations/proof_library.metta")\n'
    [line] = run(machine, header + "!(let (Certified ExplicitPathsProofs $full) &cert $full)")
    [(head, proof, term, typ)] = forms(line[1:-1])
    assert head == "has"
    installed_receiver(machine, "circle", proof, term, typ, "(Lam (Lam (Lam (Lam (Refl (idx 2))))))", "$y")
    check(machine, "!(import! &self checker)\n"
          f"!(checker:infer DependentProofs (quote (has {display(proof)})) 2000000)",
          '(Rejected (Scope has 0 "Proof"))')
    print("PASS: circle reconstructed, reflexivity refused, smaller signature refused the proof", flush=True)


def installed_receiver(machine, name, proof, term, typ, wrong_term, wrong_type):
    # The sender supplies no file, term or type. The changed claim uses the recovered fields.
    prepared = f"""
!(import! &self checker)
!(let* (((Ready $ask) (checker:open ExplicitPathsProofs))
        ($proof (quote {display(proof)}))
        ((Inferred $page (has $p $x $y)) ($ask (quote (Infer (has $proof) 2000000)))))
   (Received $page (== $p $proof) $x $y
      ($ask (quote (For (has $proof {wrong_term} {wrong_type}) 2000000)))))
"""
    received = subprocess.run([machine, "--quiet", "--lang", "relay", "-e", prepared],
                              cwd=ROOT, timeout=180, capture_output=True, text=True)
    if received.returncode or received.stderr:
        raise AssertionError((name, received.returncode, received.stderr[:300]))
    expected = ("Received", "ExplicitPathsProofs", "True", term, typ, ("NotDerived", "ExplicitPathsProofs"))
    assert forms(received.stdout.strip()[1:-1]) == [expected], (name, received.stdout[-270:])


def authored_proof(machine):
    source = ROOT / "examples/relay/observations/defined_proofs.metta"
    expected = [
        "[(Pending 1 1 false)]",
        "[(Has (Lam Nat (Lam Nat (Refl (idx 1)))) (Pi Nat (Pi Nat (Id Nat (idx 1) (idx 1)))))]",
        "[(Program Checked (Proof ((accepted))))]",
        "[(Program Checked (Proof ()))]",
    ]

    def relay(syntax, *args):
        result = subprocess.run([machine, "--quiet", "--lang", "relay", "--syntax", syntax, *args],
                                cwd=ROOT, text=True, capture_output=True, timeout=240)
        if result.returncode or result.stderr:
            raise AssertionError((syntax, result.returncode, result.stderr[:250]))
        return result.stdout.splitlines()

    plain = relay("sexpr", "--print-syntax", "atoms", source)
    indented = source.with_suffix(".indent.metta")
    assert plain and plain == relay("indent", "--print-syntax", "atoms", indented)
    for syntax, program in (("sexpr", source), ("indent", indented)):
        rows = relay(syntax, "--relay-text", "source", SOURCE, program)
        if rows != expected:
            raise AssertionError((syntax, str(rows)[:480]))
    print("PASS: Relay built and ran the proof checker in both syntaxes, including a cut and a changed binder")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--direct", type=Path, help="run on the single Transform compiler")
    parser.add_argument("--from-source", action="store_true", help="also compile the proof checker inside Relay")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(f"{boundaries(binary)} checks at the public signature", flush=True)
    field_order(binary)
    installed(binary)
    cases = requests(binary)
    machine = args.direct.resolve(strict=True) if args.direct else binary
    exercise(machine, cases, bool(args.direct) or args.from_source, args.from_source)
    if args.from_source:
        authored_proof(machine)


if __name__ == "__main__":
    main()
