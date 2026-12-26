#!/usr/bin/env python3
"""Replay source declarations and actual generated answers in a fresh typed target."""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import KernelReview, _wire
from check_agent_results import client
from check_lean_formation import quote


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/agent_results.metta"
OK = "KernelTranslated"
NO = "Unresolved"
OUT = "Outside"
LIGHT = {"1": S("diagnose::lit"), "0": S("diagnose::dim")}


def specification(e, name, safe):
    t = f"(Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref {name}))"
    return quote(e, t if safe else f"(Pi p {t} Void)")


def issued(e, name, safe):
    # The independent question must not come from the supplied type.
    verdict, = e.eval(
        f"(policy:audit Nat Action (quote (Ref rules)) (quote (Ref {name})))").to_python()
    tag, _, witness = verdict
    if tag != S("hedberg::Found" if safe else "hedberg::Excluded"):
        raise AssertionError((name, safe, tag))
    return S("Has"), witness, specification(e, name, safe)


def tables():
    example = EXAMPLE.read_text()
    for table in product(("draft", "revise", "send"), repeat=4):
        with Engine(language="relay") as e:
            # Put all common definitions before the table and client.
            e.import_("policy")
            e.run(client(example, table))
            block, = e.eval("(type:declarations)").to_python()
            claim = issued(e, "ask-twice", "send" not in table)
            yield S("Kernel"), block, claim


def replace_row(block, name, new):
    index, = [i for i, row in enumerate(block[1:], 1) if row[1] == S(name)]
    return (*block[:index], new, *block[index+1:])


def rewrite(t, old, new):
    if t == old:
        return new
    return tuple(rewrite(v, old, new) for v in t) if isinstance(t, tuple) else t


def branch_controls(programs):
    # The first and last tables differ only after the common declarations.
    # Require the old answers at the new table and vice versa. A new
    # ill-typed declaration must affect its branch alone, even for an
    # earlier claim. Last try the original articles in reverse order.
    left, right = programs[0][1], programs[-1][1]
    kind, ds, proof = left
    _, other, refutation = right
    bad = (S(":"), S("invalid"), (S("Definition"), S("Nat"), S("Nat")))
    yield "original", left, OK
    yield "new-table", (kind, other, proof), NO
    yield "invalid-extension", (kind, (*ds, bad), proof), NO
    yield "old-table", (kind, ds, refutation), NO
    yield "refusal", right, OK
    yield "original-again", left, OK


def singleton_cases():
    with Engine(language="relay") as e:
        e.run("""(: Seal (Inductive 0 (Sort 0) (Constructors (only Seal))))
            (: Tag (Inductive 1 (Pi A (Sort 0) (Sort 0))
              (Constructors (unitTag (Pi A (Sort 0) (Tag A))))))""")
        block, = e.eval("(type:declarations)").to_python()
        for family, params, T, tag, point in [
            ("Seal", "(Params)", "Seal", "only", "only"),
            ("Tag", "(Params Nat)", "(Tag Nat)", "unitTag", "(unitTag Nat)"),
        ]:
            typ = f"(Pi x {T} (Id {T} x {point}))"
            explicit = f"(fn x (IndG {family} {params} (fn u (Id {T} u {point})) " \
                       f"(Cases (Case {tag} (Refl {point}))) (Indices) x))"
            for body, want in [("(fn x (Refl x))", NO), (explicit, OK)]:
                native, = e.eval(f"(type:check {body} {typ})").to_python()
                if native[0] != S("Checked" if want == OK else "Rejected"):
                    raise AssertionError((body, native))
                yield family, (S("Kernel"), block, quote(e, f"(Has {body} {typ})")), want


def method_witnesses():
    from check_lean_contract import setup
    from check_lean_equations import numeral

    with Engine(language="relay") as e:
        setup(e)
        _, (block,) = e.eval("(module:query &m (quote (type:declarations)))").to_python()[0]
        for n in (0, 1, 4, 8):
            y, = e.eval(f"(aff:apply &plan {n})").to_python()
            if y != n:
                raise AssertionError((n, y))
            i, j = numeral(n), numeral(y)
            result, = e.eval(f"(aff:witness &m zero &post {i} {j})").to_python()
            tag, term, _ = result
            if tag != S("Witness"):
                raise AssertionError(result)
            # Ignore the supplied type. Require exactly the predicted output
            # and the caller's independent equality, then perturb each.
            for first, last, expected in [(j, i, True), (numeral(y+1), i, False),
                                          (j, numeral(n+1), False)]:
                ty = quote(e, f"(Sigma p (Id Nat (Ref rec.plus {i} zero) {first}) (Id Nat {j} {last}))")
                for mode, ok in [("Kernel", OK), ("KernelLift", "LiftTranslated")]:
                    yield "method", (S(mode), block, (S("Has"), term, ty)), ok if expected else NO


def controls():
    yield from singleton_cases()
    k = S("Kernel")
    with Engine(language="relay") as e:
        e.load(EXAMPLE)
        block, = e.eval("(type:declarations)").to_python()
        draft = issued(e, "plan", True)
        denial = issued(e, "ask-twice", False)
        yield "together", (k, block, draft, denial), OK
        for claim, other in [(draft, "ask-twice"), (denial, "plan")]:
            wrong = (*claim[:2], specification(e, other, claim is draft))
            yield "different-question", (k, block, wrong), NO
            yield "unused-claim", (k, block, draft, wrong), NO
        old = (S("Ref"), S("policy::both"), (S("App"), (S("idx"), 2), (S("idx"), 4)), (S("idx"), 0))
        changed = rewrite(block, old, (S("idx"), 0))
        if changed == block:
            raise AssertionError("gate mutation did not apply")
        # Even a claim unrelated to policy requires the signature to be admitted.
        simple = quote(e, "(Has zero Nat)")
        yield "missing-gate", (k, changed, simple), NO
        yield "restored", (k, block, draft), OK
        yield "order", (k, (block[0], block[1], *reversed(block[2:])), simple), NO
        yield "basis", (k, replace_row(block, "Nat", quote(e,
               "(: Nat (Inductive 0 (Sort 0) (Constructors (zero Nat))))")), simple), OUT
        small = block[:2]
        for label, term, verdict in [
            ("path", "(Has (fn p (Refl p)) (Pi p (Id Nat zero zero) (Id (Id Nat zero zero) p p)))", OK),
            ("irrelevance", "(Has (fn p (Refl p)) (Pi p (Id Nat zero zero) "
                            "(Id (Id Nat zero zero) p (Refl zero))))", NO),
            ("unit-no-eta", "(Has (fn x (Refl x)) (Pi x Unit (Id Unit x ())))", NO),
            ("unit-intro", "(Has (Refl ()) (Id Unit () ()))", OK),
            ("domain", "(Has (fn a (Sort 0) zero) (Pi a Nat Nat))", NO),
            ("unused", "(Has (App (fn a Nat zero) Nat) Nat)", NO),
            ("universe", "(Has (Sort 0) (Sort 0))", NO),
            ("pair", "(Has (Pair zero (Refl zero)) (Sigma n Nat (Id Nat n zero)))", OK),
            ("non-uniform", "(Has (Pair (succ zero) (Refl zero)) (Sigma n Nat (Id Nat n zero)))", NO),
            ("reordered", "(Has (IndG Nat (Params) (fn n Nat) "
                          "(Cases (Case succ (fn n (fn ih (succ ih)))) (Case zero zero)) "
                          "(Indices) (succ zero)) Nat)", OK),
            ("bad-label", "(Has (IndG Nat (Params) (fn n Nat) "
                          "(Cases (Case zero zero) (Case zero zero)) (Indices) zero) Nat)", OUT),
        ]:
            yield label, (k, small, quote(e, term)), verdict
        for kind in ("Definition", "Opaque"):
            ds = (*small, quote(e, f"(: n ({kind} Nat zero))"))
            yield kind, (k, ds, quote(e, "(Has (Refl zero) (Id Nat (Ref n) zero))")), (
                OK if kind == "Definition" else NO)
        if e.eval("(type:check Nat (Sort 1))").to_python()[0][0] != S("Checked"):
            raise AssertionError("native cumulativity control")
        yield "no-implicit-lift", (k, small, quote(e, "(Has Nat (Sort 1))")), NO
        yield "level-cost", (k, small, (S("Has"), (S("Sort"), 10**12), (S("Sort"), 10**12+1))), OUT
        yield "escaped", (k, small, (S("Has"), (S("idx"), 0), S("Nat"))), OUT
        yield "repeated", (k, block, denial, denial), OK


def check(reader, e, cases):
    result, = reader.verify(e, [a for _, a, _ in cases]).to_python()
    if result[:2] != (S("Audited"), reader.authority):
        raise AssertionError(str(result)[:140])
    for (label, article, want), receipt in zip(cases, result[2], strict=True):
        line = json.dumps(_wire(article), ensure_ascii=True, separators=(",", ":"))
        key = hashlib.sha256(line.encode("ascii")).hexdigest()
        if receipt != (S("Receipt"), key, S(want)):
            raise AssertionError((label, key, want, receipt))
    return Counter(v for _, _, v in cases)


def indexed_cases():
    # Keep the exported open laws. They are checked declarations,
    # even when the question has no need of their conclusions.
    for file, query, laws in [
        ("indexed_equations", "&laws", ("rec.map.Nil", "rec.map.Cons")),
        ("branch_equations", "&goals", ("rec.pursue.ready", "rec.pursue.explore")),
        ("length_after_map", "(cons-atom (Has &proof &claim) ())",
         ("rec.map.Nil", "rec.map.Cons", "rec.length.Nil", "rec.length.Cons",
          "rec.length-is-index.Nil", "rec.length-is-index.Cons")),
    ]:
        with Engine(language="relay") as e:
            e.load(EXAMPLE.parent / f"{file}.metta")
            result, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
            ds, = result[1]
            questions, = e.eval(query).to_python()
            opaque = tuple(row[1] for row in ds[1:] if row[2][0] == S("Opaque"))
            if opaque != tuple(map(S, laws)):
                raise AssertionError((file, opaque))
            base = (S("Has"), S("zero"), S("Nat"))
            yield file, (S("Kernel"), ds, *questions), OK
            if file == "branch_equations":
                rule, = [r for r in ds[1:] if r[1] == S("rec.pursue")]
                first = rewrite(rule, S("Fst"), S("temp"))
                new = rewrite(rewrite(first, S("Snd"), S("Fst")), S("temp"), S("Snd"))
                changed = replace_row(ds, "rec.pursue", new)
                # The altered term still returns A. Only the constructor
                # equation or a discriminating client catches the swap.
                yield "typed swap", (S("Kernel"), changed[:-2], base), OK
                yield "law catches swap", (S("Kernel"), changed, base), NO
                yield "client catches swap", (S("Kernel"), changed[:-2], *questions), NO
            if file == "length_after_map":
                # Incorrect for Nil, but still a function of the
                # requested dependent type without the case law.
                rule, = [r for r in ds[1:] if r[1] == S("rec.length")]
                new = rewrite(rule, (S("Case"), S("Nil"), S("zero")),
                              (S("Case"), S("Nil"), (S("succ"), S("zero"))))
                changed = replace_row(ds, "rec.length", new)
                length = changed.index(new)
                yield "typed offset", (S("Kernel"), changed[:length+1], base), OK
                yield "law catches offset", (S("Kernel"), changed[:length+2], base), NO
                witness, = questions
                wrong = (*witness[:2], quote(e, "(Pi A (Sort 0) Nat)"))
                yield "wrong claim", (S("Kernel"), ds, wrong), NO


def inspection_cases():
    with Engine(language="relay") as e:
        e.load(EXAMPLE.parent / "inspection.metta")
        result, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
        ds, = result[1]
        typ = "(Pi A (Sort 0) (Pi n Nat (Pi x (Inquiry A n) (Sigma a A (Id Nat n n)))))"
        agree = f"(Has (Refl (Ref rec.both)) (Id {typ} (Ref rec.both) (Ref rec.first)))"
        yield "functions", (S("Kernel"), ds, quote(e, agree)), OK
        for name in ("rec.both", "rec.first"):
            # A neutral proof can have the requested type. This is
            # independent of whether the source returns a live answer.
            family = "Inspections." + name
            use = "Nat (succ zero) (Ref test)"
            t = f"(Ref rec.inspect.{name} {use})"
            for index, verdict in [("(succ zero)", OK), ("zero", NO)]:
                goal = f"(Has {t} ({family} Nat {index} (Ref test)))"
                yield (name, index), (S("Kernel"), ds, quote(e, goal)), verdict
            wrong = f"(Has ({family}.noted Nat zero zero) ({family} Nat zero (Ref sealed)))"
            yield (name, "wrong origin"), (S("Kernel"), ds, quote(e, wrong)), NO


def consultation_cases():
    with Engine(language="relay") as e:
        e.load(EXAMPLE.parent / "consultation.metta")
        e.eval("(import! &self effects (AskFor Return))")
        e.eval("(import! &self study (again packet replies sample task))")
        e.import_("inspect")
        result, = e.eval("(let (StudyPlan $plan $w $a $b $word $sites $args) &trial "
                         "(module:query (inspect:module $plan) (quote (type:declarations))))").to_python()
        ds, = result[1]
        subject = "(Ref rec.observe (again (sample zero)))"
        sig = "Nat (Ref replies) (Ref packet)"
        last = f"(AskFor {sig} zero (fn x (Return {sig} (Pair zero x))))"
        twice = f"(AskFor {sig} zero (fn ignored {last}))"
        for label, rhs, verdict in [("both requests", twice, OK), ("erased first", last, NO)]:
            claim = quote(e, f"(Has (Refl {subject}) (Id (Ref task) {subject} {rhs}))")
            yield label, (S("Kernel"), ds, claim), verdict
        page, = e.eval("&final").to_python()
        _, _, events = page[1][-1]
        if len(events) != 2:
            raise AssertionError(events)
        for event in events:
            _, (_, i, _, _, q), _, raw, _, value = event
            for site, verdict in [(q, OK), ((S("succ"), q), NO)]:
                # The question, not the type tag of the recorded event,
                # determines the reply type. Check its meaning as well.
                typ = (S("study::Reading"), site)
                equal = (S("Id"), typ, raw, value)
                claim = S("Has"), (S("Refl"), raw), equal
                yield (i, site), (S("Kernel"), ds, claim), verdict


def diagnosis_cases():
    with Engine(language="relay") as e:
        e.load(EXAMPLE.parent / "diagnosis.metta")
        e.eval("(import! &self diagnose (unlisted))")
        e.eval("(import! &self direction (Left))")
        result, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
        ds, = result[1]
        source, = e.eval("&source").to_python()
        changed, = e.eval("&revision").to_python()
        (tag, claims), = e.eval("&proofs").to_python()
        rows = ("0001", "0100", "1000", "1010")
        if tag != S("Verified") or len(claims) != len(rows):
            raise AssertionError(tag)
        two = quote(e, "(succ (succ zero))")
        index = S("zero")
        for (_, _, goal), row in zip(claims, rows, strict=True):
            oracle = quote(e, "(fn n unlisted)")
            for bit in reversed(row):
                oracle = S("Ref"), S("diagnose::pushBit"), LIGHT[bit], oracle
            if goal != (S("Ref"), S("diagnose::Identifies"), oracle, index, source, two):
                raise AssertionError(row)
            index = S("succ"), index
        k = S("Kernel")
        yield "all four worlds", (k, ds, *claims), OK
        for i, (has, proof, goal) in enumerate(claims):
            short = (*goal[:-1], two[1])
            wrong = (*goal[:3], (S("succ"), goal[3]), *goal[4:])
            yield (i, "one measurement"), (k, ds, (has, proof, short)), NO
            yield (i, "misidentification"), (k, ds, (has, proof, wrong)), NO
        # The old run happened in row 1. The revision is wrong only
        # in row 0. Check the same evidence against each revised goal.
        for i, claim in enumerate(claims):
            revised = rewrite(claim, source, changed)
            yield (i, "shortcut"), (k, ds, revised), NO if i == 0 else OK
        # A constant selector has the right type but it must no longer
        # support the proof about all substituted continuations.
        original, = [r for r in ds[1:] if r[1] == S("readiness::preparedChoice")]
        kind, ty, _ = original[2]
        fixed = quote(e, "(fn Q (fn R (fn A (fn status (fn B (fn f Left))))))")
        replacement = *original[:2], (kind, ty, fixed)
        altered = replace_row(ds, "readiness::preparedChoice", replacement)
        last = altered.index(replacement)
        trivial = quote(e, "(Has (Refl zero) (Id Nat zero zero))")
        yield "typed constant", (k, altered[:last+1], trivial), OK
        yield "proof catches constant", (k, altered[:last+2], trivial), NO


def report_cases(e):
    from check_reports import ROWS

    basis, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
    declarations, = basis[1]
    reviewed, = e.eval("(report:prepare &m &paper &basis)").to_python()
    tag, edition, claim = reviewed
    if tag != S("Reviewed") or edition != e.eval("&edition").to_python()[0]:
        raise AssertionError(tag)
    for names in ("diagnose (bright dark ReadingBit unlisted)", "direction (Left Right)", "lists (cons nil)",
                  "policy (veto Vote)", "readiness (preferReady)",
                  "report (conclusion Finding Model sampled selected)"):
        e.eval(f"(import! &self {names})")
    model = quote(e, "(Ref Model)")
    rows = (S("lists::nil"), model)
    for row in reversed(ROWS):
        oracle = quote(e, "(fn n unlisted)")
        for bit in reversed(row):
            oracle = S("Ref"), S("diagnose::pushBit"), LIGHT[bit], oracle
        rows = S("lists::cons"), model, oracle, rows
    program, = e.eval("&source").to_python()
    strategy = quote(e, "(Ref preferReady Nat (fn i (ReadingBit i)) Nat)")
    trace = quote(e, "(sampled zero (dark zero) (selected Left "
                     "(sampled (succ zero) (bright (succ zero)) (conclusion (succ zero)))))")
    two = quote(e, "(succ (succ zero))")
    gates = quote(e, "(cons (Pi s Finding Vote) (Ref measured) "
                     "(cons (Pi s Finding Vote) (Ref editorial) (nil (Pi s Finding Vote))))")
    goal = S("Ref"), S("report::Publishable"), rows, program, two, strategy, trace, two[1], gates
    if claim[2] != goal:
        raise AssertionError("not the intended publication question")
    k = S("Kernel")
    yield "live finding", (k, declarations, claim), OK
    # Change proof and goal together wherever a changed reading or choice
    # occurs. Merely checking that both name the same trace is insufficient.
    for field, altered in [
        (trace, rewrite(trace, S("direction::Left"), S("direction::Right"))),
        (trace, rewrite(trace, S("diagnose::bright"), S("diagnose::dark"))),
        (strategy, quote(e, "(fn l (fn r Right))")),
        (gates, rewrite(gates, (S("Ref"), S("editorial")), quote(e, "(fn s veto)"))),
    ]:
        yield "edited finding", (k, declarations, rewrite(claim, field, altered)), NO
    for at, x in [(4, two[1]), (7, S("zero")), (7, two)]:
        other = *goal[:at], x, *goal[at+1:]
        yield ("wrong bound or row", at), (k, declarations, (*claim[:2], other)), NO


def checked_release(e, reader):
    from check_reports import opening

    e.run(opening())
    cases = list(report_cases(e))
    verdicts = check(reader, e, cases)
    paper = cases[0][1]
    raw = json.dumps(_wire(paper), ensure_ascii=True, separators=(",", ":"))
    digest = hashlib.sha256(raw.encode("ascii")).hexdigest()
    evaluate = '(report:referee host:relay-kernel "kernel" &judge-key &ref &m &paper &basis)'
    if e.eval(evaluate.replace('"kernel"', '"other"')).to_python() != [(S("NoVote"), S("WrongAuthority"))]:
        raise AssertionError("incorrect comparison authority")
    if e.eval("(propose &issue)").to_python() != [S("no-match")]:
        raise AssertionError("missing referee")
    calls = reader.invocations
    expected = S("ComparedReport"), reader.authority, digest, (
        S("Committed"), ((S("Agree"), S("Referee")),))
    if e.eval(evaluate).to_python() != [expected] or reader.invocations != calls+1:
        raise AssertionError("expected one independent review of the submitted judgement")
    e.eval("(bind! &selected (propose &issue))")
    body, = e.eval("(let $x &edition (source:write atoms (quote (Source (Record $x)))))").to_python()
    ref = hashlib.sha256(body.encode()).hexdigest()
    notice = S("Published"), ref, quote(e, "(succ zero)")
    action = "(commit &issue &selected)"
    if e.eval(action).to_python() != [(S("Committed"), (notice,))]:
        raise AssertionError("committed notice does not identify this edition")
    if e.eval(action).to_python() != [S("spent")]:
        raise AssertionError("publication ticket could be reused")
    reader.withdraw()
    if e.eval(evaluate).to_python() != [(S("NoVote"), S("Unavailable"))]:
        raise AssertionError("independent referee reused a withdrawn service")
    return verdicts


def study_revision_cases():
    from check_study_revision import FIRST, CHANGED, START
    from check_adaptive import nat

    with Engine(language="relay") as e:
        e.load(EXAMPLE.parent / "revise_study.metta")
        for names in ("diagnose (dim lit pushBit ReadingBit testBit unlisted)", "effects (Choose Return)",
                      "lists (cons List nil)", "repair (cell)", "report (Certification Model)"):
            e.eval(f"(import! &self {names})")
        old, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
        current, = e.eval("(module:query &live (quote (type:declarations)))").to_python()
        ds, = old[1]
        installed, = current[1]
        _, mask, law = e.eval("&law").to_python()[0]

        def catalog(rows):
            xs = "(nil (Ref Model))"
            for i, row in reversed(list(enumerate(rows))):
                w = "(fn x unlisted)"
                for j, b in reversed(list(enumerate(row))):
                    item = (f"(Ref cell fill {nat(i)} {nat(j)})" if b == "*" else
                            "lit" if b == "1" else "dim")
                    w = f"(Ref pushBit {item} {w})"
                xs = f"(cons (Ref Model) {w} {xs})"
            return xs

        sig = "Nat (fn i (ReadingBit i)) Nat"

        def program(tree):
            if isinstance(tree, int):
                return f"(Return {sig} {nat(tree)})"
            if len(tree) == 2:
                return f"(Choose {sig} {program(tree[0])} {program(tree[1])})"
            return f"(Ref testBit {nat(tree[0])} {program(tree[1])} {program(tree[2])})"

        k = S("Kernel")
        def law_for(rows):
            return quote(e, f"(Pi fill (List (Ref Model)) (Certification {catalog(rows)} "
                            f"{program(START)} (succ (succ zero))))")
        pattern = ("00*1", "01*0", "1*0*", "1*1*")
        if law[2] != law_for(pattern):
            raise AssertionError(mask)
        yield "open claim", (k, ds, law), OK
        # The fourth instrument is not observed in the actual run but
        # is essential to one of the alternatives.
        expanded = law_for(("00**", *pattern[1:]))
        open_body = rewrite(law[1], law[2][2][1], expanded[2][1])
        yield "wrong free cell", (k, ds, (S("Has"), open_body, expanded)), NO
        for binding, rows, tree, tag in [
                ("&kept", ("0011", "0110", "1101", "1111"), START, "Specialized"),
                ("&trimmed", CHANGED, FIRST, "Projected")]:
            (_, kind, _, actual, (_, proof)), = e.eval(binding).to_python()
            if kind != S(tag) or actual != quote(e, program(tree)):
                raise AssertionError(kind)
            goal = quote(e, f"(Certification {catalog(rows)} {program(tree)} (succ (succ zero)))")
            yield binding, (k, installed, (S("Has"), proof, goal)), OK
            yield binding + " too short", (k, installed, (S("Has"), proof,
                    (*goal[:-1], quote(e, "(succ zero)")))), NO
        ix = S("idx"), 0
        left = S("Fst"), (S("Fst"), ix)
        for what, alt, outcome in [
                ("other proof of the same claim", (S("Snd"), left[1]), OK),
                ("pair instead of its first proof", left[1], NO)]:
            changed = rewrite(proof, left, alt)
            if changed == proof:
                raise AssertionError("projection untouched")
            native, = e.eval((S("type:check"), changed, goal)).to_python()
            if native[0] != S("Checked" if outcome == OK else "Rejected"):
                raise AssertionError((what, native[0]))
            if outcome == OK:
                same, = e.eval((S("type:equal"), goal, proof, changed)).to_python()
                if same[:2] != (S("Rejected"), S("not-convertible")):
                    raise AssertionError("equal claims do not force definitionally equal proofs")
                equal = (S("Id"), goal, proof, changed)
                yield "not by reflexivity", (k, installed, (S("Has"), (S("Refl"), proof), equal)), NO
            yield what, (k, installed, (S("Has"), changed, goal)), outcome


def revision_cases():
    # The queries are specified independently of the generated case laws.
    # A reusable method is not a reusable answer about the fallback.
    with Engine(language="relay") as e:
        e.load(EXAMPLE.parent / "rebuild.metta")
        for version, module, low, unknown in [
            ("original", "(build:module &first)", "wait", "wait"),
            ("new fallback", "(build:module &later)", "wait", "review"),
            ("new clause", "(build:module &last)", "review", "review"),
            ("restored", "&restored", "wait", "review"),
        ]:
            result, = e.eval(f"(module:query {module} (quote (type:declarations)))").to_python()
            ds, = result[1]
            for reading, expected in [("low", low), ("unknown", unknown)]:
                for answer in ["wait", "review"]:
                    subject = f"(Ref rec.advise {reading})"
                    claim = quote(e, f"(Has (Refl {answer}) (Id Response {subject} {answer}))")
                    yield (version, reading, answer), (S("Kernel"), ds, claim), (
                        OK if expected == answer else NO)


def returned_cases(e, reader):
    # Read the installed module in the same engine as the ordinary
    # program. An ambient declaration with this spelling must not be used.
    e.run("(: rec.times (Definition Nat zero))")
    received = e.load(EXAMPLE.parent / "returned_evidence.metta").to_python()[-1]
    result, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
    declarations, = result[1]
    questions, = e.eval("&claims").to_python()
    k = S("Kernel")
    article = k, declarations, *questions
    line = json.dumps(_wire(article), ensure_ascii=True, separators=(",", ":"))
    digest = hashlib.sha256(line.encode("ascii")).hexdigest()
    if received != (S("Audited"), reader.authority, ((S("Receipt"), digest, S(OK)),)):
        raise AssertionError(received)

    # Replacing a proof by a number cannot change the multiplication
    # formula. It does invalidate this dependent interpretation.
    agreement, = [r for r in declarations[1:] if r[1] == S("rec.agree")]
    damaged = (*agreement[:2], (*agreement[2][:2], S("zero")))
    broken = replace_row(declarations, "rec.agree", damaged)
    yield "actual returned evidence", article, OK
    yield "not a proof", (k, broken, *questions), NO
    graph, path, value = questions
    wrong = rewrite(graph[2], S("rec.times"), S("rec.plus"))
    yield "different graph", (k, declarations, (*graph[:2], wrong)), NO
    yield "witness as pair", (k, declarations, (S("Has"), path[1], value[2])), NO
    yield "unchanged", article, OK

    # A substituted argument must still meet the written type, even
    # when erasing the annotation would yield the expected answer.
    for title, claim, answer in [
        ("type under binder", "(Has (fn x Nat (Ann (Id Nat x x) (Refl x))) "
                              "(Pi x Nat (Id Nat x x)))", OK),
        ("untyped lambda", "(Has (Ann (Pi x Nat Nat) (fn x x)) (Pi x Nat Nat))", OK),
        ("bad endpoint", "(Has (Ann (Id Nat zero (succ zero)) (Refl zero)) "
                         "(Id Nat zero zero))", NO),
        ("not a type", "(Has (Ann zero zero) Nat)", NO),
        ("wrong annotation", "(Has (Ann (Pi x Nat Nat) zero) Nat)", NO),
        ("missing term", "(Has (Ann Nat) Nat)", OUT),
    ]:
        yield title, (k, declarations, quote(e, claim)), answer


def literal_cases():
    with Engine(language="relay") as e:
        declarations, = e.eval("(type:declarations)").to_python()
        k = S("Kernel")
        for term, want in [("(Has True Bool)", OK), ("(Has False Bool)", OK),
                           ("(Has (Refl False) (Id Bool False True))", NO),
                           ("(Has (Refl True) (Id Bool True True))", OK),
                           ("(Has True Nat)", NO), ("(Has (Sort False) (Sort 1))", OUT)]:
            yield term, (k, declarations, quote(e, term)), want
        for atom, want in [(1, OUT), (S("True"), NO), (0, OUT), (S("False"), NO)]:
            yield str(atom), (k, declarations, (S("Has"), atom, S("Bool"))), want


def boolean_branch(bit):
    # Python equates True with 1 and False with 0. Sharing such a row
    # would change a declaration even in an unrelated question.
    with Engine(language="relay") as e:
        ds, = e.eval("(type:declarations)").to_python()
        simple = quote(e, "(Has zero Nat)")
        for value, verdict in [(bit, OK), (int(bit), OUT)]:
            row = (S(":"), S("constant"), (S("Definition"), S("Bool"), value))
            yield str(value), (S("Kernel"), (*ds, row), simple), verdict


def set_readings():
    """The target questions do not come from the translating program."""
    with Engine(language="relay") as e:
        e.load(ROOT / "tests/relay/reading_cases.metta")
        declarations, = e.eval("(type:declarations)").to_python()
        goals, = e.eval("(reading:goals)").to_python()
        enclosure = """(Pi S (Sort 1) (Pi In (Pi x S (Pi y S (Sort 0)))
          (Pi U (Pi x S S) (Pi Closed (Pi x S (Sort 0)) (Pi op (Pi x S S)
          (Pi member (Pi x S (App (App In x) (App U x)))
          (Pi closed (Pi x S (App Closed (App U x)))
          (Pi step (Pi u S (Pi h (App Closed u) (Pi y S (Pi e (App (App In y) u)
               (App (App In (App op y)) u)))))
          (Pi n S (App (App In (App op n)) (App U n)))))))))))"""
        mixed = """(Pi S (Sort 1) (Pi In (Pi x S (Pi y S (Sort 0))) (Pi U (Pi x S S)
          (Pi x S (Pi h (App (App In x) (App U x))
            (Pi y S (Pi k (App (App In y) x) (App (App In x) (App U x)))))))))"""
        no_self = """(Pi S (Sort 1) (Pi In (Pi x S (Pi y S (Sort 0)))
          (Pi induction (Pi P (Pi x S (Sort 0))
            (Pi step (Pi x S (Pi ih (Pi y S (Pi e (App (App In y) x) (App P y)))
                             (App P x)))
                   (Pi z S (App P z))))
              (Pi n S (Pi evidence (App (App In n) n) (Id Bool True False))))))"""
        for (tag, body, goal), spec, name in zip(
                goals, (enclosure, no_self, mixed, enclosure),
                ("power", "induction", "mixed", "union"), strict=True):
            expected = quote(e, spec)
            if tag != S("checks") or goal != expected:
                raise AssertionError((name, goal, expected))
            other = mixed if spec == enclosure else enclosure
            for typ, status in [(expected, OK), (quote(e, other), NO)]:
                yield name, (S("Kernel"), declarations, (S("Has"), body, typ)), status
        changed = enclosure.replace("(App Closed (App U x))", "(App Closed x)")
        yield "changed-law", (S("Kernel"), declarations,
                              (S("Has"), goals[0][1], quote(e, changed))), NO


def notebook_claims():
    """One signature, one article. Change one premise or answer at a time."""
    specs = [
        "(Has (Ref append-nil) (Pi A (Sort 0) (Pi xs (List A) "
        "(Id (List A) (Ref append A xs (nil A)) xs))))",
        "(Has (Ref depth-agrees) (Pi n Nat (Id Nat (Ref floor-log n) (Fst (Ref depth-of n)))))",
        "(Has (Ref log-explained) (Pi n Nat (Depth n (Ref floor-log n))))",
        "(Has (Ref depth-unique) (Pi n Nat (Pi i Nat (Pi j Nat (Pi p (Depth n i) "
        "(Pi q (Depth n j) (Id Nat i j)))))))",
        "(Has (Ref finish-log) (Pi n Nat (Pi rest Nat (Pi t Nat (Pi h (Halvings n rest t) "
        "(Pi d Nat (Pi proof (Depth rest d) (Depth n (Ref reserve t d)))))))))",
        "(Has (Ref position-of) (Pi A (Sort 0) (Pi x A (Pi xs (List A) "
        "(Pi p (Occurs A x xs) Nat)))))",
        "(Has (Ref stream-project) (Pi A (Sort 0) (Pi s (Stream A) (Pi i Nat A))))",
        "(Has (Ref reversals-agree) (Pi A (Sort 0) (Pi xs (List A) "
        "(Id (List A) (Ref onto A xs (nil A)) (Ref plain A xs)))))",
    ]
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/trinity_readings.metta")
        for names in ("course (reserve)", "depth (Depth depth-agrees depth-of depth-unique finish-log Halvings)",
                      "occurs (Occurs position-of)", "stream (Stream stream-project)"):
            e.eval(f"(import! &self {names})")
        ds, = e.eval("(type:declarations)").to_python()
        old, = e.eval("(hop:claim &before &saved)").to_python()
        new, = e.eval("(hop:claim &after &saved)").to_python()
        valid, = e.eval("(let (Rebuilt $k $p) (hop:rebuild &before &after &saved) "
                        "(hop:claim &after $p))").to_python()
        (_, n, k, proof), = e.eval("(depth:resume &prefix 4)").to_python()
        fact = S("Has"), proof, (S("depth::Depth"), n, k)
        if (n, k) != tuple(quote(e, "(succ " * v + "zero" + ")" * v) for v in (65, 6)):
            raise AssertionError((n, k))
        (_, theorem, goal), = e.eval(
            "(reading:question (reading:present (hotg:power-claim) 5000))").to_python()
        packet = S("Kernel"), ds, *(quote(e, s) for s in specs), old, valid, fact, (S("Has"), theorem, goal)
        yield "joint", packet, OK
        yield "old path in new table", (*packet, new), NO
        yield "false depth", (*packet, (S("Has"), proof, (S("depth::Depth"), n, (S("succ"), k)))), NO
        alternate = quote(e, "(: floor-log (Definition (Pi n Nat Nat) (fn n zero)))")
        yield "changed executable", (packet[0], replace_row(ds, "depth::floor-log", alternate), *packet[2:]), NO


def session_claims():
    """Review the full table, or exactly the table of retained witnesses."""
    for name, request in [("second_opinion", "(local-session)"),
                          ("checked_measurement", "(experiment (quote (Ref possible)))")]:
        for mode in ("session", "frontier"):
            yield from plan_claims(name, request, mode)


def plan_claims(name, request, mode):
    with Engine(language="relay") as e:
        if mode == "frontier":
            e.import_("frontier")
        e.load(ROOT / f"examples/relay/{name}.metta")
        ds, = e.eval("(type:declarations)").to_python()
        for client in (request, f"(session:with-reasons {request})"):
            (status, rows, claim), = e.eval(f"({mode}:plan {client})").to_python()
            if status != S("Plan"):
                raise AssertionError((name, status))
            packet = S("Kernel"), ds, claim
            label = f"{name}/{mode}"
            yield label, packet, OK
            # Shorten the path transcript and change both the equality
            # witness and the stated table. The rows still have the
            # right types, but this program did not produce them.
            has, (pair, all_safe, (refl, actual)), law = claim
            if not actual == law[-1] == rows:
                raise AssertionError(("row agreement", actual, law[-1], rows))
            cons, ty, (entry, steps, result), later = rows
            if steps[0] != S("lists::cons"):
                raise AssertionError(("expected nonempty steps", steps[0]))
            changed = cons, ty, (entry, steps[-1], result), later
            other = has, (pair, all_safe, (refl, changed)), (*law[:-1], changed)
            yield label + ": lost reply", (S("Kernel"), ds, other), NO
            yield label + ": omit alternative", (S("Kernel"), ds,
                  (has, (pair, all_safe, (refl, later)), (*law[:-1], later))), NO


def check_trail(name, ds, status, row, claim):
    if status != S("SelectedPath"):
        raise AssertionError((name, status))
    yield name, (S("Kernel"), ds, claim), OK
    has, (pair, all_safe, (_, (refl, got), reason)), law = claim
    if not got == row == law[-1]:
        raise AssertionError(("law agreement", got, row, law[-1]))
    changed = pair, row[1][-1], row[2]
    fake = has, (pair, all_safe, (pair, (refl, changed), reason)), (*law[:-1], changed)
    yield name + ": missing question", (S("Kernel"), ds, fake), NO


def trail_claims():
    """The selected row, the evidence for its result, and the impossibility control."""
    for name, request, choices in [
            ("second_opinion", "(local-session)", "((At 1) (At 0))"),
            ("checked_measurement", "(experiment (quote (Ref possible)))", "((At 0) (At 0))")]:
        with Engine(language="relay") as e:
            e.eval("(import! &self trail)")
            e.eval("(import-as! &self mathematics math)")
            e.load(ROOT / f"examples/relay/{name}.metta")
            ds, = e.eval("(type:declarations)").to_python()
            for value in (request, f"(session:with-reasons {request})"):
                (status, row, claim), = e.eval(f"""(let* (($s {value})
                     ($c (trail:start (math:freeze) $s))
                     ((Complete $path $events $v) (trail:finish (trail:resume $c (quote {choices})))))
                     (trail:plan $s $path))""").to_python()
                yield from check_trail(name, ds, status, row, claim)
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/open_measurement.metta")
        e.import_("session")
        ds, = e.eval("(type:declarations)").to_python()
        for request in ("(survey)", "(session:with-reasons (survey))"):
            record, = e.eval(f"""(let (Complete $path $qs $r)
                  (trail:finish (trail:replay &m (survey) &old-trail))
                  (trail:plan {request} $path))""").to_python()
            yield from check_trail("open measurement", ds, *record)
        record, = e.eval("""(let (Stopped $why $cut $remainder) &shifted
             (let (Complete $p $es $a) (trail:finish (trail:advance $cut (observed-depth 7)))
               (trail:plan (survey-with look) $p)))""").to_python()
        yield from check_trail("revised question", ds, *record)
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/reply_revision.metta")
        ds, = e.eval("(type:declarations)").to_python()
        for cursor, session in (("&repaired", "&extra"), ("&moved", "&swapped")):
            record, = e.eval(f"""(let (Complete $p $qs $x)
                  (trail:finish (trail:advance {cursor} (At 0)))
                  (trail:plan {session} $p))""").to_python()
            yield from check_trail("repaired position", ds, *record)
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/ranked_replies.metta")
        ds, = e.eval("(type:declarations)").to_python()
        (_, _, claim), = e.eval("&comparison").to_python()
        wrong, = e.eval("""(let (Used $q $v $path) &event
           (rank:claim Nat (quote (Ref compare-nat)) $v &xs $path &ys
                 (hop:path Nat zero &ys 0) zero))""").to_python()
        yield "second occurrence", (S("Kernel"), ds, claim), OK
        yield "different rank", (S("Kernel"), ds, wrong), NO
        record, = e.eval("""(let (Complete $p $es $a) (trail:finish &moved)
             (trail:plan &new $p))""").to_python()
        yield from check_trail("ranked repair", ds, *record)
    with Engine(language="relay") as e:
        e.load(ROOT / "examples/relay/two_grounds.metta")
        ds, = e.eval("(type:declarations)").to_python()
        law = "(Has (Ref information-lost) (Pi h (Ref grounds) (Pi keeps (Ref preserves-all h) Void)))"
        kept = "(Has (Refl zero) (Id Nat zero (Ref assigned-index (Ref collapsed) (Ref second-pass))))"
        lost = "(Has (Refl zero) (Id Nat zero (Ref original-index (Ref second-pass))))"
        both = S("Kernel"), ds, quote(e, law), quote(e, kept)
        yield "cannot reconstruct", both, OK
        yield "same original position", (*both, quote(e, lost)), NO


def count_laws():
    """The ordinary executable, not an independently written target proof."""
    with Engine(language="relay") as e:
        e.eval("(import! &self count-law (drop-last repeat-count repeat-law))")
        e.import_("theory")
        declarations, = e.eval("(type:declarations)").to_python()
        for name, verdict, article in [("repeat-count", OK, "Checked"), ("drop-last", NO, "NotDerived")]:
            request = f"(repeat-law ({name}))"
            (tag, body, goal), = e.eval(request).to_python()
            observed, = e.eval(f"(theory:check Dependent {request} 60000)").to_python()
            if tag != S("checks") or observed != (S(article), S("Dependent")):
                raise AssertionError((name, observed))
            yield name, (S("Kernel"), declarations, (S("Has"), body, goal)), verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_kernel.lean"]
    with Engine(language="relay") as e:
        reader = KernelReview(e, command, "kernel", cwd=args.lean_project, timeout=180)
        print("PASS reviewed publication:", dict(checked_release(e, reader)))
    programs = [(i, request, OK) for i, request in enumerate(tables())]
    cases = list(controls())
    bad, = [a for name, a, _ in cases if name == "escaped"]
    with Engine(language="relay") as e:
        reader = KernelReview(e, command, "kernel", cwd=args.lean_project, timeout=180)
        returned = list(returned_cases(e, reader))
        print("PASS returned evidence:", dict(check(reader, e, returned)))
        print("PASS indexed equations:", dict(check(reader, e, list(indexed_cases()))))
        print("PASS recursive copy:", dict(check(reader, e, list(count_laws()))))
        print("PASS set readings:", dict(check(reader, e, list(set_readings()))))
        print("PASS joint notebook:", dict(check(reader, e, list(notebook_claims()))))
        print("PASS typed sessions:", dict(check(reader, e, list(session_claims()))))
        print("PASS typed trails:", dict(check(reader, e, list(trail_claims()))))
        print("PASS ground literals:", dict(check(reader, e, list(literal_cases()))))
        for bit in (True, False):
            branches = list(boolean_branch(bit))
            check(reader, e, branches)
            check(reader, e, branches[::-1])
        print("PASS revised equations:", dict(check(reader, e, list(revision_cases()))))
        print("PASS inspection witnesses:", dict(check(reader, e, list(inspection_cases()))))
        print("PASS consultation:", dict(check(reader, e, list(consultation_cases()))))
        print("PASS diagnosis:", dict(check(reader, e, list(diagnosis_cases()))))
        print("PASS study revisions:", dict(check(reader, e, list(study_revision_cases()))))
        reader.withdraw()
        if e.eval('(kernel:review-in host:relay-kernel "kernel" &m &claims)').to_python() != [S("Unavailable")]:
            raise AssertionError("withdrawn module review")
    with Engine(language="relay") as e:
        reader = KernelReview(e, command, "kernel", cwd=args.lean_project, timeout=180)
        rejected, = reader.verify(e, [bad]).to_python()
        if rejected[-1] != S("IllScopedTerm") or reader.invocations != 0:
            raise AssertionError("free index reached a host call")
        # Also exercise the actual receiver with the malformed wire value.
        if reader._check((bad,))[2][0][-1] != S(OUT):
            raise AssertionError("receiver accepted an out-of-scope term")
        print("PASS independent generated answers:", dict(check(reader, e, programs)))
        print("PASS mixed branches:", dict(check(reader, e, list(branch_controls(programs)))))
        ordinary = [c for c in cases if c[0] != "escaped"]
        print("PASS kernel controls:", dict(check(reader, e, ordinary)))
        print("PASS method witnesses:", dict(check(reader, e, list(method_witnesses()))))
        outcomes = e.load(EXAMPLE).to_python()
        if outcomes[-2:] != [
            (S("Reviewed"), (S("AllLocal"), S("plan")), S(OK)),
            (S("Reviewed"), (S("Refutation"), S("ask-twice")), S(OK)),
        ]:
            raise AssertionError(outcomes[-2:])
        reader.withdraw()
        if e.eval("(submit-plan plan)").to_python() != [S("Unavailable")]:
            raise AssertionError("withdrawn comparison service")


if __name__ == "__main__":
    main()
