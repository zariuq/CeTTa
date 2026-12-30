#!/usr/bin/env python3
"""The same diagrams and questions through file syntax and the diagram API."""

import argparse
import json
from pathlib import Path
import subprocess

from check_contextual_gslt import refuses_calls


ROOT = Path(__file__).resolve().parents[2]
VISITS = "examples/TwoVisits.module"
INDEXED = "examples/IndexedVisits.module"
LINKED = "examples/LinkedVisits.module"
ROWS = "examples/PermissionRows.module"
SHORTEN = "examples/StepOrPath.module"
SPARSE = "tests/tcalc/sparse_offers.module"
COMPOSED = "examples/ComposedVisits.module"
FRAMES = "tests/tcalc/observation_frames.module"
CONDITIONS = "tests/tcalc/family_conditions.module"
KEPT = "tests/tcalc/kept_laws.module"
IMPORT = '!(import! &self "lib/tcalc_gslt_family.metta")'


def firings(*sites):
    events = []
    for site in sites:
        index, label = site if isinstance(site, tuple) else (0, site)
        events.append(f'({index} {json.dumps(label)})')
    return " ".join(events)


def recorded(*sites):
    """Include entry and acceptance, even for the path with no moves."""
    path = (*sites, "stage.enter") if sites else ()
    return f'(recorded (steps {firings("stage.enter", *path, "stage.accept")}))'


IDENTITY = f'(Ok (prove "Nat" ("Zero") ~>* ("Zero") {recorded()}))'


def guest_judgments(binary, work):
    """Judgments keep their own meaning even when a host call has the same spelling."""
    source = work / "judgment-names.module"
    original = (ROOT / INDEXED).read_text()
    source.write_text(original.replace("nat(", "eval(").replace("ok(", "capture(")
                      .replace('"nat"', '"eval"').replace('"ok"', '"capture"'))
    query = (f'(gslt:run-family {json.dumps(str(source))} "Pair" "open" '
             'LNil (rounds 0 0 12000))')
    # A host definition has no right to supply a proof. Keep its effects
    # observable even if the answer later gets discarded.
    lines = [IMPORT, '(= (hostCall $x $y) (println! "host equation ran"))',
             '!(gslt:claim-application "hostCall" (("A") ("B")))', '!' + query]
    names = ("Empty", "Error", "union", "eval", "capture", "hostCall", "finish")
    for name in names:
        program = f'(mode {name} (in $x $y) (out))\n(infer Once --- ({name} ("A") ("B")))\n'
        lines.append(
            f'!(let $q (gslt:claim-application "{name}" (("A") ("B"))) '
            f'(let $p {json.dumps(program)} '
            '(let $events (gslt:run-stage-goal $p (derive $q) "budget=12000") '
            '(let (some $proof) (gslt:find-derivation $events) '
            '(let (Ok $answer) (gslt:replay-claim $p $q $proof "budget=12000") '
            '(confirmed (gslt:claim-name $answer) (cdr-atom $answer)))))))')
    text = "\n".join(lines) + "\n"
    (work / "judgment-names.metta").write_text(text)
    expected = ['("hostCall" ("A") ("B"))',
                '(Ok (sequent (context (binding @4 "Nat")) '
                '(assumptions ("eval" @4)) ("capture" @4)))']
    expected.extend(f'(confirmed "{name}" ((arguments ("A") ("B")) arguments))' for name in names)
    for dialect in ("he", "petta"):
        proc = subprocess.run([binary, "--lang", dialect, "-e", text], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"judgment-names-{dialect}.out").write_text(proc.stdout)
        actual = proc.stdout.splitlines()
        want = ["[()]"] + [f"[{row}]" for row in expected] if dialect == "he" else ["true", *expected]
        assert actual == want, (dialect, actual, proc.stderr)


def both_dialects(binary, work, label, file, family, names, budget=10000):
    forms = [f'!(gslt:run-family "{file}" "{family}" "{name}" LNil (rounds 0 0 {budget}))'
             for name in names]
    source = "\n".join([IMPORT, *forms, ""])
    (work / f"{label}.metta").write_text(source)
    results = []
    for dialect in ("petta", "he"):
        proc = subprocess.run([binary, "--lang", dialect, "-e", source], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"{label}-{dialect}.out").write_text(proc.stdout)
        first, *rows = proc.stdout.splitlines()
        assert len(rows) == len(names), (dialect, rows, proc.stderr)
        if dialect == "he":
            assert first == "[()]" and all(r.startswith("[") and r.endswith("]") for r in rows), rows
            rows = [r[1:-1] for r in rows]
        else:
            assert first == "true", first
        results.append(rows)
    assert results[0] == results[1], results
    return results[0]


def equivalent_routes(binary, work):
    """Equations identify path endpoints but do not grant an arbitrary judgment."""
    names = ("path", "meeting", "joined", "first", "second", "both", "mixed", "unused")
    rows = both_dialects(binary, work, "equivalent-routes", "tests/tcalc/equivalent_routes.module",
                         "Routes", names, 18000)
    path, meeting, joined, first, second, both, mixed, unused = rows
    step = recorded("stage.move", (1, "Begin"))
    assert path == meeting == f'(Ok (prove "Term" ("Go") ~>* ("A") {step}))', rows
    change = recorded((2, "stage.exchange"), "reading.equality.forward.0.Same")
    conversion = f'(prove "Term" ("A") ~>* ("B") {change})'
    assert joined == f"(Ok (together {path[4:-1]} {conversion}))", joined
    assert first == '(Ok (marked (arguments ("A")) (context)))', first
    assert second == both == mixed == unused == "(not-yet 1)", rows


def argument_positions(binary, work):
    """The permitted step must follow its argument through the permutation."""
    moved, stayed = both_dialects(binary, work, "argument-positions",
                                  "tests/tcalc/argument_positions.module", "Turn",
                                  ("moved", "stayed"), 12000)
    step = recorded("stage.move", "Second", "Go")
    assert moved == f'(Ok (prove "Term" ("Flip" ("B") ("A")) ~>* ("Flip" ("B") ("B")) {step}))', moved
    assert stayed == "(not-yet 1)", stayed


def kept_laws(binary, work):
    """An arrow keeps the laws of collections, and the values its source tells apart."""
    carried = ("Gained", "Apart", "OneSided")
    lost = ("Splicing", "Unit", "Constant", "Merged", "Joined", "Dropped")
    # The first five have a proof of the same question before the map.
    cases = [*((name, "source") for name in lost[:5]), ("Merged", "others"),
             *((name, "along") for name in carried + lost)]
    answers = {}
    for dialect, chosen in (("petta", cases), ("he", [(name, "along") for name in ("Splicing", "Merged", "Apart")])):
        text = "\n".join([IMPORT, *(f'!(gslt:run-family "{KEPT}" "{family}" "{name}" LNil (rounds 0 0 60000))'
                                    for family, name in chosen), ""])
        (work / f"kept-laws-{dialect}.metta").write_text(text)
        proc = subprocess.run([binary, "--lang", dialect, "-e", text], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"kept-laws-{dialect}.out").write_text(proc.stdout)
        _, *rows = proc.stdout.splitlines()
        if dialect == "he":
            rows = [row[1:-1] for row in rows]
        for case, row in zip(chosen, rows, strict=True):
            assert answers.setdefault(case, row) == row, (dialect, case, row)
    for (family, name), row in answers.items():
        found = name == "source" or family in carried
        assert row.startswith("(Ok ") if found else row == "(not-yet 1)", (family, name, row)


def observation_frames(binary, work):
    """Opening a place for an observation cannot license a rule premise."""
    names = ("mixed", "closed", "isolated", "sameBehavior", "differentBehavior",
             "modal", "closedRegion", "openRegion")
    rows = both_dialects(binary, work, "frame-choices", FRAMES, "Test", names)
    mixed, closed, isolated, same, different, modal, region, short = rows
    step = recorded("stage.once", "Start")
    inside = recorded("stage.once", "compatible.enter", (1, 'compatible.in."Watch".0'),
                      "compatible.root", "Start")
    path = recorded("stage.move", "Start")
    assert mixed == ('(Ok (together (canStep (arguments ("Off") ("On")) (context)) '
                     f'(observed declared step "T" ("Off") ("On") {step}) '
                     f'(observed compatible step "T" ("Watch" ("Off")) ("Watch" ("On")) {inside}) '
                     f'(prove "T" ("Off") ~>* ("On") {path})))'), mixed
    assert same.startswith('(Ok (observed declared behavior "T" '), same
    assert modal.startswith("(Ok (modal yes (question compatible ") and inside in modal, modal
    assert region.startswith("(Ok (closed-region compatible ") and region.count("(at-image ") == 2, region
    assert closed == isolated == different == short == "(not-yet 1)", rows


def unreadable_files(binary, work):
    """A file that cannot be read gives a refusal, also where the reader answers with an Error."""
    encoded = work / "latin.module"
    encoded.write_bytes("Module { theory Größe }".encode("latin-1"))
    # Opening a directory can fail on the size check or on the read.
    files = {work: ("cannot read", "cannot size"), encoded: ("invalid UTF-8",)}
    forms = [form for path in map(json.dumps, map(str, files)) for form in (
        f'!(gslt:compile-transform {path} "" LNil)',
        f'!(gslt:compile-transform-route {path} "A" "B" LNil)',
        f'!(gslt:run-family {path} "Family" "question" LNil (rounds 0 0 100))')]
    reasons = ("the module does not parse", "a module that does not parse", "expected one module reading")
    text = "\n".join([IMPORT, *forms, ""])
    (work / "unreadable-files.metta").write_text(text)
    for dialect in ("petta", "he"):
        proc = subprocess.run([binary, "--lang", dialect, "-e", text], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"unreadable-files-{dialect}.out").write_text(proc.stdout)
        _, *rows = proc.stdout.splitlines()
        wanted = [(reason, cause) for cause in files.values() for reason in reasons]
        for (reason, cause), row in zip(wanted, rows, strict=True):
            assert row.lstrip("[").startswith(f'(gslt:invalid "{reason}" ') and any(msg in row for msg in cause), (dialect, row)


def run(binary, work):
    guest_judgments(binary, work)
    unreadable_files(binary, work)
    observation_frames(binary, work)
    argument_positions(binary, work)
    equivalent_routes(binary, work)
    kept_laws(binary, work)

    def queries(label, forms, prelude=IMPORT):
        text = prelude + "\n" + "\n".join("!" + form for form in forms) + "\n"
        proc = subprocess.run([binary, "--lang", "petta", "-e", text], cwd=ROOT,
                              capture_output=True, text=True, check=True)
        (work / f"{label}.metta").write_text(text)
        (work / f"{label}.out").write_text(proc.stdout)
        lines = proc.stdout.splitlines()
        assert lines[0] == "true" and len(lines) == len(forms) + 1, (label, lines, proc.stderr)
        return lines[1:]

    def ask(path, family, name, rank=0, unit=12000):
        return (f'(gslt:run-family {json.dumps(str(path))} "{family}" "{name}" '
                f'LNil (rounds {rank} {rank} {unit}))')

    def submit(label, request, record, part):
        library = json.dumps(str(ROOT / "lib/tcalc_gslt_family.metta"))
        refuses_calls(binary, work / f"{label}-call.metta", f"!(import! &self {library})", request, record, part)

    program = json.dumps('(mode reaches (in $x $y) (out))\n(infer Once --- (reaches ("A") ("B")))\n')
    claim = '(gslt:claim-application "reaches" (("A") ("B")))'
    [proof] = queries("claim-proof", [
        f'(let $events (gslt:run-stage-goal {program} (derive {claim}) "budget=12000") '
        '(let (some $proof) (gslt:find-derivation $events) $proof))'])
    submit("claim", f'(gslt:replay-claim {program} {claim} $record "budget=12000")', proof, '("A")')

    # Checking the entire map does not inherit the permission of one path.
    [unqualified] = queries("unqualified", [
        '(let (Ok (fixed $d) $_) (gslt:read-family "tests/tcalc/equivalent_routes.module" '
        '"Routes" "path") (gslt:check-transform-cone $d LNil 18000))'])
    assert unqualified.startswith('(gslt:invalid "the two routes give different syntax actions"'), unqualified

    connected, missing = queries("binding-equations", [
        ask("tests/tcalc/binding_equations.module", "Bind", name, unit=24000)
        for name in ("connected", "missing")])
    change = (2, "stage.exchange")
    bodies = recorded(change, 'reading.equality.in."Wrap".0', "reading.equality.arrow",
                      "reading.equality.forward.0.Contents", "stage.enter",
                      change, (1, "reading.equality.forward.0.Bodies"), "stage.enter",
                      change, 'reading.equality.in."Box".0', "reading.equality.arrow",
                      "reading.equality.reverse.0.Contents")
    assert connected == f'(Ok (prove "Term" ("Wrap" (x. ("A"))) ~>* ("Box" (y. ("A"))) {bodies}))', connected
    assert missing == "(not-yet 1)", missing

    too_soon, joined, refined, image, later, meeting, premise, erased, proper = queries("indexed", [
        ask(INDEXED, "Chain", "join"),
        ask(INDEXED, "Chain", "join", 1),
        ask(INDEXED, "Chain", "refine", 1),
        ask(INDEXED, "Chain", "image"),
        f'(let (Ok (generated $edges) $_) (gslt:read-family "{INDEXED}" "Chain" "join") '
        '(gslt:arrow-at $edges 1009))',
        ask(INDEXED, "Pair", "meeting", 6),
        ask(INDEXED, "Pair", "open"),
        ask(INDEXED, "Erase", "path"),
        ask(INDEXED, "Erase", "single")])
    assert too_soon == proper == "(not-yet 1)", (too_soon, proper)
    assert joined == refined == image == meeting == erased == IDENTITY
    assert "(stage-at 1009 " in later and "(stage-at 1010 " in later, later
    assert premise == '(Ok (sequent (context (binding @4 "Nat")) (assumptions ("nat" @4)) ("ok" @4)))', premise

    # No common receiver yet. At the next rank both the path and the
    # sequent have to be answered in one activation with the same slot.
    early, late = queries("joint-origins", [
        ask(INDEXED, "Chain", "togetherAtOne", rank) for rank in (0, 1)])
    assert early == "(not-yet 1)", early
    assert late == (f'(Ok (together {IDENTITY[4:-1]} '
                    '(sequent (context (binding @0 "Nat")) (assumptions ("nat" @0)) (ok @0))))'), late

    # A missing entry cannot terminate search or shift a later generator.
    # An unselected branch can refer to an otherwise unavailable sample.
    gap, joined, arrow, unused, diagnostic = queries("sparse-offers", [
        ask(SPARSE, "F", "join", 2),
        ask(SPARSE, "F", "join", 3),
        ask(SPARSE, "F", "forward", 6),
        ask(SPARSE, "F", "branch", 1),
        f'(gslt:family-sample "{SPARSE}" "F" "join" 1)'])
    assert gap == "(not-yet 3)", gap
    assert joined == arrow == unused == f'(Ok (prove "T" ("X") ~>* ("X") {recorded()}))', (
        joined, arrow, unused)
    assert '(gslt:bad "expected a variadic family record" 0)' in diagnostic, diagnostic

    # Each supplier is independently partial, including at the first
    # position. The equation at 1 still concerns arrows 0 and 1.
    first, gap, later, edge, early, law, whole = queries("first-offer", [
        ask(SPARSE, "Delayed", "static"),
        ask(SPARSE, "Delayed", "leg"),
        ask(SPARSE, "Delayed", "leg", 1),
        ask(SPARSE, "Delayed", "advance", 3),
        ask(SPARSE, "Delayed", "agree", 14),
        ask(SPARSE, "Delayed", "agree", 15),
        ask(SPARSE, "Delayed", "image", 1)])
    assert gap == "(not-yet 1)" and early == "(not-yet 15)", (gap, early)
    assert first == later == edge == law == whole == joined, (first, later, edge, law, whole)

    destinations = queries("composed", [
        ask(COMPOSED, "Compare", name, int(name == "chosen"))
        for name in ("single", "transported", "common", "more", "local", "chosen", "indirect")])
    assert destinations == [f'(Ok (prove "T" ("{x}") ~>* ("{x}") {recorded()}))'
                            for x in "YZZZZZZ"], destinations

    submitted, completed, absent, together = queries("shorten", [
        ask(SHORTEN, "Shorten", what) for what in ("submit", "run", "erased", "whole")])
    assert submitted == f'(Ok (prove "State" ("Queued") ~>* ("Queued") {recorded()}))', submitted
    action = recorded("stage.once", "Run")
    assert completed == f'(Ok (observed declared step "State" ("Queued") ("Done") {action}))', completed
    assert absent == "(not-yet 1)", absent
    path = recorded("stage.move", "Run")
    assert together == f'(Ok (prove "State" ("Queued") ~>* ("Done") {path}))', together

    source, moved, target = queries("modal", [
        ask(INDEXED, "Erase", what) for what in ("local", "changed", "negative")])
    assert source.startswith("(Ok (modal yes ") and recorded("stage.once", "Reduce") in source, source
    assert moved == "(not-yet 1)", moved
    assert target.startswith("(Ok (modal no ") and "(coverage LNil)" in target, target

    before, lost, other = queries("tables", [
        ask(ROWS, "Permissions", what) for what in ("before", "after", "alternative")])
    granted = recorded("stage.move", "Pass", "reading.supply")
    assert before == f'(Ok (prove "T" ("Ask" ("A")) ~>* ("A") {granted}))', before
    assert lost == "(not-yet 1)", lost
    assert other == f'(Ok (prove "T" ("Ask" ("B")) ~>* ("B") {granted}))', other
    [receipt] = queries("table-offer", [
        f'(gslt:search-family "{ROWS}" "Permissions" "before" LNil (rounds 0 0 18000))'])
    assert receipt.startswith("(found "), receipt
    submit("table", f'(gslt:check-family {json.dumps(str(ROOT / ROWS))} "Permissions" "before" $record LNil 18000)',
           receipt.replace(json.dumps(ROWS), json.dumps(str(ROOT / ROWS))), '("A")')
    valid, stale = queries("table-replay", [
        f'(gslt:check-family "{ROWS}" "Permissions" "{what}" {receipt} LNil 18000)'
        for what in ("before", "after")])
    assert valid.startswith("(Ok ") and stale.startswith("(gslt:invalid "), (valid, stale)

    def change(file, name, old, new):
        original = (ROOT / file).read_text()
        assert original.count(old) == 1, old
        path = work / (name + ".module")
        path.write_text(original.replace(old, new))
        return path

    # Reading an outer map does not force its arrows or equations to
    # occupy the same position. An actual gap cannot stand for a letter.
    missing = change(SPARSE, "missing-arrow", "word(0,2),word(2)", "word(0,1),word(1)")
    wrong_law = change(SPARSE, "missing-equation", "edits(use(1,", "edits(use(0,")
    across, triangle, no_edge, no_law = queries("independent-indices", [
        ask(SPARSE, "F", "across"), ask(SPARSE, "Delayed", "triangle"),
        ask(missing, "F", "across"), ask(wrong_law, "Delayed", "triangle")])
    assert across == triangle == joined, (across, triangle)
    assert no_edge == no_law == "(not-yet 1)", (no_edge, no_law)

    # The only change is on Other, an operation absent from the question.
    # No suffix works for both occurrences of the omitted middle stage.
    incompatible = change(COMPOSED, "different-maps",
        "back = supported(support,legs(via(to(c,last)),via(to(c,last))),finished);",
        r'other = interpret(sorts(),operators(["Y","\"Z\"()"],["Other","\"Z\"()"]),judgments());'
        ' back = supported(support,legs(via(to(c,last)),via(to(c,other))),finished);')
    no, why = queries("no-continuation", [
        ask(incompatible, "Compare", "indirect"),
        f'(let (Ok (fixed $d) $_) (gslt:read-family {json.dumps(str(incompatible))} '
        '"Compare" "indirect") (gslt:check-transform-cone $d LNil 8000))'])
    assert no == "(not-yet 1)" and why.startswith("(TransportPending representative (stage-at 4 "), (no, why)

    # Resolve references and constructor names without running unselected
    # branches. An invalid sibling must outrank a hole in a later offer.
    invalid = [
        ('early-name', 'each[k] select(k,via(),missing)', 'unknown family name'),
        ('early-operation', 'iter(0,via(),^k.^acc.Empty())', 'unknown family constructor'),
        ('early-arity', 'each[k] select(k,via(),append(0))', 'expected a variadic family record and one item'),
        ('head', 'claim("ok",claim(0,[]))', 'expected a judgment name'),
        ('undefined', 'claim("ok",append(0,0))', 'expected a variadic family record'),
        ('dollar', '«$x»()', 'unknown family constructor'),
    ]
    broken = [change(SPARSE, name, 'unused = each[k] append(0,0);',
                     f'unused = {expr};') for name, expr, _ in invalid]
    sibling = change(SPARSE, "sibling", "branches([s,via()]),append(0,0)));",
                     "branches([s,via()]),branches(append(0,0),claim(0,[]))));")
    rejected = queries("sparse-invalid", [
        *(ask(file, "Delayed", "static") for file in broken), ask(sibling, "F", "join", 3)])
    reasons = [reason for _, _, reason in invalid] + ["expected a judgment name"]
    for result, reason in zip(rejected, reasons, strict=True):
        assert result.startswith(f'(gslt:invalid "{reason}"'), (reason, result)

    # Resolve relative to the containing file even when the caller uses
    # an absolute path. The provider belongs to the external stage.
    linked, ticket = queries("linked", [ask(ROOT / LINKED, "Linked", q, unit=150000)
                                         for q in ("stepHere", "ticket")])
    assert linked == f'(Ok (prove "Nat" ("Alias") ~>* ("Zero") {recorded("stage.move", "Reduce")}))', linked
    assert ticket == '(Ok (finish (arguments ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed"))) (context)))'
    no_grant = change(LINKED, "no-grant", ',"D",tickets)', ',"D")')
    # This copy lives in a separate directory, so supply its relative inputs.
    for dependency in (INDEXED, VISITS):
        dest = work / Path(dependency).name
        dest.write_text((ROOT / dependency).read_text())
    [denied] = queries("no-grant", [ask(no_grant, "Linked", "ticket", unit=150000)])
    assert denied == "(not-yet 1)", denied

    malformed = [
        ("duplicate", 'a = stage("Base");', 'a = stage("Base"); a = stage("Base");', "duplicate family binding"),
        ("missing", "generated(edges), between(p,q);", "generated(edges), between(p,r);", "unknown family name"),
        ("keyword", "ask join", "say join", "expected ask"),
        ("generator", "ask join = generated(edges)", "ask join = generated(a)", "expected a family listing"),
        ("family", "Family Erase", "Family Pair", "duplicate family"),
        ("call", "next(i)", "unknown(i)", "unknown family constructor"),
    ]
    broken = [change(INDEXED, name, old, new) for name, old, new, _ in malformed]
    results = queries("ill-formed", [ask(p, "Chain", "join", 1) for p in broken])
    for result, (name, _, _, cause) in zip(results, malformed, strict=True):
        assert result.startswith(f'(gslt:invalid "{cause}"'), (name, result)

    # A finite miss does not distinguish an invalid square from lack of a
    # proof. Check the maps themselves for a precise negative control.
    controls = [
        (VISITS, "unused", "arrow(c,to(d,interpret(sorts(),merge,judgments())))", "arrow(c,to(d,id))",
         "Visits", "after", "the two routes give different syntax actions"),
        (VISITS, "parent", "hypothesis(1)", "hypothesis(2)", "Visits", "after",
         "the target does not replay the image of the rule"),
        (INDEXED, "missing-law", "edits(use(0,word(),word()))", "edits()", "Pair", "open",
         "the equations do not establish the required route"),
        (INDEXED, "absent-arrow", "parallel(a,b,word(0),word(1))", "parallel(a,b,word(0),word(2))",
         "Pair", "open", "the route word does not compose from this stage"),
        (INDEXED, "altered-action", "arrows(e,e)",
         r'arrows(e,arrow(a,to(b,interpret(sorts(),operators(["Alias","\"Zero\"()"]),judgments()))))',
         "Pair", "open", "the two routes give different syntax actions"),
    ]
    controls.extend((KEPT, f"kept-{fam}", "Module KeptLaws", "Module KeptLaws", fam, "along", why)
                    for fam, why in (
                        ("Splicing", 'loses a law of its collection" "C"'),
                        ("Unit", 'loses a law of its collection" "C"'),
                        ("Constant", 'loses a law of its collection" "C"'),
                        ("Merged", '(TransportPending apartness-map ("Distinct" "B"))'),
                        ("Joined", '(TransportPending apartness-map ("Unlike" (lbl sort "T")))'),
                        ("Dropped", '(TransportPending apartness-map ("Distinct" "F"))')))
    questions = []
    for path, name, old, new, fam, q, _ in controls:
        changed = change(path, name, old, new)
        questions.append(f'(let (Ok (fixed $d) $_) (gslt:read-family {json.dumps(str(changed))} '
                         f'"{fam}" "{q}") (gslt:check-transform-cone $d LNil 150000))')
    for got, (_, name, *_, why) in zip(queries("wrong-map", questions), controls, strict=True):
        assert why in got, (name, got)

    # A map carries proofs when every declaration has an image that holds.
    # Break one image at a time. The refusal names its declaration.
    def operators(name, image):
        return "sorts(),operators()", f"sorts(),operators([{json.dumps(name)}, {json.dumps(image)}])"

    without = {name: (line, "") for line in (ROOT / CONDITIONS).read_text().splitlines()
               if (name := line.split()[0] if line.split() else "") in
               ("Below", "Left", "Right", "Unlock", "Release", "Reached", "Distinct")}
    wake = 'Rouse . x:Term, y:Term |- "Request"(x,y) = "Job"(x,y);'
    kept = {
        "found": [],
        "reversed": [(wake, 'Rouse . x:Term, y:Term |- "Job"(x,y) = "Request"(x,y);')],
        "two-equations": [(wake, 'Rouse . x:Term, y:Term |- "Request"(x,y) = "Pair"(y,x); '
                                 'Turn . x:Term, y:Term |- "Job"(x,y) = "Pair"(y,x);')],
        "swapped": [operators("Pair", '"Pair"(b,a)')],
        "deeper": [operators("Pair", '"Under"(^z."Pair"(a,b))')],
        "dropped": [operators("Pair", "a")],
        "merged": [operators("Other", '"Spare"()'), without["Distinct"]],
    }
    lost = {
        "position": ([without["Below"]], 'context-image "Inside"'),
        "swapped-position": ([operators("Pair", '"Pair"(b,a)'), without["Right"]], 'context-image "First"'),
        "equation": ([(wake, "")], 'the image of the equation" "Wake"'),
        "equation-instance": ([(wake, 'Rouse . x:Term |- "Request"(x,x) = "Job"(x,x);')],
                              'the image of the equation" "Wake"'),
        "single-step": ([without["Unlock"]], 'one step for the rewrite" "Open"'),
        "path": ([without["Release"]], 'rewrite-premises "Call"'),
        "path-instance": ([('"Waiting"(x,y) ~> "Done"(x,y)', '"Waiting"(x,y) ~> "Done"(y,x)')],
                          'rewrite-premises "Call"'),
        "judgment": ([without["Reached"]], 'the image of the rule" "Finish"'),
        "judgment-premise": ([("x ~>* y |- finish(x,y);\n      Unequal", "x ~> y |- finish(x,y);\n      Unequal")],
                             'the image of the rule" "Finish"'),
        "service": ([('stage("C",tickets)', 'stage("C")')], "drops a relation declaration or fact"),
        "sort": ([operators("Other", '"Zero"()')], 'the wrong type" ("Other"'),
        "inequality": ([operators("Other", '"Spare"()')], 'terms required to be apart" "Distinct"'),
        "freshness": ([operators("Spare", '"Hold"("A"())'), without["Distinct"]], 'rewrite-premises "Clean"'),
    }

    def map_check(name, edits):
        text = (ROOT / CONDITIONS).read_text()
        for old, new in edits:
            assert text.count(old) == 1, (name, old)
            text = text.replace(old, new)
        path = work / f"condition-{name}.module"
        path.write_text(text)
        return (f'(let (Ok (fixed $d) $_) (gslt:read-family {json.dumps(str(path))} "Visits" "visit") '
                '(gslt:check-transform-cone $d LNil 150000))')

    for name, got in zip(kept, queries("kept", [map_check(*row) for row in kept.items()]), strict=True):
        assert got.startswith("(Ok "), (name, got)
    checks = [map_check(name, edits) for name, (edits, _) in lost.items()]
    for (name, (_, why)), got in zip(lost.items(), queries("lost", checks), strict=True):
        assert why in got and not got.startswith("(Ok "), (name, got)
    [visit] = queries("visit", [ask(work / "condition-deeper.module", "Visits", "visit", unit=150000)])
    assert visit.startswith('(Ok (prove "Term" ') and visit.count('(0 "Release")') == 2, visit
    for i, side in enumerate(("Left", "Right")):
        assert firings("Below", "Below", "Below", (i, side), "Release") in visit, visit

    # The submitted answer and the independent query must refer to the same stage.
    [receipt] = queries("receipt", [
        f'(gslt:search-family "{INDEXED}" "Pair" "open" LNil (rounds 0 0 12000))'])
    hypothesis = '(v. (v. ("proof:FromNat" v)))'
    assert receipt.startswith("(found ") and receipt.count(hypothesis) == 1, receipt
    forged = receipt.replace(hypothesis, '(u. (v. ("proof:FromNat" u)))')
    good, bad, different = queries("replay", [
        f'(gslt:check-family "{INDEXED}" "{family}" "{question}" {proof} LNil 15000)'
        for family, question, proof in [("Pair", "open", receipt), ("Pair", "open", forged),
                                        ("Erase", "path", receipt)]])
    assert good == premise and bad.startswith("(gslt:invalid ") and different.startswith("(gslt:invalid "), (
        good, bad, different)

    prelude = (ROOT / "examples/tcalc_two_visits.metta").read_text().split("!(tv:check", 1)[0]
    prelude = prelude.replace("../lib/tcalc_gslt_ind", "lib/tcalc_gslt_family")
    early, late, direct, checked, reindexed = queries("visits", [
        f'(== (gslt:read-family "{VISITS}" "Visits" "before") '
        '(Ok (fixed (tv:one (tv:a))) (tv:whole (tv:a))))',
        f'(== (gslt:read-family "{VISITS}" "Visits" "after") '
        '(Ok (fixed (tv:square (tv:merge))) (tv:whole (tv:a))))',
        '(tv:check (tv:square (tv:merge)) (tv:whole (tv:a)))',
        ask(VISITS, "Visits", "after", unit=150000),
        ask(VISITS, "Visits", "reindexed", unit=150000)], prelude)
    assert early == late == "true", (early, late)
    assert direct == checked == reindexed and direct.startswith("(Ok (together (prove "), direct
    assert "(finish " in direct
    under = ('reading.equality.in."Under".0', "reading.equality.arrow")
    for i, side in enumerate(("First", "Second")):
        place = (i, f'reading.equality.in."Pair".{i}')
        assert firings(*under, *under, place, (2, "reading.equality.forward.0.Wake")) in checked, checked
        for action in ("Admit", "Release"):
            assert firings("Inside", "Inside", (i, side), action) in checked, (i, action)
    [before] = queries("before", [ask(VISITS, "Visits", "before", unit=150000)])
    assert before == "(not-yet 1)", before

    print(f"Kept {len(kept)} maps and refused {len(lost)}, each for its one missing image.")
    print("Family declarations, common receivers, index equations, open assumptions, reindexing and replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    run(args.binary.resolve(strict=True), args.work.resolve())
