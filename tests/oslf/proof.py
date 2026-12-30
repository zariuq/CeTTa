"""Check both verdicts of whole formula proofs and changes to their premises."""

from argparse import ArgumentParser
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from corpus import questions
from structural import run


COINS = "tests/tcalc/modules/oslf/Coins.module"
LEVELS = "tests/tcalc/modules/oslf/Levels.module"
SPINNER = "tests/tcalc/modules/oslf/Spinner.module"
REGISTERS = "tests/oslf/Registers.module"


def replay(cmd, source, q, term, record, *flags, accepted=True):
    operands = (q, term) if term else (q,)
    data = record if isinstance(record, str) else json.dumps(record, indent=1)
    result = run(cmd, "--replay", source, *operands, "-", *flags, data=data, ok=accepted)
    if accepted:
        original = json.loads(data)
        answer = original["answer"]
        assert answer in ("established", "refuted")
        reply = {"checked": answer}
        if "assuming" in original:
            reply["assuming"] = original["assuming"]
        assert json.loads(result) == reply, (q, result)
    else:
        assert "refused" in result, result


def ask(cmd, source, q, term, want, rounds=4, flags=()):
    args = (source, q, term) if term else ("--ask", source, q)
    data = run(cmd, *args, str(rounds), *flags)
    record = json.loads(data)
    assert record["answer"] == want, (q, record)
    if want == "suspended":
        assert "proof" not in record
        replay(cmd, source, q, term, data, *flags, accepted=False)
        return record
    proof = record["proof"]
    assert proof["format"] == "oslf-proof/1"
    assert proof["nodes"][-1][3] == (2 if want == "established" else 0)
    for i, row in enumerate(proof["nodes"]):
        assert 1 <= row[0] <= len(proof["operators"])
        assert 1 <= row[1] <= len(proof["terms"])
        assert all(0 <= j < i for j in row[4:])
    replay(cmd, source, q, term, data, *flags)
    replay(cmd, source, q, term, record, *flags)
    return record


def modal(cmd, folder):
    q = "(box (typed Side))"
    proof = ask(cmd, COINS, q, "Toss", "established")
    assert len(proof["observations"][0]["edges"]) == 2

    def reject(data, query=q, term="Toss", source=COINS):
        replay(cmd, source, query, term, data, accepted=False)

    reject(proof, "(box (is H))")
    reject(proof, term="(Show H)")
    reject(json.dumps(proof) + "[]")
    reject(json.dumps(proof)[:-3])
    reject(json.dumps(proof).replace('"nodes": [', '"nodes": [[0,0,0,2],'))
    reject(json.dumps(proof).replace('"height": 0', '"height": 18446744073709551616'))
    reject(json.dumps(proof).replace('"theory": "Coins"', '"theory": "Coins", "theory": "Coins"'))
    reject(json.dumps(proof).replace('"Toss"', '"\\uD800"'))
    for part in ("answer", "child", "cycle", "unused", "target", "proof", "complete", "row", "name"):
        bad = deepcopy(proof)
        rows = bad["proof"]["nodes"]
        listing = bad["observations"][0]
        if part == "answer":
            bad["answer"] = "refuted"
            rows[-1][3] = 0
        if part == "child":
            rows[-1][5] = rows[-1][4]
        if part == "cycle":
            rows[-1][5] = len(rows)-1
        if part == "unused":
            rows.insert(-1, rows[0])
        if part == "target":
            listing["targets"][0] = listing["targets"][1]
        if part == "proof":
            listing["edges"][0] = listing["edges"][1]
        if part == "complete":
            listing["complete"] = False
        if part == "row":
            # Keep a convincing but incomplete universal certificate.
            listing["edges"].pop()
            listing["targets"].pop()
            rows.pop(-2)
            rows[-1].pop()
            bad["visits"] -= 1
        if part == "name":
            bad["proof"]["terms"][1][0] = "Coin"
        reject(bad)
    changed = folder / "Edited.module"
    changed.write_text(Path(COINS).read_text().replace('TossT : "Toss" ~> "T"', 'TossT : "Toss" ~> "H"'))
    reject(proof, source=changed)
    # A different valid topological order must work. Checking by comparing
    # a regenerated stream of rows would reject this proof.
    rows = proof["proof"]["nodes"]
    assert len(rows) == 3 and rows[-1][4:] == [0, 1]
    rows[0], rows[1] = rows[1], rows[0]
    rows[-1][4:] = [1, 0]
    replay(cmd, COINS, q, "Toss", proof)
    ask(cmd, COINS, "(box (is H))", "Toss", "refuted")
    ask(cmd, COINS, "(alwaysBefore bot)", "T", "refuted")
    ask(cmd, COINS, "(before (is Toss))", "T", "established")
    ask(cmd, COINS, "(atLeast 2 top)", "Toss", "established")
    ask(cmd, COINS, "(allButFewer 2 bot)", "Toss", "refuted")
    # Enough work for the first edge, before the second closes the list.
    prefix = ("work=20",)
    partial = ask(cmd, COINS, "(dia top)", "Toss", "established", 1, prefix)
    assert not partial["observations"][0]["complete"]
    ask(cmd, COINS, "(box (typed Side))", "Toss", "suspended", 1, prefix)
    ask(cmd, COINS, "(dia top)", "Toss", "suspended", 0)


def selected_steps(cmd):
    q = "(dia (typed Side))"
    original = ask(cmd, COINS, q, "Toss", "established")
    # Each edge suffices separately. The receiver checks the supplied
    # one even when it differs from the first found during discovery.
    source = original["observations"][0]
    assert len(source["edges"]) == 2
    for i in sorted(range(2), key=lambda k: source["targets"][k] == '("H")'):
        record = deepcopy(original)
        p = record["proof"]
        head = ("format", "work", "height", "walk", "ranks")
        tail = ("nodes", "operators", "terms")
        record["proof"] = {**{k: p[k] for k in head}, "selected": True, **{k: p[k] for k in tail}}
        target = source["targets"][i]
        p["terms"][1][1] = target
        record["observations"] = [{
            "term": source["term"], "direction": "forward", "complete": False,
            "status": "selected witnesses", "source_sort": "Coin",
            "edges": [source["edges"][i]], "targets": [target],
        }]
        replay(cmd, COINS, q, "Toss", record)
    for change in ("sort", "label", "elsewhere", "complete", "answer", "extra", "empty", "marker", "direction"):
        bad = deepcopy(record)
        row = bad["observations"][0]
        if change == "sort":
            row["source_sort"] = "Side"
        if change == "label":
            row["edges"][0] = row["edges"][0].replace("TossH", "TossT")
        if change == "elsewhere":
            # A valid proof at the same source sort and target but a
            # different subject is not evidence about the toss.
            wrong = ask(cmd, COINS, q, "(Show H)", "established")
            row["edges"] = wrong["observations"][0]["edges"]
        if change == "complete":
            row["complete"] = True
        if change == "direction":
            row["direction"] = "backward"
        if change == "answer":
            row["targets"][0] = '("T")'
        if change == "extra":
            row["edges"][0] += "\n()"
        if change == "empty":
            row["edges"] = row["targets"] = []
        if change == "marker":
            del bad["proof"]["selected"]
        replay(cmd, COINS, q, "Toss", bad, accepted=False)
    # Naming one witness cannot certify a box. Two copies of the
    # same successful derivation cannot meet a threshold of two.
    for op, query in (("box", "(box (typed Side))"), ("atLeast", "(atLeast 2 (typed Side))")):
        bad = deepcopy(record)
        bad["input"]["formula"] = query
        bad["proof"]["operators"][0] = op
        if op == "atLeast":
            row = bad["observations"][0]
            row["edges"] *= 2
            row["targets"] *= 2
        replay(cmd, COINS, query, "Toss", bad, accepted=False)


def fixpoints(cmd, folder):
    q = "(mu X (or (is High) (and (dia top) (box X))))"
    good = ask(cmd, LEVELS, q, "Low", "established")
    ranks = good["proof"]["ranks"]
    assert ranks == [2, 1, 0]
    # The independent checker accepts non-minimal progress ranks.
    for i, r in enumerate(good["progress"]["ranks"]):
        ranks[i] += 5
        r["rank"] += 5
    good["progress"]["bound"] += 5
    replay(cmd, LEVELS, q, "Low", good)
    ranks[1] = ranks[0]
    good["progress"]["ranks"][1]["rank"] = ranks[0]
    replay(cmd, LEVELS, q, "Low", good, accepted=False)
    ask(cmd, LEVELS, "(mu X (or (is Low) (and (dia top) (box X))))", "Mid", "refuted")
    q = "(mu X (or (is High) (dia X)))"
    path = ask(cmd, LEVELS, q, "Low", "established")
    assert path["path"]["shortest"] and path["proof"]["walk"] == [0, 0]
    path["proof"]["walk"][0] = 1
    replay(cmd, LEVELS, q, "Low", path, accepted=False)
    ask(cmd, LEVELS, "(reach High)", "Low", "established")
    ask(cmd, LEVELS, "(reach Low Mid)", "High", "refuted")
    q = "(nu X (mu Y (or (and (is Loop) (dia X)) (dia Y))))"
    ask(cmd, SPINNER, q, "Loop", "established")
    prefix = ask(cmd, SPINNER, q, "(Grow Z)", "refuted")
    assert prefix["proof"]["height"] == 1
    prefix["proof"]["height"] = 0
    replay(cmd, SPINNER, q, "(Grow Z)", prefix, accepted=False)
    loops = folder / "Loops.module"
    loops.write_text('Module Loops { Theory L { Types { S; } Terms { S ::= "A" | "B"; } '
                     'Rewrites { First: A ~> A; Second: A ~> A; } } theory L }')
    q = "(mu X (or (is B) (and (dia top) (box X))))"
    lasso = ask(cmd, loops, q, "A", "refuted")
    assert lasso["path"]["loop_to"] == 0 and lasso["proof"]["walk"] == [0]
    # Both firings loop, and each can justify a correct counterexample.
    step = lasso["path"]["steps"][0]
    step["edge"] = lasso["proof"]["walk"][0] = 1
    step["rule"] = "Second" if step["rule"] == "First" else "First"
    replay(cmd, loops, q, "A", lasso)
    lasso["path"]["loop_to"] = 1
    replay(cmd, loops, q, "A", lasso, accepted=False)


def observations(cmd):
    q = "(forall c Coin (at (var c) (dia top)))"
    answer = ask(cmd, COINS, q, "", "established")
    assert len(answer["proof"]["nodes"]) < answer["visits"]
    answer["proof"]["nodes"][-1].pop()
    replay(cmd, COINS, q, "", answer, accepted=False)
    ask(cmd, COINS, "(inhabited Side (is H))", "", "established")
    ask(cmd, COINS, "(implies Side top (is H))", "", "refuted")
    ask(cmd, REGISTERS, "(holds Red (atLeast 2 top))", "", "refuted")
    ask(cmd, REGISTERS, "(exists h Handle (atLeast 2 p Person (at (var h) (dia (is (var p))))))",
        "", "refuted")
    ask(cmd, REGISTERS + "#Shared",
        "(exists h Handle (atLeast 2 p Person (at (var h) (dia (is (var p))))))", "", "established")
    q = "(dia (under Second (rule Reveal)) (is (Single (lam u (Signed u)))))"
    ask(cmd, "tests/gslt/Guards.module", q, "(Panel (lam x (lam y (Open (Signed y)))))", "established")
    ask(cmd, "tests/gslt/Guards.module", q, "(Panel (lam x (lam y (Open (Signed x)))))", "refuted")
    ask(cmd, "tests/gslt/Guards.module", "(is (Single (lam z (Signed z))))",
        "(Single (lam α (Signed α)))", "established")
    q = "(and (judges (has ? Nat)) (not (judges (has ? Bool))))"
    dep = "langdef/relay/Dependent.module"
    report = ask(cmd, dep, q, "Zero", "established")
    report["judgment_observations"][0]["report"] = "(queried has answered)\n"
    replay(cmd, dep, q, "Zero", report, accepted=False)
    q = "(split bag (nonEmpty bag) (nonEmpty bag))"
    proof = ask(cmd, "tests/oslf/Collections.module", q, "(bag A B)", "established")
    proof["splits"][0]["left"] = proof["splits"][0]["right"]
    replay(cmd, "tests/oslf/Collections.module", q, "(bag A B)", proof, accepted=False)
    # The first budget visits High while checking the right disjunct.
    # A second budget can finish using the left disjunct alone.
    q = "(or (dia (dia top)) (at High (box bot)))"
    first, last = run(cmd, LEVELS, q, "Low", "1", "2").splitlines()
    assert len(json.loads(first)["observations"]) == 2
    assert last == run(cmd, LEVELS, q, "Low", "2").strip()
    replay(cmd, LEVELS, q, "Low", last)
    q = "(inhabited Side (is H))"
    result = run(cmd, "--batch", COINS, data=f"{q}||0\n")
    replay(cmd, COINS, q, "", result)


def judgments(cmd, folder):
    source = folder / "Choice.module"
    source.write_text('Module Choice { Theory C { Types { A; } Terms { A ::= "X" | "Y"; } '
                      'Judgments { pick(A,A); } Inferences { First: pick(X,X); Second: pick(X,X); '
                      'Different: pick(X,Y); } } theory C }')
    query = "(judges (pick ? X))"
    record = ask(cmd, source, query, "X", "established")
    observation = record["judgment_observations"][0]
    original = observation["report"]
    # A proof with a different rule than discovery selected is equally
    # valid. The closed conclusion and its readable citations must agree.
    i, j = (0, 1) if "First" in original else (1, 0)
    labels = ["First", "Second", "Different"]
    assert labels[i] in original
    for k in (j, 2):
        swapped = original.replace(f"(context)) {i} ", f"(context)) {k} ")
        assert swapped != original
        observation["report"] = swapped
        replay(cmd, source, query, "X", record, accepted=False)
        observation["report"] = swapped.replace(labels[i], labels[k])
        replay(cmd, source, query, "X", record, accepted=k == j)
    for forged in (original.replace("answered", "refused"), original + original,
                   original.replace("(reads)", "(reads) (parents)"), original.replace(" ", "\0", 1)):
        observation["report"] = forged
        replay(cmd, source, query, "X", record, accepted=False)
    observation["report"] = original
    record["judgment_observations"].append(deepcopy(observation))
    replay(cmd, source, query, "X", record, accepted=False)
    record["judgment_observations"].clear()
    replay(cmd, source, query, "X", record, accepted=False)
    paths = "tests/gslt/Paths.module"
    query = "(judges (unreachable ?))"
    record = ask(cmd, paths, query, "Stuck", "established")
    observation = record["judgment_observations"][0]
    assert "absent 0 arrives" in observation["report"]
    observation["report"] = observation["report"].replace("absent 0 arrives", "absent 0 now")
    replay(cmd, paths, query, "Stuck", record, accepted=False)
    scoped = folder / "Scope.module"
    text = ('Module Scope { Theory S { Types { K; } Terms { K ::= "X"; } '
            'Judgments { mark(K); blocked(K); ready(K); } Inferences { '
            'Ready: if fresh x:K with mark(x) in { not blocked(x) } then ready(X); } } theory S }')
    scoped.write_text(text)
    query = "(judges (ready ?))"
    report = ask(cmd, scoped, query, "X", "established")
    saved = deepcopy(report)
    entry = report["judgment_observations"][0]
    assert "absent 0 blocked" in entry["report"] and "(mark (arguments @0)" in entry["report"]
    entry["report"] = entry["report"].replace("(mark (arguments @0)", "(mark (arguments @1)")
    replay(cmd, scoped, query, "X", report, accepted=False)
    scoped.write_text(text.replace("ready(X);", "ready(X); New(x:K): if mark(x) then blocked(x);"))
    ask(cmd, scoped, query, "X", "refuted")
    replay(cmd, scoped, query, "X", saved, accepted=False)
    # A proof exported from a query has to distinguish the two openings
    # even when the premises ask the same question up to a local name.
    scoped.write_text('Module Scope { Theory S { Types { K; } Terms { K ::= "X"; } '
                      'Judgments { seen(K); both(K); nested(K); } Inferences { '
                      'Seen . x:K |- seen(x); '
                      'Both . | fresh x:K in { seen(x) }, fresh y:K in { seen(y) } |- both(X); '
                      'Nested . | fresh x:K in { fresh y:K in { seen(y) } } |- nested(X); } } theory S }')
    pair = ask(cmd, scoped, "(judges (both ?))", "X", "established")
    entry = pair["judgment_observations"][0]
    entry["report"] = entry["report"].replace("(parents 1 2)", "(parents 1 1)")
    replay(cmd, scoped, "(judges (both ?))", "X", pair, accepted=False)
    ask(cmd, scoped, "(judges (nested ?))", "X", "established")
    # A failed search is a refusal only when it was exhaustive.
    query = "(judges (convertible ? Alias Here))"
    row = ask(cmd, "tests/tcalc/formation_equations.module", query, "Left", "suspended",
              flags=("work=4",))
    assert {"work", "judgment-search"} <= set(row["limits"])


def hosted(binary):
    src = json.dumps(Path(COINS).read_text())
    q = '"(forall c Coin (at (var c) (dia top)))"'
    test = f"""!(import! &self oslf)
!(oslf:ask {src} "" {q} 4 ())
!(let $p (oslf:evidence {src} "" {q} "" 4 ())
    (oslf:replay {src} "" {q} "" $p ()))
!(let $p (oslf:evidence {src} "" "(box bot)" "Toss" 4 ())
    (oslf:replay {src} "" "(box bot)" "Toss" $p ()))
!(let $p (oslf:evidence {src} "" "(box bot)" "Toss" 4 ())
    (oslf:replay {src} "" "(box top)" "Toss" $p ()))
"""
    for lang in ("he", "petta", "relay"):
        lines = run([binary], "--quiet", "--lang", lang, "/dev/stdin", data=test).splitlines()
        values = [s.strip("[]") for s in lines if s != "true"]
        assert values[:3] == ["established", "established", "refuted"], (lang, lines)
        assert len(values) == 4 and values[3].startswith("(Error oslf:replay "), (lang, lines)

    for lang in ("he", "petta"):
        lines = run([binary], "--quiet", "--lang", lang, "--profile", "extended",
                    "--syntax", "indent", "examples/oslf/observed_numbers.indent.metta").splitlines()
        verdicts = [s.strip("[]") for s in lines if s != "true"]
        assert verdicts == ["established", "refuted", "established", "Outside"], (lang, lines)


def hosted_refinement(binary):
    source = ('Module Lights { Theory Test { Types { K; } Terms { K ::= "X" | "Y" | "Z"; } '
              'Rewrites { Send: X ~> Y; Skip: Z ~> Y; } } theory Test }')
    other = source.replace("Skip: Z ~> Y", "Skip: Z ~> X")
    changed = other.replace("Send: X ~> Y", "Send: X ~> Z")
    laws = ('Module Lights { Theory Test { Types { K; } Terms { K ::= "X" | "Y" | "Z"; } '
            'Equations { Alias: X = Y; } } theory Test }')
    swapped = laws.replace("Alias: X = Y", "Alias: X = Z")
    calls = Path("tests/tcalc/modules/oslf/CCSRec.module").read_text()
    # Keep every presentation name, observed rule label and subject
    # identical across the edit that changes the answer.
    program = f"""!(import! &self oslf)
!(let* (($a {json.dumps(source)}) ($b {json.dumps(other)}) ($c {json.dumps(changed)})
        ($q "(dia (is Y))")
        (((oslf:round suspended $_e0 (oslf:reuse 0 0 0) $_c0 $_s0)
          (oslf:round established $_e1 (oslf:reuse 0 1 0) $_c1 $_s1)
          (oslf:round established $_e2 (oslf:reuse 1 0 0) $_c2 $_s2)
          (oslf:round established $e3 (oslf:reuse 1 0 0) $c3 $s3)
          (oslf:round refuted $e4 (oslf:reuse 0 1 1) $_c4 $s4))
         (oslf:refine $q "X" (($a "" 0 ()) ($a "" 1 ()) ($a "" 2 ()) ($b "" 2 ()) ($c "" 2 ())))))
   (Results $c3 $s3 $s4 (oslf:replay $b "" $q "X" $e3 ()) (oslf:replay $c "" $q "X" $e4 ())))
!(let* (($src {json.dumps(calls, ensure_ascii=False)})
        ($a ((definitions "0 | (CTau CNil)\\n")))
        ($b ((definitions "0 | (CTau CNil)\\n0 | (CTau CNil)\\n")))
        ($c ((definitions "0 | (CTau (CCall CZ CArgNil))\\n")))
        ($q "(dia (is CNil))") ($term "(CCall CZ CArgNil)")
        (((oslf:round $_a $_pa $_ua $_ca $_sa)
          (oslf:round $_b $pb $ub $cb $sb)
          (oslf:round $_c $pc $uc $cc $sc))
         (oslf:refine $q $term (($src "" 1 $a) ($src "" 1 $b) ($src "" 1 $c))))
        ((oslf:assuming $laws $yes) (oslf:replay $src "" $q $term $pb $b))
        ((oslf:assuming $laws $no) (oslf:replay $src "" $q $term $pc $c)))
   (Defs $yes $no $ub $cb $sb $uc $cc $sc))
!(let* (($a {json.dumps(laws)}) ($b {json.dumps(swapped)})
        (((oslf:round $one $e1 $_1 $_2 $_3)
          (oslf:round $two $e2 $_4 $_5 $_6)) (oslf:refine "(is Y)" "X" (($a "" 1 ()) ($b "" 2 ())))))
   (Laws $one $two (oslf:replay $b "" "(is Y)" "X" $e2 ())))
!(let* (($a {json.dumps(laws)}) ($b {json.dumps(swapped)}) ($e (oslf:evidence $a "" "(is Y)" "X" 1 ())))
   (oslf:replay $b "" "(is Y)" "X" $e ()))
"""
    expected = [
        "(Results (oslf:changes True False False) (oslf:steps 1 1 False) (oslf:steps 1 0 True) established refuted)",
        "(Defs established refuted (oslf:reuse 1 0 0) (oslf:changes False False True) (oslf:steps 1 1 False) "
        "(oslf:reuse 0 1 1) (oslf:changes False False True) (oslf:steps 1 0 True))",
        '(Laws (oslf:assuming (("Test" "Alias")) established) (oslf:assuming (("Test" "Alias")) refuted) '
        '(oslf:assuming (("Test" "Alias")) refuted))',
    ]
    for language in ("he", "petta", "relay"):
        def lines(text):
            output = run([binary], "--quiet", "--lang", language, "/dev/stdin", data=text)
            return [s.strip("[]") for s in output.splitlines() if s != "true"]

        values = lines(program)
        assert values[:3] == expected, (language, values)
        assert len(values) == 4 and values[3].startswith("(Error oslf:replay "), (language, values)
        for bad in ('($src "" 1 ())', '($src "" 3 ((work 1)))', '($src "" 3 ((definitions "bad")))',
                    '($src "" 3 ((tables "forbidden")))', '($src "" 3)', '(() "" 3 ())'):
            request = f"""!(import! &self oslf)
!(let $src {json.dumps(source)} (oslf:refine "top" "X" (($src "" 2 ()) {bad})))
"""
            # PeTTa can print a multi-line diagnostic inside the string.
            message = "\n".join(lines(request))
            assert message.startswith("(Error oslf:refine ") and message.endswith(")"), (language, bad, message)
            assert "stage 2" in message and "oslf:round" not in message, (language, bad, message)
    print("HE, PeTTa and Relay replay refinements across label, assumption and guarded body edits")


def corpus(cmd, directory):
    checked = 0
    for (name, flags), rows in questions(directory).items():
        src = directory / name
        data = "".join(f"{formula}|{term}|{depth}\n" for _, _, formula, term, depth, _ in rows)
        out = run(cmd, "--batch", src, *flags, data=data)
        for (_, _, formula, term, _, _), line in zip(rows, out.splitlines(), strict=True):
            replay(cmd, src, formula, term, line, *flags)
            checked += 1
    assert checked >= 1094
    print(f"Checked both polarities of {checked} complete native formula answers.")


def tree_bases(cmd, folder):
    source = "examples/oslf/Trees.module"
    painted = "(mu X (or (built Leaf (or (is Red) (is Blue))) (built Fork X X)))"
    pairs = "(built Fork (built Leaf top) (built Leaf top))"

    def check(q, good, page=source):
        return ask(cmd, page, q, "", "established" if good else "refuted")

    green = check("(law Shape painted)", True)
    row, = green["constructor_bases"]
    assert row["states"] == row["witnesses"] == 4 and row["planning_work"] > 0
    check("(law Shape pairs)", True)
    empty = check("(law Shape cycle)", False)
    assert empty["proof"]["bases"] == [1]
    check("(everyOf Cycle bot)", True)
    check("(someOf Cycle top)", False)
    check("(forall x Tree (at (var x) " + painted + "))", True)
    # Returning to the original root inside the recursive body can turn
    # descent into a loop. The smallest counterexample needs two forks.
    jump = "(mu X (or (built Leaf top) (at (var t) (built Fork X X))))"
    reset = f"(forall t Tree {jump})"
    record = check(reset, False)
    bad, = record["constructor_bases"][0]["counterexamples"]
    assert bad.count('"Fork"') == 2, bad
    check(f"(holds {bad} {jump.replace('(var t)', bad)})", False)
    check(reset.replace("(mu ", "(nu "), True)
    check("(forall t Tree (mu X (and (is (var t)) (or (built Leaf top) (built Fork X X)))))", False)
    check("(forall t Tree (or (built Leaf top) (built Fork (at (var t) (built Fork top top)) top)))", True)
    check("(forall t Tree (or (is (Leaf Red)) (built Fork (equal (var t) (Leaf Red)) top)))", False)
    check(f"(implies Tree (built Fork top top) {painted})", True)
    check(f"(inhabited Tree (not {painted}))", False)
    check("(everyOf Tree (nu X (or (built Leaf top) (built Fork X X))))", True)
    check("(someOf Tree (built Fork (built Fork top top) (built Fork top top)))", True)
    check("(everyOf Tree (everyBuilt Fork bot (typed Tree)))", True)
    check("(everyOf Tree (everyBuilt Fork bot bot))", False)
    check("(forall x Tree (equal (var x) (var x)))", True)
    check("(countOf 2 t Tree (equal (var t) (Fork (Leaf Red) (Leaf Blue))))", False)
    check("(countOf 2 t (where Tree (built Leaf top)) top)", True)
    check("(countOf 3 t (where Tree (built Leaf top)) top)", False)
    check(f"(countOf 4 t Tree {pairs})", True)
    upper = check(f"(countOf 5 t Tree {pairs})", False)
    assert len(set(upper["constructor_bases"][0]["examples"])) == 4
    check("(and (someOf Tree (built Fork top top)) (everyOf Cycle bot))", True)
    check("(or (someOf Cycle top) (everyOf Tree top))", True)

    for entry in ("Grown", "MoreColours"):
        check("(everyOf Tree " + painted + ")", False, source + "#" + entry)
    alternate = source + "#Alternating"
    check("(someOf Odd (built Up (built Down (built Up top))))", True, alternate)
    check("(everyOf Even (mu X (or (built Root) (built Down (built Up X)))))", True, alternate)
    check("(countOf 7 x Odd top)", True, alternate)
    check("(countOf 2 x Odd (built Up (built Root)))", False, alternate)

    # Count by the independent product of the allowed colours at the
    # left and right leaves. Repeated inputs are legal and order matters.
    choices = ("bot", "(is Red)", "(is Blue)", "top")
    controls = 0
    for i, left in enumerate(choices):
        for j, right in enumerate(choices):
            size = i.bit_count() * j.bit_count()
            test = f"(built Fork (built Leaf {left}) (built Leaf {right}))"
            for k in {max(1, size), size+1}:
                check(f"(countOf {k} t Tree {test})", size >= k)
                controls += 1

    # Both leaves are permissible representatives of the sole Tree
    # state for the question top. Use the other already checked premise.
    q = "(everyOf Tree top)"
    data = check(q, True)
    prefix = data["proof"]["bases"]
    assert prefix == [3, 1, 2, 0]
    other = deepcopy(data)
    other["proof"]["bases"][1] = 0
    root = other["proof"]["nodes"][-1]
    root[-1] = root[4]
    replay(cmd, source, q, "", other)
    for bad in [None, [], [0], [1], [2, 1], [3, 1, 2, 1], [3, 1, 2, 8],
                [3, 1, 3, 0, 0], [3, 1, 777, 0], prefix + [0], prefix + [1]]:
        changed = deepcopy(data)
        if bad is None:
            del changed["proof"]["bases"]
        else:
            changed["proof"]["bases"] = bad
        replay(cmd, source, q, "", changed, accepted=False)
    for name in row:
        changed = deepcopy(green)
        basis = changed["constructor_bases"][0]
        basis[name] = "Other" if isinstance(basis[name], str) else basis[name] + 1
        replay(cmd, source, "(law Shape painted)", "", changed, accepted=False)

    # A missing class, a missing colour in a class and the same witness
    # counted twice must all fail before the final truth value is used.
    q = f"(countOf 5 t Tree {pairs})"
    data = check(q, False)
    copies = data["proof"]["bases"]
    for bad in ([2, 1], [copies[0]-1, *copies[1:-3]], [copies[0], copies[1], copies[1], *copies[3:]]):
        changed = deepcopy(data)
        changed["proof"]["bases"] = bad
        replay(cmd, source, q, "", changed, accepted=False)
    edited = folder / "Grow.module"
    edited.write_text(Path(source).read_text().replace("Colour ::= ", 'Colour ::= "Green" | '))
    replay(cmd, edited, "(law Shape painted)", "", green, accepted=False)
    edited.write_text(Path(source).read_text().replace("Around .", "Seed . |- : Cycle; Around ."))
    check("(law Shape cycle)", True, edited)
    replay(cmd, edited, "(law Shape cycle)", "", empty, accepted=False)

    # Unbounded names, equations, unguarded recursion and transitions
    # need other evidence. An exhausted proposal proves neither polarity.
    for q, page in [("(countOf 4 p Person top)", REGISTERS+"#WithNames"),
                    ("(countOf 5 t X top)", "tests/oslf/EquationalDomains.module#Infinite"),
                    ("(everyOf Tree (nu X X))", source),
                    ("(forall t Tree (nu A (mu P (at (var t) (or (built Leaf top) (built Fork P A))))))", source),
                    ("(someOf Tree (dia top))", source)]:
        result = ask(cmd, page, q, "", "suspended")
        assert "constructor_bases" not in result
    for work in (1, 8, 24, 75, 120):
        ask(cmd, source, "(law Shape painted)", "", "suspended", flags=(f"work={work}",))
    print(f"Constructor induction, {controls} colour products, edited signatures and basis mutations passed")


def main():
    parser = ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--host", action="store_true")
    parser.add_argument("--corpus", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    cmd = [binary] + (["--oslf"] if args.host else [])
    with TemporaryDirectory(dir="runtime") as directory:
        modal(cmd, Path(directory))
        selected_steps(cmd)
        fixpoints(cmd, Path(directory))
        observations(cmd)
        judgments(cmd, Path(directory))
        tree_bases(cmd, Path(directory))
    if args.host:
        hosted(binary)
        hosted_refinement(binary)
    if args.corpus:
        corpus(cmd, args.corpus)
    print("Formula evidence passed graph, coverage, scope, rank, lasso and mutation controls.")


if __name__ == "__main__":
    main()
