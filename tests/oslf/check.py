"""Native OSLF checks independent of a MeTTa evaluator or a Lean installation."""
import argparse
from functools import cache
import itertools
import json
from pathlib import Path
import subprocess
import tempfile


def run(*words, stdin=None, ok=True):
    result = subprocess.run(words, text=True, input=stdin, capture_output=True, timeout=90)
    assert result.returncode == (0 if ok else 2), (words, result.returncode, result.stderr)
    return result.stdout if ok else result.stderr


def graph_checks(binary, folder):
    """Compare nested fixed points against independent finite set iteration."""
    states = {"A", "B", "C"}
    pairs = list(itertools.product(sorted(states), repeat=2))
    total = 0
    for mask in [0, 1, 2, 5, 6, 12, 14, 33, 66, 70, 73, 84, 98, 231, 443, 511]:
        edges = [(x, y) for i, (x, y) in enumerate(pairs) if mask & (1 << i)]
        terms = " ".join(f'"{x}" . |- : S;' for x in sorted(states))
        rules = " ".join(f'R{i} : "{x}" ~> "{y}";' for i, (x, y) in enumerate(edges))
        source = folder / "Network.module"
        source.write_text(f"Module Network {{ Theory G() {{ Types {{ S; }} Terms {{ {terms} }} "
                          f"Rewrites {{ {rules} }} }} theory G() }}")

        def dia(s):
            return {x for x, y in edges if y in s}

        def box(s):
            return states - dia(states - s)

        def fix(s, step):
            while (new := step(s)) != s:
                s = new
            return s
        queries = {
            "(mu X (or (is B) (dia X)))": fix(set(), lambda s: {"B"} | dia(s)),
            "(mu X (or (dia X) (mu X (or (is B) (dia X)))))": fix(set(), lambda s: {"B"} | dia(s)),
            "(mu X (or (is B) (box X)))": fix(set(), lambda s: {"B"} | box(s)),
            "(mu X (or (is B) (and (dia top) (box X))))":
                fix(set(), lambda s: {"B"} | (dia(states) & box(s))),
            "(nu X (and (isNot B) (or (dia X) (box bot))))":
                fix(states, lambda s: (states - {"B"}) & (dia(s) | box(set()))),
            "(mu X (or (and X (is C)) (dia X)))": set(),
            "(nu X (dia X))": fix(states, dia),
            "(mu X (box X))": fix(set(), box),
            "(nu X (mu Y (or (and (is B) (dia X)) (dia Y))))":
                fix(states, lambda s: fix(set(), lambda z: ({"B"} & dia(s)) | dia(z))),
            "(nu X (and (mu Y (or (is B) (dia Y))) (box X)))":
                fix(states, lambda s: fix(set(), lambda z: {"B"} | dia(z)) & box(s)),
            "(before (is C))": {y for x, y in edges if x == "C"},
            "(alwaysBefore (is A))": states - {y for x, y in edges if x != "A"},
            "(atLeast 2 top)": {s for s in states if sum(x == s for x, y in edges) >= 2},
        }
        rows = [(q, x, x in answer) for q, answer in queries.items() for x in sorted(states)]
        data = "".join(f"{q} | {x} | 16\n" for q, x, _ in rows)
        out = run(*binary, "--batch", source, stdin=data).splitlines()
        assert len(rows) == len(out)
        for (q, x, yes), result in zip(rows, out):
            answer = json.loads(result)
            assert answer["answer"] == ("established" if yes else "refuted"), (edges, x, q, result)
            if "path" in answer:
                path = answer["path"]
                assert path["kind"] == ("witness" if yes else "counterexample")
                trace(answer)
                if path["shortest"] and q == "(mu X (or (is B) (dia X)))":
                    seen = {x}
                    for _ in range(path["length"]):
                        assert "B" not in seen
                        seen |= {to for start, to in edges if start in seen}
                    assert "B" in seen
                elif q == "(mu X (or (dia X) (mu X (or (is B) (dia X)))))":
                    # The shadowing inner test already asks reachability.
                    assert path["length"] == 0
            if "progress" in answer:
                verify_ranks(answer)
        total += len(rows)
    print(f"{total} finite graph verdicts agree with set iteration")


def verify_ranks(result):
    evidence = result["progress"]
    ranks = {r["term"]: r["rank"] for r in evidence["ranks"]}
    assert max(ranks.values()) == evidence["bound"]
    observations = {obs["term"]: obs for obs in result["observations"] if obs["direction"] == "forward"}
    for term, rank in ranks.items():
        if rank:
            row = observations[term]
            assert row["complete"] and row["targets"]
            assert rank == 1 + max(ranks[t] for t in row["targets"])


def trace(result):
    path = result["path"]
    assert path["length"] == len(path["steps"])
    by_term = {obs["term"]: obs for obs in result["observations"] if obs["direction"] == "forward"}
    current = path["start"]
    seen = []
    for step in path["steps"]:
        seen.append(current)
        record = by_term[current]
        assert record["targets"][step["edge"]] == step["to"]
        assert f'(rewrite "{step["rule"]}"' in record["edges"][step["edge"]]
        current = step["to"]
    if "loop_to" in path:
        assert seen[path["loop_to"]] == current
    return current


def protocol_interfaces(binary, cesta, folder):
    plan = folder / "projection.plan"
    module = folder / "Once.module"

    def project(source, *opts):
        plan.write_text(run(cesta, "protocol", "plan", source, "Protocols"))
        module.write_text(run(*binary, "--protocol", plan, *opts))

    project("cesta/protocols/CallOnce.module")
    callers = folder / "Callers.module"
    callers.write_text(Path("examples/oslf/Callers.module").read_text())
    bad = "(and (box bot) (split bag (single bag (is (At Bob Return_suspended))) top))"
    reach = f"(mu X (or {bad} (dia X)))"
    safe = f"(nu X (and (box X) (not {bad})))"
    start = "(bag (At Ann Start) (At Bob Start) (Cell Pending) Permit {})"

    def ask(query, mode, verdict):
        return json.loads(run(*binary, callers, query, start.format(mode), "20", f"expect={verdict}"))

    blind = ask(reach, "Blind", "established")
    assert blind["path"]["shortest"] and blind["path"]["length"] == 7 and blind["path"]["kind"] == "witness"
    assert '"Return_suspended"' in trace(blind)
    counter = ask(safe, "Blind", "refuted")
    assert counter["path"]["kind"] == "counterexample" and trace(counter) == trace(blind)
    good = ask(safe, "Recheck", "established")
    assert "path" not in good
    # Inspect the complete graph independently. A finite acyclic graph
    # has no infinite execution, even under an unfair scheduler.
    from graphlib import TopologicalSorter
    graph = {o["term"]: o["targets"] for o in good["observations"]}
    assert all(o["complete"] for o in good["observations"])
    assert set(TopologicalSorter(graph).static_order()) == set(graph)
    ends = [t for t, targets in graph.items() if not targets]
    assert len(ends) == 4 and all(t.count('"Effect"') == 1 for t in ends)
    assert sum(t.count('"Return_answered"') == 2 and '"Result"' in t for t in ends) == 2
    assert sum(t.count('"Return_raised"') == 2 and '"Failure"' in t for t in ends) == 2
    done = "(mu X (or (and (box bot) (not " + bad + ")) (and (dia top) (box X))))"
    all_finish = ask(done, "Recheck", "established")
    verify_ranks(all_finish)
    assert all_finish["progress"]["bound"] == 12
    poll = f"{callers}#MayPoll"
    run(*binary, poll, safe, start.format("Recheck"), "20", "expect=established")
    looping = json.loads(run(*binary, poll, done, start.format("Recheck"), "20", "expect=refuted"))
    trace(looping)
    assert "loop_to" in looping["path"] and looping["path"]["steps"][-1]["rule"] == "Poll"
    refused = subprocess.run([*binary, callers, safe, start.format("Recheck"), "0", "expect=established"],
                             capture_output=True, timeout=30, text=True)
    assert refused.returncode == 1 and json.loads(refused.stdout)["answer"] == "suspended"
    assert "expected established" in refused.stderr
    # Changing the actual plan changes the result even with the same hooks.
    # This still passes the local permission check.
    broken = folder / "Leave.module"
    source = Path("cesta/protocols/CallOnce.module").read_text()
    before, sep, after = source.rpartition("(Call park (Return suspended)")
    assert sep
    broken.write_text(before + "(Call park (Return resource_failure)" + after)
    project(broken)
    failed = ask("(mu X (or (split bag (single bag (is (At Bob Return_resource_failure))) top) (dia X)))",
                 "Recheck", "established")
    assert '"Return_resource_failure"' in trace(failed)

    for count in (0, 1, 2):
        project("cesta/protocols/Wait.module", f"limit=budget:{count}")
        image = json.loads(run(*binary, "--ntt", f"{module}#Steps"))
        actions = {c["head"] for c in image["constructors"]}
        assert "Yes_Acquire_request" in actions and "Next_Release_request" in actions
        assert ("Next_Transfer_request" in actions) == (count > 0)
        # Each iteration shares a single successor for the two yield outcomes.
        assert len(image["rules"]) == 3 + 8*count
    for flags in ([], ["limit=wrong:3"], ["limit=budget:2", "work=1"],
                  ["limit=budget:1", "limit=budget:2"]):
        assert "oslf:" in run(*binary, "--protocol", plan, *flags, ok=False)
    project("cesta/protocols/BoundCurrent.module", "select=bound_resume_run")
    image = json.loads(run(*binary, "--ntt", f"{module}#Steps"))
    assert any(c["head"] == "Yes_Resume_job" for c in image["constructors"])
    assert "select" in run(*binary, "--protocol", plan, ok=False)
    assert "no matching" in run(*binary, "--protocol", plan, "select=missing", ok=False)
    project("native/tcalc/Fire.module")
    first = "(dia (is Return_resource_failure))"
    assert json.loads(run(*binary, f"{module}#Steps", first, "(No_Acquire_trail Start)"))["answer"] == "established"
    print("Cesta hook steps, shortest paths, shared publication, field limits, v2 ownership and Fire passed")


def protocol_checks(binary, cesta, folder):
    source = Path("cesta/protocols/CallOnce.module")
    perform = "(built Call_perform top)"
    once = f"(mu Y (or {perform} (dia Y)))"
    twice = f"(mu X (or (and {perform} (dia {once})) (dia X)))"
    for mutated in (False, True):
        # Both plans pass Cesta's local permissions. One requests permission
        # again after the effect and may call it a second time.
        if mutated:
            original = source.read_text()
            source = folder / "Twice.module"
            source.write_text(original.replace("(Call perform (Return answered)",
                "(Call perform (Call permit (Call perform (Return answered) (Return resource_failure)) "
                "(Return resource_failure))"))
            assert source.read_text() != original
        plan = folder / "flow.plan"
        plan.write_text(run(cesta, "protocol", "plan", source, "Protocols"))
        module = folder / "Flow.module"
        module.write_text(run(*binary, "--protocol", plan))
        assert json.loads(run(*binary, module, once, "Start", "16"))["answer"] == "established"
        result = json.loads(run(*binary, module, twice, "Start", "16"))
        assert result["answer"] == ("established" if mutated else "refuted"), result
    print("Cesta plans distinguish a single effect from a second permitted call")


def judgment_checks(binary, folder):
    """Use the declared facts of real Relay judgments inside step modalities."""
    dep = Path("langdef/relay/Dependent.module")
    image = json.loads(run(*binary, "--ntt", dep))
    assert image["theory"] == "Core"
    ports = {j["name"]: j for j in image["judgments"]}
    assert ports["infer"]["local_hypotheses"]
    assert ports["openAt"]["ports"] == ["Stage", "Term", "Term", "(Term -> Term)"]
    assert any(r["name"] == "Abstraction" and r["conclusion"] == "infer" for r in image["inferences"])
    assert "(family infer infer)" in image["transform"]
    assert not image["rules"]
    assert any(arg.get("domains") == ["Term", "Term"] for c in image["constructors"]
               for arg in c["arguments"])
    vocabulary = folder / "Domains.module"
    vocabulary.write_text(run(*binary, "--ntt-module", dep))
    generated = json.loads(run(*binary, "--ntt", vocabulary))
    arg = next(c["arguments"][0] for c in generated["constructors"] if c["head"] == "built:NextCase")
    assert arg["domains"] == ["ObjTerm", "ObjTerm"]

    typed = "(judges (has ? Nat))"
    identity = "(Lam Nat (lam x x))"
    rows = [(typed, "Zero", True),
            ("(judges (has ? Bool))", "Zero", False),
            ("(judges (has Zero ?))", "Nat", True),
            ("(judges (has ? (Pi Nat (lam z Nat))))", identity, True),
            ("(judges (has ? (Pi Nat (lam z Bool))))", identity, False),
            ("(and (judges (has ? Nat)) (not (judges (has ? Bool))))", "Zero", True),
            ("(built:NextCase (lam x (lam y (bound:Term x))))", "(NextCase (lam t (lam u t)))", True),
            ("(built:NextCase (lam x (lam y (bound:Term x))))", "(NextCase (lam t (lam u u)))", False)]
    data = "".join(f"{q} | {s} | 2\n" for q, s, _ in rows)
    serial = run(*binary, "--batch", dep, stdin=data)
    assert serial == run(*binary, "--batch", dep, "threads=3", stdin=data)
    results = [json.loads(r) for r in serial.splitlines()]
    assert len(results) == len(rows)
    for result, (_, _, yes) in zip(results, rows):
        assert result["answer"] == ("established" if yes else "refuted"), result
    assert "assumption" in results[3]["judgment_observations"][0]["report"]
    short = json.loads(run(*binary, dep, f"(not {typed})", "Zero", "work=2"))
    assert short["answer"] == "suspended" and "judgment-search" in short["limits"]
    for bad in ["(judges (has Zero Nat))", "(judges (missing ?))",
                "(judges (has ? Here))", "(judges (infer ? ? Nat))"]:
        assert "at byte" in run(*binary, dep, bad, "Zero", ok=False)
    for entry, verdict in [("Application", "established"), ("ChangeType", "refuted")]:
        result = json.loads(run(*binary, f"examples/oslf/TypedReduction.module#{entry}",
                                f"(nu P (and {typed} (box P)))", f"(App {identity} Zero)", "4",
                                f"expect={verdict}"))
        assert len(result["judgment_observations"]) == 2
        if entry == "ChangeType":
            assert trace(result) == '("No")'
    if "--oslf" in binary:
        # Inspect the source declaration view, then run the ordinary
        # Transform image independently on positive and negative goals.
        declared = folder / "core.declarations"
        query = f"""!(import! &self "lib/tcalc_gslt_transform.metta")
!(let* (((gslt:parser $parser) (gslt:module-parser))
        ((gslt:module-read declared (Declared $_r $_f $text))
         (gslt:project-module-text $parser (fs:read-text "{dep}") "Core"))
        ($_closed (langdef:close-authored-parser $parser)))
   (fs:write {json.dumps(str(declared))} $text))"""
        run(binary[0], "--no-results", "--lang", "petta", "-e", query)
        assert declared.read_text() == image["transform"]
        emitted = folder / "core.tcalc"
        run(binary[0], "--no-results", "--lang", "petta", "tools/compile_module.metta",
            emitted, dep, "Core")
        program = emitted.read_text()
        assert "(transform " in program
        assert all(line.startswith(("(step ", "(native-binder ", "(transform "))
                   for line in program.splitlines())
        for term, expected in [('("Zero")', '("Nat")'),
                               ('("Lam" ("Nat") (x. x))', '("Pi" ("Nat") (x. ("Nat")))')]:
            for answer, admitted in [(expected, True), ('("Bool")', False)]:
                emitted.write_text(f'{program}(goal (has {term} {answer}) (@ (answer {answer})))\n')
                result = run(binary[0], "--lang", "tcalc", emitted)
                assert "(finished true)" in result
                assert (f"(outcome (answer {answer}))" in result.splitlines()) == admitted, result
    print(f"Relay emitted {len(ports)} judgments and {len(image['inferences'])} inferences with scoped premises")


def capacity_checks(binary, folder):
    """Compare the two capacity tests with exhaustive unit-step schedules."""
    module = Path("examples/oslf/Rounds.module")

    def apply(head, *args):
        return "(" + " ".join((json.dumps(head), *args)) + ")"

    def number(n):
        return apply("S", number(n-1)) if n else apply("Z")

    def state(workers, rounds, jobs):
        queue = apply("End")
        for n in reversed(jobs):
            queue = apply("Job", number(n), queue)
        return apply("Run", number(workers), number(rounds), queue)

    @cache
    def moves(w, k, jobs):
        active = [i for i, count in enumerate(jobs) if count]
        result = set()
        if k:
            for width in range(1, min(w, len(active))+1):
                for chosen in itertools.combinations(active, width):
                    rest = tuple(n - (i in chosen) for i, n in enumerate(jobs))
                    if not any(rest) or moves(w, k-1, rest):
                        result.add(state(w, k-1, rest))
        return result

    cases = [(w, k, jobs)
             for w, jobs in [(0, (1,)), (0, ()), (2, (0, 0)), (1, (2, 1)),
                             (2, (3, 1, 1)), (2, (2, 2, 2)), (3, (1, 1, 1, 1)),
                             (2, (0, 1, 1)), (3, (3, 1, 1))]
             for k in range(5)]
    data = "".join(f"{formula} | {state(*case)} | 1\n" for case in cases
                   for formula in ("(holds:Plan (lam p (judges:fits p)))", "(dia top)"))
    serial = run(*binary, "--batch", module, "work=500000", stdin=data)
    assert serial == run(*binary, "--batch", module, "threads=4", "work=500000", stdin=data)
    answers = [json.loads(row) for row in serial.splitlines()]
    for case, fits, step in zip(cases, answers[::2], answers[1::2], strict=True):
        expected = moves(*case)
        feasible = not any(case[2]) or bool(expected)
        assert fits["answer"] == ("established" if feasible else "refuted"), case
        assert step["answer"] == ("established" if expected else "refuted"), case
        [listing] = step["observations"]
        assert listing["complete"] and set(listing["targets"]) == expected, case
        assert len(listing["edges"]) == len(expected), case

    initial = module.with_suffix(".term").read_text().strip()
    goal = "(judges (done ?))"
    must = f"(mu X (or {goal} (and (dia top) (box X))))"
    progress = json.loads(run(*binary, module, must, initial, "4", "expect=established"))
    assert progress["progress"]["bound"] == 3
    run(*binary, module, must, initial, "4", "work=1", "expect=suspended")
    exact = f"(and (box bot) {goal})"
    for k in range(5):
        verdict = "established" if k == 3 else "refuted"
        run(*binary, module, exact, initial, "6", "expect=" + verdict)
        exact = f"(and (dia top) (box {exact}))"
    # Losing the capacity check lets the two short jobs run first.
    changed = folder / "Unrestricted.module"
    changed.write_text(module.read_text().replace(", fits((Run w d ys))", ""))
    counter = json.loads(run(*binary, changed, must, initial, "4", "expect=refuted"))
    assert counter["path"]["kind"] == "counterexample"
    late = f"(dia (is {state(2, 2, (3, 0, 0))}))"
    run(*binary, module, late, initial, "1", "expect=refuted")
    run(*binary, changed, late, initial, "1", "expect=established")
    print(f"{len(cases)} capacity problems, every timely first round, exact time and lost deadline passed")


def module_checks(binary, folder):
    """Reuse the compact module signature for questions and their typed forms."""
    if "--oslf" in binary:
        for dialect in ("he", "petta", "relay"):
            questions = run(binary[0], "--quiet", "--lang", dialect, "tests/oslf/decisions.metta")
            results = ["(oslf-questions passed)",
                       '(Error oslf:decide-many "expected a formula, term and round count at question 2")']
            expected = ["true", *results] if dialect == "petta" else [f"[{line}]" for line in results]
            assert questions.splitlines() == expected, (dialect, questions)
    root = Path("tests/gslt")
    dispatch = root / "Dispatch.module"
    typed = root / "Formation.module"
    outcomes = root / "Outcomes.module"
    export = Path("tests/tcalc/modules/gslt/Exporting.module")
    image = json.loads(run(*binary, "--ntt", dispatch))
    receive = next(c for c in image["constructors"] if c["head"] == "Receive")
    [slot] = receive["arguments"]
    assert slot["binder_names"] == ["first", "second"] and slot["domains"] == ["Bit", "Bit"]
    for source in [dispatch, typed, outcomes, export]:
        path = folder / "Predicate.module"
        path.write_text(run(*binary, "--ntt-module", source))
        generated = json.loads(run(*binary, "--ntt", path))
        assert generated["theory"] == "Predicates"
        if source == dispatch:
            arg = next(c["arguments"][0] for c in generated["constructors"] if c["head"] == "built:Receive")
            assert arg["domains"] == ["ObjBit", "ObjBit"] and arg["binder_names"] == slot["binder_names"]
    assert json.loads(run(*binary, "--ntt", export))["exports"] == ["Proc"]
    assert "unknown variable sort" in run(*binary, "--ntt", export.with_name("refused_exports.module"), ok=False)

    def verify(path, term, query, result, *opts):
        return json.loads(run(*binary, path, query, term, "5", "expect=" + result, *opts))

    # A fixed telescope has the same two ordered domains with names,
    # an anonymous group, or separate abstractions.
    grouped = "tests/tcalc/calculator/fixtures/multi_anon_binder_order.module"
    first = "(BiLam (lam x (lam y x)))"
    second = "(BiLam (lam x (lam y y)))"
    for theory in ("Named", "NamelessMulti", "NamelessCurried"):
        page = f"{grouped}#{theory}"
        for fn, wanted, other in [(first, first, second), (second, second, first)]:
            subject = f"(BiApp {fn} {first} {second})"
            verify(page, subject, f"(dia (is {wanted}))", "established")
            verify(page, subject, f"(dia (is {other}))", "refuted")
    named = folder / "Named.module"
    named.write_text(run(*binary, "--ntt-module", grouped))
    formed = json.loads(run(*binary, "--ntt", named))
    [port] = next(c["arguments"] for c in formed["constructors"] if c["head"] == "built:BiLam")
    assert port["binder_names"] == ["x", "y"] and port["domains"] == ["ObjTerm", "ObjTerm"]
    nested = "tests/tcalc/modules/names/NestedTests.module"
    assert "freshness condition" in run(*binary, "--ntt", nested + "#NamelessNamed", ok=False)
    assert '(rewrite "Go"' in run(*binary, "--transform", nested + "#NamedNameless")
    assert "repeated binder" in run(*binary, "--ntt", "tests/tcalc/modules/names/Slots.module#ShadowSame", ok=False)

    # A user judgment called empty is still an ordinary premise.
    collections = "tests/tcalc/judgment_collections.module"
    verify(collections, "(bag)", "(judges (empty ?))", "established")
    verify(collections, "(bag Dot)", "(judges (empty ?))", "refuted")

    # Returning the remainder gives the actual structural type. It keeps
    # both occurrences, a nested step proof, and a distinct predicate sort.
    unpack = "tests/tcalc/name_sorts.module#UnpackedDeclared"
    untyped = "(dia (under Go (rule Give)) (split bag (single bag (is B)) (single bag (is B))))"
    sorted_query = "(dia:Go (split:BagOfT (single:BagOfT (built:B)) (single:BagOfT (built:B))))"
    plain = verify(unpack, "(Box A)", untyped, "established")
    formed = verify(unpack, "(Box A)", sorted_query, "established")
    assert formed["predicate_sort"] == "PredT" and plain["observations"] == formed["observations"]
    verify(unpack, "(Box A)", "(dia:Go (empty:BagOfT))", "refuted")
    verify(unpack, "(Box A)", "(dia (box bot))", "established")
    assert "ill-sorted" in run(*binary, unpack, "(dia:Go (box:Give top:T))", "(Box A)", ok=False)
    [edge] = formed["observations"][0]["edges"]
    assert '(prove (sorts "T" (HashBag "T"))' in edge
    unpack_image = json.loads(run(*binary, "--ntt", unpack))
    [sort] = unpack_image["structural_sorts"]
    assert sort["carrier"] == unpack_image["rules"][1]["target"] and sort["alias"] == "BagOfT"
    saved = folder / "Remainder.module"
    saved.write_text(run(*binary, "--ntt-module", unpack))
    assert json.loads(run(*binary, "--ntt", saved))["theory"] == "Predicates"
    if "--oslf" in binary:
        proof = folder / "remainder.tcalc"
        for label, expected in [("Give", "checked"), ("Go", "invalid-witness")]:
            claim = edge[6:-1].replace('rewrite "Give"', f'rewrite "{label}"')
            proof.write_text(unpack_image["transform"] + f"(check-proof {claim})\n")
            assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof " + expected + " ")

    # A missing parameter has to have a value. A local binder, an atom
    # in the question or an extension of the signature can provide it.
    scoped = root / "Availability.module"
    absent = verify(scoped, "(Test A)", "(dia top)", "refuted")
    assert absent["observations"][0]["complete"]
    verify(scoped, "(Test A)", "(dia top)", "suspended", "work=1")
    opened = verify(scoped, "(Bind (lam x (Test A)))", "(dia (is (Bind (lam y Done))))", "established")
    assert '(inhabitant (scope (sorts "E") (lam ^0)))' in opened["observations"][0]["edges"][0]
    named = verify(scoped, "(Test (Seen (fvar v)))", "(dia (is Done))", "established")
    assert '(inhabitant ((Free "E") "var:v"))' in named["observations"][0]["edges"][0]
    verify(f"{scoped}#Extended", "(Test A)", "(dia (is Done))", "established")
    for theory in ("Cyclic", "Mutual", "Growing", "Isolated"):
        empty = verify(f"{scoped}#{theory}", "(Test A)", "(dia (is Done))", "refuted")
        assert empty["observations"][0]["complete"]
    for theory, body in [("LocallyFilled", '("Under" (lam ("FromE" ^0)))'),
                         ("Deeper", '("Acquire" (lam ("ByKey" ^0)))'),
                         ("Ordered", '("Nest" (lam (lam ^1)))')]:
        path = f"{scoped}#{theory}"
        found = verify(path, "(Test A)", "(dia (is Done))", "established")
        [edge] = found["observations"][0]["edges"]
        assert f"(inhabitant {body})" in edge, edge
        if "--oslf" in binary:
            program = run(*binary, "--transform", path)
            proof = folder / "field.tcalc"
            for claim, expected in [(edge[6:-1], "checked"), (edge[6:-1].replace(body, '("A")'), "invalid-witness")]:
                proof.write_text(program + f"(check-proof {claim})\n")
                assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof " + expected + " ")
    for theory in ("Filled", "FilledFunction"):
        row = verify(f"tests/tcalc/hidden_moves.module#{theory}", "(Hold Zero)", "(dia (is One))", "established")
        assert "(inhabitant " in row["observations"][0]["edges"][0]
    params = "tests/tcalc/result_parameters.module#"
    verify(params + "Never", "(Hold Zero)", "(dia (is One))", "refuted")
    verify(params + "Empty", "Zero", "(dia top)", "refuted")
    verify(params + "Guess", "(Hold Zero)", "(atLeast 2 top)", "established", "work=7000")
    verify(params + "Guess", "(Hold Zero)", "(box (is (Send M)))", "refuted", "work=7000")
    # An endpoint may suggest a function body. It cannot grant a free
    # constant or turn missing evidence into a universal assertion.
    unknown = verify(params + "Guess", "(Hold Zero)", "(dia (is (Send (fvar stranger))))",
                     "suspended", "work=7000")
    assert "endpoint_searches" not in unknown["observations"][0]
    value = "(New (lam x (Send x)))"
    for theory in ("Constant", "Function"):
        asked = verify(params + theory, "Zero", f"(dia (is {value}))", "established", "work=7000")
        [listing] = asked["observations"]
        assert not listing["complete"]
        [probe] = listing["endpoint_searches"]
        assert probe["count"] and listing["targets"][probe["first"]] == probe["target"]
        edge = listing["edges"][probe["first"]]
        assert '(inhabitant (lam ("Send" ^0)))' in edge
        verify(params + theory, "Zero", f"(box (isNot {value}))", "refuted", "work=7000")
        back = verify(params + theory, value, "(before (is Zero))", "established", "work=7000")
        assert back["predecessor_witnesses"][0]["forward_edge"] == probe["first"]
        if "--oslf" in binary:
            program = run(*binary, "--transform", params + theory)
            proof = folder / "offered.tcalc"
            proof.write_text(program + f"(check-proof {edge[6:-1]})\n")
            assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof checked ")
    verify(params + "Closed", "Zero", f"(dia (is {value}))", "suspended", "work=7000")
    verify(params + "Closed", "Zero", "(dia (is (New (lam x One))))", "established", "work=7000")

    paths = root / "Paths.module"
    modes = json.loads(run(*binary, "--ntt", paths))["judgments"]
    assert {j["name"]: j["observation"] for j in modes if "observation" in j} == {
        "now": "~>", "later": "~>*", "finish": "~>*", "equal": "=",
    }
    for source in (paths, f"{paths}#Cycle"):
        for expected, goals in [
            ("established", ["now ? First", "later ? Start", "later ? Last", "finish ? Ok",
                             "equal ? Start", "arrives ?", "mayArrive ?", "next ? First"]),
            ("refuted", ["now ? Last", "equal ? Last", "later ? Stuck", "unreachable ?", "next ? Last"]),
        ]:
            for goal in goals:
                verify(source, "Start", f"(judges ({goal}))", expected)
        verify(source, "Stuck", "(judges (unreachable ?))", "established")
        verify(source, "Start", "(judges (unreachable ?))", "suspended", "work=1")
    # A reply is reachable from Last. It is not an output of a State-to-State judgment.
    verify(paths, "Last", "(judges (noStateStep ?))", "established")
    verify(f"{paths}#Cycle", "Last", "(judges (noStateStep ?))", "refuted")
    if "--oslf" in binary:
        program = run(*binary, "--transform", paths)
        job = folder / "observed-path.tcalc"

        def execute(command):
            job.write_text(program + command + "\n")
            return run(binary[0], "--lang", "tcalc", job).splitlines()

        def answers(name):
            rows = execute(f'(query {name} ("Start"))')
            return [r.split("(evidence")[0].strip() for r in rows if r.startswith("(answer ")]

        assert answers("finish") == ['(answer finish (arguments ("Ok"))']
        assert answers("later") == [f'(answer later (arguments ("{state}"))' for state in ("Start", "First", "Last")]
        rows = execute('(derive (finish ("Start") ("Ok")))')
        [proof] = [r for r in rows if r.startswith("(derivation ")]
        assert '(prove (sorts "State" "Reply") ("Start") ~>* ("Ok")' in proof
        assert execute(f"(read-judgment {proof})")[0].startswith("(judgment-proof checked (finish ")
        for altered in [proof.replace('"Continue"', '"Begin"'), proof.replace("~>*", "~>", 1)]:
            assert altered != proof
            assert execute(f"(read-judgment {altered})") == ["(judgment-proof invalid)"]

    # A name may contain a Transform word separator. Keep the whole name
    # in the evidence and keep occurrences with the same conclusion apart.
    labels = f"{dispatch}#Labels"
    for term, name in [("Visitor", "an arrival"), ("Timer", "timer)"), ("Message", "sent;message")]:
        record = verify(labels, term, "(judges (seen ?))", "established")
        [reading] = record["judgment_observations"]
        assert f"(evidence 1 {json.dumps(name)} (parents))" in reading["report"]
    if "--oslf" in binary:
        program = run(*binary, "--transform", labels)
        rows = execute('(derive (seen ("Message")))')
        assert [r for r in rows if r.startswith("(evidence ")] == [
            '(evidence 1 "sent;message" (parents))',
            '(evidence 2 "message\\"copy" (parents))',
            '(evidence 3 another-copy (parents))',
        ]
        proofs = [r for r in rows if r.startswith("(derivation ")]
        assert len(proofs) == len(set(proofs)) == 3
        for proof in proofs:
            assert execute(f"(read-judgment {proof})")[0].startswith("(judgment-proof checked (seen ")
            wrong = proof.replace('"Message"', '"Timer"')
            assert wrong != proof and execute(f"(read-judgment {wrong})") == ["(judgment-proof invalid)"]

    verify(dispatch, "(Poll Visitor Off)", "(dia (rule Queue) top)", "refuted")
    verify(dispatch, "(Poll Timer Off)", "(dia (rule Queue) top)", "suspended", "work=1")
    # A source theory cannot ask for absence on a cycle, even via the
    # rule whose applicability the computed judgment is observing.
    cyclic = folder / "Cyclic.module"
    for conditions in [
        "Judgments { can(A); } Inferences { Loop(a:A): if not can(a) then can(a); }",
        "Judgments { can(A); allowed(A); } Inferences { Loop(a:A): if not allowed(a) then can(a); "
        "Back(a:A): if can(a) then allowed(a); }",
        "Judgments { can(A); step(A) ~> (A); } Rewrites { Loop: if not can(Go) then Go ~> Stop; } "
        "Inferences { Back: if step(Go,Stop) then can(Go); }",
    ]:
        cyclic.write_text('Module Cycle { Theory T { Types { A; } Terms { A ::= "Go" | "Stop"; } '
                          + conditions + ' } theory T }')
        for question in ("(judges (can ?))", "(not (judges (can ?)))"):
            message = run(*binary, cyclic, question, "Go", "work=1600", ok=False)
            assert "depends on its caller" in message, message
    step = verify(dispatch, "(Poll Timer Off)", "(dia (rule Queue) top)", "established")
    [edge] = step["observations"][0]["edges"]
    assert "(derivation " in edge and "(computed " in edge and "(judgment " in edge
    if "--oslf" in binary:
        claim = edge[6:-1]
        bad = claim.replace('(rewrite "Queue"', '(rewrite "Now"')
        assert claim != bad
        for asked, status in [(claim, "checked"), (bad, "invalid-witness")]:
            proof = folder / "queue.tcalc"
            proof.write_text(image["transform"] + f"(check-proof {asked})\n")
            assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof " + status + " ")

    record = verify(outcomes, "Observe", "(atLeast 2 top)", "refuted")
    [listing] = record["observations"]
    assert len(set(listing["edges"])) == 2 and len(set(listing["targets"])) == 1
    verify(outcomes, "Outcome", "(atLeast 2 top)", "established")
    verify(outcomes, "Outcome", "(dia:Either:Side top:Side)", "established")
    verify(outcomes, "Outcome", "(dia:Either:Coin top:Coin)", "refuted")
    verify(outcomes, "(Toss Flip)", "(dia (is (Record Heads)))", "established")
    # A variable repeated at both ends has diagonal readings. Distinct
    # variables related by steps can have independent source and target sorts.
    bare = "tests/tcalc/modules/names/BareSides.module#"
    diagonal = bare + "StepSame"
    def pairs(file):
        [rule] = json.loads(run(*binary, "--ntt", file))["rules"]
        return [(p["source"], p["sort"], p["label"]) for p in rule["targets"]]
    same = [("T", "T", "Go:T:T"), ("S", "S", "Go:S:S")]
    assert pairs(diagonal) == pairs(bare + "StepTwo") == same
    assert pairs(bare + "StepBoth") == [(a, b, f"Go:{a}:{b}") for a in "TS" for b in "TS"]
    verify(diagonal, "A", "(dia:Go:T:T built:A)", "established")
    verify(diagonal, "C", "(before:Go:S:S built:C)", "established")
    verify(diagonal, "A", "(dia (rule Go:S:S) top)", "refuted")
    assert "ill-sorted" in run(*binary, diagonal, "(dia:Go:T:T built:C)", "A", "3", ok=False)
    excluded = verify(bare + "StepTwo", "A", "(dia (is C))", "refuted", "work=100")
    assert not excluded["observations"]
    assert excluded["excluded_sorts"] == [{"label": None, "source": "T", "target": "S"}]
    cross = "tests/tcalc/modules/names/LoneCross.module#LoneLeftPremise"
    verify(cross, "Me", "(dia (under Go:N:P (rule Step)) (is Zero))", "established")
    incoming = verify(cross, "Zero", "(before:Go:N:P built:Me)", "established")
    [witness] = incoming["predecessor_witnesses"]
    assert witness["predecessor"] == '("Me")' and witness["target"] == '("Zero")'
    verify(cross, "Zero", "(alwaysBefore:Go:N:P everyBuilt:Me)", "refuted")
    wrong = verify(cross, "Zero", "(before (rule Go:P:P) (is Me))", "refuted")
    assert wrong["excluded_sorts"] == [{"label": "Go:P:P", "source": "N", "target": "P"}]
    verify(cross, "Zero", "(before:Go:P:P top:P)", "suspended")
    formed = json.loads(run(*binary, "--ntt", typed))
    assert formed["integer_sort"] == "Index" and formed["string_sort"] == "Text"
    assert [j["name"] for j in formed["judgments"] if j.get("formation") == "Expr"] == ["agrees"]
    assert '(telescope "Token"' in formed["transform"] and '(congruence "Token"' not in formed["transform"]
    verify(typed, "Digit", "(judges (agrees ? ? Natural))", "established")
    verify(typed, "Digit", "(judges (agrees ? ? Flag))", "refuted")
    verify(typed, '(Token "X" 12345678901234567890123 (vec Flag))',
           "(built:Token top:Text top:Index (single:VecOfKind top:Kind))", "established")
    for term in ['(Token "X" nope (vec Flag))', '(Token "X" 0 (vec Digit))']:
        assert "closed term" in run(*binary, typed, "top", term, ok=False)
    print("Lexical scopes, checked absence, sort-changing premises and formation judgments passed")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oslf", type=Path)
    parser.add_argument("cesta", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    binary = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    root = Path("tests/tcalc/modules")
    coins = root / "oslf/Coins.module"
    lam = root / "gslt/FullLambda.module"
    levels = root / "oslf/Levels.module"
    spinner = root / "oslf/Spinner.module"

    def ask(file, query, term, *settings):
        return [json.loads(row) for row in run(*binary, file, query, term, *settings).splitlines()]

    image = json.loads(run(*binary, "--ntt", coins))
    assert [(r["source"], r["target"]) for r in image["rules"]] == [("Coin", "Side")] * 3
    assert image["rules"][-1]["holes"] == [{"path": [0], "sort": "Side"}]
    assert image["transform"] == run(*binary, "--transform", coins)
    assert image["coverage"]["adequacy_claimed"] is False
    scoped = Path("tests/oslf/ScopedOutput.module")
    for k, wanted in [(1, "established"), (0, "refuted")]:
        target = f"(Lam (lam (Lam (lam (bvar {k})))))"
        result = ask(scoped, f"(dia (is {target}))", "(Lam (lam (f (bvar 0))))", "4")[0]
        assert result["answer"] == wanted and "(lam ^1)" in result["observations"][0]["edges"][0]
    assert ask(coins, "(dia (is T))", "(Show T)")[0]["answer"] == "established"
    assert ask(coins, "(box (is H))", "Toss")[0]["answer"] == "refuted"
    assert ask(coins, "(before top)", "Z")[0]["answer"] == "refuted"
    assert ask(coins, "(atLeast 2 top)", "Toss")[0]["answer"] == "established"
    assert ask(coins, "(someOf Coin (box bot))", "Toss")[0]["answer"] == "refuted"
    assert ask(coins, "(everyOf Coin (dia top))", "Toss")[0]["answer"] == "established"
    assert ask(coins, "(box bot)", "Toss", "1", "work=5")[0]["answer"] == "suspended"
    assert ask(coins, "(dia top)", "Toss", "1", "work=5")[0]["answer"] == "suspended"
    partial = ask(coins, "(dia top)", "Toss", "1", "work=19")[0]
    assert partial["answer"] == "established" and not partial["observations"][0]["complete"]
    assert len(partial["observations"][0]["edges"]) == 1
    for q, p in [("top", "(Show Z)"), ("top", "(bvar 0)"), ("(dia (rule Bogus) top)", "H"),
                 ("(mu X (not X))", "Toss"), ("(mu X Y)", "Toss"), ("(and top)", "H")]:
        assert "at byte" in run(*binary, coins, q, p, ok=False)
    reach = "(mu X (or (is High) (dia X)))"
    resumed = ask(levels, reach, "Low", "0", "1", "2")
    assert [r["answer"] for r in resumed] == ["suspended", "suspended", "established"]
    assert resumed[-1] == ask(levels, reach, "Low", "2")[0]
    assert ask(levels, "(box bot)", "High")[0]["answer"] == "established"
    assert ask(levels, "(alwaysBefore bot)", "High")[0]["answer"] == "refuted"
    assert ask(spinner, "(nu X (dia X))", "Loop")[0]["answer"] == "established"
    [total] = ask(spinner, "(nu X (dia X))", "(Grow Z)")
    assert total["answer"] == "established" and total["serial_sort"] == "State"
    recurrence = "(nu X (mu Y (or (and (is Loop) (dia X)) (dia Y))))"
    [escaping] = ask(spinner, recurrence, "(Grow Z)", "3")
    assert escaping["answer"] == "refuted"
    assert escaping["inductive_prefix"]["pattern"] == ["Grow", None]
    assert escaping["inductive_prefix"]["rules"]["Growth"] == "preserves"
    assert ask(spinner, recurrence, "Loop", "3")[0]["answer"] == "established"
    triple = "(Lam (lam (App (App (bvar 0) (bvar 0)) (bvar 0))))"
    [growing] = ask(lam, "(nu X (dia X))", f"(App {triple} {triple})")
    assert growing["answer"] == "established" and "reactive_embedding" in growing
    assert ask(lam, "(dia (under LamBody (rule Beta)) (is (Lam (lam (bvar 0)))))",
               "(Lam (lam (App (Lam (lam (bvar 0))) (bvar 0))))")[0]["answer"] == "established"
    assert ask(lam, "(dia (in h (App (fvar h) Ok) any) (is Ok))", "(Lam (lam (bvar 0)))")[0]["answer"] == "established"
    rho = root / "gslt/ImportingRho.module"
    allocation = root / "gslt/RhoWithNew.module"
    comm = "(bag (PInput (NQuote PZero) (lam PZero)) (POutput (NQuote PZero) PZero))"
    assert ask(rho, "(dia (is PZero))", comm)[0]["answer"] == "established"
    assert ask(allocation, "(dia top)", f"(Config World0 {comm})")[0]["answer"] == "established"
    fresh = "(Config World0 (PNew (lam PZero)))"
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        # The attached issuer supplies exactly this extension. Remove
        # only that strategy to expose the underlying open premise.
        (folder / "Rho.module").write_text((allocation.parent / "Rho.module").read_text())
        unissued = folder / allocation.name
        unissued.write_text("\n".join(line for line in allocation.read_text().splitlines()
                                       if "Strategy Supply" not in line))
        assert unissued.read_bytes() != allocation.read_bytes()
        for q, expected in [("(dia top)", "established"), ("(box bot)", "refuted")]:
            assert ask(allocation, q, fresh)[0]["answer"] == expected
            [unresolved] = ask(unissued, q, fresh)
            assert unresolved["answer"] == "suspended" and not unresolved["observations"][0]["complete"]
        base = folder / "base"
        base.mkdir()
        (base / "Leaf.module").write_text(levels.read_text())
        (base / "Mid.module").write_text('import "Leaf.module" as l\n'
                                        'Module Middle { Theory T() { l.Levels() } theory T() }')
        outer = folder / "Outer.module"
        outer.write_text('/- nested relative imports -/\nimport "base/Mid.module" as m\n'
                         'Module Outer { theory m.T() }')
        assert ask(outer, reach, "Low")[0]["answer"] == "established"
        (base / "Leaf.module").write_text('import "../Outer.module" as o\n' + levels.read_text())
        assert "cyclic" in run(*binary, "--ntt", outer, ok=False)
        vocabulary = folder / "Predicates.module"
        vocabulary.write_text(run(*binary, "--ntt-module", coins))
        signature = {r["head"]: r for r in json.loads(run(*binary, "--ntt", vocabulary))["constructors"]}
        assert signature["dia:Reveal"]["arguments"][0]["sort"] == "PredSide"
        assert signature["dia:Reveal"]["result"] == "PredCoin"
        assert signature["alwaysBefore:Reveal"]["result"] == "PredSide"
        assert signature["nu:Coin"]["arguments"][0]["binds"] == "PredCoin"
        if args.host:
            proof = folder / "check.tcalc"
            [report] = ask(coins, "(dia top)", "Toss")
            for edge in report["observations"][0]["edges"]:
                assert edge.startswith("(edge (prove ") and edge.endswith(")")
                claim = edge[6:-1]
                program = image["transform"] + f"(check-proof {claim})\n"
                proof.write_text(program)
                assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof checked ")
                wrong = claim.replace("TossH", "TossT") if "TossH" in claim else claim.replace("TossT", "TossH")
                proof.write_text(image["transform"] + f"(check-proof {wrong})\n")
                assert run(binary[0], "--lang", "tcalc", proof).startswith("(proof invalid-witness ")
        changed = folder / "Coins.module"
        changed.write_text(coins.read_text().replace('TossT : "Toss" ~> "T"', 'TossT : "Toss" ~> "H"'))
        duplicate = ask(changed, "(atLeast 2 top)", "Toss")[0]
        assert duplicate["answer"] == "refuted" and len(duplicate["observations"][0]["edges"]) == 2, duplicate
        assert ask(changed, "(dia (rule TossT) (is H))", "Toss")[0]["answer"] == "established"
        changed.write_text(coins.read_text().replace('"Reveal" . s:Side |- "Show"(s) ~> s;', ''))
        assert ask(changed, "(everyOf Coin (dia top))", "Toss")[0]["answer"] == "refuted"
        assert ask(changed, "(someOf Coin (box bot))", "Toss")[0]["answer"] == "established"
        changed.write_text(coins.read_text().replace('"Reveal" . s:Side', '"Reveal" . s:Nat'))
        assert "inconsistently sorted" in run(*binary, "--ntt", changed, ok=False)
        changed.write_text(lam.read_text().replace('~> [argument/#0]body', '~> "Err"'))
        assert ask(changed, "(nu X (and (isNot Err) (box X)))", "(App (Lam (lam Ok)) Ok)")[0]["answer"] == "refuted"
        graph_checks(binary, folder)
        protocol_checks(binary, args.cesta.resolve(), folder)
        protocol_interfaces(binary, args.cesta.resolve(), folder)
        judgment_checks(binary, folder)
        capacity_checks(binary, folder)
        module_checks(binary, folder)
    print("native OSLF admission, coverage, mutations, binders and budgets passed")


if __name__ == "__main__":
    main()
