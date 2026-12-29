"""Check compiled observers against ExportPrivateCallControls' source receipts."""
# Parked with rulec (2026-12-09): its observers are built by tools/rulec/build_private_call_observer.py, which is parked.

import json
from itertools import product
from pathlib import Path
import subprocess
import sys

from check_local_word_machines import Pending, app, evaluate, lam


class Constant(str):
    pass


def reference_term(value, swapped):
    kind, head, *children = value
    if kind in {"bound", "free"}:
        return head
    if kind == "lambda":
        return lam(reference_term(head, swapped))
    assert kind == "@", value
    if head == "Ok":
        return Constant(head)
    if head == "Lam":
        return reference_term(children[0], swapped)
    assert head == "App", value
    left, right = (reference_term(child, swapped) for child in children)
    return app(right, left) if swapped else app(left, right)


def source_form(term, swapped):
    if isinstance(term, int):
        return ["bound", term]
    if isinstance(term, Constant):
        return ["@", term]
    if isinstance(term, str):
        return ["free", term]
    if term[0] == "Lam":
        return ["@", "Lam", ["lambda", source_form(term[1], swapped)]]
    assert term[0] == "App", term
    fn, arg = (source_form(child, swapped) for child in term[1:])
    return ["@", "App", arg, fn] if swapped else ["@", "App", fn, arg]


def reference_budget(mode, term, budget, swapped):
    history = []
    try:
        value = evaluate(mode, reference_term(term, swapped), history, budget)
        status = "done"
    except Pending as waiting:
        value = waiting.args[0]
        status = "guest-pending"
    receipts = [[source_form(redex[1][1], swapped), source_form(redex[2], swapped)] for redex in history]
    return source_form(value, swapped), receipts, budget - len(history), status


def proof_key(value, read_port=None):
    _, head, *children = value
    assert head.startswith("PcProof"), value
    return [int(head.removeprefix("PcProof")), list(map(read_port or proof_key, children))]


def source_term(value, labels, depth):
    kind, head, *children = value
    if kind == "bound":
        assert not children and 0 <= head < depth, value
        return value
    assert kind == "@", value
    if head == "PcBinder":
        assert len(children) == 1, value
        return ["lambda", source_term(children[0], labels, depth + 1)]
    if head in {"PcFree", "PcAmbient"}:
        [[kind, name]] = children
        assert kind == "@", value
        if head == "PcFree":
            return ["free", bytes.fromhex(name).decode("utf-8")]
        return ["bound", depth + int(name)]
    assert head in labels, value
    return ["@", labels[head], *(source_term(child, labels, depth) for child in children)]


def scoped_proof(value, labels, depth):
    marker, head, *children = value
    assert marker == "@", value
    if head == "PcBeta":
        body, argument = children
        mark, binder, opened = body
        assert (mark, binder) == ("@", "PcBinder"), body
        return [source_term(opened, labels, depth + 1), source_term(argument, labels, depth)]
    if head == "PcBinder":
        [body] = children
        return ["lambda", scoped_proof(body, labels, depth + 1)]
    if head == "PcPremise":
        [reply] = children
        return ["premise", scoped_proof(reply, labels, depth)]
    return proof_key(value, lambda port: scoped_proof(port, labels, depth) if port[:2] == ["@", "PcPremise"]
                     else source_term(port, labels, depth))


def read_history(value, labels=None, depth=0):
    _, head, *children = value
    if head == "PcEnd":
        assert not children
        return [], []
    if head == "PcRoot":
        proof, rest = children
        proofs, visits = read_history(rest, labels, depth)
        if labels is None:
            receipt = proof_key(proof)
        else:
            receipt = scoped_proof(proof, labels, depth)
        return [receipt, *proofs], visits
    assert head == "PcVisit", value
    label, inside, rest = children
    if inside[:2] == ["@", "PcBinder"]:
        assert labels is not None, inside
        _, _, inner = inside
        first, visits = read_history(inner, labels, depth + 1)
    else:
        first, visits = read_history(inside, labels, depth)
    tail, later = read_history(rest, labels, depth)
    return [*first, *tail], [label[1], *visits, *later]


def read_answers(artifact, answers, nodes):
    labels = {f"PcCtor{i}": row["name"] for i, row in enumerate(artifact["constructors"])}
    scoped = artifact.get("scopeSort") is not None
    graph = {}

    def label(tag):
        return tag if scoped else labels.get(tag, tag)

    def term(ref):
        if isinstance(ref, int):
            return graph[ref]
        if isinstance(ref, list):
            assert scoped and len(ref) == 2 and ref[0] == "bound" and type(ref[1]) is int, ref
            return ref
        return ["@", label(ref)]

    for node, tag, fields in nodes:
        assert node not in graph
        graph[node] = ["@", label(tag), *map(term, fields)]
    decoded = []
    for value, history, *budget in answers:
        subject = term(value)
        if scoped:
            depth = 0
            if budget and budget[1] == "guest-pending":
                while subject[:2] == ["@", "PcBinder"]:
                    _, _, subject = subject
                    depth += 1
            decoded.append((source_term(subject, labels, depth), read_history(term(history), labels), *budget))
        else:
            assert not budget, budget
            decoded.append((subject, read_history(term(history))))
    return decoded


def query_words(test):
    operation = "observe-private-calls"
    budgeted = "observe-private-calls-budgeted"

    def args(case, limit):
        return [case["sortCode"], limit, *case["inputCode"]]

    cases = test["fixtures"]
    if test["mode"] == "Watch":
        return [(f"work-{limit}", operation, args(cases[0], limit)) for limit in (0, 1, 64, 128, 256, 512)]
    queries = [(case["name"], operation, args(case, 10000)) for case in cases if not case.get("budgetOnly")]
    queries.append(("zero-work", operation, args(cases[0], 0)))
    artifact = test["artifact"]
    if artifact.get("scopeSort") is not None:
        constructors = [row["name"] for row in artifact["constructors"]]
        sort = artifact["scopeSort"]
        lam = constructors.index("Lam")
        queries += [("dangling-local", operation, [sort, 0, "bound:0"]),
                    ("missing-binder", operation, [sort, 0, lam, "bound:0"]),
                    ("escaping-closure", operation, [sort, 0, "binder", "bound:0"]),
                    ("bad-name-encoding", operation, [sort, 0, "free:ff"])]
        if "swapped" in test:
            queries += [(f"budget-{budget}/{case['name']}", budgeted, [sort, 10000, budget, *case["inputCode"]])
                        for case in cases for budget in (0, 1, 2, 4)]
            beta = next(case for case in cases if case["name"] == "beta")
            queries.append(("beta-work-cut", budgeted, [sort, 1, 1, *beta["inputCode"]]))
    if test["mode"] in {"RightFirst", "LeftFirst"}:
        names = [entry["name"] for entry in artifact["constructors"]]
        pair, alpha, lift = map(names.index, ("Pair", "Alpha", "Lift"))
        item = artifact["sorts"].index("Item")
        term = artifact["sorts"].index("Term")
        queries += [("wrong-root-sort", operation, [item, 100, pair, alpha, alpha]),
                    ("wrong-field-sort", operation, [term, 0, pair, alpha, lift, alpha])]
        if not artifact.get("metered"):
            queries.append(("no-guest-meter", budgeted, [term, 100, 1, pair, alpha, alpha]))
    return queries


def run_observer(tree, cetta, output, library, test, dialect):
    queries = query_words(test)
    forms = ["!(import! &self langdef)"]
    for _, operation, word in queries:
        arguments = "LNil"
        for field in reversed(word):
            arguments = f'(LCons "{field}" {arguments})'
        forms.append(f'''!(let* (($owner (langdef:load-source-compiler {json.dumps(str(library))}))
        ($report (langdef:source-compiler-call $owner {json.dumps(operation)} {arguments}))
        ($_ (langdef:close-source-compiler $owner))) (println! $report))''')
    source = output / f"{dialect}.metta"
    source.write_text("\n".join(forms) + "\n")
    process = subprocess.run([cetta, "--lang", dialect, "--profile", "extended", "--run-contract", source],
                             cwd=tree, capture_output=True, text=True, timeout=60)
    (output / f"{dialect}.out").write_text(process.stdout)
    (output / f"{dialect}.err").write_text(process.stderr)
    assert process.returncode == 0, process.stderr
    replies = []
    for line in process.stdout.splitlines():
        if line.startswith('"['):
            replies.append(json.loads(json.loads(line)))
        elif line.startswith('["'):
            replies.append(json.loads(line))
    assert len(queries) == len(replies), (process.stdout, process.stderr)
    return {name: reply for (name, _, _), reply in zip(queries, replies, strict=True)}


def verify(test, replies):
    artifact = test["artifact"]
    if test["mode"] == "Watch":
        expected = test["fixtures"][0]["expected"]
        counts, sizes = [], []
        for limit in (0, 1, 64, 128, 256, 512):
            status, charged, answers, nodes = replies[f"work-{limit}"]
            assert status == "pending" and charged == limit
            words = [[value, history] for value, (history, _) in read_answers(artifact, answers, nodes)]
            assert words == expected[:len(words)]
            counts.append(len(words))
            sizes.append(len(nodes))
        assert counts[-1] > counts[2] > 0
        assert sizes[-1] < sum(len(proof) for _, proof in expected[:counts[-1]])
        return f"pending prefixes {counts}, term graph sizes {sizes}"

    count = 0
    cases = [case for case in test["fixtures"] if not case.get("budgetOnly")]
    for case in cases:
        name = case["name"]
        status, _, answers, nodes = replies[name]
        assert status == "table-closed", (name, status)
        decoded = read_answers(artifact, answers, nodes)
        assert [[value, history] for value, (history, _) in decoded] == case["expected"], (name, decoded)
        count += len(decoded)
        if name == "pair-value-after-closed-miss":
            pair = next(i for i, row in enumerate(artifact["constructors"]) if row["name"] == "Pair")
            order = (1, 0) if test["mode"] == "RightFirst" else (0, 1)
            assert decoded[0][1][1] == [f"PcPort{pair}_{j}" for j in order]
        if name == "skip-effect":
            assert decoded[0][0] == ["@", "False"]
            ordinals = [step[0] for step in decoded[0][1][0]]
            assert ordinals == ([2, 1] if test["mode"] == "Eager" else [1])
        if name == "root-before-hit":
            assert len(decoded) == 4 and all(not visits for _, (_, visits) in decoded)
        if name == "root-miss-visits":
            pair = next(i for i, row in enumerate(artifact["constructors"]) if row["name"] == "Pair")
            assert len(decoded) == 2
            assert all(visits == [f"PcPort{pair}_1", f"PcPort{pair}_0"] for _, (_, visits) in decoded)
        if name == "returned-guard":
            pair = next(i for i, row in enumerate(artifact["constructors"]) if row["name"] == "Pair")
            assert decoded == [(["@", "Pair", ["@", "Beta"], ["@", "Alpha"]], ([[3, []]], [f"PcPort{pair}_1"]))]
        if name == "guard-skips-loop":
            pair = next(i for i, row in enumerate(artifact["constructors"]) if row["name"] == "Pair")
            assert decoded == [(["@", "Pair", ["@", "Loop"], ["@", "Alpha"]], ([], [f"PcPort{pair}_1"]))]
            assert not case["pending"]
        if name == "guard-takes-loop":
            assert case["pending"] and not decoded
        if name == "answer-pair":
            assert case["pending"] and len(decoded) == 2
            assert all(value == ["@", "Answer"] for value, _ in decoded)
    assert replies["zero-work"] == ["pending", 0, [], []]
    if artifact.get("scopeSort") is not None:
        for invalid in ("dangling-local", "missing-binder", "escaping-closure", "bad-name-encoding"):
            assert replies[invalid][0] == "refused", replies[invalid]
    if "swapped" in test:
        assert replies["beta-work-cut"] == ["pending", 1, [], []]
        for case in test["fixtures"]:
            for budget in (0, 1, 2, 4):
                status, _, answers, nodes = replies[f"budget-{budget}/{case['name']}"]
                wanted = reference_budget(test["mode"], case["source"], budget, test["swapped"])
                assert status == "table-closed", (test["mode"], case["name"], budget, status)
                [(value, (history, _), remaining, outcome)] = read_answers(artifact, answers, nodes)
                assert (value, history, remaining, outcome) == wanted, (
                    test["mode"], case["name"], budget, wanted, value, history, remaining, outcome)
        return f"{len(cases)} queries and {count} ordered receipts, {4 * len(test['fixtures'])} guest budgets"
    if test["mode"] in {"RightFirst", "LeftFirst"}:
        for invalid in ("wrong-root-sort", "wrong-field-sort"):
            assert replies[invalid][0] == "refused", replies[invalid]
        if not artifact.get("metered"):
            assert replies["no-guest-meter"] == ["refused", "the installed artifact has no guest meter"]
    return f"{len(cases)} queries and {count} ordered receipts"


def installed_queries(tree, cetta, output, library, dialect, queries, query_after_close=False, sort="Term"):
    calls = [f'($_ (show-result (tcalc:word-run $program {json.dumps(sort)} {json.dumps(subject)} {limit})))'
             for subject, limit in queries]
    calls.append('($closed (tcalc:word-close $program))')
    if query_after_close:
        calls += [f'($after-close (tcalc:word-run $program {json.dumps(sort)} "#0" (table 0)))',
                  '($_ (show-result $after-close))']
    bindings = "\n          ".join(calls)
    forms = f'''!(import! &self {json.dumps(str(tree / "lib/tcalc_gslt_private_calls.metta"))})
(= (show-result (tcalc:word-report $theory $mode $sort $report))
   (println! (json:stringify (JsonArray ($theory $mode $sort $report)))))
(= (show-result (tcalc:word-interrupted $reason $detail))
   (println! (json:stringify (JsonArray ((repr $reason) $detail)))))
(= (show-result (tcalc:word-invalid $reason $detail))
   (println! (json:stringify (JsonArray ((repr $reason) $detail)))))
!(let $program (tcalc:word-install {json.dumps(str(library))})
   (let* ({bindings}) checked))
'''
    source = output / f"authored-{dialect}.metta"
    source.write_text(forms, encoding="utf-8")
    process = subprocess.run([cetta, "--lang", dialect, "--profile", "extended", "--run-contract", source],
                             cwd=tree, capture_output=True, text=True, timeout=60)
    assert process.returncode == 0, (process.stdout, process.stderr)
    actual = []
    for line in process.stdout.splitlines():
        if line.startswith('"['):
            line = json.loads(line)
        if line.startswith('["'):
            actual.append(json.loads(line))
    assert len(actual) == len(queries) + query_after_close, (dialect, process.stdout, process.stderr)
    return actual


def check_authored_inputs(tree, cetta, output, library, test, replies, dialect):
    selection = test["artifact"]["selection"]
    operands = ['"Lam"(^x.x)', '? "a"']
    if test["swapped"]:
        operands.reverse()
    beta = '"App"(' + ', '.join(operands) + ')'
    nested = ['"Lam"(^y.x)', '"Ok"']
    if test["swapped"]:
        nested.reverse()
    under = '"Lam"(^x. "App"(' + ', '.join(nested) + '))'
    queries = [("#536870917", "(table 10000)"), (beta, "(limits 0 10000)"), (beta, "(limits 1 10000)"),
               ('"App"("Ok")', "(limits 1 0)"), (under, "(answers first 10000)")]
    actual = installed_queries(tree, cetta, output, library, dialect, queries, query_after_close=True)
    _, _, _, ordered = actual.pop(4)
    status, _, values, nodes = ordered
    assert status == "satisfied", ordered
    artifact = test["artifact"]
    _, _, expected_values, expected_nodes = replies["under-outer-binder"]
    assert read_answers(artifact, values, nodes) == read_answers(artifact, expected_values, expected_nodes), ordered
    expected = [[selection["theory"], selection["strategy"], "Term", replies[key]]
                for key in ("external-index", "budget-0/beta", "budget-1/beta")]
    expected += [["input-arity", "App"], ["input-reader", "expected a live parser"]]
    assert actual == expected, (dialect, actual, expected)


def check_publication_order(tree, cetta, output, library, test, dialect):
    cases = {case["name"]: case for case in test["ordered"]}
    artifact = test["artifact"]
    selection = artifact["selection"]

    def unpack(receipt):
        theory, mode, sort, report = receipt
        assert [theory, mode, sort] == [selection["theory"], selection["strategy"], "Term"]
        status, work, values, nodes = report
        answers = [[value, history] for value, (history, _) in read_answers(artifact, values, nodes)]
        return status, work, answers

    def ask(cases_and_limits):
        queries = [(cases[name]["subject"], limit) for name, limit in cases_and_limits]
        return list(map(unpack, installed_queries(tree, cetta, output, library, dialect, queries)))

    start, open_, join = (cases[name]["expected"] for name in ("Start", "Open", "Join"))
    native, closed, first, open_all, open_first, join_all, join_two, zero = ask([
        ("Start", "(table 10000)"), ("Start", "(answers all 10000)"), ("Start", "(answers first 10000)"),
        ("Open", "(answers all 800)"), ("Open", "(answers first 10000)"),
        ("Join", "(answers all 10000)"), ("Join", "(answers (take 2) 10000)"), ("Open", "(answers (take 0) 0)"),
    ])
    assert native[0] == "table-closed" and native[2] == start[1:] + start[:1], native
    assert (closed[0], closed[2]) == (cases["Start"]["status"], start), closed
    assert (first[0], first[2]) == ("satisfied", start[:1]), first
    assert open_all == (cases["Open"]["status"], 800, open_), open_all
    assert (open_first[0], open_first[2]) == ("satisfied", open_[:1]), open_first
    assert (join_all[0], join_all[2]) == (cases["Join"]["status"], join), join_all
    assert (join_two[0], join_two[2]) == ("satisfied", join[:2]), join_two
    assert zero == ("satisfied", 0, []), zero

    work = first[1]
    early, exact, retained = ask([("Start", f"(answers first {work - 1})"),
                                  ("Start", f"(answers first {work})"),
                                  ("Open", f"(answers all {open_first[1]})")])
    assert early == ("pending", work - 1, []), early
    assert exact == first, exact
    assert retained == ("pending", open_first[1], open_[:1]), retained
    return [("Start", 1, 0), ("Start", 1, work - 1), ("Start", 1, work),
            ("Start", None, 10000), ("Start", 5, 10000),
            ("Open", None, open_first[1]), ("Open", None, 800), ("Open", 0, 0),
            ("Join", None, 10000), ("Join", 2, 10000),
            # Stop an inline guest before its poll charge or after one unit.
            ("Start", None, 3), ("Join", None, 14)]


def ordered_checkpoints(tree, cetta, output, library, scheduled_library, test, dialect, requests):
    artifact = test["artifact"]
    selection = artifact["selection"]
    cases = {case["name"]: case for case in test.get("ordered", test.get("fixtures", []))}

    def request(case, quota, work, operation):
        demand = "all" if quota is None else "first" if quota == 1 else f"(take {quota})"
        return cases[case]["subject"], f"({operation} {demand} {work})"

    ordinary = [request(*query, "answers") for query in requests]
    recorded = [request(*query, "answers-checkpoint") for query in requests]
    replies = installed_queries(tree, cetta, output, library, dialect, ordinary + recorded)
    scheduled = [request(*query, "answers-schedule") for query in requests]
    roots = [request(*query, "answers-nested-roots") for query in requests]
    inline = [request(*query, "answers-root-calls") for query in requests]
    callers = [request(*query, "answers-caller-schedule") for query in requests]
    journals = installed_queries(tree, cetta, output, scheduled_library, dialect, scheduled + roots + inline + callers)
    rows = []
    schedule_rows = []
    count = len(requests)
    for (name, quota, work), plain, observed, journal, root_report, inline_report, caller_report in zip(
            requests, replies[:len(requests)], replies[len(requests):],
            journals[:count], journals[count:2*count], journals[2*count:3*count], journals[3*count:], strict=True):
        assert plain[:3] == observed[:3] == journal[:3] == root_report[:3] == inline_report[:3] == caller_report[:3] == [
            selection["theory"], selection["strategy"], "Term"]
        status, charged, answers, dag = plain[3]
        checked_status, checked_work, published, _, _, shared_dag = observed[3]
        assert [status, charged] == [checked_status, checked_work], (name, dialect, plain, observed)
        assert read_answers(artifact, answers, dag) == read_answers(artifact, published, shared_dag), (name, dialect)
        assert journal[3][0] == observed[3], (name, dialect, "schedule journal changed the ordered checkpoint")
        (root_checkpoint, root_terms), root_events = root_report[3]
        assert [root_checkpoint, root_events] == journal[3], (name, dialect, "root readback changed the schedule")
        (inline_checkpoint, inline_terms), inline_events = inline_report[3]
        assert [inline_checkpoint, inline_events] == journal[3], (name, dialect, "inline readback changed the schedule")
        (caller_checkpoint, caller_terms), caller_events = caller_report[3]
        assert [caller_checkpoint, caller_events] == journal[3], (name, dialect, "caller readback changed the schedule")
        row = {"name": name, "source": cases[name]["source"], "quota": quota, "work": work}
        rows.append({**row, "packet": observed[3]})
        schedule_rows.append({**row, "packet": journal[3], "rootTerms": root_terms,
                              "inlineTerms": inline_terms, "callerTerms": caller_terms})
    selection = {"mode": test["mode"], "swapped": test.get("swapped")}
    return {**selection, "queries": rows}, {**selection, "queries": schedule_rows}


def wave_record(case, guest, work, packet):
    return {"name": case["name"], "source": case["source"], "guest": guest,
            "work": work, "packet": packet}


def scoped_waves(test, replies):
    rows = [wave_record(case, guest, 10000, replies[f"budget-{guest}/{case['name']}"])
            for case in test["fixtures"] for guest in (0, 1, 2, 4)]
    beta = next(case for case in test["fixtures"] if case["name"] == "beta")
    rows.append(wave_record(beta, 1, 1, replies["beta-work-cut"]))
    return {"mode": test["mode"], "swapped": test["swapped"], "waves": rows}


def publication_waves(tree, cetta, output, library, test, dialect):
    cases = {case["name"]: case for case in test["ordered"]}
    requests = [(case, guest, 10000) for case in cases.values() for guest in (0, 1, 2, 4)]
    requests += [(cases["Open"], 2, work) for work in (0, 1, 8, 16, 24)]
    queries = [(case["subject"], f"(limits {guest} {work})") for case, guest, work in requests]
    reports = installed_queries(tree, cetta, output, library, dialect, queries)
    rows = []
    for (case, guest, work), (theory, mode, sort, report) in zip(requests, reports, strict=True):
        assert [theory, mode, sort] == [test["artifact"]["selection"]["theory"], test["mode"], "Term"]
        rows.append(wave_record(case, guest, work, report))
    return {"mode": test["mode"], "waves": rows}


def small_root_subjects(artifact, sort):
    constructors = artifact["constructors"]
    by_sort = {}
    for row in constructors:
        if not row["fields"]:
            by_sort.setdefault(row["sort"], []).append(json.dumps(row["name"]))
    terms = []
    for row in constructors:
        if row["sort"] != sort or any(row["binders"]):
            continue
        head = json.dumps(row["name"])
        for args in product(*(by_sort.get(field, ()) for field in row["fields"])):
            terms.append(f"{head}({', '.join(args)})" if args else head)
    return terms


def record_root_journals(tree, cetta, output, library, artifact, operation="root-journal"):
    join = '"Join"("Leaf","Leaf")'
    empty = '"Join"("Fast","Leaf")'
    queries = [(join, f"({operation} 1000)"), (join, f"({operation} 8)"),
               (empty, f"({operation} 1000)"), (join, f"({operation} 0)")]
    names = ["join", "cut", "empty", "zero"]
    if operation == "root-scans":
        queries.append((f'"Join"({join},"Leaf")', f"({operation} 1000)"))
        names.append("nested")
    corpus = [(subject, f"({operation} 1000)") for subject in small_root_subjects(artifact, artifact["sorts"].index("Term"))]
    packets = {}
    for dialect in ("he", "petta"):
        reports = installed_queries(tree, cetta, output, library, dialect, queries + corpus)
        for theory, mode, sort, _ in reports:
            assert [theory, mode, sort] == ["Data", "Publish", "Term"]
        packets[dialect] = dict(zip(names, (row[3] for row in reports[:len(names)]), strict=True))
        packets[dialect]["corpus"] = [row[3] for row in reports[len(names):]]
    assert packets["he"] == packets["petta"], packets
    return packets


def main(manifest, rulec, cetta, work, record_call_schedules=False):
    tree = Path(__file__).resolve().parents[4]

    def compile_observer(program, library, *options):
        evidence = ["--emit-call-schedule", library.with_suffix(".jsonl")] if record_call_schedules else []
        subprocess.run([sys.executable, tree / "tools/rulec/build_private_call_observer.py",
                        rulec, program, library, *options, *evidence], check=True)

    waves = {"he": [], "petta": []}
    checkpoints = {"he": [], "petta": []}
    schedules = {"he": [], "petta": []}
    for number, test in enumerate(json.loads(manifest.read_text())):
        output = work / str(number)
        output.mkdir(parents=True, exist_ok=True)
        program = output / "artifact.json"
        program.write_text(json.dumps(test["artifact"], ensure_ascii=False))
        observer = output / "observer.so"
        compile_observer(program, observer)
        scheduled = output / "schedule-observer.so"
        if "ordered" in test or "swapped" in test:
            extra = ["--root-journal"] if "ordered" in test else []
            compile_observer(program, scheduled, "--schedule-journal", *extra)
        if "ordered" in test:
            for dialect in ("he", "petta"):
                requests = check_publication_order(tree, cetta, output, observer, test, dialect)
                checkpoint, schedule = ordered_checkpoints(tree, cetta, output, observer, scheduled, test, dialect, requests)
                checkpoints[dialect].append(checkpoint)
                schedules[dialect].append(schedule)
                waves[dialect].append(publication_waves(tree, cetta, output, observer, test, dialect))
            journals = record_root_journals(tree, cetta, output, scheduled, test["artifact"])
            (work / "root-journals.json").write_text(json.dumps(journals), encoding="utf-8")
            scans = record_root_journals(tree, cetta, output, scheduled, test["artifact"], "root-scans")
            for dialect in ("he", "petta"):
                for case in ("join", "cut", "empty", "zero"):
                    assert scans[dialect][case][0][0] == journals[dialect][case]
                assert [packet[0][0] for packet in scans[dialect]["corpus"]] == journals[dialect]["corpus"]
            (work / "native-root-scans.json").write_text(json.dumps(scans), encoding="utf-8")
            print(f"{test['mode']} on HE and PeTTa, 11 ordered publication checks per dialect")
            continue
        he = run_observer(tree, cetta, output, observer, test, "he")
        petta = run_observer(tree, cetta, output, observer, test, "petta")
        assert he == petta, test["mode"]
        layout = ""
        if "swapped" in test:
            layout = " (reordered fields)" if test["swapped"] else " (declared fields)"
        print(f"{test['mode']}{layout} on HE and PeTTa, {verify(test, he)}")
        if "swapped" in test:
            for dialect, replies in (("he", he), ("petta", petta)):
                waves[dialect].append(scoped_waves(test, replies))
                requests = [("beta", 1, 10000), ("beta", None, 1), ("identity", 2, 1000),
                            ("under-outer-binder", None, 1000), ("avoid-capture", 1, 1000),
                            ("preserve-external-index", 1, 1000),
                            ("discard-omega", 1, 256), ("omega", None, 192)]
                checkpoint, schedule = ordered_checkpoints(tree, cetta, output, observer, scheduled, test, dialect, requests)
                checkpoints[dialect].append(checkpoint)
                schedules[dialect].append(schedule)
        if "caller" in test:
            profile = test["caller"]
            caller_output = output / "caller"
            caller_output.mkdir(exist_ok=True)
            caller_program = caller_output / "artifact.json"
            caller_program.write_text(json.dumps(profile["artifact"], ensure_ascii=False))
            compiled = caller_output / "observer.so"
            compile_observer(caller_program, compiled, "--schedule-journal")
            requests = [(case["name"], 1, 320) for case in profile["fixtures"]]
            for dialect in ("he", "petta"):
                checkpoint, schedule = ordered_checkpoints(
                    tree, cetta, caller_output, compiled, compiled, profile, dialect, requests)
                checkpoints[dialect].append(checkpoint)
                schedules[dialect].append(schedule)
        if test["mode"] == "Normal" and "selection" in test["artifact"]:
            for dialect in ("he", "petta"):
                check_authored_inputs(tree, cetta, output, observer, test, he, dialect)
            print(f"Normal{layout} through the installed source reader, 6 checks per dialect")
    (work / "native-waves.json").write_text(json.dumps(waves), encoding="utf-8")
    (work / "native-answer-checkpoints.json").write_text(json.dumps(checkpoints), encoding="utf-8")
    (work / "native-call-schedules.json").write_text(json.dumps(schedules), encoding="utf-8")


if __name__ == "__main__":
    record = sys.argv[-1] == "--emit-call-schedules"
    arguments = sys.argv[1:-1] if record else sys.argv[1:]
    if len(arguments) != 4:
        raise SystemExit("usage: check_private_call_artifacts.py MANIFEST RULEC CETTA WORK [--emit-call-schedules]")
    main(*(Path(value).resolve() for value in arguments), record_call_schedules=record)
