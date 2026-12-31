#!/usr/bin/env python3
"""Check goal-driven MeTTa search against Relay and both CeTTa Lean checkers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/shared_tactic.metta"


def inspect(text):
    """Read the entire tiny export. Pin the target independently of the search."""
    rows = list(map(json.loads, text.splitlines()))
    if rows[:2] != [{"meta": {"format": {"version": "3.2.0"}}},
                    {"in": 1, "str": {"pre": 0, "str": "answer"}}]:
        raise AssertionError(rows[:2])
    terms = []
    for row in rows[2:-1]:
        if row.pop("ie") != len(terms) or len(row) != 1:
            raise AssertionError(row)
        tag, value = next(iter(row.items()))
        if tag in ("forallE", "lam"):
            node = (tag, terms[value["type"]], terms[value["body"]])
        elif tag == "app":
            node = ("app", terms[value["fn"]], terms[value["arg"]])
        elif tag == "bvar":
            node = value
        elif tag == "sort" and value == 0:
            node = "Prop"
        else:
            raise AssertionError((tag, value))
        terms.append(node)
    decl = rows[-1]["thm"]
    if rows[-1] != {"thm": {"all": [1], "levelParams": [], "name": 1,
                            "type": decl["type"], "value": len(terms) - 1}}:
        raise AssertionError(decl)
    # ∀ A B C : Prop, (B → C) → (A → B) → A → C
    domains = ["Prop", "Prop", "Prop", ("forallE", 1, 1), ("forallE", 3, 3), 4]
    goal = 3
    for domain in reversed(domains):
        goal = ("forallE", domain, goal)
    if terms[decl["type"]] != goal:
        raise AssertionError(("different statement", terms[decl["type"]]))
    return text.splitlines()[:3 + decl["type"]]


def verify_export(binary, program, path, text, count, refused_line=None, reason=None):
    """Run both CeTTa implementations with every extra axiom forbidden.

    A wrong proof is refused at its line. The generated checker finds no
    proof, or it also sees that the types disagree and says TypeMismatch.
    """
    path.write_text(text)
    native = subprocess.run([binary, "--quiet", "--lang", "lean", "--profile", "sealed", path],
                            cwd=ROOT, text=True, capture_output=True, timeout=90)
    generated = subprocess.run([binary, "--no-results", "--lang", "petta",
                                "tools/check_lean_export.metta", "--reader", "json",
                                "--policy", "sealed", program, path],
                               cwd=ROOT, text=True, capture_output=True, timeout=90)
    status = 0 if refused_line is None else 1
    n = (f"(lean:accepted {count} " if status == 0 else
         f'(lean:refused "line {refused_line}:')
    reasons = (reason,) if reason else ("NotAdmitted", "TypeMismatch")
    g = ((f"(Checked (Stated {count})",) if status == 0 else
         tuple(f"(Checked (Invalid {count} {refused_line} ({why} " for why in reasons))
    if (native.returncode != status or not (native.stdout + native.stderr).startswith(n) or
            generated.returncode != status or not generated.stdout.startswith(g) or
            "(axioms ()) (aside ())" not in generated.stdout or generated.stderr):
        raise AssertionError((status, native, generated))


def change_occurrence(binary, program, path, text, rows, expr, decl, count, field, steps, change,
                      reason=None):
    """Copy one route in a shared expression. Keep every other use intact."""
    claim = rows[decl]["thm"]
    node = claim[field]
    parents = []
    for kind, child in steps:
        current = rows[expr[node]]
        parents.append((current, kind, child))
        node = current[kind][child]
    original = rows[expr[node]]
    altered = change(original)
    if altered == original:
        raise AssertionError(("unchanged mutation", original))
    # The prefix ends immediately before the theorem being tested.
    # A later declaration cannot be consulted when checking it.
    prefix = text.splitlines(keepends=True)[:decl]
    next_id = max(k for k, i in expr.items() if i < decl) + 1
    def rebuild(leaf):
        index = next_id
        suffix = [dict(leaf, ie=index)]
        for parent, kind, child in reversed(parents):
            payload = {**parent[kind], child: index}
            index += 1
            suffix.append({"ie": index, kind: payload})
        suffix.append({"thm": {**claim, field: index}})
        return "".join(prefix) + "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in suffix)

    good, bad = rebuild(original), rebuild(altered)
    verify_export(binary, program, path, good, count + 1)
    verify_export(binary, program, path, bad, count, len(bad.splitlines()), reason)


def reference_path(rows, expr, root, wanted):
    """Locate a use of one particular local definition inside a proof."""
    paths = {wanted: []}
    for node, i in expr.items():
        if node in paths:
            continue
        row = rows[i]
        for kind, child in (("app", "fn"), ("app", "arg"), ("lam", "body"),
                            ("lam", "type"), ("forallE", "type"), ("forallE", "body")):
            if kind in row and row[kind][child] in paths:
                paths[node] = [(kind, child), *paths[row[kind][child]]]
                break
    return paths[root]


def change_index(old, new):
    def edit(row):
        if row.get("bvar") != old:
            raise AssertionError(row)
        return dict(row, bvar=new)
    return edit


def read_statement(rows, expr, names, node):
    """Recover the arithmetic and binders independently of the proof writer."""
    value = rows[expr[node]]
    if "const" in value:
        ref = value["const"]
        name = names[ref["name"]]
        levels = {"Eq": [1], "Nat.rec": [1], "List": [0], "List.cons": [0],
                  "List.rec": [1, 0], "Indexed.Cells.rec": [1], "Itinerary.Path.rec": [1]}
        if ref["us"] != levels.get(name, []):
            raise AssertionError(ref)
        return name
    if "sort" in value:
        return "sort", value["sort"]
    if "bvar" in value:
        return value["bvar"]
    def child(key, field):
        return read_statement(rows, expr, names, value[key][field])
    if "app" in value:
        return child("app", "fn"), child("app", "arg")
    for key in ("forallE", "lam"):
        if key in value:
            return key, child(key, "type"), child(key, "body")
    raise AssertionError(value)


def claims_in(setup, text, expected):
    if not text.startswith(setup):
        raise AssertionError("the receiver's definitions changed")
    rows = list(map(json.loads, text.splitlines()))
    # Check every target by its resolved name and universe instantiation.
    names, expr, claims = {0: ""}, {}, []
    first = len(setup.splitlines())
    for i, row in enumerate(rows):
        if "in" in row:
            field = row.get("str", row.get("num"))
            names[row["in"]] = (names[field["pre"]] + "." +
                                str(field.get("str", field.get("i")))).lstrip(".")
        elif "ie" in row:
            expr[row["ie"]] = i
        elif "thm" in row and i >= first:
            thm = row["thm"]
            if thm["levelParams"] or thm["all"] != [thm["name"]]:
                raise AssertionError(thm)
            target = read_statement(rows, expr, names, thm["type"])
            claims.append((names[thm["name"]], target, i))
        elif i >= first or "axiom" in row or "thm" in row:
            raise AssertionError((i, row))
    # The answer writer shares syntax only. A repeated expression
    # after the fixed prelude would have an existing node identifier.
    keys = [json.dumps({k: v for k, v in row.items() if k != "ie"}, sort_keys=True)
            for row in rows[first:] if "ie" in row]
    if len(set(keys)) != len(keys):
        raise AssertionError("duplicate expression in the supplied proof graph")
    actual = [(a, b) for a, b, _ in claims]
    if actual != expected:
        raise AssertionError((expected, actual))
    return rows, expr, [i for _, _, i in claims], names


def score_calls(binary, folder, plans, expected, revised_tag="(Ordinary Rejected)",
                plain_tag="(Ordinary NoProof)", route="ThroughSum"):
    """Read each host's actual stream. A sorted bag would hide the choice order."""
    plain, factored, revised = plans
    for index, (line, tag) in enumerate((
            (plain, plain_tag), (factored, route), (revised, revised_tag))):
        start = f"[(Plan {tag} "
        if not (line.startswith(start) and line.endswith(")]")):
            raise AssertionError(line[:160])
        source = json.loads(line[len(start):-2])
        file = folder / f"score-{index}.indent.metta"
        file.write_text(source)
        scores = expected[1] if index == 2 else expected[0]
        size = len(scores)
        for dialect in ("relay", "petta"):
            order = range(size - 1, -1, -1) if dialect == "relay" else range(size)
            values = [f"(At {i} {scores[i]})" for i in order]
            want = ("[" + ", ".join(values) + "]" if dialect == "relay" else "\n".join(values)) + "\n"
            for reference, debug in ((False, "calls:weigh"), (True, "calls:weigh"), (False, "measure")):
                env = dict(os.environ, CETTA_OPEN_EQUATIONS_DEBUG=debug,
                           CETTA_MAM_MEASURE_REFERENCE="1" if reference else "0")
                p = subprocess.run([binary, "--quiet", "--lang", dialect, "--syntax", "indent", file],
                                   text=True, capture_output=True, timeout=60, cwd=ROOT, env=env)
                expected_calls = 1 if index == 1 and not reference else size
                if debug == "calls:weigh":
                    matched = p.stderr.strip() == f"open-equations body calls: weigh={expected_calls}"
                elif index != 1:
                    matched = p.stderr.strip() == "measure: no proof for operand"
                elif route == "ThroughInput":
                    lines = p.stderr.splitlines()
                    matched = (lines and lines[0].startswith("measure: outer input at step ") and
                               lines[1:] == ["measure: await first operand", "measure: first demand",
                                             *(["measure: reused"] * (size - 1))])
                else:
                    lines = p.stderr.splitlines()
                    matched = (lines and lines[0].startswith("measure: proved at step ") and
                               lines[0].endswith("constant=0 left=1 right=1") and
                               lines[1:] == [f"measure: expected operand {size - 1}",
                                             "measure: first demand", *(["measure: reused"] * (size - 1))])
                if p.returncode or p.stdout != want or not matched:
                    raise AssertionError((tag, dialect, reference, p.returncode, p.stdout, p.stderr))
    print(f"PASS: {size}, 1, {size} score calls per host, {size} in reference, both operand decisions")


def check_calls(binary, flags, example, expected, actual, ordinary):
    """Check observable answers and calls in the installed module independently."""
    for reference, counts in ((False, actual), (True, ordinary)):
        env = dict(os.environ, CETTA_OPEN_EQUATIONS_DEBUG="calls:weigh",
                   CETTA_MAM_MEASURE_REFERENCE="1" if reference else "0")
        proc = subprocess.run([binary, "--quiet", "--lang", "relay", *flags, example],
                              cwd=EXAMPLE.parent, env=env, text=True, capture_output=True,
                              timeout=180, check=True)
        log = [f"open-equations body calls: weigh={n}" for n in counts]
        if expected is None:
            expected = proc.stdout.splitlines()
        if proc.stdout.splitlines() != expected or proc.stderr.splitlines() != log:
            raise AssertionError((example, reference, proc.stdout[:1200], proc.stderr))
    return expected


def installed(binary, flags):
    good = "(Answers ((At 0 10946) (At 1 10946) (At 2 10946) (At 3 10946)))"
    edited = good.replace("1 10946", "1 28657").replace("2 10946", "2 28657")
    expected = [
        "[(Search (Defer 40 58 (Prices 18 1 10 1 1)) (Frontier 0 1 0 fifo 0))]",
        f"[(Whole (Ordinary NoProof) {good})]",
        "[(Search (Inspect 40 36 4) (Page () paused) (Frontier 0 1 0 fifo 1))]",
        f"[(Whole (Ordinary paused) {good})]",
        f"[(Whole Original {good})]",
        f"[(Whole ThroughSum {good})]",
        f"[(Whole ThroughSum {good})]",
        f"[(Whole (Ordinary (Changed Body)) {edited})]",
        "[revoked]", "[(interrupted revoked)]",
    ]
    check_calls(binary, flags, "installed_score.metta", expected, [4, 4, 4, 1, 1, 4], [4] * 6)
    print("PASS: proof skip and pause, installed calls 4, 4, 4, 1, 1, 4 and none after revocation")

    live = "[(LeanLive (Theories 1) (Theorems 1))]"
    revoked, spent = "[(interrupted revoked)]", "[(interrupted spent)]"
    good = "(Answers ((At 0 987) (At 1 987) (At 2 987)))"
    expected = [
        live, "[Kept]", "[(interrupted unauthorized)]", "[(Page ((At 0 987)) more)]",
        "[revoked]", revoked, revoked, revoked, f"[(Whole ThroughSum {good})]",
        "[(Page () paused)]", "[(Committed ())]", spent, spent,
        "[(Residual changed-arithmetic)]", "[(Withheld (Residual changed-arithmetic))]",
        "[(Evidence Checked Rejected)]", "[Rechecked]", "[Kept]", f"[(Whole ThroughSum {good})]",
        f"[(Whole ThroughSum {good})]", f"[(Whole Original {good})]",
        spent, revoked, "[cancelled]", "[cancelled]", "[revoked]", revoked, revoked, live,
    ]
    check_calls(binary, flags, ROOT / "tests/relay/score_readers.metta", expected, [1, 1, 1, 3], [3] * 4)
    print("PASS: three readers, one received theorem, independent suspension, revocation and spend")

    sizes = [1, 2, 3, 1, 2]
    states = ["Waiting", "Waiting", "Searching", "Serving", "Serving"]
    direct = [size + 1 for size in sizes]
    for grant in ([], flags):
        chosen = "ThroughSum" if grant else "(Ordinary receiver-required)"
        replies = []
        for size, state in zip(sizes, states, strict=True):
            route = chosen if state == "Serving" else "(Ordinary NoProof)"
            score = {1: 233, 2: 987, 3: 10946}[size]
            rows = " ".join(f"(At {i} {score})" for i in range(size + 1))
            replies.append(f"(Reply {state} (Whole {route} (Answers ({rows}))))")
        expected = ["[(" + " ".join(replies) + ")]", "[(LeanLive (Theories 0) (Theorems 0))]"]
        check_calls(binary, [*grant, "--syntax", "indent"], "when_to_prove.indent.metta",
                    expected, [2, 3, 4, 1, 1] if grant else direct, direct)
    print("PASS: repeated requests start and resume one search, sharing requires the receiver")


def projected(binary, flags):
    """Same ordered rows and semantic charge, fewer physical evaluations."""
    first = "[(Page ((At 0 987)) more)]"
    expected = [
        "[(Page ((At 0 987) (At 1 987) (At 2 987)) complete)]",
        "[ThroughSum]", "[(Page () more)]", "[(Page () paused)]",
        first, "[(Page ((At 1 987)) more)]", "[(Page ((At 2 987)) complete)]",
        first, "[(Withheld (Changed Body) cancelled)]",
        "[(Revised (Ordinary (Changed Body)) (Page ((At 0 987) (At 1 1597) (At 2 987)) complete))]",
        "[cancelled]", first, "[dfs]", "[watching]",
        "[(Page ((Cut Nil Nil)) more)]", "[(Page ((Cut Nil Nil)) more)]",
        "[(Page () paused)]", "[revoked]", "[(Page () (interrupted revoked))]",
        "[cancelled]", "[(interrupted revoked)]", "[cancelled]",
    ]
    for reference in (True, False):
        env = dict(os.environ, CETTA_OPEN_EQUATIONS_DEBUG="charged:weigh",
                   CETTA_MAM_CHARGED_REFERENCE="1" if reference else "0")
        proc = subprocess.run([binary, "--quiet", "--lang", "relay", *flags,
                               "projected_score.metta"], cwd=EXAMPLE.parent, env=env,
                              text=True, capture_output=True, timeout=180, check=True)
        if proc.stdout.splitlines() != expected:
            raise AssertionError(("projected rows", expected, proc.stdout))
        if reference:
            price = proc.stderr.splitlines()[0].split()[-1]
            if not price.isdigit() or int(price) <= 0:
                raise AssertionError(("missing charge", proc.stderr))
        visits = ["evaluated"] * 5 if reference else ["evaluated", "reused", "reused",
                                                      "evaluated", "evaluated"]
        if proc.stderr.splitlines() != [f"module charge: {v} {price}" for v in visits]:
            raise AssertionError(("projected charge", reference, proc.stderr))
    print("PASS: projected rows keep their charge through pause, edit, withdrawal and revocation")


def retained(run, flags, snapshots):
    """Compare every exported module with the programs exercised in both hosts."""
    original, factored, revised = snapshots
    live = "[(LeanLive (Theories 1) (Theorems 1))]"
    revoked = "[(interrupted revoked)]"
    first = "[(Page ((At 0 987)) more)]"
    paused = "[(Page () paused)]"
    checked = "[Checked]"
    expected = [
        checked, original.replace("(Ordinary NoProof)", "Original", 1), factored,
        "[ThroughSum]", paused, checked, first, "[(Page ((At 1 987) (At 2 987)) complete)]",
        live, first, "[(Evidence Checked Rejected)]", "[changed-theory]", "[((Pending))]", "[(Changed Body)]",
        "[(Withheld (Changed Body) cancelled)]",
        revised.replace("(Ordinary Rejected)", "(Ordinary (Changed Body))", 1),
        "[(Revision (Ordinary (Changed Body)) (Page ((At 0 987) (At 2 987) (At 1 1597)) complete))]",
        live, checked, "[cancelled]", "[changed-theory]", factored, "[spent]",
        paused, "[revoked]", revoked, revoked, "[cancelled]", revoked, live,
    ]
    got = run(*flags, "live_score.metta")
    if got != expected:
        raise AssertionError(("live", expected, got))
    # Execute the released source itself, after validating all outcomes
    # including the refused stale release and the refused second use.
    published = got[got.index("[spent]") - 1]
    arithmetic = "[(Residual changed-arithmetic)]"
    outside = "[(Residual outside-fragment)]"
    stale = "[(Changed Declarations)]"
    hit = "[(Page (Checked) complete)]"
    expected = [
        hit, "[(Residual unsupported-observer)]", "[(Residual expected-natural)]",
        "[Original]", "[(Residual expected-natural)]", paused,
        "[(Page ((At 0 987) (At 1 987) (At 2 987)) complete)]",
        "[(Rows 0 Original (Page ((At 0 144)) complete))]",
        "[(Rows 0 ThroughSum (Page ((At 0 144)) complete))]",
        *(f"[(Rows 1 (Ordinary {reason}) (Page ((At 0 233) (At 1 233)) complete))]"
          for reason in ("NoProof", "Rejected", "receiver-required")),
        hit, checked, "[(Page ((Residual outside-fragment)) complete)]",
        outside, outside, "[0]", checked, paused, checked, arithmetic, arithmetic,
        "[(Evidence Checked Rejected)]", checked, stale, stale,
        "[(Ordinary (Changed Declarations))]", "[(Evidence Checked Checked)]", live,
    ]
    got = run(*flags, ROOT / "tests/relay/retained_score.metta")
    if got != expected:
        raise AssertionError(("controls", expected, got))
    print("PASS: live plans, ordinary fallback, stale suffixes, changed premises and revoked authority")
    return published


def add(a, b):
    return ("Measure.plus", a), b


def mul(a, b):
    return ("Measure.times", a), b


def distributed(a, b, height, arity, reverse=False):
    """The expected statement in the target theory, using its own binder indices."""
    left = add(mul(a, height), mul(b, height))
    right = mul(add(a, b), height)
    if reverse:
        left, right = right, left
    statement = (("Eq", "Nat"), left), right
    for _ in range(arity):
        statement = ("forallE", "Nat", statement)
    return left, statement


def triples(binary, program, path, run, flags, setup):
    probes = run(*flags, ROOT / "tests/relay/score_scopes.metta")
    if probes != ["[(For f (* slot slot))]", "[(For f slot)]", "[Varying]", "[Varying]",
                  *(["[Outside]"] * 5), "[(Residual open-article)]",
                  *(["[(Residual unsupported-term)]"] * 3),
                  "[1]", "[0]", "[0]", "[0]", "[Encoded]",
                  "[(Residual unsupported-term)]", "[(Residual unsupported-term)]"]:
        raise AssertionError(("scopes", probes))
    # The receiver has no triples declaration. The live clause supplies
    # the body under both binders. Never take that body from the theorem.
    example = EXAMPLE.with_name("count_triples.metta")
    source = example.read_text()
    ordinary, edit = source.split("!(triples 1 1)", 1)
    edit = edit[edit.index("!(remove-atom"):edit.index("!(triples 1 1)")]
    names, count, raw, plain, chosen, revised = run(*flags, "-e", ordinary + """
!(bind! &article (plan:exchange &self &measure &goal &answer))
!(let (Article $keys $_) &article $keys)
!(count (reify (match &self (= (triples $x $y) $_) yes)))
!(let (Article $_ $doc) &article $doc)
!(live:ask &plain (Emit Results 2))
!(live:ask &ready (Emit Results 2))
""" + edit + "!(live:ask &ready (Emit Results 2))")
    if names != "[(plus plus-assoc times times-over-plus triples)]" or count != "[1]":
        raise AssertionError((names, count))
    text, = json.loads(raw)

    whole = add(1, 0)
    left, target = distributed(1, 0, mul(whole, whole), 2)
    rows, expr, claims, constants = claims_in(setup, text, [
        ("additionAssociates", "Measure.assoc"), ("distribute", "Measure.distribute"),
        ("factor", target)])
    verify_export(binary, program, path, text, 25)

    # Replace the left input by the right input in just one occurrence
    # on either side. A mutation inside the local lambda changes only
    # the proof's interpretation. Its independent target stays fixed.
    final = claims[-1]

    def child(node, tag, field):
        return rows[expr[node]][tag][field]

    def variable(node):
        # Descend the left operand of applications to the first binder.
        steps = []
        while "app" in rows[expr[node]]:
            op = child(node, "app", "fn")
            field = "arg" if "const" in rows[expr[op]] else "fn"
            steps.append(("app", field))
            node = child(node, "app", field)
        if rows[expr[node]].get("bvar") != 1:
            raise AssertionError(rows[expr[node]])
        return steps

    def change_first(field, steps):
        node = rows[final]["thm"][field]
        for tag, sub in steps:
            node = child(node, tag, sub)
        change_occurrence(binary, program, path, text, rows, expr, final, 24, field,
                          steps + variable(node), change_index(1, 0))

    statement = [("forallE", "body")] * 2
    change_first("type", statement + [("app", "fn"), ("app", "arg")])
    change_first("type", statement + [("app", "arg")])
    links_end = expr[rows[claims[0]]["thm"]["type"]]
    links_start = len(setup.splitlines())
    aliases = [node for node, i in expr.items() if links_start <= i < links_end
               and "lam" in rows[i] and "lam" in rows[expr[rows[i]["lam"]["body"]]]]
    alias, = aliases
    if read_statement(rows, expr, constants, alias) != ("lam", "Nat", ("lam", "Nat", left)):
        raise AssertionError("different definition under proof binders")
    occurrence = reference_path(rows, expr, rows[final]["thm"]["value"], alias)
    change_first("value", occurrence + [("lam", "body")] * 2)

    score_calls(binary, path.parent, [plain, chosen, revised], ([6765] * 3, [6765, 1597, 6765]),
                "(Ordinary (Changed Body))")
    good = "(Answers ((At 0 6765) (At 1 6765) (At 2 6765)))"
    edited = good.replace("1 6765", "1 1597")
    expected = [
        "[" + "(succ " * 8 + "zero" + ")" * 8 + "]", f"[(Whole (Ordinary NoProof) {good})]",
        f"[(Whole ThroughSum {good})]", f"[(Whole Original {good})]",
        "[" + "(succ " * 5 + "zero" + ")" * 5 + "]", "[(Changed Body)]",
        f"[(Whole (Ordinary (Changed Body)) {edited})]", "[revoked]", "[(interrupted revoked)]",
    ]
    check_calls(binary, flags, example, expected, [3, 1, 3, 3], [3] * 4)
    other = example.with_suffix(".indent.metta")
    if run("--print-syntax", "atoms", example) != run("--syntax", "indent", "--print-syntax", "atoms", other):
        raise AssertionError("different source terms in the two presentations")
    if run(*flags, "--syntax", "indent", other) != expected:
        raise AssertionError(other)
    # A checked statement whose operand still depends on both slots
    # cannot authorize sharing. A changed target must fail locally.
    # Losing a lemma outside the dependency closure leaves the plan valid.
    controls = run(*flags, "-e", ordinary + """
!(let* (((Body $body) (plan:read &self triples))
        ((Has $p $t) (plan:claim triples $body ReadBody))
        ($page (quote (Page ((Proved (Definition $t $p))) complete))))
   (CheckedOnly (plan:local triples $body $body $t $p)
                (plan:permission &self &measure triples $body $body $page)))
!(let* (((Body $body) (plan:read &self triples))
        ((Request $_f $wrong) (plan:request (quote (theorem wrong (x y : Nat)
              (== (triples x y) (times (plus x y) (plus x y))))))))
   (plan:permission &self &measure triples $body $wrong &answer))
!(live:ask &ready Current)
!(let $t (match &self (: times-comm $entry) $entry)
    (remove-atom &self (: times-comm $t)))
!(live:ask &ready Current)
!(let $t (match &self (: times-over-plus $entry) $entry)
    (remove-atom &self (: times-over-plus $t)))
!(live:ask &ready Current)
!(let $s (live:ask &ready (Open Results 2)) (live:mode $s))
""")
    if controls != ["[(CheckedOnly Checked (Ordinary varying-operand))]", "[(Ordinary Rejected)]",
                    "[Checked]", "[Checked]", "[(Changed Declarations)]", "[(Ordinary (Changed Declarations))]"]:
        raise AssertionError(("dependencies and operand checks", controls))
    print("PASS: typed triples from one live clause, both syntaxes, expanded theorem and three mutations")
    operator_triples(binary, program, path, run, flags, setup, target)


def operator_triples(binary, program, path, run, flags, setup, target):
    """Check the live infix equation and both endpoints of the transported one."""
    example = EXAMPLE.with_name("operator_triples.metta")
    other = example.with_suffix(".indent.metta")
    if run("--print-syntax", "atoms", example) != run("--syntax", "indent", "--print-syntax", "atoms", other):
        raise AssertionError("different primitive arithmetic inputs")

    def proof(answer, product="*", addition="+"):
        variable = "(idx 1) (idx 0)"
        width = f"(+ {variable})"
        result = f"({product} {width} (* ({addition} {variable}) {width}))"
        return f"[(Proof {answer} (Pi Nat (Pi Nat (Id Nat (triples {variable}) {result}))))]"

    good = "(Answers ((At 0 6765) (At 1 6765) (At 2 6765)))"
    edited = good.replace("1 6765", "1 377")
    shared = f"[(Whole ThroughSum {good})]"
    direct = f"[(Whole Original {good})]"
    revision = f"[(Whole (Ordinary (Changed Body)) {edited})]"
    expected = ["[8]", proof("Checked"), shared, direct, "[2]", proof("Rejected"),
                revision, "[revoked]", "[(interrupted revoked)]"]
    check_calls(binary, flags, example, expected, [1, 3, 3], [3, 3, 3])
    if run(*flags, "--syntax", "indent", other) != expected:
        raise AssertionError(other)

    # Read the complete sent theorem and execute the three emitted programs.
    source = example.read_text()
    ordinary, edit = source.split("!(triples 1 1)", 1)
    edit = edit[edit.index("!(remove-atom"):edit.index("!(triples 1 1)")]
    names, raw, original, chosen, revised = run(*flags, "-e", ordinary + """
!(bind! &article (plan:exchange &self &measure &goal &answer))
!(let (Article $keys $_) &article $keys)
!(let (Article $_ $doc) &article $doc)
!(live:ask &ready (Emit Work 2))
!(live:ask &ready (Emit Results 2))
""" + edit + "!(live:ask &ready (Emit Results 2))")
    if names != ("[(identity::cong identity::sym identity::trans identity::cong2 "
                  "plus plus-assoc times times-over-plus plus-path times-path)]"):
        raise AssertionError(names)
    def check_interpretation(doc, statement):
        text, = json.loads(doc)
        claims_in(setup, text, [("additionAssociates", "Measure.assoc"),
                                ("distribute", "Measure.distribute"), ("factor", statement)])
        verify_export(binary, program, path, text, 25)

    check_interpretation(raw, target)
    score_calls(binary, path.parent, [original, chosen, revised], ([6765] * 3, [6765, 377, 6765]),
                "(Ordinary (Changed Body))", "Original")

    controls = (ROOT / "tests/relay/operator_paths.metta").read_text()
    proof_one, count, wrong, doc, *responses = check_calls(
        binary, [*flags, "-e"], ordinary + controls, None, [3, 1, 3, 1, 1], [3] * 5)
    one = "[(Proof Checked (Pi Nat (Id Nat (doubled-square (idx 0)) (+ (* (idx 0) (idx 0)) (* (idx 0) (idx 0))))))]"
    if (proof_one, count, wrong) != (one, "[0]", "[(Ordinary Rejected)]"):
        raise AssertionError((proof_one, count, wrong))
    check_interpretation(doc, distributed(0, 0, 0, 1, reverse=True)[1])

    rectangles = EXAMPLE.with_name("rectangles.indent.metta").read_text()
    *steps, doc = run(*flags, "--syntax", "indent", "-e", rectangles + """
count(reify(plan:request(&goal)))
plan:exchange(&self, &measure,
    @theorem(combine, [x, y, z, `:`, Nat], area(x, z, y) == (x + y) * z), &answer)
plan:exchange(&self, &measure,
    @theorem(combine, [x, y, z, `:`, Nat], area(x, y, z) == (x + z) * y), &answer)
let Article{$_, $doc} = &article in $doc
""")
    if steps != ["[(Ordinary paused)]", "[cancelled]", "[8]", "[9]", "[(Page () paused)]",
                 "[8]", "[7]", "[(Ordinary invalidated)]", "[cancelled]", "[(Ordinary Rejected)]",
                 "[(Proof Checked (Pi Nat (Pi Nat (Pi Nat (Id Nat (area (idx 2) (idx 1) (idx 0)) "
                 "(* (+ (idx 2) (idx 1)) (idx 0)))))))]", "[Checked]", "[0]",
                 "[(Residual outside-fragment)]", "[(Ordinary Rejected)]"]:
        raise AssertionError(("three arguments and a paused edit", steps))
    check_interpretation(doc, distributed(2, 1, 0, 3)[1])
    print("PASS: live clauses and two receiving checkers at one, two and three arguments")

    want = ["[Checked]", "[Rejected]", "[Rejected]", "[Checked]", "[Checked]", "[Rejected]",
            "[(Reading Checked Rejected Checked)]", "[Rejected]",
            "[(Changed Declarations)]", proof("Residual"),
            f"[(Whole (Ordinary (Changed Declarations)) {good})]",
            "[Checked]", proof("Checked"), shared, "[(LeanLive (Theories 1) (Theorems 1))]",
            "[27]", "[18]", "[8]", proof("Rejected"), "[(Changed Body)]",
            f"[(Whole (Ordinary (Changed Body)) {good})]", "[Checked]", shared,
            "[(Changed Body)]", "[Checked]", shared,
            "[(Residual outside-fragment)]", "[Checked]", "[(Residual outside-fragment)]",
            "[(Residual outside-fragment)]", "[0]", "[(Residual changed-arithmetic)]",
            "[(Residual changed-arithmetic)]", "[Checked]",
            "[8]", proof("Residual"), "[(Residual changed-arithmetic)]", "[(Residual changed-arithmetic)]",
            "[Checked]", "[8]", "[(Residual outside-fragment)]", "[0]"]
    if responses != want:
        raise AssertionError(("arithmetic paths", responses))

    missing = ordinary.replace('!(include "natural_operators.metta")', "")
    if run(*flags, "-e", missing + "!(check-now) !(live:ask &ready (Query Results 2)) !(lean:live)") != [
            proof("Residual"), f"[(Whole (Ordinary Residual) {good})]", "[(LeanLive (Theories 0) (Theorems 0))]"]:
        raise AssertionError("missing conversion must decline before export")

    mixed = source.replace("(* $side (pairs $width))", "(times $side (pairs $width))")
    mixed = mixed.replace("(starts $l (+ $l $r))", "(starts $l (plus $l $r))")
    mixed = mixed.replace("(* (+ a b) (* (+ a b) (+ a b)))", "(times (+ a b) (* (plus a b) (+ a b)))")
    mixed_expected = expected.copy()
    for i, status in ((1, "Checked"), (5, "Rejected")):
        mixed_expected[i] = proof(status, "Ref times", "Ref plus")
    if run(*flags, "-e", mixed) != mixed_expected:
        raise AssertionError("mixed arithmetic disagrees")
    print("PASS: arithmetic by induction, mixed operators, exact goal, missing and withdrawn conversions")


def subset_statement():
    """Reconstruct both folds and the length recursion from the specification."""
    nat, numbers = "Nat", ("List", "Nat")
    zero, succ = "Nat.zero", "Nat.succ"
    one = succ, zero
    two = succ, one

    def fold(domain, base, step, major):
        motive = ("lam", domain, nat)
        ih = ("lam", (motive, 0), step)
        if domain == numbers:
            op = ("List.rec", nat)
            method = ("lam", nat, ("lam", numbers, ih))
        else:
            op = "Nat.rec"
            method = ("lam", nat, ih)
        return (((op, motive), base), method), major

    # Recursion on the first input. In the product step the multiplier
    # sits under two extra binders, at index two.
    double = fold(nat, zero, fold(nat, 0, (succ, 0), 2), two)
    inc = fold(nat, 0, (succ, 0), one)
    lhs = ("lam", numbers, fold(numbers, one, double, 0)), 0
    size = ("lam", numbers, fold(numbers, zero, inc, 0)), 0
    rhs = ("lam", nat, fold(nat, one, double, 0)), size
    return "forallE", numbers, ((("Eq", nat), lhs), rhs)


def whole(route, *scores):
    rows = " ".join(f"(At {i} {v})" for i, v in enumerate(scores))
    return f"[(Whole {route} (Answers ({rows})))]"


def sum_statement():
    """Sum(append(r,l)) = Sum(append(l,r)), with the supplied recursive bodies."""
    nat, lists = "Nat", ("List", "Nat")

    def rec(domain, result, base, rhs, arg):
        motive = ("lam", domain, result)
        ih = ("lam", (motive, 0), rhs)
        if domain == lists:
            op = ("List.rec", nat)
            method = ("lam", nat, ("lam", lists, ih))
        else:
            op = "Nat.rec"
            method = ("lam", nat, ih)
        return (((op, motive), base), method), arg

    add = rec(nat, nat, 0, ("Nat.succ", 0), 2)
    total = ("lam", lists, rec(lists, nat, "Nat.zero", add, 0))
    append_step = ("lam", lists, ((("List.cons", nat), 3), (1, 0)))
    append = rec(lists, ("forallE", lists, lists), ("lam", lists, 0), append_step, 1)
    join = ("lam", lists, ("lam", lists, (append, 0)))
    lhs, rhs = (total, ((join, 0), 1)), (total, ((join, 1), 0))
    return "forallE", lists, ("forallE", lists, ((("Eq", nat), lhs), rhs))


def sum_scores(binary, program, path, run, flags, setup):
    example = EXAMPLE.with_name("sum_scores.metta")
    source = example.read_text()
    expanded = source.replace('!(include "sum_law.metta")', EXAMPLE.with_name("sum_law.metta").read_text())
    other = example.with_suffix(".indent.metta")
    if run("--print-syntax", "atoms", "-e", expanded) != run("--print-syntax", "atoms", "--syntax", "indent", other):
        raise AssertionError("different sum programs")
    claim = ("(Pi Numbers (Pi Numbers (Id Nat (total (join-lists (idx 0) (idx 1))) "
             "(total (join-lists (idx 1) (idx 0))))))")
    before = [2584] * 4
    after = [610, 377, 233, 610]
    changed = "(Ordinary (Changed Body))"
    direct = "(Ordinary NoProof)"
    paused = "[(Page () paused)]"
    route = "ThroughInput"
    results = [paused, paused, f"[(Proof Checked {claim})]", whole(direct, *before),
               whole("Original", *before), whole(route, *before), whole(route, *([610] * 4)),
               whole(route, *before), f"[(Proof Rejected {claim})]", whole(changed, *after),
               "[revoked]", "[(interrupted revoked)]"]
    check_calls(binary, flags, example, results, [4, 4, 1, 1, 1, 4], [4] * 6)
    if run(*flags, "--syntax", "indent", other) != results:
        raise AssertionError(other)

    ordinary, edit = source.split("!(let $p &first", 1)
    edit = edit[edit.index("!(remove-atom"):edit.index("!(review)", edit.index("!(remove-atom"))]
    raw, plain, chosen, revised = run(*flags, "-e", ordinary + """
!(let (Article $_keys $doc) (plan:exchange &self &measure &goal &answer) $doc)
!(live:ask &plain (Emit Results 3))
!(live:ask &ready (Emit Results 3))
""" + edit + "!(live:ask &ready (Emit Results 3))")
    score_calls(binary, path.parent, [plain, chosen, revised], (before, after), changed, direct, route)
    text, = json.loads(raw)
    rows, expr, (last,), _ = claims_in(setup, text, [("factor", sum_statement())])
    verify_export(binary, program, path, text, 23)
    # Duplicate l in the right-hand join, leaving the proof unchanged.
    # Already l = [] and r = [1] separate the two statements.
    change_occurrence(binary, program, path, text, rows, expr, last, 22, "type",
                      [("forallE", "body")] * 2 + [("app", "arg")] * 3, change_index(0, 1),
                      reason="TypeMismatch")

    controls = (ROOT / "tests/relay/sum_scores.metta").read_text()
    bad_join = "[(Residual changed-join)]"
    three = [610] * 3
    expected = [
        "[1]", *(["[0]"] * 5), whole("(Ordinary paused)", *three),
        whole("(Ordinary receiver-required)", *three), whole(route, 144),
        whole(route, *before), whole(route, *before), whole(route, *([144] * 4)),
        whole(route, *([610] * 4)), whole(route, *before),
        "[(Stream Original (Page ((At 0 610) (At 1 610) (At 2 610)) complete))]",
        "[Original]", paused, "[(Withheld (Changed Body) cancelled)]",
        whole(changed, 233, 377, 610, 233), "[Checked]", bad_join, bad_join, "[Checked]",
        whole(route, *three), "[(Residual outside-fragment)]", "[0]",
    ]
    check_calls(binary, [*flags, "-e"], ordinary + controls, expected,
                [3, 3, 1, 1, 1, 1, 1, 1, 4, 1], [3, 3, 1, 4, 4, 4, 4, 4, 4, 3])
    print("PASS: sum over actual inputs, rotation proof, scoped endpoints and changed append")


def subset_scores(binary, program, path, run, flags, setup):
    example = EXAMPLE.with_name("subset_scores.metta")
    other = example.with_suffix(".indent.metta")
    # The benchmark includes just the law. Compare the complete
    # program to the indented presentation with the law in place.
    expanded = example.read_text().replace('!(include "subset_law.metta")',
                                           EXAMPLE.with_name("subset_law.metta").read_text())
    if run("--print-syntax", "atoms", "-e", expanded) != run("--syntax", "indent", "--print-syntax", "atoms", other):
        raise AssertionError("different source programs for choosing positions")


    claim = "(Pi Numbers (Id Nat (subsets (idx 0)) (power (len (idx 0)))))"
    before = [6765] * 4
    after = [610, 377, 233, 610]
    changed = "(Ordinary (Changed Body))"
    expected = ["[8]", "[(Page () paused)]", f"[(Proof Checked {claim})]",
                whole("(Ordinary NoProof)", *before), whole("Original", *before),
                whole("ThroughSum", *before), whole("ThroughSum", *before),
                f"[(Proof Rejected {claim})]", whole(changed, *after),
                "[revoked]", "[(interrupted revoked)]"]
    check_calls(binary, flags, example, expected, [4, 4, 1, 1, 4], [4] * 5)
    if run(*flags, "--syntax", "indent", other) != expected:
        raise AssertionError(other)

    # The order of independent declarations changes the path ordering.
    # A single use of the induction hypothesis can close either goal.
    late = expanded.replace("(existing power) (existing subsets)", "(existing subsets) (existing power)")
    if late == expanded or run(*flags, "-e", late) != expected:
        raise AssertionError("declaration order lost the proof")
    false = late.split("!(bind! &law", 1)[0].replace("(* 2 (power $k))", "(* 3 (power $k))")
    if run(*flags, "-e", false + "!(let $p &answer $p)") != ["[(Page () complete)]"]:
        raise AssertionError("changed recursion proved by induction")
    # A different fold adds two words per entry to a three-word header.
    storage = late.split("!(subsets (Cons 3", 1)[0].replace("subsets", "storage").replace("power", "width")
    storage = storage.replace("(storage Nil) 1", "(storage Nil) 3").replace("(width zero) 1", "(width zero) 3")
    storage = storage.replace("(* 2 ", "(+ 2 ") + "!(live:ask &ready (Query Results 3))"
    check_calls(binary, [*flags, "-e"], storage, [whole("ThroughSum", *([10946] * 4))], [1], [4])

    source = example.read_text()
    ordinary, edit = source.split("!(subsets (Cons 3", 1)
    edit = edit[edit.index("!(remove-atom"):edit.index("!(review)", edit.index("!(remove-atom"))]
    raw, plain, chosen, revised = run(*flags, "-e", ordinary + """
!(let (Article $_keys $doc) (plan:exchange &self &measure &goal &answer) $doc)
!(live:ask &plain (Emit Results 3))
!(live:ask &ready (Emit Results 3))
""" + edit + "!(live:ask &ready (Emit Results 3))")
    score_calls(binary, path.parent, [plain, chosen, revised], (before, after), changed)

    # A list of length zero still has one cut. A pattern with no
    # matching cuts, on the other hand, must leave the score undemanded.
    selected = (path.parent / "score-1.indent.metta").read_text()
    empty = selected.replace("let Cut{$l, $r}", "let NoCut{$l, $r}")
    if selected == empty:
        raise AssertionError("cut pattern not found")
    for language in ("relay", "petta"):
        proc = subprocess.run([binary, "--quiet", "--lang", language, "--syntax", "indent", "-e", empty],
                              cwd=ROOT, text=True, capture_output=True, check=True, timeout=30,
                              env=dict(os.environ, CETTA_OPEN_EQUATIONS_DEBUG="calls:weigh"))
        if proc.stdout or proc.stderr.splitlines() != ["open-equations body calls: weigh=0"]:
            raise AssertionError((language, proc.stdout, proc.stderr))

    text, = json.loads(raw)
    rows, expr, (last,), _ = claims_in(setup, text, [("factor", subset_statement())])
    verify_export(binary, program, path, text, 23)
    # Asking for the length itself instead of the power of that
    # length leaves the old proof and all its local definitions intact.
    def length_only(eq):
        rhs = rows[expr[eq["app"]["arg"]]]
        return dict(eq, app=dict(eq["app"], arg=rhs["app"]["arg"]))
    change_occurrence(binary, program, path, text, rows, expr, last, 22, "type",
                      [("forallE", "body")], length_only)

    controls = (ROOT / "tests/relay/subset_scores.metta").read_text()
    two = [987] * 3
    outside = "[(Residual outside-fragment)]"
    invalid = "[(Residual expected-natural)]"
    results = [
        *(whole(f"(Ordinary {why})", *two)
          for why in ("InvalidEvidence", "paused", "receiver-required", "Rejected")),
        whole("ThroughSum", 233), invalid, invalid, whole("ThroughSum", *before),
        whole("Original", *before),
        "[(Stream Original (Page ((At 0 987) (At 1 987) (At 2 987)) complete))]",
        "[Original]", "[(Page () paused)]", "[(Withheld (Changed Body) cancelled)]",
        whole(changed, *([987] * 4)), whole(changed, *([4181] * 4)),
        "[Checked]", whole("ThroughSum", *two), "[Rejected]", whole("(Ordinary Rejected)", *two),
        "[Checked]", outside, "[Checked]", outside, "[0]", "[(CheckedFormula Definition)]",
        whole("(Ordinary unlinked)", 233, 377, 610, 233),
    ]
    check_calls(binary, [*flags, "-e"], ordinary + controls, results,
                [3, 3, 3, 3, 1, 1, 4, 4, 4, 1, 3, 4], [3, 3, 3, 3, 1, 4, 4, 4, 4, 3, 3, 4])
    print("PASS: recursive values, edited fold, content-sensitive sum and checked length interpretation")


def indexed_statement():
    """Both local programs, including their recursive hypotheses."""
    typ, nat, vec = ("sort", 1), "Nat", "Indexed.Cells"
    fn = ("forallE", 1, 1)
    def app(head, *args):
        for arg in args:
            head = (head, arg)
        return head
    def bind(kind, args, body):
        for arg in reversed(args):
            body = kind, arg, body
        return body
    def lam(args, body):
        return bind("lam", args, body)
    def cells(a, n):
        return app(vec, a, n)

    # In the step, three binders k, x, xs separate the new
    # hypothesis from the ambient n and v. P is applied to k and xs.
    def recurse(a, b, base, result):
        def motive(offset):
            at = nat if b is None else cells(b + 2 + offset, 1)
            return lam([nat, cells(a + 1 + offset, 0)], at)
        ih = app(motive(3), 2, 0)
        step = lam([nat, a + 1, cells(a + 2, 1), ih], result)
        return app(vec + ".rec", a, motive(0), base, step, 1, 0)

    length = lam([typ, nat, cells(1, 0)], recurse(2, None, "Nat.zero", ("Nat.succ", 0)))
    push = app(vec + ".push", 7, 3, (6, 2), 0)
    args = [typ, typ, fn, nat, cells(3, 0)]
    mapping = lam(args, recurse(4, 3, (vec + ".empty", 3), push))
    mapped = app(mapping, 4, 3, 2, 1, 0)
    return bind("forallE", args, app("Eq", nat, app(length, 3, 1, mapped), 1))


def indexed_transport(binary, program, path, run):
    receiver = EXAMPLE.with_name("Indexed.ndjson")
    example = EXAMPLE.with_name("indexed_lean.metta")
    source = example.read_text()
    for grant, expected in (([], "receiver-required"),
                            (["--relay-input", "indexed", receiver], "text-grant-required"),
                            (["--relay-text", "indexed", receiver.with_name("Measure.ndjson")],
                             "different-receiver")):
        if run(*grant, example) != [f"[{expected}]"]:
            raise AssertionError(expected)
    flags = ["--relay-text", "indexed", receiver]
    controls = (ROOT / "tests/relay/indexed_lean.metta").read_text()
    ok, raw, wrong, mismatch, shadow, opaque, unknown, short = run(
        *flags, "-e", source + "\n!(let $doc &article $doc)\n" + controls)
    if (not ok.startswith('[(Checked (Root "preserved") ') or
            not ok.endswith('(Declarations 8) (Axioms ()))]') or
            not wrong.startswith('[(Refused "preserved" ') or
            [mismatch, shadow, opaque, unknown] != [
                "[Rejected]", "[(Residual unsupported-term)]",
                "[(Residual unsupported-dependency)]", "[(Residual unknown-definition)]"]):
        raise AssertionError((ok, wrong, mismatch, shadow, opaque, unknown))

    setup = receiver.read_text()
    text, = json.loads(raw)
    rows, expr, claims, names = claims_in(setup, text, [
        ("expanded", indexed_statement()), ("preserved", "Indexed.lengthAfterMap")])
    linked_target(rows, expr, claims)
    verify_export(binary, program, path, setup, 6)
    verify_export(binary, program, path, text, 8)
    # In the step's hypothesis P k xs, replace k by n. Both refer
    # to naturals. The held entries and the field xs do not change.
    step = [("app", "fn")] * 2 + [("app", "arg")] + [("lam", "body")] * 3
    k = step + [("lam", "type"), ("app", "fn"), ("app", "arg")]
    motive = [("lam", "body")] * 5 + [("app", "fn")] * 3 + [("lam", "body")] * 3
    body = [("forallE", "body")] * 5 + [("app", "fn"), ("app", "arg"), ("app", "arg")]
    mapping = body + [("app", "fn")] * 5 + [("lam", "body")] * 5
    for field, where in [("value", motive), ("type", mapping)]:
        change_occurrence(binary, program, path, text, rows, expr, claims[0], 6,
                          field, where + k, change_index(2, 4))

    # A true theorem about length alone can be accepted locally
    # without proving the requested equality about map.
    shorter, = json.loads(short)
    verify_export(binary, program, path, shorter, 7, len(shorter.splitlines()))
    changed = source.replace("(Universe 0 One)", "(Universe 0 0)")
    refusal, univ = run(*flags, "-e", changed + "\n!(let $doc &article $doc)")
    if not refusal.startswith('[(Refused "expanded" "conversion: different universes'):
        raise AssertionError(refusal)

    univ_text, = json.loads(univ)
    first = next(i for i, line in enumerate(univ_text.splitlines(), start=1) if "thm" in json.loads(line))
    verify_export(binary, program, path, univ_text, 6, first)
    program_text = (example.parent.parent / "length_after_map.metta").read_text()
    base = program_text.split("!(bind! &xs", 1)[0]
    for call in ["(rec.map $A $B $f $k $xs)", "(rec.length $A $k $xs)",
                 "(rec.length-is-index $A $k $xs)"]:
        edited = base.replace(call, call.replace("$k", "(succ $k)"), 1)
        if edited == base or run(*flags, "-e", edited + "\n!(let $m &m $m)") != [
                "[(Unadmitted type-mismatch)]"]:
            raise AssertionError(("recursive index", call))
    print("PASS: indexed map, both checks, recursive indices, universe and distinct target")


def route_statement(*, elaborated):
    """Expand reversal independently. Keep both children's own endpoints."""
    path, nat = "Itinerary.Path", "Nat"

    def app(head, *args):
        for arg in args:
            head = (head, arg)
        return head

    def bind(kind, args, body):
        for arg in reversed(args):
            body = kind, arg, body
        return body

    params = [nat, nat, app(path, 1, 0)]
    rev = app(path, 1, 2)
    motive = bind("lam", params, rev)
    hop = bind("lam", [nat, nat], app(path + ".hop", 0, 1))
    # The second application of P is under one more binder.
    field, ih = app(path, 2, 1), app(motive, 4, 3, 1)
    joined = bind("lam", [nat, nat, nat, field, field, ih, ih],
                  app(path + ".join", 4, 5, 6, 0, 1))
    turn = bind("lam", params, app(path + ".rec", motive, hop, joined, 2, 1, 0))
    if elaborated:
        # An Ann is exported as an application of the typed identity.
        turn = (("lam", bind("forallE", params, rev), 0), turn)
    twice = app(turn, 1, 2, app(turn, 2, 1, 0))
    return bind("forallE", params, app("Eq", app(path, 2, 1), twice, 0))


def linked_target(rows, expr, claims):
    final = rows[claims[-1]]["thm"]
    if rows[expr[final["value"]]].get("const") != {"name": rows[claims[0]]["thm"]["name"], "us": []}:
        raise AssertionError("the receiver did not use the expanded theorem")


def route_transport(binary, program, path, run):
    receiver = EXAMPLE.with_name("Itinerary.ndjson")
    example = EXAMPLE.with_name("return_trip.metta")
    source = example.read_text()
    other = example.with_suffix(".indent.metta")
    flags = ["--relay-text", "journey", receiver]
    if run("--print-syntax", "atoms", example) != run("--print-syntax", "atoms", "--syntax", "indent", other):
        raise AssertionError("route programs differ")
    controls = (ROOT / "tests/relay/return_trip.metta").read_text()
    *data, raw = run(*flags, "-e", source + "\n" + controls)
    start, probe = data[:7], data[7:]
    a, k, b = "zero", "(succ zero)", "(succ (succ zero))"
    def joined(x, y):
        return f"[(Answers ((Join {x} {k} {y} (Hop {x} {k}) (Hop {k} {y}))))]"
    paused = "[(Page () paused)]"
    if (start[:-1] != [joined(b, a), joined(a, b), paused, "[(Proof Checked)]", "[(Outside Rejected)]",
            "[(Inside (Normal (Lam (Route zero zero) (idx 0))) (Replay Checked))]"] or
            not start[-1].startswith('[(Checked (Root "preserved") ') or
            not start[-1].endswith("(Declarations 7) (Axioms ()))]") or
            run(*flags, "--syntax", "indent", other) != start):
        raise AssertionError(start)
    if probe != [f"[(Answers ((Hop {a} {b})))]", "[(Page () complete)]", "[Checked]", "[Rejected]",
                 "[(Refused changed-signature)]",
                 "[(Derived (Normal (Lam (Route zero zero) (idx 0))) (Lam (Route zero zero) (Ref cancel (idx 0))))]",
                 "[(Derived (Normal (Lam (Route zero zero) (Ref turn (idx 0)))) "
                 "(Lam (Route zero zero) (Refl (Ref turn (idx 0)))))]",
                 paused, "[Checked]", "[(Unadmitted type-mismatch)]"]:
        raise AssertionError(probe)
    setup = receiver.read_text()
    text, = json.loads(raw)
    rows, expr, claims, _ = claims_in(setup, text, [
        ("expanded", route_statement(elaborated=True)), ("preserved", "Itinerary.roundTrip")])
    linked_target(rows, expr, claims)
    verify_export(binary, program, path, setup, 5)
    verify_export(binary, program, path, text, 7)
    # Each recursive premise is printed as P #4 #3 #1. The first
    # sits under a,k,b,p,q and the second also under the first proof.
    case = [("lam", "body")] * 3 + [("app", "fn")] * 3 + [("app", "arg")]
    first = case + [("lam", "body")] * 5
    second = first + [("lam", "body")]
    end = [("lam", "type"), ("app", "fn"), ("app", "arg")]
    for tail, old, new in [(first + end, 3, 2), (second + end, 3, 4),
                           (second + [("lam", "body"), ("app", "arg")], 0, 1)]:
        change_occurrence(binary, program, path, text, rows, expr, claims[0], 5,
                          "value", tail, change_index(old, new))

    # Give the same named proposition an independently built proof.
    # This one uses the existing cong2 and its two earlier helpers.
    reply, sent = run(*flags, "-e", (ROOT / "tests/relay/return_trip_cong.metta").read_text())
    manual, = json.loads(sent)
    if reply != start[-1] or text == manual:
        raise AssertionError((reply, start[-1]))
    rows, expr, claims, _ = claims_in(setup, manual, [
        ("expanded", route_statement(elaborated=False)), ("preserved", "Itinerary.roundTrip")])
    linked_target(rows, expr, claims)
    verify_export(binary, program, path, manual, 7)
    cases = run("-e", (ROOT / "tests/relay/by_constructors.metta").read_text())
    pair = ["[Checked]", "[exhausted]"]
    if cases != pair * 2 + ["[(Residual outside-congruence)]"] * 5 + [
            "[(Residual unknown-definition)]"] + pair * 2 + ["[Checked]"]:
        raise AssertionError(cases)
    print("PASS: generated induction, two endpoints, local cancellation, changed index and three recursive fields")


def open_annotations(binary, program, path, run, flags, setup):
    # Reopening each field in isolation would give the same one-variable
    # pattern. The original binders select two different naturals.
    source = """!(include "measure_receiver.metta")
!(bind! &series (quote (
  (Claim "inner" (Statement (Pi x Nat (Pi y Nat (Id Nat (Ann Nat y) y)))) End
     (fn x (fn y (Refl y))))
  (Claim "outer" (Statement (Pi x Nat (Pi y Nat (Id Nat (Ann Nat x) x)))) End
     (fn x (fn y (Refl x)))))))
!(reading:over &measure (reading:base) &series)"""
    raw, = run(*flags, "-e", source)
    text, = json.loads(raw)
    def target(i):
        point = (("lam", "Nat", 0), i)
        return ("forallE", "Nat", ("forallE", "Nat", ((("Eq", "Nat"), point), i)))
    claims_in(setup, text, [("inner", target(0)), ("outer", target(1))])
    verify_export(binary, program, path, text, 24)
    raw, = run(*flags, "-e", source.replace("(Ann Nat x)", "(Ann Nat y)"))
    bad, = json.loads(raw)
    verify_export(binary, program, path, bad, 23, len(bad.splitlines()))


def transported(binary, program, path):
    """The original theory contains definitions of propositions, no proofs."""
    receiver = EXAMPLE.with_name("Measure.ndjson")
    setup = receiver.read_text()

    def run(*args):
        p = subprocess.run([binary, "--quiet", "--lang", "relay", *args],
                           cwd=EXAMPLE.parent, text=True, capture_output=True, timeout=90, check=True)
        if p.stderr:
            raise AssertionError(p.stderr)
        return p.stdout.splitlines()

    indexed_transport(binary, program, path, run)
    route_transport(binary, program, path, run)
    for flags, reason in (([], "receiver-required"),
                          (["--relay-input", "measure", receiver], "text-grant-required"),
                          (["--relay-text", "measure", receiver.with_suffix(".lean")], "different-receiver")):
        if run(*flags, "rotation_lean.metta") != [f"[{reason}]"]:
            raise AssertionError(reason)
    flags = ["--relay-text", "measure", receiver]
    open_annotations(binary, program, path, run, flags, setup)
    sum_scores(binary, program, path, run, flags, setup)
    subset_scores(binary, program, path, run, flags, setup)
    reply, = run(*flags, "rotation_lean.metta")
    state, judgment, raw, restored = run(*flags, "-e", """
!(include "rotation_lean.metta")
!(review &result)
!(let $doc &article (lean:check-ndjson (lean:theory sealed) $doc))
!(let $doc &article $doc)
!(remove-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(review &result)
""")
    if (state != "[(Evidence Checked Rejected)]" or
            restored != "[(Evidence Checked Checked)]" or
            reply != f"[(Transfer (Saved Checked) (Current Rejected) (Received {judgment[1:-1]}))]" or
            not judgment.startswith('[(Checked (Root "lengthRotate") ') or
            not judgment.endswith("(Declarations 27) (Axioms ()))]")):
        raise AssertionError((state, restored, judgment, reply))
    text, = json.loads(raw)
    common = [("rightZero", "Measure.plusZero"), ("rightSucc", "Measure.plusSucc"),
              ("commutes", "Measure.comm")]
    requested = common + [("lengthJoin", "Measure.lengthJoin"), ("lengthRotate", "Measure.lengthRotate")]
    rows, expr, claims, names = claims_in(setup, text, requested)
    verify_export(binary, program, path, setup, 22)
    verify_export(binary, program, path, text, 27)
    # Descend through the two outer binders and the application to the
    # list. In the step case Eq.rec must use the induction hypothesis.
    lemma, final = claims[-2:]

    # The proof brings actual recursive terms to the receiver. Only
    # the requested propositions use the receiver's named definitions.
    first = len(setup.splitlines())
    sent_names = {names[row["const"]["name"]] for row in rows[first:] if "const" in row}
    if sent_names & {"Measure.plus", "Measure.len", "Measure.join", "Measure.rotate"}:
        raise AssertionError("an expected definition replaced the supplied program")

    # The first theorem uses both the data-valued recursion of plus
    # and the proposition-valued induction that proves rightZero.
    recursors = [(i, row["const"]) for i, row in enumerate(rows)
                 if i >= len(setup.splitlines()) and "const" in row
                 and names[row["const"]["name"]] == "Nat.rec"]
    if [c["us"] for _, c in recursors] != [[0], [1]]:
        raise AssertionError(recursors)
    for (index, c), level in zip(recursors, [1, 0]):
        lines = text.splitlines(keepends=True)
        wrong = dict(rows[index], const=dict(c, us=[level]))
        lines[index] = json.dumps(wrong, separators=(",", ":")) + "\n"
        verify_export(binary, program, path, "".join(lines), 22, claims[0] + 1)

    # Change just the increment in the supplied length on the left of
    # the induction motive. Keep every other occurrence of one intact.
    def constant(node):
        row = rows[expr[node]]
        return names[row["const"]["name"]] if "const" in row else None

    one, = [i for i in range(first, claims[0]) if "app" in rows[i]
            and constant(rows[i]["app"]["fn"]) == "Nat.succ"
            and constant(rows[i]["app"]["arg"]) == "Nat.zero"]
    zero = rows[expr[rows[one]["app"]["arg"]]]["const"]
    route = reference_path(rows, expr, rows[lemma]["thm"]["value"], rows[one]["ie"])
    change_occurrence(binary, program, path, text, rows, expr, lemma, 25, "value",
                      route, lambda row: dict(ie=row["ie"], const=zero), reason="TypeMismatch")

    # Changing the shared node also changes later uses in the proof.
    # The receiver's requested declaration stays fixed in either case.
    lines = text.splitlines(keepends=True)
    lines[one] = json.dumps(dict(ie=rows[one]["ie"], const=zero), separators=(",", ":")) + "\n"
    verify_export(binary, program, path, "".join(lines), 25, lemma + 1)

    # Constructor arithmetic proves exactly the same requested statements.
    source = EXAMPLE.with_name("rotation.metta").read_text()
    ctor = source.replace("(len Nil) 0", "(len Nil) zero").replace("(+ 1 (len $xs))", "(succ (len $xs))")
    driver = EXAMPLE.with_name("rotation_lean.metta").read_text()
    old = driver.replace('!(include "rotation.metta")', ctor)
    *_, receipt, raw_ctor = run(*flags, "-e", old + "\n!(let $doc &article $doc)")
    if ctor == source or not receipt.startswith("[(Transfer (Saved Checked) (Current Rejected) "):
        raise AssertionError(receipt)
    ctor_text, = json.loads(raw_ctor)
    claims_in(setup, ctor_text, requested)
    verify_export(binary, program, path, ctor_text, 27)

    step = [("lam", "body")] * 2 + [("app", "fn"), ("app", "arg")] + [("lam", "body")] * 3
    change_occurrence(binary, program, path, text, rows, expr, lemma, 25, "value",
                      step + [("app", "arg")], change_index(0, 1))
    for index, changed, count, line in (
            (final, {"thm": dict(rows[final]["thm"], type=rows[lemma]["thm"]["type"])}, 26, final + 1),
            (final, {"thm": dict(rows[final]["thm"], value=rows[lemma]["thm"]["value"])}, 26, final + 1)):
        if changed == rows[index]:
            raise AssertionError("mutation did not change the proof request")
        lines = text.splitlines(keepends=True)
        lines[index] = json.dumps(changed, separators=(",", ":")) + "\n"
        verify_export(binary, program, path, "".join(lines), count, line)
    # A non-affine invariant, originally posed without a proof term.
    # Change only the cross coefficient from two to three after search.
    before, nine, raw, after, eleven = run(*flags, "-e", """
!(include "square_lean.metta")
!(review &answer)
!(quadratic 1 2)
!(let $doc &article $doc)
!(remove-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r))))
!(add-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (plus (times $l $r) (times $l $r)))) (times $r $r))))
!(review &answer)
!(quadratic 1 2)
""")
    if (before != "[(Evidence Checked Checked)]" or after != "[(Evidence Checked Rejected)]"
            or nine != "[" + "(succ " * 9 + "zero" + ")" * 9 + "]"
            or eleven != "[" + "(succ " * 11 + "zero" + ")" * 11 + "]"):
        raise AssertionError((before, nine, after, eleven))
    text, = json.loads(raw)
    claims_in(setup, text, common + [
        ("additionAssociates", "Measure.assoc"), ("distribute", "Measure.distribute"),
        ("swap", "Measure.swap"), ("productZero", "Measure.timesZero"),
        ("productSucc", "Measure.timesSucc"), ("productCommutes", "Measure.timesComm"),
        ("distributeRight", "Measure.distributeRight"), ("factor", "Measure.factor")])
    verify_export(binary, program, path, text, 33)
    print("PASS: rotation and quadratic proofs, fixed receiver, edited helper and wrong evidence")
    plans = run(*flags, "square_plan.metta")
    published = retained(run, flags, [plans[0], plans[1], plans[3]])
    if plans[2] != "[(Evidence Checked Rejected)]":
        raise AssertionError(plans[2])
    score_calls(binary, path.parent, [plans[0], published, plans[3]],
                ([10946] * 4, [10946, 28657, 28657, 10946]))
    triples(binary, program, path, run, flags, setup)
    installed(binary, flags)
    projected(binary, flags)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--program", type=Path, default=ROOT / "runtime/checkers/lean.inferences.tcalc")
    args = parser.parse_args()
    binary, program = args.binary.resolve(strict=True), args.program.resolve(strict=True)

    def relay(source):
        p = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", source],
                           cwd=ROOT, text=True, capture_output=True, timeout=60, check=True)
        if p.stderr:
            raise AssertionError(p.stderr)
        return p.stdout.splitlines()

    example = EXAMPLE.read_text()
    pause, found = relay(example)
    if (pause != "[(Page () paused)]" or "(Relay Checked)" not in found or
            '(Lean (Checked (Root "answer")' not in found or "(Axioms ())" not in found):
        raise AssertionError((pause, found))
    # Search sees the goal before the deliberately bad candidate exists.
    setup = example.split("!(bind! &job", 1)[0]
    good, bad, refused = relay(setup + """
!(let* (($g &goal) ($p (tactic:propose $g))) (tactic:export $g $p))
!(bind! &wrong (quote (fn a (fn b (fn c (fn f (fn g (fn x (App g (App f x))))))))))
!(let $g &goal (tactic:export $g &wrong))
!(let $g &goal (tactic:check $g &wrong))
""")
    if '(Relay Rejected) (Lean (Refused "answer"' not in refused:
        raise AssertionError(refused)
    good, bad = (json.loads(row)[0] for row in (good, bad))
    if inspect(good) != inspect(bad) or good == bad:
        raise AssertionError("changing the proof should preserve the target")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "candidate.ndjson"
        verify_export(binary, program, path, good, 1)
        verify_export(binary, program, path, bad, 0, len(bad.splitlines()))
        transported(binary, program, path)

    # Missing premise, cyclic implication, unsupported identity, repeated
    # premise and two distinct proofs sharing the same implication type.
    cases = relay(setup + """
!(take (search (tactic:propose (quote (Pi A (Sort 0) (Pi B (Sort 0) (Pi x A B)))))) 3 100000)
!(take (search (tactic:propose (quote (Pi A (Sort 0) (Pi h (Pi x A A) A))))) 3 100000)
!(take (search (tactic:propose (quote (Pi A (Sort 0) (Pi x A (Id A x x)))))) 3 100000)
!(take (search (tactic:propose (quote (Pi A (Sort 0) (Pi x A (Pi y A A)))))) 3 100000)
!(let* (($g (quote (Pi A (Sort 0) (Pi f (Pi x A A) (Pi g (Pi x A A) (Pi x A A))))))
        ($p (quote (fn A (fn f (fn g (fn x (App f (App g x))))))))
        ($q (quote (fn A (fn f (fn g (fn x (App g (App f x)))))))))
  (Same (tactic:check $g $p) (tactic:check $g $q) (car-atom (type:check (Refl $p) (Id $g $p $q)))))
""")
    if (cases[:-1] != ["[(Page () complete)]"] * 2 + [
            "[(Page ((Residual outside-fragment)) complete)]",
            "[(Page ((Lam (Lam (Lam (idx 0)))) (Lam (Lam (Lam (idx 1))))) complete)]"] or
            cases[-1].count("(Relay Checked)") != 2 or cases[-1].count("(Lean (Checked") != 2 or
            not cases[-1].endswith(" Rejected)]")):
        raise AssertionError(cases)
    print("PASS: composition from a goal, proof mutation in three checkers, scope and search controls")


if __name__ == "__main__":
    main()
