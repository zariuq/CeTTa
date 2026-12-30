"""Replay finite native claims in Relay against a receiver-supplied typed frame."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from independent import finite, forms
from structural import run

SOURCE = Path("examples/oslf/Lamp.module")
CLIENT = SOURCE.with_name("finite-replay.metta")
REQUEST = SOURCE.with_suffix(".expect").read_text()
FRAME = REQUEST.removeprefix("(Receive").split("(Expect")[0].strip()
ALL = "(forall x Button (at (var x) (box (typed Color))))"


def check(binary, folder, question, article, mode="", frame=FRAME, rounds=4, page=None):
    query, subject, expected = question
    request = folder / "receiver"
    proof = folder / "article"
    request.write_text(f'(Receive {frame} (Expect {json.dumps(query)} {json.dumps(subject)} {rounds} "{expected}"))')
    proof.write_text(article if isinstance(article, str) else json.dumps(article, indent=1))
    flags = (mode,) if mode else ()
    grants = ("--relay-fs", "page", page) if page else ()
    return run([binary], "--quiet", "--lang", "relay", "--relay-fs", "expect", request,
               "--relay-fs", "article", proof, *grants, CLIENT, *flags).strip()


def verdict(answer):
    return f'[(Checked "{answer}")]'


def native(binary, query, subject, source=SOURCE, rounds=4):
    args = (source, query, subject) if subject else ("--ask", source, query)
    return json.loads(run([binary], "--oslf", *args, str(rounds)))


def questions(binary, folder):
    positive = [
        (ALL, ""),
        ("(countOf 2 x Button (at (var x) (dia (is Blue))))", ""),
        ("(forall x Button (exists x Color (equal (var x) Red)))", ""),
        ("(forall x (where Button (dia top)) (at (var x) (box (typed Color))))", ""),
        ("(everyOf Empty bot)", ""),
        ("(implies Button top (box (typed Color)))", ""),
        ("(equal A A)", ""),
        ("(atLeast 2 (typed Color))", "A"),
        ("(atLeast 0 (typed Color))", "A"),
        ("(atLeast 2 backward (typed Button))", "Blue"),
        ("(allButFewer 2 (is Blue))", "A"),
        ("(before (is A))", "Red"),
        ("(box (rule A1) (is Red))", "A"),
        ("(dia (rule A2) (is Blue))", "A"),
        ("(or (dia (is Red)) (dia (is Blue)))", "A"),
        ("(and (dia (is Red)) (dia (is Blue)))", "A"),
        ("(box bot)", "C"),
        ("(box top)", "A"),
        ("(box (is Blue))", "B"),
        ("(dia (typed Color))", "A"),
        ("(dia (is Blue))", "A"),
        ("(holds A (and (dia (is Red)) (dia (is Blue))))", ""),
        ("(at A (and (dia (is Red)) (dia (is Blue))))", ""),
        ("(isNot A)", "B"),
        ("(untyped Color)", "B"),
    ]
    negative = [
        ("(countOf 3 x Button (at (var x) (dia (is Blue))))", ""),
        ("(forall x Button (exists y Color (at (var x) (dia (is (var y))))))", ""),
        ("(inhabited Empty top)", ""),
        ("(implies Button top (dia (is Red)))", ""),
        ("(equal A B)", ""),
        ("(not (equal A A))", ""),
        ("(atLeast 3 (typed Color))", "A"),
        ("(atLeast 2 backward (typed Button))", "Red"),
        ("(allButFewer 1 (is Blue))", "A"),
        ("(alwaysBefore (is A))", "Blue"),
        ("(dia (rule A2) (is Red))", "A"),
        ("(and (dia (is Red)) (dia (is Blue)))", "B"),
        ("(dia top)", "C"),
        ("(dia bot)", "A"),
        ("(box (is Blue))", "A"),
        ("(not (dia (is Red)))", "A"),
        ("(built A)", "B"),
        ("(atLeast 2 (is Blue))", "A"),
    ]
    answers = {}
    for expected, cases in (("established", positive), ("refuted", negative)):
        for query, subject in cases:
            record = native(binary, query, subject)
            assert record["answer"] == expected, (query, subject, record)
            question = (query, subject, expected)
            checked = check(binary, folder, question, record)
            assert checked == verdict(expected), (question, checked)
            answers[query, subject] = question, record
    print(len(positive), "positive and", len(negative), "negative finite statements checked in Relay")
    return answers


def spelling(term):
    return term if isinstance(term, str) else "(" + " ".join(map(spelling, term)) + ")"


FIXED = (
    "(mu X (or (is East) (dia X)))",
    "(nu X (and (isNot East) (box X)))",
    "(mu X (or (is East) (and (dia top) (box X))))",
    "(nu X (and (isNot East) (or (box bot) (dia X))))",
    "(mu X (box X))",
    "(nu X (dia X))",
    "(mu X (or (is East) (box X)))",
    "(nu X (and (isNot East) (dia X)))",
    "(nu X (box X))",
    "(mu X (dia X))",
    "(mu X (or (is East) (atLeast 1 X)))",
    "(nu X (atLeast 2 X))",
    "(mu X (allButFewer 2 X))",
    "(mu X (or (is East) (dia (not (not X)))))",
    "(mu X (or (box bot) (dia X)))",
    "(nu X (and (dia top) (box X)))",
    "(mu X (and (dia top) (box X)))",
    "(nu X (or (box bot) (dia X)))",
)


def fixed_matrix(binary, source, frame, edges):
    # The reference computes sets to stability. Relay receives a
    # typed frame and proof choices, with no calls to the native checker.
    program = ['!(import-as! &self oslf-evidence proof)', f'!(bind! &frame (quote {frame}))']
    outcomes = []
    for query in FIXED:
        expected = "established" if finite(edges, forms(query)[0], "West") else "refuted"
        data = native(binary, query, "West", source)
        assert data["answer"] == expected, (query, edges, data)
        packet = json.dumps(json.dumps(data))
        program.append(f'!(proof:replay &frame (Expect "{query}" "West" 4 "{expected}") {packet})')
        outcomes.append(verdict(expected))
    result = run([binary], "--quiet", "--lang", "relay", "/dev/stdin", data="\n".join(program) + "\n")
    for query, want, actual in zip(FIXED, outcomes, result.splitlines(), strict=True):
        assert want == actual, (edges, query, actual, want)


def frames(folder, places):
    # Construct both inputs from the same bits, independently of any
    # emitted evidence. Empty outgoing sets remain in the carrier.
    source = folder / "Board.module"
    declarations = " | ".join(map(json.dumps, places))
    vertices = " ".join(f'("{p}" "Place")' for p in places)
    n = len(places)
    for mask in range(1 << (n*n)):
        steps = [(a, b) for i, a in enumerate(places) for j, b in enumerate(places)
                 if mask & (1 << (n*i+j))]
        rules = "".join(f" Rule{i}: {a} ~> {b};" for i, (a, b) in enumerate(steps))
        source.write_text('Module Board { Theory Board { Types { Place; } '
                          'Terms { Place ::= ' + declarations + '; } Rewrites {' + rules + '} } theory Board }')
        links = "".join(f'("Rule{i}" "{a}" "{b}")' for i, (a, b) in enumerate(steps))
        frame = f'(Frame "Board" ("Place") ({vertices}) ({links}))'
        yield source, frame, {a: {y for x, y in steps if x == a} for a in places}


def relations(binary, folder):
    for source, frame, edges in frames(folder, ("West", "East")):
        branches = any(len(group) >= 2 for group in edges.values())
        reflexive = all(a in group for a, group in edges.items())
        for formula, expected in (
            ("(forall p Place (at (var p) (dia (is (var p)))))", reflexive),
            ("(exists p Place (at (var p) (atLeast 2 top)))", branches),
            ("(forall p Place (at (var p) (allButFewer 2 bot)))", not branches),
        ):
            want = "established" if expected else "refuted"
            record = native(binary, formula, "", source)
            assert record["answer"] == want, (edges, formula, record)
            result = check(binary, folder, (formula, "", want), record, frame=frame)
            assert result == verdict(want), (edges, formula, result)
        fixed_matrix(binary, source, frame, edges)
    print("All 16 directed relations on two points retained reflexivity, branching and its dual")
    print(16 * len(FIXED), "positive and negative fixed points agreed with independent iteration")


def fixed_controls(binary, folder):
    # A and B can keep retrying even though B has a route to C.
    # D is a real state with its own loop, unreachable from A.
    cycle = folder / "Repeat.module"
    cycle.write_text('Module Repeat { Theory Attempts { Types { K; } Terms { K ::= "A" | "B" | "C" | "D"; } '
                     'Rewrites { Enter: A ~> B; Back: B ~> A; Exit: B ~> C; Stay: D ~> D; } } theory Attempts }')
    frame = ('(Frame "Attempts" ("K") (("A" "K") ("B" "K") ("C" "K") ("D" "K")) '
             '(("Enter" "A" "B") ("Back" "B" "A") ("Exit" "B" "C") ("Stay" "D" "D")))')
    passed = denied = 0

    def accepted(query, expected, start="A", rounds=4, model=frame, source=cycle):
        nonlocal passed
        statement = (query, start, expected)
        packet = native(binary, query, start, source, rounds)
        assert packet["answer"] == expected, (query, expected, packet)
        got = check(binary, folder, statement, packet, frame=model, rounds=rounds)
        assert got == verdict(expected), (query, rounds, got, packet)
        proposal = check(binary, folder, statement, packet, "emit", model, rounds)
        assert proposal.startswith("[(Evidence ") and proposal.endswith(")]"), proposal
        term = proposal[len("[(Evidence "):-2]
        if query.startswith(("(mu ", "(nu ")):
            assert term.startswith("(Pair "), term
        assert check(binary, folder, statement, term, "term", model, rounds) == verdict(expected)
        passed += 1
        return statement, packet, term

    def rejected(statement, packet, model=frame, rounds=4, mode=""):
        nonlocal denied
        got = check(binary, folder, statement, packet, mode, model, rounds)
        assert got == "[Rejected]", (statement, got)
        denied += 1

    yes, no = "established", "refuted"
    reaches = "(mu X (or (is C) (dia X)))"
    avoids = "(nu X (and (isNot C) (box X)))"
    progress = "(mu X (or (is C) (and (dia top) (box X))))"
    persists = "(nu X (and (isNot C) (or (box bot) (dia X))))"
    for query, answer in ((reaches, yes), (avoids, no), (progress, no), (persists, yes)):
        # No path or loop is certified by inspecting the first arrow.
        partial = native(binary, query, "A", cycle, 1)
        assert partial["answer"] == "suspended" and "proof" not in partial
        rejected((query, "A", answer), partial, rounds=1)
        statement, record, term = accepted(query, answer, rounds=2)
        assert record["path"]["length"] == 2
        rejected(statement, record, rounds=1)
        rejected(statement, record, rounds=3)
        forged = deepcopy(record)
        forged["rounds"] = 1
        forged["proof"]["nodes"][-1][2] = 1
        rejected(statement, forged, rounds=1)
        opposite = no if answer == yes else yes
        rejected((query, "A", opposite), term, rounds=2, mode="term")
        forged = deepcopy(record)
        forged["answer"] = opposite
        forged["proof"]["nodes"][-1][3] = 0 if answer == yes else 2
        rejected((query, "A", opposite), forged, rounds=2)
        for mutation in ("rule", "step", "depth", "minimal", "walk", "loop"):
            altered = deepcopy(record)
            path = altered["path"]
            if mutation == "rule":
                path["steps"][-1]["rule"] = "Stay"
            if mutation == "step":
                path["steps"][-1]["to"] = '("D")'
            if mutation == "depth":
                altered["proof"]["nodes"][0][2] += 1
            if mutation == "minimal":
                path["shortest"] = not path["shortest"]
            if mutation == "walk":
                altered["proof"]["walk"][-1] += 1
            if mutation == "loop":
                path["loop_to"] = 1
            rejected(statement, altered, rounds=2)
        if query in (progress, persists):
            assert record["path"]["loop_to"] == 0
            altered = deepcopy(record)
            del altered["path"]["loop_to"]
            rejected(statement, altered, rounds=2)
        else:
            assert record["path"]["shortest"] and "loop_to" not in record["path"]

    # A changed frame invalidates a closed region even when its old
    # table and the externally supplied question remain byte-identical.
    edited = frame.replace('("Back" "B" "A")', '("Back" "B" "D")')
    for query, expected in (("(mu X (or (is D) (dia X)))", no),
                            ("(nu X (and (isNot D) (box X)))", yes)):
        statement, packet, term = accepted(query, expected)
        assert "path" not in packet and "progress" not in packet
        rejected(statement, packet, edited)
        rejected(statement, term, edited, mode="term")
        forged = deepcopy(packet)
        next(r for r in forged["observations"] if r["edges"])["complete"] = False
        rejected(statement, forged)

    # A genuine dead end at the depth limit can be checked directly.
    # Claiming terminality at A, or importing another polarity, cannot.
    for query, expected in (("(mu X (box X))", yes), ("(nu X (dia X))", no),
                            ("(mu X (dia X))", no), ("(nu X (box X))", yes)):
        statement, packet, _ = accepted(query, expected, "C", rounds=0)
        assert packet["terminal_head"] == "C"
        packet["terminal_head"] = "A"
        rejected(statement, packet, rounds=0)
    statement, packet, _ = accepted("(nu X (dia X))", yes, "D")
    assert packet["reactive_embedding"] == '("D")'
    packet["reactive_embedding"] = '("C")'
    rejected(statement, packet)

    # A seriality shortcut concerns every point of the sort. Omitting
    # a single edge to create a dead end invalidates that certificate.
    total = folder / "Total.module"
    total.write_text(cycle.read_text().replace("Stay: D ~> D;", "Stay: D ~> D; Again: C ~> D;"))
    serial = frame.replace('("Stay" "D" "D")', '("Stay" "D" "D") ("Again" "C" "D")')
    statement, packet, term = accepted("(nu X (dia X))", yes, model=serial, source=total)
    assert packet["serial_sort"] == "K"
    rejected(statement, packet)
    rejected(statement, term, mode="term")
    packet["serial_sort"] = "Other"
    rejected(statement, packet, serial)
    statement, packet, _ = accepted(reaches, no, model=FRAME, source=SOURCE)
    assert packet["absent_constructor"] == "C"
    packet["absent_constructor"] = "B"
    rejected(statement, packet, FRAME)

    # On a path to Red either of the parallel edges is a valid proof.
    to_red = "(mu X (or (is Red) (dia X)))"
    statement, packet, _ = accepted(to_red, yes, model=FRAME, source=SOURCE)
    step = packet["path"]["steps"][0]
    others = [(i, f"A{n}") for i, edge in enumerate(packet["observations"][0]["edges"])
              for n in (1, 3) if f'"A{n}"' in edge and i != step["edge"]]
    [(index, rule)] = others
    step["edge"] = packet["proof"]["walk"][0] = index
    step["rule"] = rule
    assert check(binary, folder, statement, packet, frame=FRAME) == verdict(yes)

    # Ranks need not be minimal. Their order must be strict on every
    # required edge, and their table must cover the whole reached set.
    query = "(mu X (box X))"
    statement, packet, term = accepted(query, yes, model=FRAME, source=SOURCE)
    enlarged = deepcopy(packet)
    enlarged["proof"]["ranks"] = [r + 9 for r in enlarged["proof"]["ranks"]]
    for entry in enlarged["progress"]["ranks"]:
        entry["rank"] += 9
    enlarged["progress"]["bound"] += 9
    assert check(binary, folder, statement, enlarged, frame=FRAME) == verdict(yes)
    for mutation in ("rank", "table", "bound", "bound-type", "duplicate", "move", "miss", "edge"):
        altered = deepcopy(packet)
        ranks = altered["progress"]["ranks"]
        if mutation == "rank":
            ranks[1]["rank"] = altered["proof"]["ranks"][1] = ranks[0]["rank"]
        if mutation == "table":
            ranks[0]["rank"] += 1
        if mutation == "bound":
            altered["progress"]["bound"] += 1
        if mutation == "bound-type":
            altered["proof"]["ranks"][1] = ranks[1]["rank"] = -1
        if mutation == "duplicate":
            ranks[1]["term"] = ranks[2]["term"]
        if mutation == "move":
            altered["progress"]["require_move"] = True
        if mutation == "miss":
            ranks.pop()
            altered["proof"]["ranks"].pop()
        if mutation == "edge":
            row = next(r for r in altered["observations"] if r["edges"])
            row["edges"].pop()
            row["targets"].pop()
        rejected(statement, altered, FRAME)
    # Keep the root marked but remove the decrease to the destination.
    bad = term.replace("::atMark 2", "::atMark 1", 1).replace("::marked 1", "::marked 0", 1)
    assert bad != term
    rejected(statement, bad, FRAME, mode="term")
    statement, packet, _ = accepted("(mu X (or (typed Color) (and (dia top) (box X))))",
                                    yes, model=FRAME, source=SOURCE)
    assert packet["progress"]["require_move"]
    packet["progress"]["require_move"] = False
    rejected(statement, packet, FRAME)

    # The same recursive occurrence proves itself coinductively. It
    # cannot prove itself inductively. A negative occurrence is illegal.
    _, _, self_proof = accepted("(nu X X)", yes)
    accepted("(mu X X)", no)
    for raw in ("(mu X X)", "(nu X (not X))", "(nu X (forall y (where K X) top))",
                "(mu X (implies K X top))", "(nu X (dia (not X)))", "(nu X (nu Y Y))"):
        rejected((raw, "A", yes), self_proof, mode="term")
    statement, packet, _ = accepted("(nu X (box X))", yes)
    variable = packet["proof"]["operators"].index("X") + 1
    close = next(r for r in packet["proof"]["nodes"] if r[0] == variable and len(r) == 4)
    close[3] = 0
    rejected(statement, packet)
    for query, want in (("(mu X (or (is C) (dia (rule Enter) X)))", no),
                        ("(nu X (and (isNot D) (alwaysBefore X)))", yes),
                        ("(mu X (or (is C) (exists y K (at (var y) X))))", yes),
                        ("(mu X (forall y (where K (not X)) (at (var y) X)))", no),
                        ("(mu X (or (is C) (atLeast 1 backward X)))", no)):
        accepted(query, want)
    # Each outer assignment has its own obligation. The two binders
    # in the conjunction deliberately use the same local spelling.
    for query, want in (
        ("(forall s K (at (var s) (mu X (or (is C) (and (dia top) (box X))))))", no),
        ("(exists s K (at (var s) (nu X (and (isNot D) (box X)))))", yes),
        ("(at A (dia (mu X (or (is C) (dia X)))))", yes),
        ("(at A (and (mu X (or (is C) (dia X))) (nu X (and (isNot D) (box X)))))", yes),
        ("(at A (not (mu X (or (is D) (dia X)))))", yes),
        ("(forall y K (at A (mu X (or (is (var y)) (dia X)))))", no),
    ):
        accepted(query, want, "")
    local = "(forall s K (at (var s) (mu X (or (is (var s)) (dia X)))))"
    _, packet, term = accepted(local, yes, "")
    different = local.replace("(is (var s))", "(is D)")
    packet["input"]["formula"] = different
    rejected((different, "", yes), packet)
    rejected((different, "", yes), term, mode="term")
    print(passed, "fixed-point terms checked again in fresh processes and", denied, "changes rejected")


def examples(binary, folder):
    template = SOURCE.with_suffix(".expect")
    article = folder / "lamp.json"
    question = folder / "lamp.expect"
    flags = ["--quiet", "--lang", "relay", "--relay-fs", "expect", template, "--relay-fs", "article", article]
    article.write_text(json.dumps(native(binary, ALL, "")))
    assert run([binary], *flags, CLIENT).strip() == verdict("established")
    law = "(mu X (or (is Blue) (and (dia top) (box X))))"
    article.write_text(json.dumps(native(binary, law, "A")))
    question.write_text(f'(Expect "{law}" "A" 4 "refuted")')
    assert run([binary], *flags, "--relay-fs", "question", question, CLIENT).strip() == verdict("refuted")
    question.write_text("(WrongQuestion)")
    assert run([binary], *flags, "--relay-fs", "question", question, CLIENT).strip() == "[Rejected]"


def pages(binary, folder):
    """The receiver reads its own declarations, never a sender-selected compiler or frame."""
    page = folder / "Receiver.module"
    original = SOURCE.read_text()
    closed = '(Page "" Closed)'
    rejected = 0

    def review(statement, article, permission=closed, mode="", given=page):
        return check(binary, folder, statement, article, mode, permission, page=given)

    def reject(statement, article, permission=closed, mode="", given=page):
        nonlocal rejected
        result = review(statement, article, permission, mode, given)
        assert result == "[Rejected]", (statement, permission, result)
        rejected += 1

    def accept(src, query, subject, expected):
        page.write_text(src.read_text())
        record = native(binary, query, subject, src)
        statement = (query, subject, expected)
        assert record["answer"] == expected
        result = review(statement, record)
        assert result == verdict(expected), (statement, result)
        export = review(statement, record, mode="emit")
        assert export.startswith("[(Evidence ") and export.endswith(")]"), export
        term = export[len("[(Evidence "):-2]
        assert review(statement, term, mode="term") == verdict(expected)
        return statement, record, term

    question, answer, term = accept(SOURCE, ALL, "", "established")
    assert review(question, answer, '(Page "Lamp" Closed)') == verdict("established")
    # No declaration in an article, no open capability and no manual
    # table can override the separately granted receiver's page.
    for permission in ('(Page "" Open)', '(Page "" $permission)', '(Page "" Closed Extra)',
                       '(Page "Missing" Closed)', '(Page "")', '(Page "" (Compile "Lamp"))', FRAME):
        reject(question, answer, permission)
    reject(question, answer, given=None)
    for old, new in [
        ('A2: "A" ~> "Blue"', 'A2: "A" ~> "B"'),
        ('A2: "A" ~> "Blue"', 'A2: "A" ~> "Missing"'),
        ('A2: "A" ~> "Blue"', 'A2: "A" ~> "Blue"; A2: "A" ~> "Red"'),
        ('A3: "A" ~> "Red";', ''),  # The other derivation still reaches Red.
        ('A3:', 'Renamed:'),
        ('B . |- : Button;', 'B . |- : Color;'),
        ('Button; Color; Empty;', 'Button; Empty;'),
        ('Terms {', 'Terms { Added . |- : Button;'),
        ('Terms {', 'Terms { Added . arg:Button |- : Button;'),
        ('Terms {', 'Terms { Added . ^x.p:[Color -> Button] |- : Button;'),
        ('Rewrites {', 'Judgments { present(Button); } Rewrites {'),
        ('Rewrites {', 'Equations { Law: B = C; } Rewrites {'),
        ('Rewrites {', 'Rewrites { Any . x:Button |- x ~> Red;'),
        ('Rewrites {', 'Rewrites { Read . | "Grant"(B) |- B ~> Red;'),
        ('Module Lamp', 'NotAModule Lamp'),
        ('theory Lamp', 'theory Lamp } !(Compile "Lamp")'),
    ]:
        assert old in original
        page.write_text(original.replace(old, new))
        reject(question, answer)
    page.write_text(original.replace('A2: "A" ~> "Blue"', 'A2: "A" ~> "B"'))
    reject(question, term, mode="term")
    forged = deepcopy(answer)
    forged["compiled"] = '(Compiled 4 0 "(step one)")'
    page.write_text(original)
    reject(question, forged)

    # The compiler emits no result-sort record for Empty. Its
    # declaration is nevertheless indispensable to form the query.
    question, answer, term = accept(SOURCE, "(everyOf Empty bot)", "", "established")
    for old, new in (("Empty;", ""), ("Empty;", "Empty = Int;"), ("Empty;", "Empty = String;"),
                     ("Terms {", "Terms { Present . |- : Empty;")):
        page.write_text(original.replace(old, new))
        reject(question, answer)
        reject(question, term, mode="term")

    accept(SOURCE, "(atLeast 3 (typed Color))", "A", "refuted")
    accept(SOURCE, "(mu X (or (is Blue) (and (dia top) (box X))))", "A", "refuted")
    accept(Path("tests/tcalc/modules/oslf/Levels.module"), "(mu X (or (is High) (dia X)))",
           "Low", "established")
    # Observe all smaller values. A second way to the same value is
    # invisible here. A missing move or a new kind of move is observable.
    smaller = SOURCE.with_name("Smaller.module")
    zero = "(box bot)"
    one = f"(and (dia {zero}) (box {zero}))"
    required = f"(and (dia {zero}) (dia {one}))"
    two = f"(and {required} (box (or {zero} {one})))"
    accept(smaller, zero, "Stop", "established")
    accept(smaller, one, "Once", "established")
    accept(smaller, required, "Extra", "established")
    for who in ("Pair", "Copy", "Gap", "Extra"):
        expected = "established" if who in ("Pair", "Copy") else "refuted"
        accept(smaller, two, who, expected)
    claim, record, proof = accept(smaller, two, "Pair", "established")
    page.write_text(smaller.read_text().replace('Right: "Pair" ~> "Once";',
                                               'Right: "Pair" ~> "Pair";'))
    reject(claim, record)
    reject(claim, proof, mode="term")
    print("Receiver-owned pages checked typed steps, an empty sort and both fixed-point polarities, rejecting",
          rejected, "edits or unsupported requests")


def products(binary, folder):
    """The frame contains every ground tree, including repeated arguments."""
    source = folder / "Shapes.module"
    text = '''Module Bodies { Theory Proof {
  Types { Wrapped; Pair; V; Void; Missing; }
  Terms {
    W . p:Pair |- : Wrapped;
    P . x:V, y:V |- : Pair;
    V ::= "A" | "B";
    Ghost . x:V, h:Void |- : Missing;
  }
  Rewrites {
    Pick: (P A B) ~> B;
    Green: A ~> (P A A);
    Open: (W (P A B)) ~> (P A B);
  }
  } theory Proof }'''
    source.write_text(text)
    yes, no = "established", "refuted"
    checks = [
        ("top", "A", yes),
        ("(countOf 4 x Wrapped top)", "", yes),
        ("(countOf 5 x Pair top)", "", no),
        ("(inhabited Missing top)", "", no),
        ("(forall x Void (at (Ghost A (var x)) top))", "", yes),
        ("(forall x V (at (P (var x) B) top))", "", yes),
        ("(forall x V (equal (P (var x) B) (P (var x) B)))", "", yes),
        ("(equal (P A B) (P B A))", "", no),
        ("(dia (is (P A A)))", "A", yes),
        ("(before (is (W (P A B))))", "(P A B)", yes),
        ("(built W (built P (is A) (is B)))", "(W (P A B))", yes),
        ("(built P (is A) (is B))", "(P A A)", no),
        ("(everyBuilt P (is A) (is B))", "(P A A)", yes),
        ("(everyBuilt P (is B) (is A))", "(P A B)", no),
        ("(everyBuilt P bot bot)", "A", yes),
        ("(built P (dia top) (box top))", "(P A B)", yes),
        ("(mu X (or (is B) (dia X)))", "(W (P A B))", yes),
        ("(mu X (or (is (W (P A B))) (dia X)))", "A", no),
        ("(mu X (or (is B) (built P top X)))", "(P A B)", yes),
    ]
    script = ["!(import-as! &self oslf-evidence proof)"]
    wanted = []
    records = {}

    def add(statement, record, want, src=text, bound=""):
        q, subject, expected = statement
        spec = f'(Page {json.dumps(src)} "" Closed {bound})'
        request = f'(Expect {json.dumps(q)} {json.dumps(subject)} 4 "{expected}")'
        script.append(f'!(proof:replay {spec} {request} {json.dumps(json.dumps(record))})')
        wanted.append(want)

    for statement in checks:
        q, subject, expected = statement
        packet = native(binary, q, subject, source)
        assert packet["answer"] == expected, (statement, packet)
        records[q, subject] = packet
        add(statement, packet, verdict(expected))

    # Two values, four pairs with three nodes apiece and four
    # wrappers with four nodes apiece. Ghost has an empty factor.
    simple = checks[0]
    proof = records["top", "A"]
    nodes = 2 + 4*3 + 4*4
    spec = f'(Page "" Closed (Expand {nodes}))'
    assert check(binary, folder, simple, proof, frame=spec, page=source) == verdict(yes)
    for n in (str(nodes-1), "-1", "30.0", "True", "$n"):
        add(simple, proof, "[Rejected]", bound=f"(Expand {n})")
    fields = ", ".join(f"x{i}:V" for i in range(16))
    add(simple, proof, verdict(yes), text.replace("x:V, h:Void", fields + ", last:Void"),
        f"(Expand {nodes})")
    for old, new in [
        ("x:V, h:Void", fields),                # excessive expansion
        ("x:V, h:Void", "x:V, x:V"),            # repeated declaration
        ("x:V, h:Void", "x:Undeclared"),       # unknown argument sort
        ("x:V, h:Void", "x:Missing"),          # direct cycle
        ("p:Pair", "p:Wrapped"),               # recursive wrapper
        ("x:V, y:V", "x:Wrapped, y:V"),        # mutual cycle
        ("x:V, y:V", "x:V, y:Void"),           # untypable ground endpoint
        ("(P A B) ~> B", "(P (P A B) B) ~> B"),
        ("(P A B) ~> B", "(P A) ~> B"),
        ("Pick: (P A B)", "Pick . x:V |- (P x B)"),
    ]:
        assert old in text
        add(simple, proof, "[Rejected]", text.replace(old, new))
    for q, subject, change in (
        ("(countOf 5 x Pair top)", "", text.replace("Terms {", "Terms { Other . |- : Pair;")),
        ("(before (is (W (P A B))))", "(P A B)", text.replace("Open:", "Different:")),
        ("(mu X (or (is B) (dia X)))", "(W (P A B))", text.replace("~> B;", "~> A;")),
    ):
        packet = records[q, subject]
        add((q, subject, packet["answer"]), packet, "[Rejected]", change)

    # Type-check unvisited predicates too. There is no assignment
    # from Void which could expose a malformed constructor argument.
    empty = records["(forall x Void (at (Ghost A (var x)) top))", ""]
    for body in ("(at (Ghost (var x) A) top)", "(built P top)", "(at (P A (var x)) top)"):
        wrong = f"(forall x Void {body})"
        altered = deepcopy(empty)
        altered["input"]["formula"] = wrong
        add((wrong, "", yes), altered, "[Rejected]")
    q, subject = "(mu X (or (is (W (P A B))) (dia X)))", "A"
    altered = deepcopy(records[q, subject])
    assert altered["absent_constructor"] == "W"
    altered["absent_constructor"] = "P"
    add((q, subject, no), altered, "[Rejected]")
    q, subject = "(mu X (or (is B) (built P top X)))", "(P A B)"
    packet = records[q, subject]
    evidence = check(binary, folder, (q, subject, yes), packet, "emit", spec, page=source)
    assert evidence.startswith("[(Evidence ") and evidence.endswith(")]"), evidence
    term = evidence[len("[(Evidence "):-2]
    assert check(binary, folder, (q, subject, yes), term, "term", spec, page=source) == verdict(yes)
    for wrong in ("(mu X (or (is B) (built P (not X) X)))",
                  "(mu X (or (is A) (built P top X)))"):
        assert check(binary, folder, (wrong, subject, yes), term, "term", spec, page=source) == "[Rejected]"

    out = run([binary], "--quiet", "--lang", "relay", "/dev/stdin", data="\n".join(script) + "\n")
    for i, (actual, expected) in enumerate(zip(out.splitlines(), wanted, strict=True)):
        assert actual == expected, (i, script[i+1], actual, expected)
    print(len(checks), "finite product claims checked, including empty factors and nested constructors.",
          wanted.count("[Rejected]")+2, "changes, cycles and invalid or excessive expansions rejected.")


def catalogs(binary, folder):
    # The import file exists in the sender's working area. Only an
    # explicit in-memory catalog makes it available to the receiver.
    source = folder / "Signal.module"
    basis = folder / "Points.module"
    base = 'Module Points { Theory Points { Types { K; Empty; } Terms { K ::= "Red" | "Blue"; } } }'
    main = ('import "Points.module" as P Module Main { Theory Sign { P.Points '
            'Rewrites { Turn: Red ~> Blue; } } theory Sign }')
    basis.write_text(base)
    source.write_text(main)
    query = "(dia (is Blue))"
    data = native(binary, query, "Red", source)
    assert data["answer"] == "established"
    expected = f'(Expect "{query}" "Red" 4 "established")'
    program = ["!(import-as! &self oslf-evidence proof)",
               f"!(bind! &article {json.dumps(json.dumps(data))})"]
    pair = f'("Points.module" {json.dumps(base)})'
    root = json.dumps(main)
    providers = [pair, "", pair+" "+pair, pair.replace("Points.module", "Other.module"),
                 pair.replace("Blue", "Green")]
    inputs = [f'(Page (Bundle {root} ({items})) "" Closed)' for items in providers]
    inputs += [f'(Page {root} "" Closed)', '(Page (Compiled 1 0 "") "" Closed)',
               '(Page (Book (fn job Approved)) "" Closed)',
               f'(Page (Bundle {root} ({pair})) "" $authority)',
               f'(Page (Bundle {root} ({pair})) "" Closed (Compile "Sign"))']
    for spec in inputs:
        program.append(f"!(proof:replay {spec} {expected} &article)")
    out = run([binary], "--quiet", "--lang", "relay", "/dev/stdin", data="\n".join(program) + "\n")
    assert out.splitlines() == [verdict("established")] + ["[Rejected]"] * (len(inputs)-1), out
    print("The explicit import catalog works. Missing, changed, duplicated and fabricated providers were refused.")


def terms(binary, folder, answers):
    def emit(question, record):
        evidence = check(binary, folder, question, record, "emit")
        assert evidence.startswith("[(Evidence ") and evidence.endswith(")]"), evidence
        term = evidence[len("[(Evidence "):-2]
        assert check(binary, folder, question, term, "term") == verdict(question[2])
        return term

    question, data = answers[ALL, ""]
    proof = emit(question, data)
    assert check(binary, folder, question, "(Refl zero)", "term") == "[Rejected]"
    assert check(binary, folder, question, "$unfilled", "term") == "[Rejected]"
    changed = FRAME.replace('("A2" "A" "Blue")', '("A2" "A" "B")')
    assert check(binary, folder, question, proof, "term", changed) == "[Rejected]"

    # Every constructor and its target type must be recovered by the
    # receiver. At the second position the other colour is also a witness.
    question, data = answers["(dia (typed Color))", "A"]
    proof = emit(question, data)
    [(use, predicate, first, left, count, reason, tail)] = forms(proof)
    assert use.endswith("useHere") and (first, left, count) == ("0", "1", "0")
    skip = use.removesuffix("useHere") + "skipHere"
    done = (tail[0], predicate, "2", "0")
    other = (skip, predicate, "0", "1", "1",
             (use, predicate, "1", "0", "0", reason, done))
    assert check(binary, folder, question, spelling(other), "term") == verdict("established")
    assert check(binary, folder, question, spelling((*other[:3], "0", *other[4:])), "term") == "[Rejected]"

    question, data = answers["(equal A B)", ""]
    proof = emit(question, data)
    same = ("(equal A A)", "", "refuted")
    assert check(binary, folder, same, proof, "term") == "[Rejected]"
    print("Both polarities and an alternative choice were rechecked as closed terms in fresh processes")


def changes(binary, folder, answers):
    rejected = 0

    def reject(obj, request=answers[ALL, ""][0], frame=FRAME):
        nonlocal rejected
        result = check(binary, folder, request, obj, frame=frame)
        assert result == "[Rejected]", (request, frame, result)
        rejected += 1

    question, data = answers[ALL, ""]
    for change in (
        "suspended", "forged", "unused", "cycle", "at", "sort", "operator", "missing",
        "target", "duplicate", "changed", "drop", "incomplete", "work", "assumed", "equation",
        "undeclared", "unseen", "depth", "unknown", "negative", "context", "status", "selected",
    ):
        bad = deepcopy(data)
        proof = bad["proof"]
        rows = proof["nodes"]
        listing = next(x for x in bad["observations"] if len(x["edges"]) == 3)
        if change == "suspended":
            bad["answer"] = "suspended"
        if change == "forged":
            bad["answer"] = "refuted"
            rows[-1][3] = 0
            reject(bad, (ALL, "", "refuted"))
            continue
        if change == "unused":
            rows.insert(-1, rows[0])
        if change == "cycle":
            rows[-1][4] = len(rows)-1
        if change == "at":
            rows[1][4] = 10**6
        if change == "sort":
            proof["terms"][1][0] = "Color"
        if change == "operator":
            proof["operators"][2] = "dia"
        if change == "missing":
            rows[-1].pop()
        if change == "target":
            listing["targets"][0] = '("B")'
        if change == "duplicate":
            listing["edges"][0] = listing["edges"][-1]
        if change == "changed":
            listing["edges"][0] = listing["edges"][0].replace("rewrite ", "bad ")
        if change == "drop":
            listing["edges"].pop()
            listing["targets"].pop()
        if change == "incomplete":
            listing["complete"] = False
        if change == "status":
            listing["status"] = "(derivations unfinished (work 5))"
        if change == "selected":
            proof["selected"] = True
        if change == "work":
            proof["work"] = 0
        if change == "assumed":
            bad["assuming"] = [["Lamp", "Ignore"]]
        if change == "equation":
            bad["equations"] = ["A=B"]
        if change == "undeclared":
            proof["terms"][1][1] = '("D")'
        if change == "unseen":
            bad["observations"] = []
        if change == "depth":
            rows[-1][2] = 2
        if change == "unknown":
            rows[0][3] = 1
        if change == "negative":
            rows[0][3] = 0
        if change == "context":
            rows[-1][5] = rows[-1][4]
        reject(bad)
    reject(json.dumps(data).replace('"theory":', '"theory":"Lamp","theory":'))
    reject(data, frame=FRAME.replace('("A2" "A" "Blue")', '("A2" "A" "B")'))
    reject(data, frame=FRAME.replace('("A2" "A" "Blue")', '("A2" "A" "Missing")'))
    reject(data, frame=FRAME.replace('("A" "Button")', '("A" "Button") ("A" "Color")'))
    reject(data, frame=FRAME.replace('("A" "Button")', '("D" "Button") ("A" "Button")'))
    reject(data, frame=FRAME.replace('("B1" "B" "Blue")', '("Equation" "B" "A" "Blue")'))
    # Alter just the outer binding of the quantifier at the receiver
    # and keep the original receipt's own labels and branch claims.
    alt = ALL.replace("(var x)", "B")
    copied = deepcopy(data)
    copied["input"]["formula"] = alt
    reject(copied, (alt, "", "established"))

    # Two distinct derivations reach Red. A table containing both is
    # genuine, while two references to Red cannot establish a second hit.
    target, two = answers["(atLeast 2 (typed Color))", "A"]
    moved = deepcopy(two)
    rows = moved["proof"]["nodes"]
    assert rows[-1][4:] == [0, 1]
    rows[0], rows[1] = rows[1], rows[0]
    rows[-1][4:] = [1, 0]
    assert check(binary, folder, target, moved) == verdict("established")
    forged = deepcopy(two)
    rows = forged["proof"]["nodes"]
    rows.pop(1)
    rows[-1][5] = 0
    forged["proof"]["terms"].pop()
    reject(forged, target)

    # Delete one subproof while keeping every remaining row reachable,
    # every term used, and the original complete outgoing observation.
    forged = deepcopy(two)
    rows = forged["proof"]["nodes"]
    rows.pop(1)
    rows[-1].pop()
    forged["proof"]["terms"].pop()
    forged["visits"] -= 1
    reject(forged, target)
    universal = "(box (typed Color))"
    forged["input"]["formula"] = universal
    forged["proof"]["operators"][0] = "box"
    reject(forged, (universal, "A", "established"))

    # Even on the empty domain a test must be formed in the receiver's
    # language. No inhabitants can stand in for a missing constructor.
    target, empty = answers["(everyOf Empty bot)", ""]
    bad = deepcopy(empty)
    bad["input"]["formula"] = "(everyOf Empty (is Missing))"
    reject(bad, (bad["input"]["formula"], "", "established"))
    print(rejected, "changes rejected, with full coverage reconstructed from the receiver's frame")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--three", action="store_true", help="also check all directed relations on three points")
    args = parser.parse_args()
    binary = args.binary.resolve()
    with TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        answers = questions(binary, folder)
        relations(binary, folder)
        fixed_controls(binary, folder)
        examples(binary, folder)
        pages(binary, folder)
        products(binary, folder)
        catalogs(binary, folder)
        terms(binary, folder, answers)
        changes(binary, folder, answers)
        if args.three:
            for source, frame, edges in frames(folder, ("West", "East", "North")):
                fixed_matrix(binary, source, frame, edges)
            print(512 * len(FIXED), "fixed-point proofs agreed on all 512 three-point frames")


if __name__ == "__main__":
    main()
