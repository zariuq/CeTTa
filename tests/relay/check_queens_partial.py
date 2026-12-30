#!/usr/bin/env python3
"""Compare partial queens results against all geometrically legal prefixes."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import re
import subprocess


def geometry(offers, depth, start, known):
    # Enumerate positions, not distinct values. The placed board is newest first.
    leaves = {}
    reads = set()
    for size in range(depth + 1):
        for slots in product(range(len(offers)), repeat=size):
            moves = tuple(offers[i] for i in slots)
            board = moves[::-1] + start
            if any(x == y or abs(x - y) == j - i
                   for (i, x), (j, y) in combinations(enumerate(board), 2)):
                continue
            if any((c, moves[:i][::-1] + start) not in known for i, c in enumerate(moves)):
                continue
            if size == depth:
                leaves[slots] = ("Answer", row(board))
            else:
                # A guard can be missing even for a move that would fail.
                for i, c in enumerate(offers):
                    if (c, board) in known:
                        reads.add((c, board))
                    else:
                        leaves[slots + (i,)] = ("Question", f"{c} {row(board)}")
    # Lexicographic order of the offer positions is depth-first order.
    return [leaves[key] for key in sorted(leaves)], reads


def visible(leaves):
    shown = []
    for kind, value in leaves:
        if kind == "Question":
            return shown, "waiting"
        shown.append(value)
    return shown, "complete"


def page(leaves, issued=()):
    shown, status = visible(leaves)
    if shown[:len(issued)] != list(issued):
        return "ChangedPrefix"
    return f"(Page {row(shown[len(issued):])} {status})"


def row(items):
    return "(" + " ".join(map(str, items)) + ")"


def cells(board):
    value = "nil"
    for column in reversed(board):
        value = f"(cell {column} {value})"
    return value


def table(known):
    return row(f"({c} {cells(board)})" for c, board in sorted(known))


def cases():
    cols = (1, 3)
    keys = list(product(cols, ((), (1,), (3,))))
    full = set(keys)
    # All 64 partial worlds. Every known reply is withdrawn in one run and
    # supplied in another, including replies hidden behind a missing guard.
    for bits in product((False, True), repeat=len(keys)):
        known = {key for key, bit in zip(keys, bits) if bit}
        yield cols, 2, (), full - known, known

    yield (), 0, (), set(), set()
    yield (), 1, (), set(), set()
    yield cols, 0, (3, 1), full, set()
    repeated = (1, 1, 3)
    root = {(1, ()), (3, ())}
    yield repeated, 2, (), root, full
    yield repeated, 2, (), full, full - root
    yield repeated, 2, (), full, full - {(1, (1,))}
    yield repeated[::-1], 2, (), full, full - {(1, (1,))}
    yield repeated, 1, (1,), full, {(3, (1,))}
    yield repeated, 1, (1,), {(3, (1,))}, full
    # Both diagonal directions conflict with 2. Column 5 stays legal.
    yield (1, 3, 5), 1, (2,), {(5, (2,))}, {(1, (2,)), (3, (2,)), (5, (2,))}
    # The repeated 1 attacks the older queen at distance two.
    yield repeated, 1, (5, 3), set(), {(3, (5, 3))}
    yield repeated, 1, (5, 3), {(3, (5, 3))}, {(3, (5, 3)), (1, (5, 3))}


def check_guards(r, include, ordinary):
    # Exercise the original recursive predicate and check each proof.
    # Include boards with multiple attacks, even on different diagonals.
    equations = r.preamble(ordinary.read_text())
    for depth in range(4):
        source, expected = [equations, include], []
        for board in product((1, 2, 3), repeat=depth):
            for c in (1, 2, 3, 5):
                first = next((i for i, d in enumerate(board, 1)
                              if c == d or abs(c - d) == i), None)
                kind = f"(At {first})" if first else "ClearPath"
                expected.append(f"(Guard {first is None} {kind} Checked)")
                source.append(f"!(guard-observation {c} {cells(board)})")
        r.check("\n".join(source), *expected, args=("--quiet",))


def check_ordered(r, include):
    # Toggle one key in each of the 64 two-row tables. The independent
    # read set includes answered attacks but excludes unused replies.
    cols = (1, 3)
    keys = list(product(cols, ((), (1,), (3,))))
    source, expected = [include], []
    for menu, depth, board, before, after in cases():
        if menu == cols and depth == 2 and not board:
            edits = [before ^ {key} for key in keys]
        else:
            edits = [after]
        old, reads = geometry(menu, depth, board, before)
        issued, _ = visible(old)
        changes, inputs = [], []
        for later in edits:
            fresh, _ = geometry(menu, depth, board, later)
            # Reach the common subtable from both ends, by key alone.
            inputs.append(f"({table(later)} {table(before-later)} {table(later-before)})")
            changes.append(f"(Edit {reads <= later} {page(fresh)} {page(fresh)} "
                           f"{page(fresh, issued)} True True)")
        source.append(f"!(ordered-queens {row(menu)} {depth} {cells(board)} "
                      f"{table(before)} {row(inputs)})")
        expected.append(f"(Pages {page(old)} {page(old)} {row(changes)})")
        if len(expected) == 2:
            r.check("\n".join(source), *expected, args=("--quiet",))
            source, expected = [include], []
    if expected:
        r.check("\n".join(source), *expected, args=("--quiet",))


def check_deep_edits(r, include):
    # Only the eight guards on this placement have replies. The other
    # seven positions at each reached row must each remain a question.
    moves = (1, 5, 8, 6, 3, 7, 2, 4)
    if any(abs(a-b) == j-i for (i,a), (j,b) in combinations(enumerate(moves), 2)):
        raise AssertionError("a diagonal on the proposed path")
    cols = tuple(range(1, 9))
    keys = [(c, moves[:i][::-1]) for i, c in enumerate(moves)]
    known = set(keys)
    source = [include, f"!(bind! &full (partial-table {table(known)}))",
              f"!(bind! &saved (ordered-rows {row(cols)} 8 nil &full))",
              "!(display-row (row-answer &saved))"]
    expected = []
    for i, (q, b) in enumerate(keys):
        after = known - {(q, b)}
        pending = [f"(Question {c} {row(prior)})" for _, prior in keys[:i+1]
                   for c in cols if (c, prior) not in after]
        expected.append(pending)
        source.append(f"!(display-row (row-answer (withdraw-guard {q} {cells(b)} &saved)))")
    complete = [f"(Answer {row(moves[::-1])})"] + [
        f"(Question {c} {row(prior)})" for q, prior in keys for c in cols if c != q]
    r.check("\n".join(source), complete, *expected, args=("--quiet",))


def check_row_work(r, program):
    # One clearance opens a second row. The subsequent rejection
    # consumes that offer. Removing its parent also hides that reply.
    n = 8
    for event, questions, kept, opened in (
        ("clear", 2*n-2, 0, 2),
        ("withdraw", 2*n-1, 1, 0),
        ("hide", n, 0, 0),
        ("unused", n, 0, 0),
        ("same", 2*n-2, 2, 0),
    ):
        result = subprocess.run([r.binary, "--quiet", "--lang", "relay", program,
                                 "rows", str(n), event], capture_output=True, text=True, check=True)
        actual = re.sub(r"\(Work [1-9]\d* \(ElapsedNs \d+\)\)", "work", result.stdout)
        sizes = re.search(r"\(Bytes ([1-9]\d*) ([1-9]\d*)\)", actual)
        if not sizes:
            raise AssertionError(("missing record sizes", event, actual))
        target = (f"[(Guards {n} {event} (Count {questions}) (Page () waiting) "
                  f"(SameRecord True) (SameBag True) (Expanded {questions} True) "
                  f"(Kept {kept}) (New {opened}) "
                  "sizes (Initial work) (Repair work) (Fresh work) (FreshBag work))]\n")
        if result.stderr or actual.replace(sizes[0], "sizes") != target:
            raise AssertionError(("staged queens workload", target, result))
        r.count += 1

    for width in (1, 2, 4, 8):
        result = subprocess.run([r.binary, "--quiet", "--lang", "relay", program,
                                 "withdraw", str(width)], capture_output=True, text=True, check=True)
        actual = re.sub(r"\(Work [1-9]\d* \(ElapsedNs \d+\)\)", "work", result.stdout)
        legal = sum(abs(a - b) > 1 for a, b in product(range(width), repeat=2))
        target = (f"[(Withdrawal {width} (AnsweredBefore {width + width**2}) "
                  f"(Remaining {legal+1}) (Page () waiting) (Same True True) "
                  "(Initial work) (OneKey work) (Table work) (Fresh work))]\n")
        if result.stderr or actual != target:
            raise AssertionError(("single withdrawal", target, result))
        r.count += 1

    # Each withdrawal opens one question. It removes no legal board,
    # but the first missing reply blocks the whole visible page.
    for width in (2, 4):
        legal = sum(abs(a - b) > 1 for a, b in product(range(width), repeat=2))
        pages = row(f"(Seen {legal+i+1} (Page () waiting))" for i in range(width))
        target = f"[(Withdrawals {width} (Remaining {width**2}) (SameRecord True) {pages})]\n"
        for mode in ("key", "table"):
            result = subprocess.run([r.binary, "--quiet", "--lang", "relay", program,
                                     "series", str(width), mode], capture_output=True,
                                    text=True, check=True)
            if result.stderr or result.stdout != target:
                raise AssertionError(("withdrawal series", mode, target, result))
            r.count += 1


def subscriptions(offers, depth, start, known):
    """Enumerate all legal complete boards first, even below an unanswered guard."""
    missing = set()
    for moves in product(set(offers), repeat=depth):
        board = moves[::-1] + start
        if any(x == y or abs(x - y) == j - i
               for (i, x), (j, y) in combinations(enumerate(board), 2)):
            continue
        for i, c in enumerate(moves):
            key = c, moves[:i][::-1] + start
            if key not in known:
                missing.add(f"(Ask {c} {row(key[1])})")
                break
        else:
            return ["Ready"]
    return sorted(missing) or ["NoBoard"]


def check_completion_test(r, include):
    """Compare the existence test with the geometry of every remaining row."""
    data = [((0, 3, 5), (0,), 2), ((1, 257), (257,), 1),
            ((1, 2), (70,), 1), ((1, 4), (2,), 0), ((), (), 2)]
    for size in range(1, 6):
        cols = tuple(range(1, size+1))
        for placed in range(min(2, size)+1):
            for xs in permutations(cols, placed):
                if all(abs(xs[i]-xs[j]) != j-i for i, j in combinations(range(placed), 2)):
                    # The repeated offer changes multiplicity, but cannot create a new board.
                    data.append((cols[::-1] + (1,), xs, size-placed))
    for offset in range(0, len(data), 12):
        source, expected = [include], []
        for cols, xs, n in data[offset:offset+12]:
            yes = any(all(x != y and abs(x-y) != j-i
                          for (i, x), (j, y) in combinations(enumerate(b + xs), 2))
                      for b in product(set(cols), repeat=n))
            args = f"{row(cols)} {n} {cells(xs)}"
            source.append(f"!(Both (can-finish {args}) (scan-rest {args}))")
            expected.append(f"(Both {yes} {yes})")
        r.check("\n".join(source), *expected, args=("--quiet",))


def check_subscriptions(r, root):
    fixture = root / "observations/queens_watch.metta"
    include = f'!(include "{fixture}")'
    check_completion_test(r, include)
    prelude = include + """
(= (notify $cols $depth $start $known)
    (let* (($w (map-atom $known ($c $xs) (entry $c $xs)))
           ($tree (more-rows $w (ordered-rows $cols $depth $start ())))
           ($what (subscriptions $tree)))
      (amb Marker (case $what
        (((Listen $keys) (let $asks (show-needs $what) (superpose $asks)))
         ($answer $answer))))))
"""
    batch, expected = [prelude], []
    examples = [(cs, d, b, w) for cs, d, b, _, w in cases()]
    for size in range(1, 6):
        cols = tuple(range(1, size+1))
        examples += [(cols, size, (), set()), (cols[::-1], size, (), set(product(cols, ((),))))]
    for cols, depth, board, known in examples:
        batch.append(f"!(notify {row(cols)} {depth} {cells(board)} {table(known)})")
        expected.append(["Marker", *subscriptions(cols, depth, board, known)])
        if len(expected) == 12:
            r.check("\n".join(batch), *expected, args=("--quiet",))
            batch, expected = [prelude], []
    if expected:
        r.check("\n".join(batch), *expected, args=("--quiet",))

    # Independent full solutions determine the exact subscriptions for
    # each of the 64 questions after clearing the first row.
    columns = range(1, 9)
    solutions = [p for p in permutations(columns)
                 if all(abs(p[i]-p[j]) != j-i for i, j in combinations(range(8), 2))]
    pairs = {(p[0], p[1]) for p in solutions}
    if len(solutions) != 92 or len(pairs) != 36:
        raise AssertionError((len(solutions), len(pairs)))
    r.check(include + """
!(bind! &cols (range-atom 1 9))
!(bind! &start (ordered-rows &cols 8 nil ()))
!(bind! &later (more-rows (facts &cols nil) &start))
!(count (reify (row-answer &later)))
!(let $keys (show-needs (subscriptions &later)) (superpose $keys))
""", "64", [f"(Ask {b} ({a}))" for a, b in sorted(pairs)], args=("--quiet",))

    office = root / "queens_office.metta"
    atoms = []
    waiting = "(Page () waiting)"
    asked = "((Ask 4 (2)))"
    for syntax, path in (("sexpr", office), ("indent", office.with_suffix(".indent.metta"))):
        args = ["--quiet", "--lang", "relay", "--syntax", syntax]
        res = subprocess.run([r.binary, *args, "--print-syntax", "atoms", path],
                             text=True, capture_output=True, check=True)
        if res.stderr or not res.stdout:
            raise AssertionError(res)
        atoms.append(res.stdout)
        res = subprocess.run([r.binary, *args, path], text=True, capture_output=True, check=True)
        want = [asked, waiting, "spent", "Ready", waiting,
                "(Page ((4 2)) complete)", "ChangedPrefix", asked]
        if res.stderr or res.stdout.splitlines() != [f"[{s}]" for s in want]:
            raise AssertionError((syntax, res))
        r.count += len(want)
    if atoms[0] != atoms[1]:
        raise AssertionError("different queens office terms")
    source = office.read_text().replace('!(include "observations/queens_watch.metta")', include)
    prepared = source.split("!(bind! &accepted")[0]
    for edit, why, facts in (
            ("""!(bind! &drop (let ($q $e) (entry 4 &b)
    (world:grant &office (quote (Rule (take (Reported $q $e)) (,))))))
!(bind! &dropped (commit &drop (propose &drop)))""", "stale", "1"),
            ("""!(bind! &off (let (Watch $q $right $job) &reader
    (world:revoke &office $right)))""", "revoked", "2")):
        r.check(prepared + edit + """
!(receive-square &reader &ticket)
!(size-atom (world:facts &office))""", asked, waiting, why, facts, args=("--quiet",))

    # A proof of an attack on 1 cannot answer the question about 4.
    # Bypass the checked sender to verify the receiving end as well.
    r.check(prepared.split("!(bind! &reply")[0] + """
!(let* ((($q $_) (entry 4 &b))
        (($_q $bad) (entry 1 &b)))
    (car-atom (send-square &office ($q $bad))))
!(let* ((($q $_) (entry 4 &b))
        (($_q $bad) (entry 1 &b))
        ($g (world:grant &office (quote (Rule (read (Open)) (Reported $q $bad))))))
    (let $_ (commit $g (propose $g)) ()))
!(let (Page ($ticket) complete) (visit &reader 8000)
   (car-atom (receive-square &reader $ticket)))
!(let ((Open) (Reported $q $proof)) (world:facts &office) Untaken)""",
            asked, waiting, "Rejected", "Unconfirmed", "Untaken", args=("--quiet",))


def live_service(r, root):
    fixture = root / "observations/queens_service.metta"
    include = f'!(include "{fixture.with_name("queens_watch.metta")}")'
    src = fixture.read_text().replace('!(include "queens_watch.metta")', include)
    wait = "(Page () waiting)"
    complete = "(Page ((3 1) (1 3) (1 3) (3 1)) complete)"
    args = ("--quiet",)
    r.check(src, "(Updated Updated Updated Updated)", wait,
            "Updated", "(Page ((3 1)) waiting)", "Updated", "(Page ((1 3) (1 3) (3 1)) complete)",
            "Updated", "Ready", "(Page ((1 3)) waiting)", "True", "Updated", "revoked", "revoked",
            "(Page () paused)", "Updated", "Retry", "cancelled", "(Witness False True)", "True",
            "Updated", "Updated", "stale", "(ChangedAt 0)", "Ready", "Updated", "True",
            complete, "spent", "NoRequest", args=args)

    # Traverse all partial reply tables in one world. Adjacent Gray codes
    # differ at exactly one question, possibly below an unanswered parent.
    setup = src.split("!(map-atom &below")[0]
    cols = (1, 3, 1)
    keys = list(product((1, 3), ((), (1,), (3,))))
    issued = ["(3 1)", "(1 3)", "(1 3)", "(3 1)"]
    lines, expected = [setup], []
    prior = "&blank"
    for i in range(64):
        bits = i ^ (i >> 1)
        if i:
            c, b = keys[(i & -i).bit_length() - 1]
            name = f"&edit{i}"
            if bits & (i & -i):
                lines.append(f"!(use (report &office Missing (entry {c} {cells(b)})))")
                update = f"(more-rows (table-of &office) {prior})"
            else:
                lines.append(f"!(use (retract &office (entry {c} {cells(b)})))")
                update = f"(withdraw-guard {c} {cells(b)} {prior})"
            lines.append(f"!(bind! {name} {update})")
            expected.append("Updated")
            prior = name
        known = {q for j, q in enumerate(keys) if bits & (1 << j)}
        leaves, _ = geometry(cols, 2, (), known)
        now, _ = visible(leaves)
        lines.append(f"!(== {prior} (ordered-rows &cols 2 nil (table-of &office)))")
        lines.append(f"!(available {prior})")
        lines.append(f"!(observe-page (quote {row(issued)}) {prior})")
        expected.extend(["True", page(leaves), page(leaves, issued) if now == issued
                         else f"(ChangedAt {len(now)})"])
    r.check("\n".join(lines), *expected, args=args)

    # A proposal which loses its grant after the snapshot cannot publish.
    r.check(setup + """
!(bind! &p (review &office &blank ()))
!(let (Prepared $g $_t $_r) &p (world:revoke &office $g))
!(issue &p)
!(issue (review &office &blank ()))
!(issue (review &office &blank ()))""", "revoked", "revoked", wait, "NoRequest", args=args)
    print("PASS: live queens service, all 64 partial tables, revised witnesses and protected publication")


def live_theorems(r, root):
    """Test the program reader and exercise the proofs under changed equations."""
    args = ("--quiet",)
    include = f'!(include "{root / "observations/queens_equations.metta"}")\n'
    board = "(EveryBoard (Sound Checked) (Complete Checked))"
    failed = "(EveryBoard (Sound Rejected) (Complete Rejected))"
    ok = "(AllSizes (Sound Checked) (Complete Checked) (Restores Checked))"
    expected = ["(Universal Checked)", board, ok, "(Correspondence Checked)", "(TwoQueens 0)", "EmptyBoard",
                ["(Placement (cell 3 (cell 1 (cell 4 (cell 2 nil)))) (First (succ (succ zero))))",
                 "(Placement (cell 2 (cell 4 (cell 1 (cell 3 nil)))) (First (succ (succ (succ zero)))))"],
                "Rejected", "(Extended (cell 4 (cell 2 nil)) (Original (cell 2 nil)))"]
    for form, suffix in (("sexpr", "metta"), ("indent", "indent.metta")):
        path = root / f"queens_theorem.{suffix}"
        source = path.read_text().replace("observations/queens_roundtrip.metta",
            str(root / "observations/queens_roundtrip.metta"))
        r.check(source, *expected, args=(*args, "--syntax", form))

    # Merely importing the theorem must leave the working program intact.
    theorem = root / "queens_theorem.metta"
    use = f'!(include "{theorem}")\n'
    r.check(use + "!(check-queens (search-source &self)) !(count (reify (place 2 2 nil)))",
            "Checked", "0", args=args)
    bad = (root / "observations/queens_bad_diagonal.metta").read_text()
    r.check(bad.replace("../queens_theorem.metta", str(theorem)),
            "(TwoQueensNow (cell 1 (cell 2 nil)))", "(Earlier Checked)",
            "(Changed Rejected)", args=args)

    # Remove all sample evaluations. Recheck the proof term itself
    # and try replacing completeness by a second copy of soundness.
    declaration = (root / "queens_theorem.metta").read_text().split("!(bind! &original")[0]
    declaration = declaration.replace("observations/queens_roundtrip.metta",
                                      str(root / "observations/queens_roundtrip.metta"))
    r.check(declaration + """
!(match &self (: queens-theorem (Definition $T $p))
    (Proof (car-atom (type:check $p $T))
           (car-atom (type:check (fn n (fn ys (Pair (Ref sound-board n ys)
                                                     (Ref sound-board n ys)))) $T))))""",
            "(Proof Checked Rejected)", args=args)

    # Check every body at its declared type, then ask for the converse
    # at the wrong endpoint. No test creates a proof by evaluating a board.
    names = ("scan-sound", "scan-complete", "search-sound", "search-complete",
             "preserve", "append-move", "route-legal", "legal-route",
             "sound-board", "complete-board", "route-undo", "undo-stack")
    inspect = "".join(f"!(match &self (: {name} (Definition $T $p)) "
                      "(car-atom (type:check $p $T)))\n" for name in names)
    r.check(include + inspect + """
!(car-atom (type:check (Ref complete-board)
   (Pi n Nat (Pi ys Board (Pi p (Ref Solution n ys)
       (Ref Runs Nat Board (Ref choices n) (Ref scan-row) (Ref place-row) n nil nil))))))
!(let (Search $m $g $p) (search-source &self)
   (car-atom (type:check (Refl nil) (Ref Runs Nat Board (App $m 0) $g $p 0 nil nil))))
""", *(["Checked"] * len(names)), "Rejected", "Checked", args=args)

    both = root / "observations/queens_roundtrip.metta"
    r.check(f'!(include "{both}")' + """
!(match &self (: run-back (Definition $T $p)) (car-atom (type:check $p $T)))
!(match &self (: route-back (Definition $T $p)) (car-atom (type:check $p $T)))
!(match &self (: equivalent (Definition $T $p)) (car-atom (type:check $p $T)))
!(round-at &cols2 0)
!(round-at &cols2 1)
!(let* (($cols &cols2) ($first (route $cols nil (cell 1 nil) (0)))
        ($second (route $cols nil (cell 1 nil) (1))))
   (car-atom (type:check (Ref route-back $cols 1 nil (cell 1 nil) $first)
     (Id (Route $cols 1 nil (cell 1 nil))
         (Ref route-again $cols 1 nil (cell 1 nil) $first) $second))))""",
            "Checked", "Checked", "Checked", "(Normal Nat zero)", "(Normal Nat (succ zero))",
            "Rejected", args=args)

    # Read the actual clauses, keeping duplicates and variable identities.
    pick, guard, loop = (root / "queens.metta").read_text().split("!(place")[0].strip().split("\n\n")
    first = pick.splitlines()[0]
    step = guard.split("\n", 1)[1]
    check = "!(board-theorem &old) !(board-theorem (search-source &self))"
    for old, new, result in [
            (first, first.replace("$n) $n)", "$n) (+ $n 1))"), failed),
            (step, step.replace("(- $r $d)", "(+ $r $d)"), failed),
            (step, step.replace("(+ $d 1)", "$d"), "(Outside clauses)"),
            (loop, loop.replace("(cell $q $qs)", "(cell $q nil)"), failed),
            (loop, loop.replace("(safe $q 1", "(safe $q 0"), failed),
            (loop, loop.replace("$q ", "$fresh "), board),
            (loop, loop.replace("(cell $q $qs)", "(cell $free $qs)"), "(Outside clauses)"),
            (loop, loop.replace("(pick $n)", "(pick $q)"), "(Outside clauses)")]:
        if new == old:
            raise AssertionError(("unchanged mutation", old))
        edit = f"!(remove-atom &self (quote {old})) !(add-atom &self (quote {new}))"
        r.check(include + "!(bind! &old (search-source &self))" + edit + check,
                board, result, args=args)
    r.check(include + f"!(add-atom &self (quote {first})) "
            "!(board-theorem (search-source &self)) !(place 1 1 nil)",
            "(Outside clauses)", ["(cell 1 nil)"] * 2, args=args)
    # Changing the ordinary inverse invalidates its law alone.
    r.check(include + """
!(remove-atom &self (quote (= (undo (succ $k) $xs) (previous (undo $k $xs)))))
!(add-atom &self (quote (= (undo (succ $k) $xs) (undo $k $xs))))
!(verify-search (search-source &self))
!(car-atom (type:check (Ref undo-stack)
   (Pi xs Board (Pi ys Board (Id Board (undo (height xs) (stack xs ys)) ys)))))
!(undo (height (cell 3 nil)) (stack (cell 3 nil) (cell 2 nil)))
""", "(AllSizes (Sound Checked) (Complete Checked) (Restores Rejected))", "Rejected",
            "(cell 3 (cell 2 nil))", args=args)
    print("PASS: live queens equations, induction in both directions, reconstruction and edits")


def check_queens_partial(r):
    fixture = Path(__file__).resolve().with_name("queens_partial.metta")
    include = f'!(include "{fixture}")'
    check_guards(r, include, fixture.parents[2] / "examples/relay/queens.metta")
    check_ordered(r, include)
    check_deep_edits(r, include)
    check_subscriptions(r, fixture.parents[2] / "examples/relay")
    live_service(r, fixture.parents[2] / "examples/relay")
    live_theorems(r, fixture.parents[2] / "examples/relay")
    source = [include]
    expected = []
    for cols, depth, board, before, after in cases():
        source.append(f"!(partial-queens {row(cols)} {depth} {cells(board)} "
                      f"{table(before)} {table(after)})")
        leaves, _ = geometry(cols, depth, board, after)
        bag = [f"({kind} {value})" for kind, value in leaves]
        counted = [f"(Copies {n} {item})" for item, n in Counter(bag).items()]
        expected.append(["Marker"] + counted + [f"({observer} {item})"
                          for observer in ("Compact", "Fresh", "Weighted", "Staged", "Revised")
                          for item in bag])
        if len(expected) == 10:
            r.check("\n".join(source), *expected, args=("--quiet",))
            source, expected = [include], []
    if expected:
        r.check("\n".join(source), *expected, args=("--quiet",))

    # Compare complete answer bags. Prices and times may change independently.
    program = fixture.parents[2] / "benchmarks/relay/queens_readings.metta"
    check_row_work(r, program)
    for pairs, mode in ((0, "change"), (1, "same"), (2, "change"), (2, "withdraw")):
        result = subprocess.run([r.binary, "--quiet", "--lang", "relay", program, str(pairs), mode],
                                capture_output=True, text=True, check=True)
        total = pairs * (2 if mode == "withdraw" else 1)
        row_text = re.sub(r"\(Work [1-9]\d* \(ElapsedNs \d+\)\)", "work", result.stdout)
        row_text = re.sub(r"\(Bytes \d+ \d+ \d+\)", "sizes", row_text)
        target = (f"[(Proposals {pairs} {mode} (Count {total}) (Same True True True) sizes "
                  "(Fresh work) (Repair work) (Decisions work) (Weighted work))]\n")
        if result.stderr or row_text != target:
            raise AssertionError(("weighted queens workload", target, result))
        r.count += 1


if __name__ == "__main__":
    import argparse
    from conformance import Relay

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="./cetta")
    r = Relay(parser.parse_args().binary)
    check_queens_partial(r)
    print(f"PASS: {r.count} partial queens checks with ordered edits, staged, weighted, compact and fresh observations")
