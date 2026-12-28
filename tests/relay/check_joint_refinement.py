"""Compare joint and staged restriction of waiting rows, including native binders."""
import argparse
from itertools import permutations, product
from pathlib import Path
import re
import subprocess


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/joint_refinement.metta"
WAIT = "(Page () waiting)"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    checks = 0

    def run(source):
        nonlocal checks
        proc = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", source],
                              text=True, capture_output=True, timeout=15)
        if proc.returncode or proc.stderr:
            raise AssertionError((source, proc))
        checks += 1
        return proc.stdout.splitlines()

    def check(source, expected):
        got = run(source)
        if got != [f"[{expected}]"]:
            raise AssertionError((source, expected, got))

    def once(query, pairs, receipt, values, start=WAIT, kind="search", end="complete"):
        check(f"""!(let* (($h ({kind} {query})) ($a (take $h 20))
                        ($r (work:refine $h (quote ({pairs})))))
                    (R $a $r (take $h 20)))""",
              f"(R {start} {receipt} (Page ({values}) {end}))")

    xy = "($x 1) ($y 2)"
    one = "(Refined 1 0 0)"
    for inputs in (xy, "($y 2) ($x 1)"):
        once("(+ $x $y)", inputs, one, "3")
        once("(Pair $x (+ $y 1))", inputs, one, "(Pair 1 3)")
        once("(amb done (+ $x $y) (+ $x $y))", inputs, "(Refined 2 0 0)",
             "3 3", "(Page (done) waiting)")
        once("(chain (unify $x $y) $_ (+ $x $y))", inputs, "(Refined 0 0 1)", "")
    once("(chain (unify $x $y) $_ (+ $x $y))", "($y 2) ($x 2)", one, "4")
    once("(+ $x $y)", xy, "protected", "", kind="work:live", end="waiting")
    once("(count (collapse (amb one (+ $x $y))))", xy, one, "2")
    rows = "(amb (chain (unify $x 1) $_ ok) (chain (unify $x 2) $_ bad) (+ $y 1))"
    once(f"(count (collapse {rows}))", xy, one, "2")
    once(f"(reflect (collapse {rows}))", xy, one, "3 ok")
    once("(count (collapse (amb (chain (unify $x $y) $_ equal) (+ $x $y))))", xy, one, "1")
    once("(answers:values (reify (amb (Pair $x 3) (+ $y 2))))", xy, one, "(4 (Pair 1 3))")
    once(f"(count (collapse (amb (count (collapse {rows})) (chain (unify $x 2) $_ bad))))",
         xy, one, "1")
    once("(Pair (count (collapse (amb (+ $x 1) (+ $y 2)))) $x)",
         xy, "(Refined 2 0 0)", "(Pair 2 1)")
    once("(delay $d (amb (+ $y 1) 7) (reflect (collapse (Pair (force $d) (force $d)))))",
         "($y 2)", one, "(Pair 3 3) (Pair 7 7)")
    once("(delay $c (amb (+ $x $y) 5) "
         "(let $b (collapse (force $c)) (Pair (reflect $b) (force $c))))",
         xy, one, "(Pair 3 3) (Pair 5 5)")

    # Killing a whole caller is not the same as its last child failing.
    # One may legitimately count zero or select Empty only in the latter case.
    rejected = "(Refined 0 0 1)"
    given = "($x 2) ($y 3)"
    once("(chain (unify $x 1) $_ (count (collapse (amb yes (+ $y 1)))))", given, rejected, "")
    once("(count (collapse (chain (unify $x 1) $_ (+ $y 1))))", given, rejected, "0")
    once("(case (chain (unify $x 1) $_ (+ $y 1)) ((Empty none) ($v $v)))",
         given, rejected, "none")
    once("(chain (unify $x 1) $_ (case (+ $y 1) ((Empty none) ($v $v))))", given, rejected, "")
    once("(count (collapse (chain (unify $x 1) $_ (count (collapse (+ $y 1))))))",
         given, rejected, "0")
    once("(amb (chain (unify $x 1) $_ (count (collapse (amb yes (+ $y 1))))) "
         "(count (collapse (amb (chain (unify $x 1) $_ keep) (+ $y 2)))))",
         given, "(Refined 1 0 1)", "1")
    once("(count (collapse (amb (reflect (range-atom 0 512)) (+ $x $y))))", xy, one, "513")

    # Equal counts in every fully specified world need not give equal
    # counts with one field left open. The tick releases a silent guard.
    fields = """(Pair
        (count (collapse (amb (chain (unify $x True) $_ yes)
                              (chain (unify $x False) $_ yes) (let 1 (+ $tick 1) (fail)))))
        (count (collapse (amb (chain (unify $y True) $_ yes)
                              (chain (unify $y False) $_ yes) (let 1 (+ $tick 1) (fail))))))"""
    for x, y in product((None, True, False), repeat=2):
        tell = "($tick 0)" + (f" ($x {x})" if x is not None else "")
        tell += f" ($y {y})" if y is not None else ""
        once(fields, tell, one, f"(Pair {1 + (x is None)} {1 + (y is None)})")

    # A name from entered code can have no reader-owned frame. It still
    # belongs to the caller, even if the answer is a ground constant.
    use = """(let $b (collapse (amb (chain (unify $x 1) $_ ok) (chain (unify $x 2) $_ bad)))
                (Pair (reflect $b) $x))"""
    if run("!" + use) != ["[(Pair bad 2), (Pair ok 1)]"]:
        raise AssertionError("direct capture")
    check(f"!(let $h (search {use}) (take $h 10))", "(Page ((Pair bad 2) (Pair ok 1)) complete)")
    check("""(= (read $x) $x)
             !(let* (($h (search (Pair (reflect (collapse (amb (read 2) (read 3) (+ $y 4)))) $x)))
                      ($_ (take $h 8)) ($_ (work:refine $h (quote (($y 1) ($x end))))))
                 (take $h 8))""", "(Page ((Pair 5 end) (Pair 3 end) (Pair 2 end)) complete)")
    # Count compatibility of occurrences, not distinct returned values.
    for x, y, z in product(range(3), repeat=3):
        private = ("(amb same (chain (unify $x 1) $_ same) (chain (unify $x 1) $_ same) "
                   "(chain (unify $y $x) $_ same) (chain (unify $y 0) $_ same) "
                   "(let 2 (+ $z 1) same))")
        n = 1 + 2 * (x == 1) + (x == y) + (y == 0) + (z == 1)
        check(f"""!(let* (($h (search (count (collapse {private})))) ($_ (take $h 8))
                         ($first (work:refine $h (quote (($x {x})))))
                         ($last (work:refine $h (quote (($y {y}) ($z {z}))))))
                    (R $first $last (take $h 8)))""",
              f"(R (Refined 0 1 0) {one} (Page ({n}) complete))")
    check("!(let $h (search (+ $x $y)) (work:refine $h (quote (($x 1)))))", "not-waiting")
    check("""!(let* (($h (search (+ $x $y))) ($cut (take $h 1 0))
                     ($bad (work:refine $h (quote (($x 0))))) ($ready (take $h 5))
                     ($good (work:refine $h (quote (($x 2) ($y 3))))))
               (R $cut $bad $ready $good (take $h 10)))""",
          f"(R (Page () paused) not-waiting {WAIT} {one} (Page (5) complete))")
    check("""!(let* (($h (search (amb done (+ $x $y)))) ($_ (take $h 1)))
                   (work:refine $h (quote (($x 1)))))""", "not-waiting")
    for op, result in [("transfer", "moved"), ("cancel", "cancelled")]:
        check(f"""!(let* (($h (search (+ $x $y))) ($_ (take $h 8)) ($_ (work:{op} $h)))
                    (work:refine $h (quote (($x 1)))))""", result)

    # A bad last entry must not commit an earlier binding, even on a different branch.
    for packet, problem in [
        ("()", "invalid-input"), ("(($x 0) ($y $h))", "invalid-input"),
        ("(($x 0) ($y $x))", "invalid-input"), ("(($x 0) ($y 2 3))", "invalid-input"),
        ("(($x 0) (slot 1))", "invalid-input"), ("(($x 0) ($x 1))", "duplicate-input"),
        ("(($x 0) ($z 2))", "outside-scope"),
    ]:
        check(f"""!(let* (($h (search (amb (+ $x 10) (+ $y 20)))) ($_ (take $h 8))
                         ($bad (work:refine $h (quote {packet})))
                         ($good (work:refine $h (quote ({xy})))))
                    (R $bad $good (take $h 8)))""",
              f"(R {problem} (Refined 2 0 0) (Page (11 22) complete))")
    check("""!(let* (($h (search (let 3 (+ $x 1) $x))) ($_ (take $h 8))
                     (((Conditional $y $eq)) (work:obligations $h))
                     ($bad (work:refine $h (quote (($y 4)))))
                     ($good (work:refine $h (quote (($x 2))))))
               (R $bad $good (take $h 8)))""",
          "(R outside-scope (Refined 1 0 0) (Page (2) complete))")

    first, both, later = run(EXAMPLE.read_text())
    slots = re.findall(r"\$G#\d+", first)
    if len(slots) != 4 or slots[0] != slots[1] or slots[2] != slots[3] or slots[0] == slots[2]:
        raise AssertionError(("each row binds its own G", first))
    rows = " ".join(
        f"(Conditional (Answer left (ctx {slot} left right)) "
        f"(Equations (((f (Lam (ctx {slot} (idx 0) (idx 0)))) (f (Lam {rhs}))))))"
        for slot, rhs in zip(slots[::2], ["a", "(idx 0)"]))
    if (first != f"[(Report {WAIT} (Refined 0 2 2) {WAIT} ({rows}) "
                 "(Refined 1 0 1) (Page ((Answer left a)) complete))]" or
            both != "[(Report (Refined 1 0 3) (Page ((Answer left a)) complete))]" or
            later != "[(Report (Refined 0 1 0) (Refined 1 0 0) (Page ((Pair 3 2)) complete))]"):
        raise AssertionError((first, both, later))

    # Count occurrences independently of the VM: two identity rows, one constant.
    # On a diagonal input, either projection looks like the identity. Off diagonal
    # we must recover the particular projection supplied, not an arbitrary unifier.
    facts = "(f (fn i i)) (f (fn j j)) (f (fn i a))"
    choice = "(unify (fn x (fn y (ctx $k x y))) (fn i (fn j {})) $k bad)"
    check(f"!(let* (($p {choice.format('i')}) ($q {choice.format('j')})) (R $q))", "(R bad)")
    other = choice.replace("$k", "$l")
    check(facts + f"""!(let* (($p {choice.format('i')})
                  ($h (search (count (collapse (match &self (f (fn x (ctx $F x x))) (Result $F))))))
                  ($b (take $h 10)) ($r (work:refine $h (quote (($F $p))))))
               (R $b $r (take $h 12)))""", f"(R {WAIT} (Refined 2 0 1) (Page (2) complete))")
    query = """(match &self (, (f (fn x (ctx $F x x))) (f (fn t (ctx $G t t))))
                            (Answer (ctx $F left right) (ctx $G left right)))"""
    projections = [("i", "left", 2), ("j", "right", 2), ("a", "a", 1)]
    for (p, left, n), (q, right, m) in product(projections, repeat=2):
        count = n * m
        bag = " ".join([f"(Answer {left} {right})"] * count)
        start = f"""!(let* (($p {choice.format(p)}) ($q {other.format(q)})
                      ($h (search {query})) ($_ (take $h 20))"""
        for packet in ("($F $p) ($G $q)", "($G $q) ($F $p)"):
            check(facts + start + f"""($r (work:refine $h (quote ({packet})))))
                                    (R $r (take $h 20)))""",
                  f"(R (Refined {count} 0 {9-count}) (Page ({bag}) complete))")
        check(facts + start + """($r (work:refine $h (quote (($F $p)))))
                                  ($mid (take $h 20))
                                  ($s (work:refine $h (quote (($G $q))))))
                               (R $r $mid $s (take $h 20)))""",
              f"(R (Refined 0 {3*n} {9-3*n}) {WAIT} (Refined {count} 0 {3*n-count}) "
              f"(Page ({bag}) complete))")

    check(facts + f"""!(let* (($h (search {query})) ($_ (take $h 20))
                          ($_ (add-atom &self (f (fn x b)))))
                       (work:refine $h (quote (($F 1)))))""", "invalidated")
    # A non-flat field can change upon substitution. Use only a stable
    # outer constructor, and require explicit revalidation before refinement.
    for edit, disjoint in [("(unrelated value)", True), ("(f a b)", True),
                           ("(f a)", False), ("(f (fn y y))", False),
                           ("(f $x)", False), ("($g 1)", False),
                           ("(ctx (Contextual 0 (f (fn y y))))", False)]:
        check(facts + f"""!(let* (($p {choice.format('i')})
                  ($h (search (match &self (f (fn x (ctx $F x x))) (Result (ctx $F l r)))))
                  ($_ (take $h 20)) ($_ (add-atom &self {edit}))
                  ($pre (work:refine $h (quote (($F $p)))))
                  ($valid (work:revalidate $h)) ($r (work:refine $h (quote (($F $p))))))
                (R $pre $valid $r (take $h 20)))""",
              "(R invalidated revalidated (Refined 2 0 1) (Page ((Result l) (Result l)) complete))"
              if disjoint else "(R invalidated invalidated invalidated invalidated)")
    # Extending the output must not wrap a delayed comparison in all
    # previous successful equations. Its scope and size are unchanged.
    for width in (1, 8, 24):
        names = " ".join(f"$v{i}" for i in range(width))
        offers = " ".join(f"($_ (work:refine $h (quote (($v{i} {i})))))" for i in range(width))
        nums = " ".join(map(str, range(width)))
        line, = run(f"""(f (fn i i))
           !(let* (($p {choice.format('j')})
                   ($h (search (match &self (f (fn t (ctx $F t t))) (R (ctx $F l r) {names}))))
                   ($_ (take $h 20)) {offers}
                   ($open (work:obligations $h)) ($_ (work:refine $h (quote (($F $p))))))
              (Result $open (take $h 20)))""")
        expected = (f"[(Result ((Conditional (R (ctx F l r) {nums}) "
                    "(Equations (((f (Lam (ctx F (idx 0) (idx 0)))) (f (Lam (idx 0)))))))) "
                    f"(Page ((R r {nums})) complete))]")
        if re.sub(r"\$F#\d+", "F", line) != expected:
            raise AssertionError((line, expected))
    # The output fields can be supplied before the equation wakes.
    # The already bound tag still filters, even though it no longer
    # occurs in the normalized equation. F and G are the same input.
    aliased = """(event 1 (fn i i)) (event 1 (fn i i)) (event 2 (fn i i))
!(let* (($p (unify (fn x (fn y (ctx $k x y))) (fn i (fn j j)) $k bad))
        ($h (search (chain (unify $F $G) $_
                       (match &self (event $tag (fn t (ctx $F t t))) (R $tag $a $b (ctx $F l r))))))
        ($a1 (take $h 8))
        ($t (work:refine $h (quote (($a 3) ($b 4)))))
        ($u (work:refine $h (quote (($tag 1)))))
        ((Frontier 0 1 2 fifo $steps) (work:view $h))
        (not-waiting (work:refine $h (quote (($a 5)))))
        ($w (take $h 8))
        ($v (work:refine $h (quote (($a AGAIN)))))
        ($r REPLY))
    (Report $a1 $t $u $w $v $r (take $h 8)))
"""
    for reply, count in [("(work:refine $h (quote (($F $p))))", "(Refined 2 0 0)"),
                         ("(work:input $h $G $p)", "2")]:
        check(aliased.replace("REPLY", reply).replace("AGAIN", "3"),
              f"(Report {WAIT} (Refined 0 3 0) (Refined 0 2 1) {WAIT} (Refined 0 2 0) "
              f"{count} (Page ((R 1 3 4 r) (R 1 3 4 r)) complete))")
    check(aliased.replace("REPLY", "(work:refine $h (quote (($F $p))))").replace("AGAIN", "5"),
          f"(Report {WAIT} (Refined 0 3 0) (Refined 0 2 1) {WAIT} "
          "(Refined 0 0 2) not-waiting (Page () complete))")
    # Reordering the earlier tells must preserve both observed values
    # and counts. Check all intermediate receipts, not only the last bag.
    history = []
    for order, tag, last, key in product(permutations(("a", "b", "tag")), (1, 2), (3, 5), ("F", "G")):
        values = {"a": 3, "b": 4, "tag": tag}
        alive, steps, receipts = 3, [], []
        for i, name in enumerate(order):
            n = 3 - tag if name == "tag" else alive
            receipts.append(f"(Refined 0 {n} {alive - n})")
            steps.append(f"($s{i} (work:refine $h (quote ((${name} {values[name]})))))")
            # Even a rejected child has to retire before the next tell.
            if n < alive:
                steps.append(f"({WAIT} (take $h 8))")
            alive = n
        accepted = alive if last == 3 else 0
        receipts.append(f"(Refined 0 {accepted} {alive - accepted})")
        steps.append(f"($s3 (work:refine $h (quote (($a {last})))))")
        steps.append(f"($r (work:refine $h (quote ((${key} $p)))))")
        report = f"(Refined {accepted} 0 0)" if accepted else "not-waiting"
        answers = " ".join([f"(R {tag} 3 4 r)"] * accepted)
        history.append((f"""!(let* (($p {choice.format('j')})
            ($h (search (chain (unify $F $G) $_
              (match &self (event $tag (fn t (ctx $F t t))) (R $tag $a $b (ctx $F l r))))))
            ($start (take $h 8)) {' '.join(steps)})
          (Done $start $s0 $s1 $s2 $s3 $r (take $h 8)))""",
          f"[(Done {WAIT} {' '.join(receipts)} {report} (Page ({answers}) complete))]"))
    header = "(event 1 (fn i i)) (event 1 (fn i i)) (event 2 (fn i i))\n"
    got = run(header + "\n".join(query for query, _ in history))
    for (query, expected), actual in zip(history, got, strict=True):
        if actual != expected:
            raise AssertionError((query, expected, actual))

    # If the last child dies, its caller must already see the input.
    check(f"""!(let* (($p {choice.format('a')})
                  ($h (search (case (unify (fn t (ctx $F t t)) (fn u u))
                                    ((Empty (failed $F)) ($ok yes)))))
                  ($_ (take $h 20)) ($r (work:refine $h (quote (($F $p))))))
               (R $r (take $h 8)))""",
          "(R (Refined 0 0 1) (Page ((failed (Contextual 2 (lam (lam a))))) complete))")
    # A shared reading correlates both uses. Separate allocations give
    # the product. A paused single path is not a productive enumeration.
    def pair(i, j):
        return f"(Pair (Reading {i} 23) (Reading {j} 23))"

    def page(first, stop):
        return "(Page (" + " ".join(pair(i, i) for i in range(first, stop)) + ") more)"

    sensor = EXAMPLE.with_name("shared_sensor.metta").read_text()
    series = run(sensor)
    if series != [
        "[" + ", ".join(pair(i, i) for i in (1, 0)) + "]",
        "[" + ", ".join(pair(i, j) for i, j in product((1, 0), repeat=2)) + "]",
        f"[(Series {page(0, 3)} {page(3, 5)})]",
        "[(Limit (Page () paused) cancelled)]",
        f"[(StillPossible {WAIT} (Refined 0 1 0) {one} (Page (2) complete))]",
    ]:
        raise AssertionError(series)
    print(f"Relay joint refinement: {checks} runs passed, including {len(history)} tell histories")


if __name__ == "__main__":
    main()
