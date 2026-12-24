#!/usr/bin/env python3
"""Check that each branch owns its answers, with and without a scheduler."""

from pathlib import Path
import re
import subprocess
import sys


HEADER = """!(import! &self (library lib_transform))
!(bind! &s (new-space))
!(bind! &clock (new-state 0))
(= (tick) (let $t (get-state &clock) (let $_ (change-state! &clock (+ $t 1)) $t)))
"""

VISITS = """(= (inner $n)
   (if (== $n 0) (tick)
     (let $world (new-space)
       (let $_ (add-atom $world (door))
         (transform $world (, (take (door)) (let $answer (inner (- $n 1)))) $answer)))))
!(inner DEPTH)
!(clock (get-state &clock))
!(add-atom &s (job))
!(add-atom &s (job))
!(twice (collapse (transform &s (, (job) (let $k (tick))) $k)))
!(orders (collapse (transform &s (, (take (job)) (let $world (new-space))) ready)))
!(spent (collapse (match &s (job) unfilled)))
"""

# These dependencies are inside ordinary user code. No explicit collect
# or absent is present to tell the implementation which space to watch.
READS = """!(bind! &dest (new-space))
!(bind! &other (new-state 0))
(= (menu) (if (== (collapse (match &dest (won $y) yes)) ()) (superpose (red blue)) green))
!(add-atom &s (key))
!(wins (collapse (transform &s (, (key) (let $color (menu))) (won $color) &dest)))
!(fresh (collapse (transform &s (, (key) (let $color (menu))) (won $color) &dest)))
!(choices (collapse (match &dest (won $color) $color)))
(= (grade 7) True)
(= (grade 8) (== (get-state &clock) 0))
(= (aside $x) (let $_ (change-state! &other 1) $x))
(= (consume $x) (let $_ (change-state! &clock 1) $x))
(= (restore $x) (let $_ (change-state! &clock 1) (let $_ (change-state! &clock 0) $x)))
!(aside-results (collapse (transform &s (let True (grade $x)) (aside $x))))
!(written-back (collapse (transform &s (let True (grade $x)) (restore $x))))
!(records (collapse (tf:propose &s ((take (key)) (let True (grade $x))) (out $x))))
!(observed (collapse (transform &s (let True (grade $x)) (consume $x))))
!(stale (collapse (tf:fire &s ((take (key)) (let True (grade 8))) (out 8))))
!(retained (collapse (match &s (key) here)))
!(private-use (collapse (transform &s
   (, (let $world (new-space)) (let $_ (add-atom $world (item 7))) (take $world (item $n))) (got $n))))
!(bind! &empty (new-space))
!(stale-empty (collapse (transform &s
    (, (take (key)) (absent &empty (gone)) (let $_ (add-atom &empty (gone)))) bad)))
!(still-held (collapse (match &s (key) here)))
"""

# Direct scans and equation lookups both grant rights to the resulting
# answer. Revocation between replies must invalidate the second one.
AUTHORITY = """!(bind! &powers (new-space))
!(add-atom &powers (allow 7))
!(add-atom &powers (allow 8))
(= (permitted) (match &powers (allow $k) $k))
(= (revoke $x) (let $_ (remove-atom &powers (allow 8)) $x))
!(revoked (collapse (transform &s (let $x (permitted)) (revoke $x))))
!(next (collapse (transform &s (let $x (permitted)) $x)))
(= (auth 7) True)
(= (auth 8) True)
(= (retire $x) (let $_ (remove-atom &self (= (auth 8) True)) $x))
!(retired (collapse (transform &s (let True (auth $x)) (retire $x))))
!(now (collapse (transform &s (let True (auth $x)) $x)))
"""

RACE = """!(add-atom &s (ticket))
(= (compete $name) (transform &s (, (take (ticket)) (let $v (tick))) (winner $name $v)))
!(select 0 (search-policy
   (control FIFO (demand all) (retain True) (workers W) (budget LIMIT) (quantum 6)
      (costs native-events-v1) (receipts True)
      HISTORY))
   (superpose ((compete a) (compete b))))
!(ticks (get-state &clock))
!(left (collapse (match &s (ticket) here)))
"""


# What follows an answer changes the program. The answers that still wait rest on
# the definitions their question can use, through other functions too, and on no
# others: they come unless one of these was withdrawn or a new one was added.
DEFINITIONS = """(= (allowed $x) (if (== (barred $x) yes) False (listed $x)))
(= (listed 7) True)
(= (listed 8) True)
(= (listed 9) True)
(= (count) 0)
(= (by-name $f $x) ($f $x))
!(bind! &code (new-space))
!(add-atom &code (test 7 (listed 7)))
!(add-atom &code (test 8 (listed 8)))
(= (tested $x) (match &code (test $x $code) (eval $code)))
(= (follow $x) (let $_ CHANGE $x))
!(answers (collapse (transform &s (let True QUESTION) (follow $x))))
"""
UNRELATED = "(add-atom &self (= (seen $x) yes))"
WITHDRAWN = "(remove-atom &self (= (listed 9) True))"
CHANGES = [
    ("(allowed $x)", UNRELATED, "7 8 9"),
    ("(allowed $x)", "(let $n (count) (let $m (+ $n 1) (let $_ (remove-atom &self (= (count) $n)) "
                     "(add-atom &self (= (count) $m)))))", "7 8 9"),
    ("(allowed $x)", WITHDRAWN, "7"),
    ("(allowed $x)", "(add-atom &self (= (barred 8) yes))", "7"),
    ("(allowed $x)", "(add-atom &self (: listed (-> Number Bool)))", "7"),
    # Nothing but the run says which function these call.
    ("(by-name listed $x)", UNRELATED, "7"),
    ("(tested $x)", UNRELATED, "7"),
]


# What a question defines belongs to its own answers. What another question
# defines or withdraws ends the answers of each that can use it: on the same way,
# in the candidates found before, and for all rows of an extension at once.
OWNERS = """(= (known 0) 0)
(= (square $x) (let $old (collapse (known $x)) (let $v (* $x $x)
   (let $_ (add-atom &self (= (known $x) $v)) $v))))
(= (told none) yes)
(= (tell) (let $p (superpose (a b c)) (let $old (collapse (told $p))
   (let $_ (add-atom &self (= (told $p) yes)) $p))))
(= (sure $x) True)
(= (note $x) (let $_ (add-atom &self (= (seen $x) yes)) True))
(= (undo $x) (let $_ (add-atom &self (= (sure 9) False)) True))
(= (undo-four $x) (if (== $x 4) (undo $x) True))
(= (pick) 1)
(= (pick) 2)
(= (drop-two $x) (let $_ (remove-atom &self (= (pick) 2)) True))
!(add-atom &s (row 3))
!(add-atom &s (row 4))
!(answers (collapse (transform &s SOURCES $x)))
"""
OWNED = [
    ("(, (row $x) (let $v (square $x)))", "3 4"),
    ("(let $x (tell))", "a b c"),
    ("(, (row 3) (all (, (row $x) (let $v (square $x)))))", "3 4"),
    ("(, (row $x) (let True (sure $x)) (let True (note $x)))", "3 4"),
    ("(, (row $x) (let True (sure $x)) (let True (undo $x)))", ""),
    ("(, (row $x) (let True (sure $x)) (let True (undo-four $x)))", "3"),
    ("(, (let $x (pick)) (let True (drop-two $x)))", ""),
    ("(, (row 3) (all (, (row $x) (let True (sure $x)) (let True (undo-four $x)))))", ""),
]


def run(binary, lang, body, workers=0):
    options = ["--profile", "extended", "--num-threads", str(workers)] if workers else []
    result = subprocess.run([binary, "--lang", lang, *options, "-e", HEADER + body],
                            text=True, capture_output=True, check=True)
    return "\n".join(line.strip("[]") for line in result.stdout.splitlines())


def check_lookups(binary, lang):
    # A fused query must observe the spaces on both sides of the join.
    # Only an exact lookup can ignore an unrelated ground append.
    for nested in (False, True):
        for pattern, added, expected in (
            ("(item 7)", "(other 2)", "a b"),
            ("(item 7)", "(item 8)", "a b"),
            ("(item 7)", "(item 7)", "a"),
            ("(item 7)", "(item $open)", "a"),
            ("(item $x)", "(item 8)", "a"),
        ):
            lookup = f"(match &hold {pattern} yes)"
            if nested:
                lookup = f"(match &outer (unit) {lookup})"
            body = f"""!(bind! &hold (new-space))
!(bind! &outer (new-space))
!(add-atom &hold (item 7))
!(add-atom &outer (unit))
(= (menu) (if (== (collapse {lookup}) (yes)) (superpose (a b)) c))
(= (put $k) (let $_ (add-atom &hold {added}) $k))
!(given (collapse (transform &s (let $k (menu)) (put $k))))"""
            trace = run(binary, lang, body)
            assert f"(given ({expected}))" in trace.splitlines(), (lang, lookup, added, trace)


def check_service_effects(binary, lang):
    """A visit owns its effects. Earlier replies still need their own authority."""
    memo = """!(bind! &cache (new-space))
(= (lookup $x) (collapse (match &cache (memo $x $v) $v)))
(= (square $x)
   (let $old (lookup $x)
     (if (== $old ())
         (let $v (* $x $x) (let $_ (add-atom &cache (memo $x $v)) $v))
         (car-atom $old))))
!(add-atom &s (job 3))
!(answer (collapse (transform &s
   (, (take (job $x)) (let $k (square $x)) (let $m (square (+ $x 1))))
   (done $x $k $m))))
!(entries (collapse (match &cache (memo $x $v) (entry $x $v))))
!(left (collapse (match &s (job $x) $x)))"""
    trace = run(binary, lang, memo).splitlines()
    assert "(answer ((done 3 9 16)))" in trace and "(left ())" in trace, trace
    assert "(entries ((entry 3 9) (entry 4 16)))" in trace, trace

    choices = """!(add-atom &s (job 1))
!(add-atom &s (job 2))
!(add-atom &s (job 3))
!(taken (collapse (transform &s
   (, (let $x (match &s (job $x) $x)) (take (job $x))) (done $x))))
!(left (collapse (match &s (job $x) $x)))
!(add-atom &s (parent a b))
!(add-atom &s (parent a c))
!(add-atom &s (parent b d))
!(add-atom &s (ask a))
(= (child $x) (match &s (parent $x $y) $y))
!(added (collapse (transform &s (, (ask $x) (let $y (child $x))) (reached $y) &s)))
!(answers (collapse (match &s (reached $y) $y)))"""
    trace = run(binary, lang, choices).splitlines()
    assert "(taken ((done 1) (done 2) (done 3)))" in trace and "(left ())" in trace, trace
    assert "(added (1 1))" in trace and "(answers (b c))" in trace, trace

    copies = """!(add-atom &s (job 1))
!(add-atom &s (job 1))
!(taken (collapse (transform &s
   (, (let $x (match &s (job $x) $x)) (take (job $x))) (done $x))))
!(left (collapse (match &s (job $x) $x)))
!(bind! &w (new-space))
!(add-atom &w (allow a))
!(add-atom &w (allow b))
(= (replace $v) (let $_ (remove-atom &w (allow b)) (let $_ (add-atom &w (allow b)) $v)))
!(kept (collapse (transform &s (let $k (match &w (allow $k) $k)) (replace $k))))
!(fresh (collapse (transform &s (let $k (match &w (allow $k) $k)) $k)))"""
    trace = run(binary, lang, copies).splitlines()
    assert "(taken ((done 1) (done 1)))" in trace and "(left ())" in trace, trace
    assert "(kept (a))" in trace and "(fresh (a b))" in trace, trace

    world = """!(bind! &w (new-space))
!(add-atom &w (door))
!(add-atom &s (key))
(= (peek) (collapse (transform &w (door) open)))
(= (menu) (if (== (peek) (open)) (superpose (a b)) c))
(= (shut $x) (let $_ (remove-atom &w (door)) $x))
!(accepted (collapse (transform &s (, (key) (let $k (menu))) (shut $k))))
!(next (collapse (transform &s (, (key) (let $k (menu))) $k)))"""
    trace = run(binary, lang, world).splitlines()
    assert "(accepted (a))" in trace and "(next (c))" in trace, trace
    # Planning a second read does not reach it if the first one fails.
    missed = world.replace("(door) open)", "(, (missing) (door)) open)").replace(
        "(== (peek) (open))", "(== (peek) ())")
    trace = run(binary, lang, missed).splitlines()
    assert "(accepted (a b))" in trace and "(next (a b))" in trace, trace
    # PeTTa can materialize an empty logical location at its first write.
    # Adding a fact on a skipped branch is harmless. Adding a missing
    # prerequisite changes the answer and retires the saved alternatives.
    empty = """!(bind! &w (new-space))
(= (peek) (collapse (transform &w (, (no) (door)) open)))
(= (menu) (if (== (peek) ()) (superpose (a b)) c))
(= (arrive $x) (let $_ (add-atom &w (door)) $x))
!(served (collapse (transform &s (let $k (menu)) (arrive $k))))"""
    trace = run(binary, lang, empty).splitlines()
    assert "(served (a b))" in trace, trace
    trace = run(binary, lang, empty.replace("(, (no) (door))", "(door)")).splitlines()
    assert "(served (a))" in trace, trace
    if lang == "petta":
        trace = run(binary, lang, world.replace(
            "(collapse (transform &w (door) open))",
            "(transaction (collapse (match &w (door) open)))")).splitlines()
        assert "(accepted (a))" in trace and "(next (c))" in trace, trace
        trace = run(binary, lang, memo.replace(
            "(let $k (square $x))", "(let $k (transaction (square $x)))")).splitlines()
        assert "(answer ((done 3 9 16)))" in trace and "(left ())" in trace, trace
        assert "(entries ((entry 3 9) (entry 4 16)))" in trace, trace


def check_definitions(binary, lang):
    """An answer rests on what its question can use, however far away that is."""
    chain = "\n".join(f"(= (step{i} $x) (step{i + 1} $x))" for i in range(60))
    chain += "\n(= (step60 $x) (listed $x))\n"
    for question, change, expected in CHANGES + [
            ("(step0 $x)", UNRELATED, "7 8 9"), ("(step0 $x)", WITHDRAWN, "7")]:
        body = DEFINITIONS.replace("QUESTION", question).replace("CHANGE", change)
        trace = run(binary, lang, chain + body)
        assert f"(answers ({expected}))" in trace.splitlines(), (lang, question, change, trace)
    for sources, expected in OWNED:
        trace = run(binary, lang, OWNERS.replace("SOURCES", sources))
        assert f"(answers ({expected}))" in trace.splitlines(), (lang, sources, trace)


def plain(binary):
    for lang in ("petta", "he"):
        check_lookups(binary, lang)
        check_service_effects(binary, lang)
        check_definitions(binary, lang)
        for depth in range(11):
            trace = run(binary, lang, VISITS.replace("DEPTH", str(depth)))
            for row in ["(clock 1)", "(twice (1 2))", "(orders (ready ready))", "(spent ())"]:
                assert row in trace.splitlines(), (lang, depth, trace)
        trace = run(binary, lang, READS)
        for row in ["(wins (1))", "(fresh (1))", "(choices (red green))", "(aside-results (7 8))",
                    "(written-back (7))", "(observed (7))", "(stale ())", "(retained (here))",
                    "(private-use ((got 7)))", "(stale-empty ())", "(still-held (here))"]:
            assert row in trace.splitlines(), (lang, row, trace)
        authority = run(binary, lang, AUTHORITY)
        for row in ["(revoked (7))", "(next (7))", "(retired (7))", "(now (7))"]:
            assert row in authority.splitlines(), (lang, row, authority)
        records, = (line for line in trace.splitlines() if line.startswith("(records "))
        assert records.count("(tf:cand ") == 2 and "(grade 7)" in records and "(grade 8)" in records
        setup = "\n".join(f"!(add-atom &s (order {i}))" for i in range(60))
        trace = run(binary, lang, setup + """
!(filled (collapse (transform &s (, (take (order $id)) (let $die (random-int 1 6))) (rolled $id))))
!(left (collapse (match &s (order $id) $id)))""")
        assert sorted(map(int, re.findall(r"\(rolled (\d+)\)", trace))) == list(range(60)), trace
        assert "(left ())" in trace.splitlines(), trace
    print("Both dialects visited one leaf at depths 0–10, filled 60 orders and rejected stale replies.")


def scheduled(binary, *, history):
    record = "(history (selections 256) (nodes 512) (bytes 1048576) (owners 20000))" if history else ""
    race = RACE.replace("HISTORY", record)
    for lang in ("petta", "he"):
        for workers in (1, 2, 4):
            body = race.replace("(workers W)", f"(workers {workers})")
            full = run(binary, lang, body.replace("LIMIT", "3000"), workers)
            assert re.search(r"\(Observation \(\(winner [ab] 0\)\) ", full), full[:240]
            assert "(status closed)" in full and "(ticks 1)\n(left ())" in full, full[-240:]
            counts = dict(re.findall(r'\(Counter "(worker-dispatch|worker-join)" (\d+)\)', full))
            assert counts["worker-dispatch"] == counts["worker-join"]
            assert (int(counts["worker-dispatch"]) > 0) == (workers > 1)
            explicit = body.replace("transform &s (, (take", "tf:fire &s ((take")
            direct = run(binary, lang, explicit.replace("LIMIT", "3000"), workers)
            assert re.search(r"\(Observation \(\(tf:fired \(\(winner [ab] 0\)\)\)\) ", direct), direct[:240]
            assert "(ticks 1)\n(left ())" in direct, direct[-180:]
            early = run(binary, lang, body.replace("LIMIT", "1"), workers)
            assert "(Observation ()" in early and "(status suspended)" in early, early[:180]
            assert "(ticks 0)\n(left (here))" in early, early[-180:]
    print("One winner and one tick at 1, 2 and 4 workers. A cut before the claim left both resources untouched.")


if __name__ == "__main__":
    executable = Path(sys.argv[1]).resolve(strict=True)
    plain(executable)
    if "--scheduled" in sys.argv[2:]:
        scheduled(executable, history="--without-history" not in sys.argv[2:])
