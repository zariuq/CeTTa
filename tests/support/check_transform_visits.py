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
; A state that holds again what an answer read from it is no reason against it.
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
; What the match adds itself is no obstacle, though it had found it absent.
!(own-addition (collapse (transform &s
    (, (take (key)) (absent &empty (gone)) (let $_ (add-atom &empty (gone)))) fired)))
!(still-held (collapse (match &s (key) here)))
!(bind! &cancel (new-space))
(= (cancel-put $x) (let $_ (add-atom &cancel (stop)) $x))
!(cancelled (collapse (transform &s (, (absent &cancel (stop)) (let $x (superpose (a b)))) (cancel-put $x))))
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
      POLICY))
   (superpose ((compete a) (compete b))))
!(ticks (get-state &clock))
!(left (collapse (match &s (ticket) here)))
"""

SCHEDULED_SCENARIOS = """(= (inner $n)
   (if (== $n 0) (tick)
     (let $world (new-space)
       (let $_ (add-atom $world (door))
         (transform $world (, (take (door)) (let $answer (inner (- $n 1)))) $answer)))))
(= (inner-pure $n)
   (if (== $n 0) 42
     (let $world (new-space)
       (let $_ (add-atom $world (door))
         (transform $world (, (take (door)) (let $answer (inner-pure (- $n 1)))) $answer)))))
!(bind! &other (new-state 0))
!(bind! &powers (new-space))
!(add-atom &powers (allow 7))
!(add-atom &powers (allow 8))
!(bind! &cancel (new-space))
!(add-atom &s (key))
(= (grade 7) True)
(= (grade 8) (== (get-state &clock) 0))
(= (aside $x) (let $_ (change-state! &other 1) $x))
(= (restore $x) (let $_ (change-state! &clock 1) (let $_ (change-state! &clock 0) $x)))
(= (consume $x) (let $_ (change-state! &clock 1) $x))
(= (permitted) (match &powers (allow $k) $k))
(= (revoke $x) (let $_ (remove-atom &powers (allow 8)) $x))
(= (cancel-put $x) (let $_ (add-atom &cancel (stop)) $x))
(= (do-aside) (transform &s (let True (grade $x)) (aside $x)))
(= (do-restore) (transform &s (let True (grade $x)) (restore $x)))
(= (do-consume) (transform &s (let True (grade $x)) (consume $x)))
(= (do-revoke) (transform &s (let $x (permitted)) (revoke $x)))
(= (do-cancel) (transform &s (, (absent &cancel (stop)) (let $x (superpose (a b)))) (cancel-put $x)))
(= (idle) idle)
!(select 0 (search-policy
   (control FIFO (demand all) (retain True) (workers W) (budget LIMIT) (quantum 6)
      POLICY))
   (superpose (GOAL (idle))))
!(clock (get-state &clock))
!(retained (collapse (match &s (key) here)))
"""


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
(= (exchange $v) (let $_ (remove-atom &w (allow b)) (let $_ (add-atom &w (allow c)) $v)))
!(exchanged (collapse (transform &s (let $k (match &w (allow $k) $k)) (exchange $k))))
!(fresh (collapse (transform &s (let $k (match &w (allow $k) $k)) $k)))"""
    trace = run(binary, lang, copies).splitlines()
    assert "(taken ((done 1) (done 1)))" in trace and "(left ())" in trace, trace
    # The first firing writes b anew: the question still gives b, so the second
    # answer stands. Once c is there instead, b is refused and c does not take
    # its place.
    assert "(kept (a b))" in trace and "(exchanged (a))" in trace, trace
    assert "(fresh (a c))" in trace, trace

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


def plain(binary):
    for lang in ("petta", "he"):
        check_lookups(binary, lang)
        check_service_effects(binary, lang)
        for depth in range(11):
            trace = run(binary, lang, VISITS.replace("DEPTH", str(depth)))
            for row in ["(clock 1)", "(twice (1 2))", "(orders (ready ready))", "(spent ())"]:
                assert row in trace.splitlines(), (lang, depth, trace)
        trace = run(binary, lang, READS)
        for row in ["(wins (1))", "(fresh (1))", "(choices (red green))", "(aside-results (7 8))",
                    "(written-back (7 8))", "(observed (7))", "(stale ())", "(retained (here))",
                    "(private-use ((got 7)))", "(own-addition (fired))", "(still-held ())",
                    "(cancelled (a))"]:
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


def obs_answers(trace):
    """Extract the top-level answer list of the first (Observation (...) ...) line."""
    line = next(row for row in trace.splitlines() if row.startswith("(Observation ("))
    pos = len("(Observation (")
    depth, items, cur = 0, [], []
    while pos < len(line):
        ch = line[pos]
        if ch == "(" :
            depth += 1
            cur.append(ch)
        elif ch == ")":
            if depth == 0:
                tok = "".join(cur).strip()
                if tok:
                    items.append(tok)
                break
            depth -= 1
            cur.append(ch)
        elif ch.isspace() and depth == 0:
            tok = "".join(cur).strip()
            if tok:
                items.append(tok)
            cur = []
        else:
            cur.append(ch)
        pos += 1
    return sorted(items)


def check_policy_fields(trace, workers, *, has_cost, has_history):
    assert "(status closed)" in trace, trace[:260]
    if has_cost:
        assert "(trace-status Complete)" in trace and "(work (Exact " in trace, trace[:320]
        counts = dict(re.findall(r'\(Counter "(worker-dispatch|worker-join)" (\d+)\)', trace))
        assert counts["worker-dispatch"] == counts["worker-join"], counts
        assert (int(counts["worker-dispatch"]) > 0) == (workers > 1), (workers, counts)
    else:
        assert "(cost " not in trace, trace[:260]
    if has_history:
        match = re.search(r"\(History .*?\(status (Complete|Incomplete)\)", trace)
        assert match is not None, trace[:360]
    else:
        assert "(history " not in trace, trace[:260]


def check_scheduled_space_lifetimes(binary, lang, workers):
    """Verify suspension/resume, escaping aliases, freed shared dependencies, and revocation."""
    init_box = ("!(bind! &box (new-state (new-space)))" if lang == "petta"
                else "!(bind! &box (let $init (new-space) (new-state $init)))")
    common = f"""{init_box}
(= (churn $n) (if (== $n 0) ok (let $t (new-space) (let $_ (add-atom $t (x $n)) (churn (- $n 1))))))
(= (inner $n)
   (if (== $n 0) (tick)
     (let $world (new-space)
       (let $_ (add-atom $world (door))
         (transform $world (, (take (door)) (let $answer (inner (- $n 1)))) $answer)))))
(= (idle) idle)
"""
    pol = f"(search-policy (control FIFO (retain True) (workers {workers}) (budget 5000) (quantum 6)))"
    pol_all = f"(search-policy (control FIFO (demand all) (retain True) (workers {workers}) (budget 5000) (quantum 6)))"
    pol_cut = f"(search-policy (control FIFO (demand all) (retain True) (workers {workers}) (budget 1) (quantum 6)))"

    # Suspend & resume with fresh local spaces (demand 1 and budget cut 1).
    resumed = run(binary, lang, common + f"""
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (superpose ((inner 2) (inner 2))))
   (let $_ (churn 20)
     (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
       (select 0 {pol_all} $r)
       (resumed $p $rest $t $t2))))
!(clock (get-state &clock))""", workers)
    assert "(resumed (0) (1) (status satisfied) (status closed))" in resumed, (lang, workers, resumed)
    assert "(clock 2)" in resumed, (lang, workers, resumed)

    cut = run(binary, lang, common + f"""
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 0 {pol_cut} (superpose ((inner 2) (idle))))
   (let $_ (churn 20)
     (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
       (select 0 {pol_all} $r)
       (bcut $p $rest $t $t2))))
!(clock (get-state &clock))""", workers)
    assert "(status suspended) (status closed))" in cut and "(clock 1)" in cut, (lang, workers, cut)

    # Escaping local space via state cell: external mutation must invalidate.
    esc_mut = run(binary, lang, common + f"""
(= (make-esc-box) (let $w (new-space) (let $_1 (add-atom $w (flag 1)) (let $_2 (change-state! &box $w) (transform $w (flag $x) $x)))))
(= (esc-box) (let $v (let $outer (new-space) (let $_3 (add-atom $outer (go)) (transform $outer (, (take (go)) (let $a (make-esc-box))) $a))) (superpose ((branch $v) (branch $v)))))
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (esc-box))
   (let $w (get-state &box)
     (let $_4 (add-atom $w (flag 2))
       (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
         (select 0 {pol_all} $r)
         (esc-mut $p $t2)))))""", workers)
    assert "(esc-mut ((branch 1)) (status invalidated))" in esc_mut, (lang, workers, esc_mut)

    def save_and_resume(goal, tag):
        if lang == "petta":
            return f"""!(bind! &res (new-state (let (Observation $p $s $c (residual $r) $wk $t) (select 1 {pol} {goal}) $r)))
!(let $fresh (new-space) (change-state! &box $fresh))
!(churn 40)
!(let $r (get-state &res)
   (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
     (select 0 {pol_all} $r)
     ({tag} $t2)))"""
        return f"""!(let (Observation $p $s $c (residual $r) $wk $t) (select 1 {pol} {goal}) (bind! &res $r))
!(let $fresh (new-space) (change-state! &box $fresh))
!(churn 40)
!(let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
   (select 0 {pol_all} &res)
   ({tag} $t2))"""

    # Escaping local space via state cell: dropping and reclaiming it without mutation must invalidate.
    esc_free = run(binary, lang, common + f"""
(= (make-esc-box) (let $w (new-space) (let $_1 (add-atom $w (flag 1)) (let $_2 (change-state! &box $w) (transform $w (take (flag $x)) $x)))))
(= (esc-box) (let $v (let $outer (new-space) (let $_3 (add-atom $outer (go)) (transform $outer (, (take (go)) (let $a (make-esc-box))) $a))) (superpose ((branch $v) (branch $v)))))
{save_and_resume("(esc-box)", "esc-free")}""", workers)
    assert "(esc-free (status invalidated))" in esc_free, (lang, workers, esc_free)

    # Escaping local space via outer space: external mutation must invalidate.
    esc_sp = run(binary, lang, common + f"""
(= (make-esc-space) (let $w (new-space) (let $_1 (add-atom $w (flag 1)) (let $_2 (add-atom &s (held $w)) (match $w (flag $x) $x)))))
(= (esc-space) (let $v (make-esc-space) (superpose ((branch $v) (branch $v)))))
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (esc-space))
   (let $_3 (collapse (match &s (held $w) (add-atom $w (flag 2))))
     (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
       (select 0 {pol_all} $r)
       (esc-sp $p $t2))))""", workers)
    assert "(esc-sp ((branch 1)) (status invalidated))" in esc_sp, (lang, workers, esc_sp)

    # Escaping local space via returned answer: external mutation must invalidate.
    esc_ret = run(binary, lang, common + f"""
(= (make-esc-ret) (let $w (new-space) (let $_1 (add-atom $w (flag 1)) (let $_2 (match $w (flag $x) $x) $w))))
(= (esc-ret) (let $w (make-esc-ret) (superpose ($w $w))))
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (esc-ret))
   (let $w (car-atom $p)
     (let $_3 (add-atom $w (flag 2))
       (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
         (select 0 {pol_all} $r)
         (ret-escaped $t2)))))""", workers)
    assert "(ret-escaped (status invalidated))" in esc_ret, (lang, workers, esc_ret)

    # Freeing a pre-existing observed shared dependency while suspended must invalidate.
    shared_freed = run(binary, lang, common + f"""
!(let $w (new-space) (let $_1 (add-atom $w (flag 1)) (change-state! &box $w)))
(= (read-shared) (let $w (get-state &box) (transform $w (flag $x) $x)))
(= (shared-pair) (let $v (let $outer (new-space) (let $_2 (add-atom $outer (go)) (transform $outer (, (take (go)) (let $a (read-shared))) $a))) (superpose ((seen $v) (seen $v)))))
{save_and_resume("(shared-pair)", "shared-freed")}""", workers)
    assert "(shared-freed (status invalidated))" in shared_freed, (lang, workers, shared_freed)

    # Revocation in an observed space and in &self while suspended must invalidate.
    rev_space = run(binary, lang, common + f"""
!(bind! &powers (new-space))
!(add-atom &powers (allow 7))
(= (permitted) (match &powers (allow $k) $k))
(= (perm-pair) (let $v (permitted) (superpose ((ok $v) (ok $v)))))
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (perm-pair))
   (let $_ (remove-atom &powers (allow 7))
     (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
       (select 0 {pol_all} $r)
       (rev-space $p $t2))))""", workers)
    assert "(rev-space ((ok 7)) (status invalidated))" in rev_space, (lang, workers, rev_space)

    rev_self = run(binary, lang, common + f"""
(= (auth 7) True)
(= (auth 8) True)
!(let (Observation $p $s $c (residual $r) $wk $t)
   (select 1 {pol} (superpose ((auth 7) (auth 8))))
   (let $_ (remove-atom &self (= (auth 8) True))
     (let (Observation $rest $s2 $c2 $r2 $wk2 $t2)
       (select 0 {pol_all} $r)
       (rev-self $t2))))""", workers)
    assert "(rev-self (status invalidated))" in rev_self, (lang, workers, rev_self)


def scheduled(binary, *, history):
    costs = "(costs native-events-v1)"
    record = "(receipts True)"
    if history:
        record += " (history (selections 256) (nodes 512) (bytes 1048576) (owners 20000))"
    for lang in ("petta", "he"):
        for workers in (1, 2, 4):
            for price in ("", costs):
                for log in ("", record):
                    policy = f"{price} {log}".strip()
                    has_cost = bool(price)
                    has_hist = bool(log) and history
                    body = RACE.replace("(workers W)", f"(workers {workers})").replace("POLICY", policy)
                    full = run(binary, lang, body.replace("LIMIT", "3000"), workers)
                    assert re.search(r"\(Observation \(\(winner [ab] 0\)\) ", full), (lang, workers, policy, full[:240])
                    assert "(ticks 1)\n(left ())" in full, (lang, workers, policy, full[-240:])
                    check_policy_fields(full, workers, has_cost=has_cost, has_history=has_hist)

                    if has_cost and (has_hist or not history):
                        explicit = body.replace("transform &s (, (take", "tf:fire &s ((take")
                        direct = run(binary, lang, explicit.replace("LIMIT", "3000"), workers)
                        assert re.search(r"\(Observation \(\(tf:fired \(\(winner [ab] 0\)\)\)\) ", direct), direct[:240]
                        assert "(ticks 1)\n(left ())" in direct, direct[-180:]
                        check_policy_fields(direct, workers, has_cost=has_cost, has_history=has_hist)

                    # Ask-once nested depth, 7/8 choices, stale reads, permission changes & cancellation
                    base_sc = SCHEDULED_SCENARIOS.replace("(workers W)", f"(workers {workers})").replace("POLICY", policy)
                    for goal, want_items, want_clock in (
                        ("(inner 1)", ["0", "idle"], "(clock 1)"),
                        ("(inner 2)", ["0", "idle"], "(clock 1)"),
                        ("(inner 4)", ["0", "idle"], "(clock 1)"),
                        ("(inner-pure 3)", ["42", "idle"], "(clock 0)"),
                        ("(do-aside)", ["7", "8", "idle"], "(clock 0)"),
                        ("(do-restore)", ["7", "8", "idle"], "(clock 0)"),
                        ("(do-consume)", ["7", "idle"], "(clock 1)"),
                        ("(do-revoke)", ["7", "idle"], "(clock 0)"),
                        ("(do-cancel)", ["a", "idle"], "(clock 0)"),
                    ):
                        got = run(binary, lang, base_sc.replace("GOAL", goal).replace("LIMIT", "3000"), workers)
                        assert obs_answers(got) == sorted(want_items), (lang, workers, policy, goal, obs_answers(got), got[:320])
                        assert f"{want_clock}\n(retained (here))" in got, (lang, workers, policy, goal, got[-180:])
                        check_policy_fields(got, workers, has_cost=has_cost, has_history=has_hist)

                    # Early budget cut must never manufacture answers or leak side effects.
                    if (price == "" and log == "") or (has_cost and bool(log)):
                        early = run(binary, lang, body.replace("LIMIT", "1"), workers)
                        assert "(Observation ()" in early and "(status suspended)" in early, (lang, workers, policy, early[:180])
                        assert "(ticks 0)\n(left (here))" in early, (lang, workers, policy, early[-180:])
                        early_c = run(binary, lang, base_sc.replace("GOAL", "(do-consume)").replace("LIMIT", "1"), workers)
                        assert "(Observation ()" in early_c and "(status suspended)" in early_c, (lang, workers, policy, early_c[:180])
                        assert "(clock 0)\n(retained (here))" in early_c, (lang, workers, policy, early_c[-180:])
            check_scheduled_space_lifetimes(binary, lang, workers)
    print("One winner and one tick at 1, 2 and 4 workers across cost/history on and off, "
          "with nested fresh locals, escaping aliases, freed shared dependencies, suspend/resume, "
          "stale reads, permission changes, cancellation and budget cuts.")


if __name__ == "__main__":
    executable = Path(sys.argv[1]).resolve(strict=True)
    plain(executable)
    if "--scheduled" in sys.argv[2:]:
        scheduled(executable, history="--without-history" not in sys.argv[2:])
