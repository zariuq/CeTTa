"""An integrated night-watch review, against independently generated logs."""
import argparse
from itertools import product
from pathlib import Path

from check_ambient import term
from check_trace_pairs import languages, reference
from check_views import observation
from conformance import Relay


ROOT = Path(__file__).resolve().parents[2]
LETTERS = ((), (0,), (1,), (2,), (4,))
STEPS = ((1, 2), (1,), (3,), (1,))
SENT = ("Monitor", 0, STEPS, (0, 3, 4, 3))
LOST = ("Monitor", 0, STEPS, (0, 1, 2, 2))
RETRY = ("Monitor", 0, ((1, 2), (1,), (2, 3), (1,)), (0, 1, 2, 2))
MODELS = ("Models", LETTERS, SENT, LOST)
SETUP = f"""!(import! &self image)
!(import! &self nat)
!(import! &self skill)
!(import! &self watch)
!(bind! &scene {term(MODELS)})
!(bind! &alt (watch:invoice))
!(bind! &art (watch:derive &alt 1500000))
!(bind! &tariff (watch:review &alt &art 1500000))
!(bind! &trained (watch:learn (watch:upfront) 6))
!(bind! &fast (watch:prepare &trained))
!(bind! &plans (watch:offers &tariff &fast (watch:menu &scene)))
!(bind! &choice (watch:choose &plans 3 10 watch:discreet))
"""
QUIET = ("--quiet",)


def ideal(right, depth, budget, urgent):
    options = []
    for d in range(depth + 1):
        n = reference(LETTERS, SENT, right, d)
        if n is not None and 1 + 2*n <= budget:
            options.append((d, n, 1 + 2*n))
    if not options:
        return "Wait"
    select = min(options, key=lambda x: (x[2], x[0]) if urgent else (x[0], x[2]))
    return term(("Use", *select, "Native"))


def example(r):
    slow = ideal(LOST, 3, 10, False)
    fast = ideal(LOST, 3, 10, True)
    r.check((ROOT / "examples/relay/night_watch.metta").read_text(),
            "((Checked SimpleFunctions) (Checked SimpleFunctions))",
            "(TariffChange Tariff False (Rejected article))",
            "(Uses True True True False)", "(Blocked CubicalPaths (FunctionLine))",
            "(Learned (Candidate (1 3 5 7 9 11) (Recurrence (1) (2 1))) (Answers (13)) 13)",
            "(True True True True)",
            "(Draft ((Estimate 2 5) (Estimate 2 9) (Estimate 3 5) (Estimate 3 9)) (Unresolved display))",
            "Changed", "(Corrected ((Estimate 2 9) (Estimate 3 5)))",
            "(Appraisals (Appraisal Mina Ada quiet Unhurried (Evidence False True 2)) "
            "(Appraisal Mina Ada quiet Prompt (Evidence True True 2)))",
            f"(Agenda {slow} {fast} Wait)",
            "(Pairs ((0 0) (2 2) (1 2) (3 3) (1 3)) True False)",
            "no-match", "(Committed ((Agree Ada)))", "(Committed ((Decline Ada)))",
            "(NotReceived stale)", "(LastAttempt (Refused stale))", "no-match",
            "(Committed ((Agree Ada)))", "(Receipt (Under Ada 2 4 Missing) (NotReceived spent))",
            "dfs", "(Earlier (timer timer timer timer) more)", "fifo", "(Contributor True)", "cancelled",
            "0", "(Page () paused)", "(Frontier 0 1 0 fifo 1)", "dfs", "fifo",
            "(Reviews more complete (Routes True ((inbox question translate)) 2 0))",
            "(Round 4 (Observed (Assigned review) (Assigned translate)))",
            "(Round 4 (Observed (Assigned audit) (Assigned review)))",
            "(Round 4 (Observed (Assigned audit) (Assigned translate)))",
            "(Disabled (After 1 2) (Event 0))", "unauthorized",
            "(Committed (Observed (Assigned audit)))",
            "(Committed (Round 4 (Observed (Assigned review) (Assigned translate))))", "spent",
            "(Withdrawn Rejected Rejected (Review (Local Ada) (Local Missing)))",
            "((Suggestion 0 (View 2) True False) (Suggestion 17 (View 3) True True))",
            "(Refused diagnosis)", ideal(RETRY, 2, 9, True), ideal(RETRY, 3, 9, True),
            args=QUIET)


def plans(r):
    # Enumerate log languages, then minimize over every depth rather
    # than trusting either the proposed menu or its annotations.
    queries, expected = [], []
    for right, (d, budget, urgent) in product((LOST, RETRY), product(range(5), (0, 4, 5, 8, 9, 10), (False, True))):
        score = "watch:quick" if urgent else "watch:discreet"
        ps = "&plans" if right == LOST else "&new"
        queries.append(f"!(watch:summary (watch:choose {ps} {d} {budget} {score}))")
        expected.append(ideal(right, d, budget, urgent))
    retry = term(("Models", LETTERS, SENT, RETRY))
    r.check(SETUP + f"!(bind! &new (watch:offers &tariff &fast (watch:menu {retry})))\n"
            + "\n".join(queries), *expected, args=QUIET)


def logs(r):
    # Include every observed word (also those absent from both
    # languages), not just words along an intended positive path.
    counts = dict.fromkeys(("Delivered", "Missing", "StillOpen", "OutsideModels"), 0)
    for d in range(4):
        views = [observation((i, LETTERS), d) for i in range(len(LETTERS))]
        representatives = {v: views.index(v) for v in set(views)}
        for n, (a, b) in enumerate(zip(languages(SENT, views), languages(LOST, views)), 1):
            if n > 4:
                break
            probes, outcomes = [], []
            for w in product(sorted(representatives), repeat=n):
                probes.append(tuple(representatives[v] for v in w))
                state = ("StillOpen" if w in b else "Delivered") if w in a else (
                    "Missing" if w in b else "OutsideModels")
                outcomes.append(state)
                counts[state] += 1
            setup = f"!(import! &self watch)\n!(bind! &scene {term(MODELS)})\n"
            r.check(setup + f"""!(bind! &read (watch:reader &scene {d}))
!(map-atom {term(probes)} $xs (App &read $xs))""", term(outcomes), args=QUIET)
            # Keep the independent, more expensive direct reporting
            # route on all the same inputs in smaller batches.
            for start in range(0, len(probes), 24):
                part = slice(start, start + 24)
                r.check(setup + f"""!(map-atom {term(probes[part])} $xs
    (let (Reports $stream) (watch:sample &scene {d} {n} $xs)
       (watch:read &scene {d} $stream)))""", term(outcomes[part]), args=QUIET)
    assert all(counts.values())
    return counts


def controls(r):
    r.check(SETUP + """
!(watch:choose &plans 3 10 (watch:strategy (watch:appraise Mina Ada quiet (Pain Other))))
!(watch:choose &plans 3 10 (fn pair (amb 1 1)))
!(watch:choose &plans 3 10 missing)
!(watch:choose &plans 3 10 (fn pair (fail)))
!(watch:summary (watch:choose &plans 3 10 (fn pair 2)))
!(watch:summary (watch:choose &plans 3 10 (fn pair (let (Costs $d $p) pair $d))))
!(watch:request Ada &scene (Limits 0 1) &choice &alt &art 0)
!(watch:request Ada &scene (Limits 3 10) &choice &alt &art 0)
!(let (Selected $s (Plan $d $n $fee $via $pf)) &choice
  (watch:request Ada &scene (Limits 3 10) (Selected $s (Plan $d $n 2 $via $pf)) &alt &art 1500000))
!(watch:request Ada &scene (Limits 3 10) (quote (Selected $s $x)) &alt &art 16000)
!(watch:bill &tariff (method:prepare (fn n (+ 1 n))) 4)
!(watch:bill &tariff NoMethod 4)
!(watch:sample &scene 2 4 (0 1 1))
!(watch:sample &scene 2 4 (0 8 8 8))
!(watch:sample &scene 2 4 (quote (0 1 $x 2)))
!(== (watch:sample &scene 2 4 (0 1 1 1)) (watch:sample &scene 2 4 (quote (0 1 1 1 $future))))
!(let (Models $rs $l $r) &scene
   (car-atom (watch:choose (watch:offers &tariff &fast (watch:menu (Models $rs $l $l)))
                           3 10 watch:quick)))
""", "(Unresolved history)", *["(Unresolved score)"]*3,
            ideal(LOST, 3, 10, False), ideal(LOST, 3, 10, True),
            "(Refused limits)", "(Pending budget)", "(Refused price)", "(Unresolved open request)",
            "(Charge 9 Staged)", "(Charge 9 Staged)", "(Pending records 1)", "(Invalid letter)",
            "(Unresolved records)", "True", "Unresolved", args=QUIET)


def readings(r):
    r.check(SETUP + """
!(watch:review-without &alt &art 1500000 (FunctionLine Eliminate))
!(watch:review-without &alt &art 1500000 (NotARule))
!(watch:review-without &alt &art 0 (FunctionLine))
!(car-atom (watch:review-without &alt &art 1500000 (ReverseLine)))
!(watch:review-without &alt &art 1500000 (quote ($name)))
!(watch:review-without &alt bogus 1500000 ())
!(bind! &req (watch:request Ada &scene (Limits 3 10) &choice &alt &art 1500000))
!(let* (((Request $scan $p) &req)
          ((Reports $xs) (watch:sample &scene 2 4 (0 2 2 1))))
    (map-atom ((Inbox Ada 2 4 $xs) (Inbox Lee 2 4 $xs) (Inbox Ada 2 3 $xs) (Inbox Ada 3 4 $xs)) $packet
       (car-atom (watch:listen $scan (Committed ($packet))))))
!(let* (((Request $scan $p) &req)
          ((Reports $xs) (watch:sample &scene 3 4 (0 2 2 1))))
    (watch:listen $scan (Committed ((Inbox Ada 2 4 $xs)))))
!(watch:sample &scene 2 4 (0 1 1))
!(watch:sample &scene 2 4 (0 8 8 8))
!(watch:sample &scene 2 4 (quote (0 1 $x 2)))

!(let (Request $scan $p) &req (watch:listen $scan (quote (Committed ((Inbox $who 2 4 ()))))))
!(let* (($alt (watch:invoice)) ((connects $p $t $before $after) (watch:receipts $alt))
  ($two (nat:term 2)) ($four (nat:term 4))
  ($f (watch:upfront))
  ($bound (quote (Sigma k Nat (Id Nat (App $f $two) k))))
  ($wrong (quote (Sigma k Nat (Id Nat (App $f $four) k)))))
   (RecordTest (car-atom (type:check (App $after $two) $bound))
               (car-atom (type:check (App $after $two) $wrong))))

""", "(Blocked CubicalPaths (FunctionLine Eliminate))", "(Outside rule-list)", "(Pending budget)",
            "Tariff", "(Outside rule-list)", "(Outside article)",
            "(Under NotReceived NotReceived NotReceived)", "(Invalid records)",
            "(Pending records 1)", "(Invalid letter)", "(Unresolved records)",
            "(Unresolved observation)", "(RecordTest Checked Rejected)", args=QUIET)


def notations(r):
    r.check(SETUP + """
!(bind! &raw (image:read (skill:image &trained)))
!(bind! &other (image:named &raw))
!(watch:roundtrip &raw metta)
(= (part) (quote (g $x)))
!(let ($a $b) ((part) (part)) (source:write metta (Source (Record (= (f $a) $b)))))
!(== (image:scoped (module:install &raw)) (image:scoped (module:install &other)))
!(== (image:pack &raw) (image:pack &other))
!(bind! &named (image:named (source:read metta "!(hold (fn x (pair x $a)) $b $a)")))
!(map-atom (metta pystyle spoken atoms) $s (watch:roundtrip &named $s))
!(image:named garbled)
!(map-atom (metta pystyle spoken atoms) $s
    (module:query (module:install (source:read $s (source:write $s &other))) (quote (sequence 6))))
""", "True", '(Unreadable "loss of source identity")', "True", "False",
            "(True True True True)", '(Unreadable "expected source document")',
            "((Answers (13)) (Answers (13)) (Answers (13)) (Answers (13)))", args=QUIET)


def handoff(r):
    r.check("""!(import-as! &self superposition sp)
!(import! &self desk)
!(import! &self desk (watch:document watch:order))
!(bind! &s (watch:document (Under Ada 2 4 Missing)))
!(bind! &order (watch:order Ada))
!(bind! &work (search (sp:search &s &order sp:keep)))
!(bind! &p (let (Page ($x) $left) (take &work 1) $x))
!(sp:verify &s &order &p)
!(desk:publish &s (Under Ada 3 2 Missing) &p)
!(desk:publish &s (Under Ada 2 4 Delivered) &p)
!(desk:publish &s (Under Bea 2 4 Missing) &p)
!(desk:publish &s (Under Ada 2 4 Missing) wrong)
!(let $p &p (desk:publish &s (quote (Under $id 2 4 Missing)) $p))
!(remove-atom &s (quote (Equation translate (Wire $x) (Local $x))))
!(desk:publish &s (Under Ada 2 4 Missing) &p)
""", "Accepted", "DifferentQuestion", "NoInvestigation", "NotVerified", "NotVerified",
            "(Unresolved handoff)", "NotVerified", args=QUIET)
    # The same cells under very different regimes. Authorization does not
    # come from the price law or an identical program at the other end.
    r.check(SETUP + """
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &key $k) (bind! &addr $a)))
(= (ask) (watch:open Ada &scene (Limits 3 10) &choice &alt &art 1500000 &addr (0 2 2 1)))
!(bind! &one (ask))
!(bind! &two (ask))
!(let (Watch $scan $w $g $card) &one (world:fork $w))
!(watch:reply &one &key Yes)
!(bind! &pending (watch:propose &one))
!(watch:reply &two &key Yes)
!(watch:commit &two &pending)
!(watch:reply &one &key Withdraw)
!(watch:commit &one &pending)
!(watch:commit &two (watch:propose &two))
""", "sealed", "(Committed ((Agree Ada)))", "(Committed ((Agree Ada)))",
            "(NotReceived unauthorized)", "(Committed ((Decline Ada)))",
            "(NotReceived stale)", "(Under Ada 2 4 Missing)", args=QUIET)


def guest(r):
    # Two distinct grounds support the same shallow plan. Resampling
    # yields a product, sharing a diagonal. Check bags, not printed order.
    one = ("Plan", 2, 4, 9, "Native", "east")
    rows = (one, (*one[:-1], "west"), ("Plan", 3, 2, 5, "Native", "other"))
    shared = [term(("Estimate", p[1], p[3])) for p in rows]
    separate = [term(("Estimate", p[1], q[3])) for p in rows for q in rows]
    r.check(f"""!(import! &self desk)
!(import-as! &self language lang)
!(bind! &guest (lang:compile (desk:language)))
!(bind! &rows {term(rows)})
!(bind! &question (desk:estimates &rows))
!(lang:run &guest &question)
!(lang:change &guest (quote (Demand Consult (seq fn))) (quote (Demand Consult (seq fn arg))))
!(lang:run &guest &question)
!(desk:aligned &rows ((Estimate 2 9) (Estimate 3 5)))
!(desk:aligned &rows ((Estimate 2 9) (Estimate 3 5) (Estimate 2 9)))
""", separate, "Changed", shared, "(Unresolved display)", term(rows), args=QUIET)


def forecast_tests(r):
    path = ROOT / "examples/relay/observations/forecast_test.metta"
    expect1 = "(Expect 1 (Template (0 0 0)) (Provenance 2 (a b)))"
    expect2 = "(Expect 2 (Template (1 0 0 0)) (Provenance 2 (c d)))"
    r.check(path.read_text(),
            f"(Proposed (Observe 7 (0 0 0 1 1 1) ({expect1} {expect2})))",
            f"(ConsistentWith 7 2 ({expect2}))", "(OutsideModels 7 3)",
            "(Consensus 6 1 ((Supported (Template (1 0 0 0)) 2 (c d))))",
            "ChangedExperiment", "ChangedExperiment", args=QUIET)

    # The histories agree as long as possible for the two orders.
    # One law stays at 1 after the first k terms. The other adds 1
    # to the term m positions back, so they split at k+m, even when
    # both predict 1 for the very next observation.
    def evidence(label, seed, weight):
        initial = tuple(range(seed, seed + len(weight)))
        history = initial + tuple(1 + weight[0]*i for i in initial)
        return ("Checked", label, history, ("Recurrence", initial, (1, *weight)))

    for m in range(2, 9):
        calls, expected = [], []
        for k in range(2, m + 1):
            first = (0,) * k
            second = (1,) + (0,) * (m-1)
            rows = tuple(evidence(label, seed, weights) for label, seed, weights in
                         (("a", 1, first), ("b", 3, first), ("c", 5, second), ("d", 8, second)))
            prefix = (0,) * k + (1,) * (m+2-k)
            votes = (("Expect", 1, ("Template", first), ("Provenance", 2, ("a", "b"))),
                     ("Expect", 2, ("Template", second), ("Provenance", 2, ("c", "d"))))
            calls.append(f"""!(let (Batch $table 4 0 0)
                   (skill:record-all (skill:library-empty) (quote {term(rows)}))
                 (watch:forecast-test $table (quote {term(prefix)}) 2 1))""")
            expected.append(term(("Observe", k+m, prefix, votes)))
        r.check("!(import! &self watch)\n!(import! &self skill)\n" + "\n".join(calls),
                *expected, args=QUIET)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    r = Relay(parser.parse_args().binary)
    example(r)
    guest(r)
    forecast_tests(r)
    readings(r)
    notations(r)
    handoff(r)
    plans(r)
    counts = logs(r)
    controls(r)
    print(f"PASS: night watch across 120 policy settings and {sum(counts.values())} words, "
          f"{counts}; {r.count} observations including batches")


if __name__ == "__main__":
    main()
