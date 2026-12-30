"""Metering, interruption boundaries and typed conversations on retained work."""
import argparse
from pathlib import Path

from check_intention import START
from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


EXAMPLE = ROOT / "examples/relay/late_confirmation.metta"
GUARD = """!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &g (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &p (propose &g))
!(preview &p)
"""


def revocation(binary):
    exact(binary, GUARD + """
!(bind! &w (work:live (amb first (let* (($z (+ 1 2)) ($r (world:revoke &hall &g)) ($_ (add-atom &self bad))) last))))
!(work:watch &w &g &p)
!(take &w 3 (Dispatches 100))
!(take &w 3)
!(work:view &w)
!(count (reify (match &self bad yes)))
!(world:history &hall)
!(work:cancel &w)
""", "watching", "(Page (first) (interrupted revoked))", "(Page () (interrupted revoked))",
          "(interrupted revoked)", "0",
          "(History (Event 1 () (Initial ((Active)))) (Event 2 (1) (Granted Rule)) "
          "(Event 3 (1 2) (Proposed ())) (Event 4 (2) Revoked))", "cancelled")
    exact(binary, GUARD + """
!(let* (($old (work:live (let $n (+ $x 1) (let $_ (add-atom &self seen) $n))))
        ($installed (work:watch $old &g &p))
        ($again (work:watch $old &g &p))
        ($begin (take $old 1 (Dispatches 20)))
        ($new (work:transfer $old))
        ($alias (work:input $old $x 7))
        ($input (work:input $new $x 7))
        ($blocked (work:fork $new))
        ($frozen (work:freeze $new))
        ($done (commit &g &p))
        ($second (work:input $new $x 8))
        ($view (work:obligations $new))
        ($replay (take $new 3))
        ($cancel (work:cancel $new)))
   (Moved $installed $again $begin $alias $input $blocked $frozen $done $second $view $replay $cancel (work:view $new)))
!(count (reify (match &self seen yes)))
""", "(Moved watching protected (Page () waiting) moved 1 protected protected (Committed ()) "
          "(interrupted spent) (interrupted spent) (Page () (interrupted spent)) cancelled cancelled)", "0")
    exact(binary, GUARD + """
!(bind! &guard (world:grant &hall (quote (Requires (Has (Refl zero) (Id Nat zero zero)) (Rule (read (Active)) (,))))))
!(bind! &other (propose &guard))
!(bind! &job (work:live (let $n (+ $x 1) (add-atom &self out))))
!(work:watch &job &guard &p)
!(work:watch &job &guard &other)
!(work:watch (search 2) &g &p)
!(add-atom &self (quote (: t (Definition Nat zero))))
!(take &job 2 (Dispatches 100))
!(remove-atom &self (quote (: t (Definition Nat zero))))
!(take &job 1)
!(count (reify (match &self out yes)))
""", "(interrupted unauthorized)", "watching", "protected", "(Page () (interrupted changed-theory))",
          "(Page () (interrupted changed-theory))", "0")
    exact(binary, """!(import! &self intent)
!(bind! &room (intent:start sample 3))
!(add-atom &self (quote (: bad (Definition Nat missing))))
!(get-type 3)
!(intent:stop &room)
!(world:facts &room)
""", "(UnresolvedSignature bad unknown)", "(Committed ((Stopped sample 3)))", "((Stopped sample 3))")


def module_watch(binary):
    source = GUARD + """!(bind! &m (module:install (quote (Source (Record (= (test) (amb first second second)))))))
!(bind! &job (module:search &m (quote (test))))
"""
    stopped = "(Page () (interrupted revoked))"
    exact(binary, source + """!(work:watch &job &g &p)
!(work:watch &job &g &p)
!(work:freeze &job)
!(work:fork &job)
!(take &job 1 1)
!(take &job 1 1000)
!(bind! &new (work:transfer &job))
!(take &job 2)
!(work:freeze &new)
!(work:fork &new)
!(world:revoke &hall &g)
!(work:view &new)
!(take &new 3 (Dispatches tree 500))
!(take &new 3)
!(work:transfer &new)
!(work:cancel &new)
!(module:query &m (quote (test)))
""", "watching", "protected", "protected", "protected", "(Page () paused)", "(Page (first) more)",
          "moved", "protected", "protected", "revoked", "(interrupted revoked)", stopped, stopped,
          "(interrupted revoked)", "cancelled", "(Answers (first second second))")

    # An earlier handoff of the declaration or a fork taken before the
    # watch has separate authority. A watch narrows every alias of this job.
    exact(binary, source + """
!(bind! &copy (work:fork &job))
!(bind! &alias &job)
!(work:watch &job &g &p)
!(work:watch &alias &g &p)
!(commit &g &p)
!(take &alias 2)
!(take &copy 4)
""", "watching", "protected", "(Committed ())", "(Page () (interrupted spent))",
          "(Page (first second second) complete)")

    # Find genuine parked visits with a nonempty private answer bank.
    # A zero-dispatch pull observes exactly what was already there.
    seen = set()
    for n in range(1, 33):
        parked = source + f"""
!(work:watch &job &g &p)
!(bind! &outer (work:live (take &job 3)))
!(take &outer 1 (Dispatches tree {n}))
"""
        drain = "!(take &job 3 (Dispatches 0))"
        watch, outer, ready = run(binary, parked + drain)
        check(watch == "[watching]", watch)
        if ready in ("[(Page (first) paused)]", "[(Page (first second) paused)]"):
            seen.add(ready)
            check(outer == "[(Page () paused)]", outer)
            exact(binary, parked + "!(world:revoke &hall &g)\n" + drain + "\n!(take &job 3)",
                  "watching", "(Page () paused)", "revoked", stopped, stopped)
    check(len(seen) == 2, seen)


def charges(binary):
    driver = """
!(let* (((Launched $job) (intent:launch &w &q (New 500000)))
        ($pages (map-atom (range-atom 0 ROUNDS) $i
          (case (take $job 1 (Dispatches CHUNK))
            (((Page ((Advice $t $p $v $a)) $s) (Done $a $s))
             ((Page () $s) $s) ($bad $bad))))))
    (Run $pages (work:view $job) (world:facts &w)))
"""
    reference = None
    for quantum in (100000, 5000, 511, 83):
        source = START + driver.replace("CHUNK", str(quantum)).replace("ROUNDS", str(100000 // quantum + 1))
        row, = run(binary, source)
        tag, pages, view, world = parse_row(row)
        check(tag == S("Run") and view[:5] == (S("Frontier"), 1, 0, 0, S("fifo")), row)
        check(world == parse_row("[((Turn trial 1 (Call (Ref method) ((Lam (succ (idx 0)))) (zero))))]"), world)
        done = parse_row("[(Done (succ zero) complete)]")
        i = pages.index(done)
        check(pages[:i] == (S("paused"),) * i and
              pages[i+1:] == (S("complete"),) * (len(pages)-i-1), row)
        if reference is None:
            reference = view[-1]
        # The admission and checker can charge more than one per visit.
        check(view[-1] == reference and i * quantum < reference, (quantum, view))
    exact(binary, START + """

!(let (Launched $job) (intent:launch &w &q (New 500000)) (bind! &worker $job))
!(bind! &driver (work:live (take &worker 1 (Dispatches 60000))))
!(let $r (take &driver 1 (Dispatches 100))
    (case $r (((Page ((Page (($tag $t $p $v $a)) $s)) $s2) (Done $a $s $s2)) ($bad $r))))
""", "(Done (succ zero) complete complete)")
    # A finite ancestor still enforces its ceiling. An attempted but
    # refused operation may itself cost a dispatch before the retry.
    paused, before, finished, after = run(binary, START + """

!(let (Launched $job) (intent:launch &w &q (New 500000)) (bind! &worker $job))
!(bind! &driver (work:live (take &worker 1 (Dispatches 60000))))
!(let $r (take &driver 1 5000)
    (case $r (((Page ((Page (($tag $t $p $v $a)) $s)) $s2) (Done $a $s $s2)) ($bad $r))))
!(work:view &worker)
!(let $r (take &driver 1 (Dispatches 100)) (case $r (((Page ((Page (($tag $t $p $v $a)) $s)) $s2) (Done $a $s $s2)) ($bad $r))))
!(work:view &worker)
""")
    check(paused == "[(Page () paused)]" and finished == "[(Done (succ zero) complete complete)]",
          (paused, finished))
    check(0 < parse_row(before)[-1] < reference <= parse_row(after)[-1], (before, after))


def scheduler(binary):
    exact(binary, """!(import! &self rotation)
!(let* (($h (search 11)) ($k (search 12))
        ($same-id (rotation:run Fair 1 50 2 (quote ((Evt 0 (Cancel a))))
                    ((Job a $h None) (Job a $k None))))
        ($same-work (rotation:run Fair 1 50 2 () ((Job a $h None) (Job b $h None)))))
   (Rejected $same-id $same-work (take $h 1) (take $k 1)))
!(rotation:run Fair 1 50 2 () (quote ((Bad broken))))
!(rotation:run Fair 1 50 2 () (quote ((Job a b c))))
!(rotation:run Fair 1 50 2 (quote ((Bad ignored))) ((Job x (search 3) None)))
""", "(Rejected (Outside addresses) (Outside owners) (Page (11) complete) (Page (12) complete))",
          "(Outside jobs)", "(Outside jobs)", "(Outside visit)")
    exact(binary, START + """

!(import! &self rotation)
(= (spin) (amb (amb) (spin)))
!(let* (((Launched $job) (intent:launch &w &q (New 500000)))
        ($rows ((Job commission $job None) (Job silent (search (spin)) None)))
        ($queue (rotation:open Fair 1 (Dispatches 5000) $rows))
        ($first (take $queue 2))
        ($active (rotation:advance $queue $first 4 ()))
        ($_ (intent:stop &w))
        ($end (rotation:advance $queue $active 2 (quote ((Evt 1 (Cancel silent)))))))
  (Result $end (world:facts &w)))
""", "(Result (Page ((Run Fair (Stop AllDone) (Active ()) (Waiting ()) "
          "(Retired ((Done commission (interrupted stale)) (Done silent cancelled))) (Emits ()) "
          "(Log ((Turn 0 commission (interrupted stale) ()) (EvtCancel 1 silent cancelled))))) "
          "complete) ((Stopped trial 1)))")
    header = (ROOT / "examples/relay/fair_visits.metta").read_text().split("; --- SUMMARY ---")[0]
    stale, pause, finished = run(binary, header + """

!(bind! &s (rotation:open Fair 1 (Dispatches 40) ((mk-blocked one 10) (mk-blocked two 20))))
!(bind! &opening (take &s 2))
!(bind! &wait (rotation:advance &s &opening 3 ()))
!(rotation:advance &s &opening 1 ())
!(let $p &wait $p)
!(rotation:advance &s &wait 3 (quote ((Evt 0 (Wake two 1)) (Evt 1 (Wake one 2)))))
""")
    check(stale == "[(NotAdvanced 0)]" and "(Stop IdleWaiting)" in pause
          and "(Waiting (one two))" in pause, (stale, pause))
    check(finished == "[(Page ((Run Fair (Stop AllDone) (Active ()) (Waiting ()) "
          "(Retired ((Done two complete) (Done one complete))) (Emits ((Emit two 21) (Emit one 12))) "
          "(Log ((EvtWake 0 two 1 1) (Turn 0 two complete (21)) (EvtWake 1 one 2 1) "
          "(Turn 1 one complete (12)))))) complete)]", finished)


def confirmation(binary):
    exact(binary, EXAMPLE, "(Reading (BadReply endpoints) (Selected (Consult 0 () dialogue (succ zero))) "
          "(Earlier (Page () (interrupted stale)) ((Open))) (Later (succ (succ zero)) "
          "((Delivered (Consult 0 () dialogue (succ zero)) station "
          "(Pair (succ (succ zero)) (Refl (succ (succ zero))))))) (Next (HandBack sampling)))")
    header = EXAMPLE.read_text().split("; Replace the consultation")[0]
    # Stop on either side of the final wake. The offer must still be
    # available for independent withdrawal, not consumed on cancellation.
    for when in ("before", "after"):
        queue = "!(consult:decide &job &selected Continue)\n"
        stop = "!(intent:stop &task)\n"
        result = run(binary, header + """
!(let (Launched $job) (intent:commission &task poll &receiver) (bind! &job $job))
!(bind! &page (consult:pull &job (Dispatches 5000)))
!(bind! &letter (consult:offer &page station &good &permit))
!(consult:submit &job &page (consult:letter &letter))
!(bind! &selected (consult:pull &job (Dispatches 5000)))
""" + (stop + queue if when == "before" else queue + stop) + """
!(consult:pull &job (Dispatches 5000))
!(consult:state &letter)
!(consult:withdraw &letter)
!(consult:state &letter)
""")
        wake = "[(interrupted stale)]" if when == "before" else "[1]"
        stopped = "[(Committed ((Stopped sampling 1)))]"
        middle = [stopped, wake] if when == "before" else [wake, stopped]
        check(result == ["[1]", *middle, "[(Page () (interrupted stale))]", "[((Open))]",
                         "[(Committed ((Withdrawn)))]", "[((Withdrawn))]"], result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    target = parser.parse_args().binary.resolve(strict=True)
    revocation(target)
    module_watch(target)
    charges(target)
    scheduler(target)
    confirmation(target)
    print("PASS: guarded dispatch, module transfers, parked answers, nested accounting and late confirmations")


if __name__ == "__main__":
    main()
