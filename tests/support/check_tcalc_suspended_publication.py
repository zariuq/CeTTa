#!/usr/bin/env python3
"""Resume a suspended transaction after a competing read-only input was changed."""
from pathlib import Path
import subprocess
import sys
import tempfile

AUTHORED = "(ABTBind Lam (Binders x) (App x (ABTBind Lam (Binders x) x)))"
RENAMED = "(ABTBind Lam (Binders y) (App y (ABTBind Lam (Binders x) x)))"
OPENED = "(App (Free scope-cut) (Lam (idx 0)))"


def run(binary, root, source, fuel, change, edit_kind="add", authored=AUTHORED):
    # The harmless tail leaves an interval in which the prospective output is
    # already private, both dependencies have been read, and publication is pending.
    delay = "(s " * 96 + "zero" + ")" * 96
    stored = f"(Stored {authored})"
    evidence = f"(Evidence {OPENED})"
    if edit_kind != "add":
        atom = stored if change == "&input" else evidence
        replacement = f"(Stored {RENAMED})" if edit_kind == "rename" else atom
        edit = f"(let $_ (remove-atom {change} {atom}) (add-atom {change} {replacement}))"
    else:
        edit = f"(add-atom {change} changed)"
    source.write_text(f"""!(import! &self (library lib_tcalc_control))
!(bind! &input (new-space))
!(bind! &witness (new-space))
!(bind! &sink (new-space))
!(bind! &unrelated (new-space))
!(add-atom &input {stored})
!(add-atom &witness {evidence})
!(add-atom &sink base)
!(add-atom &unrelated base)
(= (busy zero) ok)
(= (busy (s $n)) (busy $n))
(= (work-used (route-record $route $strategy $law $modes $observer $footprint
                            (work $used) $retained $owner $state $taken $transfers)) $used)
(= (writer $input-epoch $witness-epoch)
    (transaction
      (if (== (work:source-status &input (Work:Require $input-epoch)) Work:Current)
        (if (== (work:source-status &witness (Work:Require $witness-epoch)) Work:Current)
         (let* (((tf:fired ((Held $binder)))
                  (tf:fire &input ((absent changed) (read (Stored $binder))) (Held $binder)))
               ((Lam $body) (__cetta_abt_parse (AbtSignatures) $binder))
               ($opened (__cetta_abt_open (AbtSignatures) (Free scope-cut) $body))
               ((tf:fired ((mark))) (tf:fire &witness ((read (Evidence $opened))) (mark)))
               ($_ (add-atom &sink observed-absence))
               ($_ (println! pinned)) ($_ (busy {delay}))) (won $binder $opened))
         (empty))
        (empty))))
!(let $e (work:source-epoch &input)
   (let $w (work:source-epoch &witness)
     (let $h (work-new (writer $e $w)) (add-atom &self (held $h)))))
!(match &self (held $h) (let $_ (work-budget $h {fuel}) (work-take $h 1)))
!(println! cut)
!(before (collapse (get-atoms &sink)))
!(match &self (held $h) (before-work (work-used (work-record $h))))
!{edit}
!(match &self (held $h) (let $_ (work-budget $h 100000) (catch (work-take $h 1))))
!(match &self (held $h) (again (catch (work-take $h 1))))
!(after (sort-atom (collapse (get-atoms &sink))))
!(match &self (held $h) (after-work (work-used (work-record $h))))
""")
    p = subprocess.run([binary, "--lang", "petta", source], cwd=root,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=True)
    return p.stdout.splitlines()


def work_used(lines, key):
    prefix = f"({key}-work "
    fields = [line[len(prefix):-1] for line in lines if line.startswith(prefix)]
    assert len(fields) == 1, lines
    return int(fields[0])


def main():
    binary = Path(sys.argv[1]).resolve()
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "suspension.metta"
        # Find a real cut after the guarded read. How many native instructions
        # lead to that cut is a property of the current scheduling implementation.
        for fuel in (12, 24, 48, 96, 192, 384, 768):
            stale = run(binary, root, source, fuel, "&input")
            if ("pinned" in stale and stale.index("pinned") < stale.index("cut")
                    and "(taken () paused)" in stale):
                break
        else:
            raise AssertionError(f"could not observe a suspended private write: {stale}")
        assert "(before (base))" in stale, stale
        assert "(taken () (failed WorkInvalidated))" in stale, stale
        assert "(again (taken () (failed WorkInvalidated)))" in stale, stale
        assert "(after (base))" in stale, stale
        assert stale.count("pinned") == 1, stale
        assert work_used(stale, "after") == work_used(stale, "before"), stale

        for owner, edit in (("&input", "same"), ("&witness", "same"), ("&input", "rename")):
            replaced = run(binary, root, source, fuel, owner, edit)
            assert replaced.index("pinned") < replaced.index("cut"), replaced
            assert "(taken () paused)" in replaced and "(before (base))" in replaced, replaced
            assert "(taken () (failed WorkInvalidated))" in replaced, replaced
            assert "(again (taken () (failed WorkInvalidated)))" in replaced, replaced
            assert "(after (base))" in replaced and replaced.count("pinned") == 1, replaced
            assert work_used(replaced, "after") == work_used(replaced, "before"), replaced

        for authored in (AUTHORED, RENAMED):
            ok = run(binary, root, source, fuel, "&unrelated", authored=authored)
            assert ok.index("pinned") < ok.index("cut"), ok
            assert "(taken () paused)" in ok and "(before (base))" in ok, ok
            assert any(line.startswith(f"(taken ((won {authored} {OPENED})) ") for line in ok), ok
            assert "(again (taken () complete))" in ok, ok
            assert "(after (base observed-absence))" in ok, ok
            assert ok.count("pinned") == 1, ok
            assert work_used(ok, "after") > work_used(ok, "before"), ok
    print("Suspended transaction resumed exactly once; conflicting input refused, disjoint writer accepted")


if __name__ == "__main__":
    main()
