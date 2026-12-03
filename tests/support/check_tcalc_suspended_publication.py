#!/usr/bin/env python3
"""Resume a suspended transaction after a competing read-only input was changed."""
from pathlib import Path
import subprocess
import sys
import tempfile


def run(binary, root, source, fuel, change):
    # The harmless tail leaves an interval in which the prospective output is
    # already private, both dependencies have been read, and publication is pending.
    delay = "(s " * 96 + "zero" + ")" * 96
    source.write_text(f"""!(import! &self (library lib_tcalc_control))
!(bind! &input (new-space))
!(bind! &sink (new-space))
!(bind! &unrelated (new-space))
!(add-atom &input base)
!(add-atom &sink base)
!(add-atom &unrelated base)
(= (busy zero) ok)
(= (busy (s $n)) (busy $n))
(= (writer $epoch)
    (transaction
      (if (== (work:source-status &input (Work:Require $epoch)) Work:Current)
        (let* (((tf:fired ((mark))) (tf:fire &input ((absent changed)) (mark)))
               ($_ (add-atom &sink observed-absence))
               ($_ (println! pinned)) ($_ (busy {delay}))) won)
        (empty))))
!(let $e (work:source-epoch &input)
   (let $h (work-new (writer $e)) (add-atom &self (held $h))))
!(match &self (held $h) (let $_ (work-budget $h {fuel}) (work-take $h 1)))
!(println! cut)
!(before (collapse (get-atoms &sink)))
!(add-atom {change} changed)
!(match &self (held $h) (let $_ (work-budget $h 100000) (catch (work-take $h 1))))
!(after (sort-atom (collapse (get-atoms &sink))))
""")
    p = subprocess.run([binary, "--lang", "petta", source], cwd=root,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=True)
    return p.stdout.splitlines()


def main():
    binary = Path(sys.argv[1]).resolve()
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "suspension.metta"
        # Find a real cut after the guarded read. How many native instructions
        # lead to that cut is a property of the current scheduling implementation.
        for fuel in (12, 24, 48, 96, 192, 384):
            stale = run(binary, root, source, fuel, "&input")
            if ("pinned" in stale and stale.index("pinned") < stale.index("cut")
                    and "(taken () paused)" in stale):
                break
        else:
            raise AssertionError(f"could not observe a suspended private write: {stale}")
        assert "(before (base))" in stale, stale
        assert "(taken () (failed WorkHostError))" in stale, stale
        assert "(after (base))" in stale, stale
        assert stale.count("pinned") == 1, stale

        ok = run(binary, root, source, fuel, "&unrelated")
        assert ok.index("pinned") < ok.index("cut"), ok
        assert "(taken () paused)" in ok and "(before (base))" in ok, ok
        assert any(line.startswith("(taken (won) ") for line in ok), ok
        assert "(after (base observed-absence))" in ok, ok
        assert ok.count("pinned") == 1, ok
    print("Suspended transaction resumed exactly once; conflicting input refused, disjoint writer accepted")


if __name__ == "__main__":
    main()
