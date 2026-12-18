#!/usr/bin/env python3
"""Check scoped part operations by unifying their results with ground probes."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


# Stored rows are freshened independently, even when both use the same
# spelling. In the inline control, equal spellings refer to the same variable.
PROBES = """!(import! &self part)
!(bind! &s (new-space))
!(add-atom &s (lit (pos (eq (m e $v) $v))))
!(add-atom &s (rhs (m $x $x)))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r)
     (case $p (((pos (eq (m (m red red) blue) blue)) distinct) ($other joined)))))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r)
     (case $p (((pos (eq (m (m red blue) blue) blue)) split) ($other kept)))))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r)
     (case $p (((pos (eq (m (m red red) red) blue)) split) ($other kept)))))
!(match &s (, (lit $l) (rhs $r))
   (case (pair $l $r) (((pair (pos (eq (m e blue) blue)) (m red red)) distinct) ($other joined))))
!(let $l (pos (eq (m e $v) $v)) (let $r (m $x $x)
   (let $p (part:replace $l (1 1 1) $r)
     (case $p (((pos (eq (m (m red red) blue) blue)) distinct) ($other joined))))))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r)
     (case (pair $l $p) (((pair (pos (eq (m e blue) blue)) (pos (eq (m (m red red) red) red))) lost) ($other kept)))))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r)
     (case (pair $r $p) (((pair (m blue blue) (pos (eq (m (m red red) red) red))) lost) ($other kept)))))
!(match &s (lit $l)
   (let $p (part:at $l (1 2))
     (case (pair $l $p) (((pair (pos (eq (m e blue) blue)) red) lost) ($other kept)))))
!(match &s (, (lit $l) (rhs $r))
   (let $p (part:replace $l (1 1 1) $r) (let $v (part:at $l (1 2)) (part:count $p $v))))
!(match &s (lit $l)
   (let $p (part:replace $l (1 1 1) $l)
     (case $p (((pos (eq (m (pos (eq (m e red) red)) blue) blue)) split) ($other kept)))))
"""

LOOP = """!(import! &self part)
!(bind! &s (new-space))
!(add-atom &s (lhs (f a $x $x)))
!(add-atom &s (rhs (m $x $x)))
(= (loop $n)
   (if (== $n 0) done
      (let $result (collapse (match &s (, (lhs $left) (rhs $right))
                             (part:replace $left (1) $right)))
           (loop (- $n 1)))))
!(loop ROUNDS)
"""

PROFILES = ("he", "he --profile he-dtt", "petta", "he --profile extended",
            "petta --profile extended")
MODES = ({}, dict(CETTA_HE_SHARED_EXECUTION="0", CETTA_OPEN_EQUATIONS_REFERENCE="1",
                  CETTA_PREPARED_PURE_REFERENCE="1", CETTA_PETTA_SEARCH_MACHINE="0"),
         dict(CETTA_OEM_COLLECT_STRESS="1", CETTA_PETTA_COLLECT_STRESS="1"))


def run(binary, file, profile, mode, answers, stats=False):
    cmd = [binary, "--lang", *profile.split()]
    if stats:
        cmd.append("--emit-runtime-stats")
    result = subprocess.run([*cmd, file], env={**os.environ, **mode},
                            text=True, capture_output=True)
    expected = (["true"] * 3 + answers if profile.startswith("petta")
                else ["[()]"] * 4 + [f"[{answer}]" for answer in answers])
    if result.returncode or result.stdout.splitlines() != expected:
        raise SystemExit(f"{profile} {mode} {file.name} expected {expected}\n"
                         f"{result.stdout}\n{result.stderr[:1000]}")
    if stats:
        return int(re.search(r"^runtime-counter frame-identity-live (\d+)$",
                             result.stderr, re.MULTILINE)[1])


def main(binary, stats):
    with tempfile.TemporaryDirectory() as work:
        for same in (False, True):
            file = Path(work) / ("same.metta" if same else "apart.metta")
            file.write_text(PROBES.replace("$v", "$x") if same else PROBES)
            answers = ["distinct", "kept", "kept", "distinct",
                       "joined" if same else "distinct", "kept", "kept", "kept", "2", "kept"]
            for profile in PROFILES:
                for mode in MODES:
                    run(binary, file, profile, mode, answers)

        # Storing fresh caller identities in the term universe gives the
        # right answers but pins both row frames on every iteration.
        if stats:
            for profile in PROFILES[:3]:
                live = []
                for rounds in (64, 2000):
                    file = Path(work) / f"loop-{rounds}.metta"
                    file.write_text(LOOP.replace("ROUNDS", str(rounds)))
                    live.append(run(binary, file, profile, {}, ["done"], True))
                if live[1] > live[0]:
                    raise SystemExit(f"{profile} retained frame count grew from {live[0]} to {live[1]}")
    print("PASS: part reads, edits and counts preserve distinct scopes and aliases")


if __name__ == "__main__":
    main(sys.argv[1], "--stats" in sys.argv[2:])
