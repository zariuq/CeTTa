#!/usr/bin/env python3
"""Measure a branching equality tactic on one sealed HOL store per sample."""
import argparse
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import tempfile
import time

CHECK = """
(= (checked-join $v $goal $p $q $lane)
   (let $th (hol:infer $v TRANS ($p $q))
     (if (hol:graph-same $goal (hol:graph-concl $th))
       (case (hol:graph-ports $th)
         (((TRANS $a $b) (if (hol:graph-same $p $a)
                             (if (hol:graph-same $q $b) (answer $lane) (empty)) (empty)))))
       (empty))))
"""


def program(width, mode, view):
    # Both strategies inspect the same Space. On this family all middle
    # variables have different names, and physical equality agrees with alpha.
    if mode == "indexed":
        select = "(match $db (right $mid $end $q) $q)"
    else:
        select = ("(let ($other $proposal) (match $db (right $key $end $candidate) ($key $candidate)) "
                  "(if (== $other $mid) $proposal (empty)))")
    search = ("(= (search $v $db $start $end $goal) "
              "(let* ((($lane $mid $p) (match $db (left $start $label $m $a) ($label $m $a))) "
              "($q " + select + ")) (checked-join $v $goal $p $q $lane)))")
    rows = []

    def bind(name, value):
        rows.append(f"(${name} {value})")

    bind("s", "(hol:tcalc)")
    bind("v", f"(hol:view $s {view})")
    bind("db", "(new-space)")
    bind("ty", '(hol:graph-type $s "bool" ())')
    for name in ("x", "z"):
        bind(name, f'(hol:graph-var $s "{name}" $ty)')
        bind(name + "id", f"(hol:graph-id ${name})")
    bind("goal", "(hol:graph-eq $s $x $z)")
    bind("reverse", "(hol:graph-eq $s $z $x)")
    for i in range(width):
        bind(f"m{i}", f'(hol:graph-var $s "m{i}" $ty)')
        bind(f"id{i}", f"(hol:graph-id $m{i})")
        bind(f"le{i}", f"(hol:graph-eq $s $x $m{i})")
        bind(f"l{i}", f"(hol:infer $v ASSUME ($le{i}))")
        bind(f"insertL{i}", f"(add-atom $db (left $xid {i} $id{i} $l{i}))")
        if i % 2 == 0:
            bind(f"re{i}", f"(hol:graph-eq $s $m{i} $z)")
            bind(f"r{i}", f"(hol:infer $v ASSUME ($re{i}))")
            bind(f"insertR{i}", f"(add-atom $db (right $id{i} $zid $r{i}))")
    # This plausible index entry holds m0=m0. Its join issues m0=z, which
    # the requested conclusion rejects. A bare reachability check would count it.
    bind("misleading", "(hol:infer $v REFL ($m0))")
    bind("insertBad", "(add-atom $db (left $xid invalid $id0 $misleading))")
    return ('!(import! &self holkernel)\n' + CHECK + search + '\n!(let* (' +
            '\n'.join(rows) + ') (result (collapse (search $v $db $xid $zid $goal)) '
            '(reverse-answers (collapse (search $v $db $zid $xid $reverse)))))\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--worker", type=Path, help="measure the independent Transform worker")
    parser.add_argument("--width", type=int, default=16)
    parser.add_argument("--repeats", type=int, default=5)
    args = parser.parse_args()
    if args.width < 2 or args.repeats < 1:
        parser.error("width must be at least two and repeats must be positive")
    cetta = args.cetta.resolve()
    environment = dict(os.environ, TCALC_HOL_TRANSPORT="worker" if args.worker else "native")
    if args.worker:
        environment["TCALC_HOL_BIN"] = str(args.worker.resolve())
    root = Path(__file__).resolve().parents[2]
    cases = [(m, v) for m in ("indexed", "scan") for v in ("dag", "flat", "frames")]
    times = {key: [] for key in cases}
    rng = random.Random(2026)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "search.metta"
        for iteration in range(args.repeats + 1):
            rng.shuffle(cases)
            for mode, view in cases:
                source.write_text(program(args.width, mode, view))
                start = time.perf_counter()
                output = subprocess.run([cetta, "--lang", "petta", source], cwd=root,
                                        env=environment, capture_output=True, text=True, check=True)
                elapsed = 1000 * (time.perf_counter() - start)
                lines = output.stdout.strip().splitlines()
                verdict = lines[-1] if lines else ""
                answers = re.findall(r"\(answer ([^() ]+)\)", verdict)
                if (sorted(answers) != sorted(str(i) for i in range(0, args.width, 2)) or
                        not verdict.startswith("(result (") or not verdict.endswith("(reverse-answers ()))")):
                    raise RuntimeError(f"{mode}/{view}: unexpected proof results {output.stdout} {output.stderr}")
                if iteration:
                    times[mode, view].append(elapsed)
    for (mode, view), samples in sorted(times.items()):
        print(f"{mode} {view}: {len(range(0, args.width, 2))} proofs, "
              f"median {statistics.median(samples):.2f} ms ({len(samples)} runs)")


if __name__ == "__main__":
    main()
