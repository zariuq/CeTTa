#!/usr/bin/env python3
"""Compile the request workshop with the shared build and replay in Relay.

The services differ only in Fetch. Check shared and sensitive proofs,
scope, shadowing, discarded replies and the unrelated toggle language.
"""

from __future__ import annotations

import argparse
import re
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import compile_sources, compile_views

MODULE_PATH = ROOT / "examples/relay/RelayWorkshop.module"
PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def run_relay(binary: Path, source: str, *, label: str, timeout: int = 120) -> tuple[list[str], float]:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / f"{label}.metta"
        prog.write_text(source)
        t0 = time.monotonic()
        res = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", str(prog)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        dt = time.monotonic() - t0
        check(
            res.returncode == 0 and not res.stderr,
            f"{label}: rc={res.returncode} stderr={res.stderr}",
        )
        return res.stdout.splitlines(), dt


def parse_signature_sets(program: str) -> tuple[set[str], set[str], set[str]]:
    ctors: set[str] = set()
    sorts: set[str] = set()
    modes: set[str] = set()
    for line in program.splitlines():
        m = re.match(r'\(result-sort "([^"]+)" "([^"]+)"\)', line)
        if m:
            ctors.add(m.group(1))
            sorts.add(m.group(2))
        mm = re.match(r'\(ports ([^ ]+) ', line)
        if mm:
            modes.add(mm.group(1))
    return ctors, sorts, modes


def verify_compile_and_signatures(binary: Path) -> dict[str, str]:
    sources = [
            ("PlanBase", Path("examples/relay/RelayWorkshop.module"), "PlanBase"),
            ("EchoService", Path("examples/relay/RelayWorkshop.module"), "EchoService"),
            ("BumpService", Path("examples/relay/RelayWorkshop.module"), "BumpService"),
            ("FlagControl", Path("examples/relay/RelayWorkshop.module"), "FlagControl"),
    ]
    images = compile_sources(binary, sources)
    check(
        set(images) == {"PlanBase", "EchoService", "BumpService", "FlagControl"},
        f"unexpected images: {list(images)}",
    )

    base_lines = images["PlanBase"].splitlines()
    echo_lines = images["EchoService"].splitlines()
    bump_lines = images["BumpService"].splitlines()
    flag_lines = images["FlagControl"].splitlines()

    check(echo_lines[:-1] == base_lines, "EchoService must extend PlanBase prefix identically")
    check(bump_lines[:-1] == base_lines, "BumpService must extend PlanBase prefix identically")
    check(len(echo_lines) == len(bump_lines), f"Echo vs Bump line count mismatch: {len(echo_lines)} vs {len(bump_lines)}")
    diffs = [(i, a, b) for i, (a, b) in enumerate(zip(echo_lines, bump_lines)) if a != b]
    check(
        len(diffs) == 1 and "ExecFetch" in diffs[0][1] and "ExecFetch" in diffs[0][2],
        f"Echo and Bump must differ only in ExecFetch, got diffs: {diffs}",
    )

    echo_modes = [l for l in echo_lines if l.startswith("(ports ")]
    flag_modes = [l for l in flag_lines if l.startswith("(ports ")]
    check(
        echo_modes == [
            '(ports val (in 0) (out) (sorts "Val"))',
            '(ports valid (in 0) (out) (sorts "Plan"))',
            '(ports exec (in 0) (out 1) (sorts "Plan" "Val"))',
        ],
        f"unexpected EchoService modes: {echo_modes}",
    )
    check(
        flag_modes == [
            '(ports flagVal (in 0) (out) (sorts "Flag"))',
            '(ports wellCmd (in 0) (out) (sorts "Cmd"))',
            '(ports runCmd (in 0) (out 1) (sorts "Cmd" "Flag"))',
        ],
        f"unexpected FlagControl modes: {flag_modes}",
    )

    # Strict disjointness of constructor names, sort names, and judgment names.
    e_ctors, e_sorts, e_modes = parse_signature_sets(images["EchoService"])
    f_ctors, f_sorts, f_modes = parse_signature_sets(images["FlagControl"])
    check(e_ctors.isdisjoint(f_ctors), f"shared constructors: {e_ctors & f_ctors}")
    check(e_sorts.isdisjoint(f_sorts), f"shared sorts: {e_sorts & f_sorts}")
    check(e_modes.isdisjoint(f_modes), f"shared modes: {e_modes & f_modes}")
    return compile_views(binary, sources, declarations=images)


def relay_preamble(images: dict[str, str]) -> str:
    return f"""
!(import! &self theory)
!(bind! &base-img {images["PlanBase"]})
!(bind! &echo-img {images["EchoService"]})
!(bind! &bump-img {images["BumpService"]})
!(bind! &flag-img {images["FlagControl"]})
(= (run-check $name $img $claim $budget)
   (theory:inquire $name $img (theory:goal $claim) Check $budget))
(= (run-derive $name $img $claim $budget)
   (case (theory:inquire (GuestRules $name) $img (theory:goal $claim) Explain $budget)
     (((Evidence $who $q $proof $fields) (quote (Derived $name $claim $proof)))
      ($bad $bad))))
(= (run-shared-derive $name $img $claim $budget)
   (let (Derived $owner $goal $proof) (run-derive $name $img $claim $budget)
     (Derived $owner $goal (theory:store-proof Shared $proof))))
(= (run-replay $name $img $claim $article $budget)
   (case (theory:review-in (GuestRules $name) $img (theory:goal $claim) $article $budget Check)
     (((Checked (GuestRules $who)) (Checked $who)) ($bad $bad))))
(= (run-explain $name $img $claim $article $budget)
   (theory:review-in (GuestRules $name) $img (theory:goal $claim) $article $budget Explain))
(= (run-infer-checked $name $img $inputs $budget)
   (case (theory:inquire (GuestRules $name) $img (theory:goal $inputs) Infer $budget)
     (((Candidates ($proof))
       (let $full (theory:conclusion $inputs $proof)
         (case (run-replay $name $img $full $proof $budget)
           (((Checked $who) (InferredChecked $who $full))
            ($err $err)))))
      ($other $other))))
"""


def verify_execution_capture_and_replay(binary: Path, images: dict[str, str]) -> float:
    src = relay_preamble(images) + """
!(let* (
        ; 1. Independent valid(...) proofs covering ValidLet, ValidFetch, ValidThen, ValidDone,
        ;    ValZero, ValSucc, ValPair — replay Echo <-> Bump + alpha-rename + capture-change negative!
        ($q-val-n   (quote (valid (Fetch zero (fn x (Fetch x (fn y (Done (Pair x y)))))))))
        ($q-val-na  (quote (valid (Fetch zero (fn a (Fetch a (fn b (Done (Pair a b)))))))))
        ($q-val-bad (quote (valid (Fetch zero (fn x (Fetch x (fn x (Done (Pair x x)))))))))
        ($q-val-lt  (quote (valid (Let (succ zero) (fn x (Then (Fetch x (fn y (Done (Pair x y)))) (fn z (Done (Pair z x)))))))))
        ($a-val-e   (theory:article (run-derive EchoService &echo-img $q-val-n  20000)))
        ($a-val-b   (theory:article (run-derive BumpService &bump-img $q-val-n  20000)))
        ($a-val-lt  (theory:article (run-derive EchoService &echo-img $q-val-lt 20000)))

        ; 2. Independent exec(...) proof on pure Let/Then/Done plan replays Echo <-> Bump & PlanBase!
        ($q-pure    (quote (exec (Let (succ zero) (fn x (Then (Done (Pair x zero)) (fn y (Done (Pair y x))))))
                                 (Pair (Pair (succ zero) zero) (succ zero)))))
        ($a-pure-e  (theory:article (run-derive EchoService &echo-img $q-pure 20000)))
        ($a-pure-b  (theory:article (run-derive BumpService &bump-img $q-pure 20000)))

        ; 3. Sensitive exec(...) proofs on single and nested Fetch plans diverge between Echo and Bump.
        ($q-f-echo  (quote (exec (Fetch zero (fn r (Done r))) zero)))
        ($q-f-bump  (quote (exec (Fetch zero (fn r (Done r))) (succ zero))))
        ($a-f-echo  (theory:article (run-derive EchoService &echo-img $q-f-echo 20000)))
        ($a-f-bump  (theory:article (run-derive BumpService &bump-img $q-f-bump 20000)))

        ($q-n-echo  (quote (exec (Fetch zero (fn x (Fetch x (fn y (Done (Pair x y))))))
                                 (Pair zero zero))))
        ($q-n-bump  (quote (exec (Fetch zero (fn x (Fetch x (fn y (Done (Pair x y))))))
                                 (Pair (succ zero) (succ (succ zero))))))
        ($a-n-echo  (theory:article (run-derive EchoService &echo-img $q-n-echo 20000)))
        ($a-n-bump  (theory:article (run-derive BumpService &bump-img $q-n-bump 20000)))

        ; Dead-binder Fetch: when r is unused, ?k[zero] == ?k[succ zero] == Done zero, so Echo proof replays in Bump.
        ($q-dead-f  (quote (exec (Fetch zero (fn r (Done zero))) zero)))
        ($a-dead-e  (theory:article (run-derive EchoService &echo-img $q-dead-f 20000)))

        ; 4. Nested binders, 3-level capture preservation, and lexical shadowing (canonical zero/succ):
        ($q-cap3-e  (quote (exec (Let (succ zero) (fn x (Fetch zero (fn y (Let (Pair x y) (fn z (Done (Pair z x))))))))
                                 (Pair (Pair (succ zero) zero) (succ zero)))))
        ($q-cap3-b  (quote (exec (Let (succ zero) (fn x (Fetch zero (fn y (Let (Pair x y) (fn z (Done (Pair z x))))))))
                                 (Pair (Pair (succ zero) (succ zero)) (succ zero)))))
        ($q-tf-e    (quote (exec (Then (Fetch zero (fn a (Done a))) (fn x (Fetch x (fn y (Done (Pair x y))))))
                                 (Pair zero zero))))
        ($q-tf-b    (quote (exec (Then (Fetch zero (fn a (Done a))) (fn x (Fetch x (fn y (Done (Pair x y))))))
                                 (Pair (succ zero) (succ (succ zero))))))
        ($q-sq-e    (quote (exec (Let (succ zero) (fn x (Fetch x (fn x (Done x))))) (succ zero))))
        ($q-sq-b    (quote (exec (Let (succ zero) (fn x (Fetch x (fn x (Done x))))) (succ (succ zero)))))
        ($q-sh-e    (quote (exec (Let (succ zero) (fn x (Fetch zero (fn x (Done x))))) zero)))
        ($q-sh-b    (quote (exec (Let (succ zero) (fn x (Fetch zero (fn x (Done x))))) (succ zero))))

        ; 5. Raw Transform same-name literal shadowing (bypassing theory:lower's v0/v1 renaming):
        ($raw-sq    (quote (exec ("Let" ("Succ" ("Zero")) (x. ("Fetch" x (x. ("Done" x))))) ("Succ" ("Succ" ("Zero"))))))
        ($raw-sh    (quote (exec ("Let" ("Succ" ("Zero")) (x. ("Fetch" ("Zero") (x. ("Done" x))))) ("Zero"))))
        ($raw-sq-c  (theory:inquire BumpService &bump-img $raw-sq Check 20000))
        ($raw-sh-c  (theory:inquire EchoService &echo-img $raw-sh Check 20000))

        ; 6. Synthesis roundtrip via Infer + theory:conclusion + replay (exact == with canonical zero/succ!):
        ($inf-e     (run-infer-checked EchoService &echo-img
                      (quote (exec (Fetch zero (fn x (Fetch x (fn y (Done (Pair x y)))))))) 20000))
        ($inf-b     (run-infer-checked BumpService &bump-img
                      (quote (exec (Fetch zero (fn x (Fetch x (fn y (Done (Pair x y)))))))) 20000))

        ; 7. Explain (Instances) + Shared proof cross-theory replay:
        ($ev-val    (run-explain BumpService &bump-img $q-val-n $a-val-e 20000))
        ($sh-val-a  (theory:article (run-shared-derive EchoService &echo-img $q-val-n  20000)))
        ($sh-f-a    (theory:article (run-shared-derive EchoService &echo-img $q-f-echo 20000))))
   (WorkshopCore
     (IndepValid
       (run-replay BumpService &bump-img $q-val-n   $a-val-e  20000)
       (run-replay EchoService &echo-img $q-val-n   $a-val-b  20000)
       (run-replay BumpService &bump-img $q-val-na  $a-val-e  20000)
       (run-replay BumpService &bump-img $q-val-bad $a-val-e  20000)
       (run-replay BumpService &bump-img $q-val-lt  $a-val-lt 20000)
       (car-atom $ev-val) (index-atom $ev-val 1) (car-atom (index-atom $ev-val 4)))
     (IndepExec
       (run-replay BumpService &bump-img $q-pure   $a-pure-e 20000)
       (run-replay EchoService &echo-img $q-pure   $a-pure-b 20000)
       (run-replay PlanBase    &base-img $q-pure   $a-pure-e 20000)
       (run-replay BumpService &bump-img $q-dead-f $a-dead-e 20000))
     (SensitiveReplay
       (run-replay EchoService &echo-img $q-f-echo $a-f-echo 20000)
       (run-replay BumpService &bump-img $q-f-echo $a-f-echo 20000)
       (run-replay BumpService &bump-img $q-f-bump $a-f-bump 20000)
       (run-replay EchoService &echo-img $q-f-bump $a-f-bump 20000)
       (run-replay BumpService &bump-img $q-n-echo $a-n-echo 20000)
       (run-replay EchoService &echo-img $q-n-bump $a-n-bump 20000)
       (run-replay EchoService &echo-img $q-f-bump $a-f-echo 20000)
       (run-replay BumpService &bump-img $q-val-n  $sh-val-a 20000)
       (run-replay BumpService &bump-img $q-f-echo $sh-f-a   20000))
     (CaptureAndShadow
       (run-check EchoService &echo-img $q-cap3-e 20000)
       (run-check BumpService &bump-img $q-cap3-b 20000)
       (run-check EchoService &echo-img $q-tf-e   20000)
       (run-check BumpService &bump-img $q-tf-b   20000)
       (run-check EchoService &echo-img $q-sq-e   20000)
       (run-check BumpService &bump-img $q-sq-b   20000)
       (run-check EchoService &echo-img $q-sh-e   20000)
       (run-check BumpService &bump-img $q-sh-b   20000)
       $raw-sq-c $raw-sh-c)
     (InferRoundtrip
       (== $inf-e (InferredChecked EchoService $q-n-echo))
       (== $inf-b (InferredChecked BumpService $q-n-bump)))))
"""
    lines, dt = run_relay(binary, src, label="workshop_core")
    expected = (
        "[(WorkshopCore "
        "(IndepValid (Checked BumpService) (Checked EchoService) (Checked BumpService) "
        "(Rejected article) (Checked BumpService) Evidence (GuestRules BumpService) ProofFields) "
        "(IndepExec (Checked BumpService) (Checked EchoService) (Checked PlanBase) (Checked BumpService)) "
        "(SensitiveReplay (Checked EchoService) (Rejected article) "
        "(Checked BumpService) (Rejected article) "
        "(Rejected article) (Rejected article) (Rejected article) "
        "(Checked BumpService) (Rejected article)) "
        "(CaptureAndShadow (Checked EchoService) (Checked BumpService) "
        "(Checked EchoService) (Checked BumpService) "
        "(Checked EchoService) (Checked BumpService) "
        "(Checked EchoService) (Checked BumpService) "
        "(Checked BumpService) (Checked EchoService)) "
        "(InferRoundtrip True True))]"
    )
    check(lines == [expected], f"workshop_core mismatch:\ngot:  {lines}\nwant: {[expected]}")
    return dt


def verify_negatives_and_distinct_control(binary: Path, images: dict[str, str]) -> float:
    src = relay_preamble(images) + """
!(let* (
        ; Valid Abort proof replays Echo -> Bump, while Abort has no exec derivation in either!
        ($q-val-ab  (quote (valid Abort)))
        ($a-val-ab  (theory:article (run-derive EchoService &echo-img $q-val-ab 20000)))
        ; Valid EchoService proof & FlagControl proofs for cross-theory isolation tests:
        ($q-e-done  (quote (exec (Done zero) zero)))
        ($a-e-done  (theory:article (run-derive EchoService &echo-img $q-e-done 20000)))
        ($q-f-tog   (quote (runCmd (Toggle Off (fn x (Toggle x (fn y (Emit y))))) Off)))
        ($q-f-cap   (quote (runCmd (Toggle Off (fn x (Toggle On (fn y (Emit x))))) On)))
        ($q-f-shad  (quote (runCmd (Toggle Off (fn x (Toggle Off (fn x (Emit x))))) On)))
        ($q-f-well  (quote (wellCmd (Toggle Off (fn x (Toggle x (fn y (Emit y))))))))
        ($a-f-tog   (theory:article (run-derive FlagControl &flag-img $q-f-tog 20000)))
        ($a-f-well  (theory:article (run-derive FlagControl &flag-img $q-f-well 20000)))
        ($inf-flag  (run-infer-checked FlagControl &flag-img
                      (quote (runCmd (Toggle Off (fn x (Toggle On (fn y (Emit x))))))) 20000))
        ($e-modes   (theory:records (theory:declarations &echo-img)))
        ($f-modes   (theory:records (theory:declarations &flag-img))))
   (WorkshopControls
     (AbortValidAndNoExec
       (run-replay BumpService &bump-img $q-val-ab $a-val-ab 20000)
       (run-check EchoService &echo-img (quote (exec Abort zero)) 20000)
       (run-check BumpService &bump-img (quote (exec Abort zero)) 20000)
       (run-check EchoService &echo-img (quote (exec (Let zero (fn x Abort)) zero)) 20000)
       (run-check PlanBase    &base-img (quote (exec (Fetch zero (fn r (Done r))) zero)) 20000))
     (ScopeAndSortNegatives
       ; Query/arg positions of Fetch, Let, Then are outside their continuation binder scope:
       (run-check EchoService &echo-img (quote (valid (Fetch x (fn x (Done x))))) 20000)
       (run-check EchoService &echo-img (quote (valid (Let x (fn x (Done x))))) 20000)
       (run-check EchoService &echo-img (quote (valid (Then (Done x) (fn x (Done x))))) 20000)
       (run-check EchoService &echo-img (quote (valid (Done x))) 20000)
       (run-check EchoService &echo-img (quote (valid (Fetch zero (fn x x)))) 20000)
       ; Non-Val datum in exec must fail (enforced by val(a) premise):
       (run-check EchoService &echo-img (quote (exec (Done Bogus) Bogus)) 20000)
       (run-check EchoService &echo-img (quote (exec (Let Bogus (fn x (Done zero))) zero)) 20000)
       (run-check EchoService &echo-img (quote (exec (Fetch Bogus (fn r (Done zero))) zero)) 20000)
       (run-check EchoService &echo-img (quote (exec (Let Abort (fn x (Done zero))) zero)) 20000))
     (PolicyMismatchNegatives
       (run-check BumpService &bump-img (quote (exec (Fetch zero (fn r (Done r))) zero)) 20000)
       (run-check EchoService &echo-img (quote (exec (Fetch zero (fn r (Done r))) (succ zero))) 20000)
       (run-check EchoService &echo-img (quote (exec (Let (succ zero) (fn x (Fetch zero (fn x (Done x))))) (succ zero))) 20000))
     (BudgetControl
       (run-replay EchoService &echo-img $q-e-done $a-e-done 1))
     (FlagControlPositive
       (run-check FlagControl &flag-img $q-f-well 20000)
       (run-check FlagControl &flag-img $q-f-tog  20000)
       (run-check FlagControl &flag-img $q-f-cap  20000)
       (run-check FlagControl &flag-img $q-f-shad 20000)
       (== $inf-flag (InferredChecked FlagControl $q-f-cap)))
     (FlagHaltWellAndNoRun
       (run-check FlagControl &flag-img (quote (wellCmd Halt)) 20000)
       (run-check FlagControl &flag-img (quote (runCmd Halt Off)) 20000)
       (run-check FlagControl &flag-img (quote (runCmd Halt On)) 20000))
     (FlagNegatives
       (run-check FlagControl &flag-img (quote (wellCmd (Toggle x (fn x (Emit x))))) 20000)
       (run-check FlagControl &flag-img (quote (runCmd (Toggle Off (fn x (Emit x))) Off)) 20000))
     (CrossTheoryIsolation
       (theory:question $e-modes $q-f-tog  False)
       (theory:question $f-modes $q-e-done False)
       (theory:question $e-modes $q-e-done False)
       (theory:question $f-modes $q-f-tog  False)
       (run-replay FlagControl &flag-img $q-e-done $a-e-done 20000)
       (run-replay FlagControl &flag-img $q-f-tog  $a-e-done 20000)
       (run-replay EchoService &echo-img $q-f-tog  $a-f-tog  20000)
       (run-replay EchoService &echo-img $q-e-done $a-f-tog  20000)
       (run-replay BumpService &bump-img $q-f-well $a-f-well 20000))))
"""
    lines, dt = run_relay(binary, src, label="workshop_controls")
    expected = (
        "[(WorkshopControls "
        "(AbortValidAndNoExec (Checked BumpService) (NotDerived EchoService) "
        "(NotDerived BumpService) (NotDerived EchoService) (NotDerived PlanBase)) "
        "(ScopeAndSortNegatives (NotDerived EchoService) (NotDerived EchoService) "
        "(NotDerived EchoService) (NotDerived EchoService) (NotDerived EchoService) "
        "(NotDerived EchoService) (NotDerived EchoService) "
        "(NotDerived EchoService) (NotDerived EchoService)) "
        "(PolicyMismatchNegatives (NotDerived BumpService) (NotDerived EchoService) "
        "(NotDerived EchoService)) "
        "(BudgetControl (Pending replay)) "
        "(FlagControlPositive (Checked FlagControl) (Checked FlagControl) "
        "(Checked FlagControl) (Checked FlagControl) True) "
        "(FlagHaltWellAndNoRun (Checked FlagControl) (NotDerived FlagControl) (NotDerived FlagControl)) "
        "(FlagNegatives (NotDerived FlagControl) (NotDerived FlagControl)) "
        "(CrossTheoryIsolation False False True True "
        "(Outside judgment) (Rejected article) (Outside judgment) (Rejected article) (Outside judgment)))]"
    )
    check(lines == [expected], f"workshop_controls mismatch:\ngot:  {lines}\nwant: {[expected]}")
    return dt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    images = verify_compile_and_signatures(binary)
    dt_core = verify_execution_capture_and_replay(binary, images)
    dt_ctrl = verify_negatives_and_distinct_control(binary, images)
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    mod_loc = len(MODULE_PATH.read_text().splitlines())
    print(
        f"PASS: relay_workshop ({PASSED} checks in {elapsed:.2f}s; "
        f"RelayWorkshop.module={mod_loc}L, core={dt_core:.2f}s, controls={dt_ctrl:.2f}s, "
        f"peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
