"""Verify examples/relay/reconsider.metta and adversarial study/frontier invariants."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs

EXAMPLE = ROOT / "examples/relay/reconsider.metta"


def S(name):
    return Symbol(name)


def T(text):
    return StringLiteral(text)


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def run_file(binary, path):
    proc = subprocess.run([binary, "--quiet", "--lang", "relay", str(path)],
                          cwd=ROOT, capture_output=True, text=True, timeout=60)
    check(proc.returncode == 0 and not proc.stderr,
          f"{path}: rc={proc.returncode} stderr={proc.stderr[:300]} stdout={proc.stdout[:300]}")
    return proc.stdout.splitlines()


def run_expr(binary, source):
    proc = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", source],
                          cwd=ROOT, capture_output=True, text=True, timeout=60)
    check(proc.returncode == 0 and not proc.stderr,
          f"expr failed: rc={proc.returncode} stderr={proc.stderr[:300]} stdout={proc.stdout[:300]}")
    return proc.stdout.splitlines()


def parse_row(row):
    check(row.startswith("[") and row.endswith("]"), f"unexpected row shape: {row[:200]}")
    value, = parse_sexprs(row[1:-1])
    return value


def verify_example(binary):
    rows = run_file(binary, EXAMPLE)
    records = [parse_row(r) for r in rows]
    check(len(records) == 5, f"expected 5 summary rows, got {len(records)}: {records}")

    # 1. Intention: permissive -> port-0 sandbox reconsideration.
    intention, paused, recovery, forks, endpoints = records
    check(intention == (
        S("Intention"),
        (S("Initial"), (S("Kept"), 0), (S("Removed"), 0),
         (S("Learned"), 0), S("False")),
        (S("SandboxedWork"), (S("Kept"), 0), (S("Removed"), 0),
         (S("Learned"), 1), S("True"), S("False"),
         (S("Rejected"), (S("Scope"), S("Path"), 1, T("Plan"))),
         S("True")),
    ), f"unexpected Intention row: {intention}")

    # 2. Paused: sliced frontier under full isolation.
    check(len(paused) == 7
          and paused[0] == S("Paused")
          and paused[1] == (S("Pending"), S("frontier"))
          and paused[2] == (S("Kept"), 1)
          and paused[3] == (S("Removed"), 0)
          and paused[4] == (S("Learned"), 1)
          and len(paused[5]) == 2 and paused[5][0] == S("Work") and paused[5][1] > 0,
          f"unexpected Paused row: {paused}")
    view1 = paused[6]
    check(len(view1) == 6 and view1[0] == S("ProofFrontier")
          and view1[1] == 0 and view1[2] == 1
          and view1[3] == paused[5][1]
          and view1[3] + view1[4] == 60000
          and view1[5] == S("more"),
          f"unexpected first ProofFrontier view: {view1}")

    # 3. Recovery: multi-step Advance, fork-preserved View, safe replay, zero-work reuse.
    check(recovery[0] == S("Recovery") and len(recovery) == 6,
          f"unexpected Recovery shape: {recovery}")
    second_pause, found, saved_view, replay, reuse = recovery[1:]
    check(len(second_pause) == 7
          and second_pause[0] == S("SecondPause")
          and second_pause[1] == (S("Pending"), S("frontier"))
          and second_pause[2] == (S("Kept"), 2)
          and second_pause[3] == (S("Removed"), 0)
          and second_pause[4] == (S("Learned"), 0)
          and len(second_pause[5]) == 2
          and second_pause[5][0] == S("Work") and second_pause[5][1] > view1[3],
          f"unexpected SecondPause: {second_pause}")
    view2 = second_pause[6]
    check(len(view2) == 6 and view2[0] == S("ProofFrontier")
          and view2[1] == 0 and view2[2] == view1[2] + 1
          and view2[3] == second_pause[5][1]
          and view2[3] + view2[4] == 60000
          and view2[5] == S("more"),
          f"unexpected second ProofFrontier view: {view2}")
    check(len(found) == 8
          and found[0] == S("Found")
          and found[1] == (S("Kept"), 2)
          and found[2] == (S("Removed"), 0)
          and found[3] == (S("Learned"), 0)
          and len(found[4]) == 2 and found[4][0] == S("Work") and found[4][1] > view2[3]
          and found[5] == S("True") and found[6] == S("True") and found[7] == S("True"),
          f"unexpected Found: {found}")
    check(saved_view == (S("SavedView"), view1),
          f"paused frontier View mutated across forks: {saved_view} vs {view1}")
    check(replay == (
        S("Replay"),
        S("True"),
        (S("Rejected"), (S("Scope"), S("Path"), 1, T("Plan"))),
        (S("Rejected"), (S("Scope"), S("Path"), 2, T("Plan"))),
    ), f"unexpected Replay checks: {replay}")
    check(reuse == (
        S("Reuse"),
        (S("Kept"), 2), (S("Removed"), 0), (S("Learned"), 0),
        (S("Work"), 0), S("True"),
    ), f"unexpected Reuse checks: {reuse}")

    # 4. Forks: opposite single-port relaxations keep one cut and drop the other.
    check(forks == (
        S("Forks"),
        (S("RelaxRecover"), (S("Kept"), 1), (S("Removed"), 1),
         (S("Learned"), 0), S("True"), S("True")),
        (S("FlipToRecover"), (S("Kept"), 1), (S("Removed"), 1),
         (S("Learned"), 0), S("True"), S("True")),
    ), f"unexpected Forks row: {forks}")

    # 5. Endpoints: Bypass is reachable under port-1 isolation, NotDerived under port-0.
    check(endpoints == (
        S("Endpoints"),
        (S("BypassRecoverOnly"), (S("Kept"), 0), (S("Removed"), 0),
         (S("Learned"), 0), S("True"), S("True"),
         (S("Rejected"), (S("Scope"), S("Path"), 1, T("Plan")))),
        (S("BypassWorkIsolated"), S("NotDerived"),
         (S("Kept"), 0), (S("Removed"), 0), (S("Learned"), 1)),
        (S("BypassFullIsolated"), S("NotDerived"),
         (S("Kept"), 1), (S("Removed"), 0), (S("Learned"), 0)),
    ), f"unexpected Endpoints row: {endpoints}")


def verify_adversarial(binary):
    marker = "; 1. Start from"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing section marker {marker!r} in {EXAMPLE}")
    header = text.split(marker, 1)[0]

    # A. Independent syntax:watch cross-check of the 2x2 port lattice on the three plans,
    #    plus fresh-study mid-slice discovery and cross-endpoint witness rejection.
    lattice_and_replay = header + """
!(import! &self syntax)
!(let* (((Guest $_id $vocab $_open) (pick Open))
        ($planA (quote (Session (fn k (Delegate (fn local (Use k)) (fn res (Use res)))))))
        ($planB (quote (Session (fn k (Delegate (fn local (Use local)) (fn res (Log k (Use res))))))))
        ($planC (quote (Session (fn k (Log k (Delegate (fn local (Use local)) (fn res (Use res))))))))
        ((Watching $_da $reA) (syntax:watch $vocab "Plan" $planA 60000))
        ((Watching $_db $reB) (syntax:watch $vocab "Plan" $planB 60000))
        ((Watching $_dc $reC) (syntax:watch $vocab "Plan" $planC 60000))
        ((Study $s) (pick (quote (Study "Plan" Request ~>* Settled))))
        ((Pass (Pending frontier) $fk0 $fr0 $fl0 $_fwk0 $fp)
           ($s (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000 1))))
        ((Pass (Proved $fid $fw) $fk1 $fr1 $fl1 $_fwk1 $_fn)
           ($fp (quote (Advance 25))))
        ((Study $b) (pick (quote (Study "Plan" Request ~>* Bypass))))
        ((Pass (Proved $_bid $bw) $_bk $_br $_bl $_bwk $_bn)
           ($b (quote (Under () 60000)))))
   (CrossCheck
     (WatchA ($reA (quote (("Delegate" 0)))) ($reA (quote (("Delegate" 1)))))
     (WatchB ($reB (quote (("Delegate" 0)))) ($reB (quote (("Delegate" 1)))))
     (WatchC ($reC (quote (("Delegate" 0) ("Delegate" 1)))))
     (FreshSlice $fk0 $fr0 $fl0 $fk1 $fr1 $fl1 (same-id? &isolated $fid) (checked? &isolated Settled $fw))
     (CrossEndpoint
       (replay &isolated Bypass $fw)
       (replay &recover-only Settled $bw))))
"""
    rows = [parse_row(r) for r in run_expr(binary, lattice_and_replay)]
    check(len(rows) == 1, f"expected 1 CrossCheck row, got {rows}")
    cc = rows[0]
    check(cc == (
        S("CrossCheck"),
        (S("WatchA"), (S("Captures"), ((T("Delegate"), 0),)), S("InScope")),
        (S("WatchB"), S("InScope"), (S("Captures"), ((T("Delegate"), 1),))),
        (S("WatchC"), S("InScope")),
        (S("FreshSlice"),
         (S("Kept"), 0), (S("Removed"), 0), (S("Learned"), 0),
         (S("Kept"), 0), (S("Removed"), 0), (S("Learned"), 2),
         S("True"), S("True")),
        (S("CrossEndpoint"),
         (S("Rejected"), S("witness")),
         (S("Rejected"), S("witness"))),
    ), f"unexpected CrossCheck result: {cc}")

    # B. Authority, budget, advance, and malformed-request refusals on Study,
    #    paused NEXT, completed NEXT, and scoped Guest.
    negatives = header + """
!(let* (((Study $st) (pick (quote (Study "Plan" Request ~>* Settled))))
        ((Pass (Proved $_id $_w) $_dk $_dr $_dl (Work $full-work) $done)
           ($st (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000))))
        ($short (// $full-work 2))
        ((Pass $short-res $_sk $_sr $_sl $_swk $_sn)
           ($st (quote (Under (("Delegate" 0) ("Delegate" 1)) $short))))
        ((Pass (Pending frontier) $_k $_r $_l $_wk $p)
           ($st (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000 1))))
        ((Pass $adv0 $ak0 $ar0 $al0 $awk0 $ap0) ($p (quote (Advance 0))))
        ((Guest $_gid $_gv $ask) &isolated))
   (Negatives
     ($st (quote (Under (("Delegate" 2)) 60000)))
     ($st (quote (Under (("Delegate" 0) ("Delegate" 0)) 60000)))
     ($st (quote (Under (("Bogus" 0)) 60000)))
     ($st (quote (Under () 0)))
     ($st (quote (Under () -1)))
     ($st (quote (Under () 60000 -1)))
     ($st (quote (Under $open 60000)))
     ($st (quote (Assume (Avoided ()))))
     ($st (quote (Under (("Delegate" 0) ("Delegate" 1)) 1)))
     $short-res
     ($p (quote (Advance -1)))
     ($p (quote (Advance $open)))
     ($p (quote (Unknown 1)))
     ($done View)
     ($done (quote (Advance 1)))
     ($ask (quote (Study "Planner" "Plan" Request ~>* Settled)))
     ($ask (quote (Under () 60000)))
     (ZeroAdvance $adv0 $ak0 $ar0 $al0 (== $awk0 (Work (index-atom ($p View) 3)))
       (== ($ap0 View) ($p View)))))
"""
    rows = [parse_row(r) for r in run_expr(binary, negatives)]
    check(len(rows) == 1, f"expected 1 Negatives row, got {rows}")
    neg = rows[0]
    check(neg == (
        S("Negatives"),
        (S("Outside"), S("resets")),
        (S("Outside"), S("resets")),
        (S("Outside"), S("resets")),
        (S("Pending"), S("budget")),
        (S("Outside"), S("budget")),
        (S("Outside"), S("advances")),
        (S("Outside"), S("open")),
        (S("Outside"), S("request")),
        (S("Pending"), (S("Scope"), S("Proof"), 0, T("Plan"), S("search"))),
        (S("Pending"), S("search")),
        (S("Outside"), S("advances")),
        (S("Outside"), S("open")),
        (S("Outside"), S("request")),
        (S("Outside"), S("request")),
        (S("Outside"), S("request")),
        (S("Outside"), S("request")),
        (S("Outside"), S("request")),
        (S("ZeroAdvance"),
         (S("Pending"), S("frontier")),
         (S("Kept"), 0), (S("Removed"), 0), (S("Learned"), 0),
         S("True"), S("True")),
    ), f"unexpected Negatives result: {neg}")

    # C. Counterfactual without CommitSafe: strict isolation proves NotDerived
    #    after learning both captures, and relaxing either port recovers the
    #    corresponding route with no stale false exclusion.
    no_safe = "\n".join(line for line in header.splitlines() if "CommitSafe" not in line) + """
!(let* (((Study $st) (pick (quote (Study "Plan" Request ~>* Settled))))
        ((Pass $res0 $k0 $r0 $l0 $_w0 $n0)
           ($st (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000))))
        ((Pass (Proved $_id1 $w1) $k1 $r1 $l1 $_w1 $_n1)
           ($n0 (quote (Under (("Delegate" 0)) 60000))))
        ((Pass (Proved $_id2 $w2) $k2 $r2 $l2 $_w2 $_n2)
           ($n0 (quote (Under (("Delegate" 1)) 60000)))))
   (Counterfactual
     (car-atom $res0) $k0 $r0 $l0
     (RelaxPort1 $k1 $r1 $l1 (checked? &work-only Settled $w1))
     (RelaxPort0 $k2 $r2 $l2 (checked? &recover-only Settled $w2))))
"""
    rows = [parse_row(r) for r in run_expr(binary, no_safe)]
    check(len(rows) == 1, f"expected 1 Counterfactual row, got {rows}")
    cf = rows[0]
    check(cf == (
        S("Counterfactual"),
        S("NotDerived"),
        (S("Kept"), 0), (S("Removed"), 0), (S("Learned"), 2),
        (S("RelaxPort1"), (S("Kept"), 1), (S("Removed"), 1),
         (S("Learned"), 0), S("True")),
        (S("RelaxPort0"), (S("Kept"), 1), (S("Removed"), 1),
         (S("Learned"), 0), S("True")),
    ), f"unexpected Counterfactual result: {cf}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    verify_example(binary)
    verify_adversarial(binary)
    print("PASS: reconsider example, 2x2 scope lattice, frontier pause/fork, replays and negative controls")


if __name__ == "__main__":
    main()
