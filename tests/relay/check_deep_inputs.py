"""Verify deep nested Relay inputs, presentation round-trips, and Dec 27 proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def nest(open_s, close_s, depth, leaf):
    return open_s * depth + leaf + close_s * depth


def succ_n(depth):
    return nest("(succ ", ")", depth, "zero")


RELAY_IMPORT = "!(import! &self relay)\n"

DEEP_CASES = [
    ("quoted nesting", lambda n: "!(quote " + nest("(a ", ")", n, "b") + ")"),
    ("succ typed", lambda n: RELAY_IMPORT + f"!(type:infer {succ_n(n)})"),
    ("succ normal", lambda n: RELAY_IMPORT + f"!(type:normal {succ_n(n)})"),
    ("refl of deep", lambda n: RELAY_IMPORT + f"!(type:check (Refl {succ_n(n)}) (Id Nat {succ_n(n)} {succ_n(n)}))"),
    ("deep product type", lambda n: RELAY_IMPORT + "!(type:infer " + nest("(Pi x Nat ", ")", n, "Nat") + ")"),
    ("deep lambda", lambda n: RELAY_IMPORT + "!(type:infer " + nest("(fn x Nat ", ")", n, "zero") + ")"),
    ("deep application", lambda n: RELAY_IMPORT + "!(type:normal " + nest("(App (fn x Nat (succ x)) ", ")", n, "zero") + ")"),
    ("deep pairs", lambda n: RELAY_IMPORT + "!(type:infer " + nest("(Pair zero ", ")", n, "zero") + ")"),
    ("plain recursion", lambda n: f"(= (up $n) (if (== $n 0) z (s (up (- $n 1)))))\n!(let $x (up {n}) done)"),
    ("deep unify", lambda n: f"(= (up $n $e) (if (== $n 0) $e (s (up (- $n 1) $e))))\n!(let $x (up {n} a) (let $y (up {n} $q) (unify $x $y same other)))"),
    ("deep equality", lambda n: f"(= (up $n) (if (== $n 0) z (s (up (- $n 1)))))\n!(== (up {n}) (up {n}))"),
    ("long tuple", lambda n: "!(size-atom (quote (" + "a " * n + ")))"),
    ("many facts", lambda n: "\n".join(f"(f {i})" for i in range(n)) + "\n!(size-atom (collapse-list))"),
    ("deep amb", lambda n: "!(let $x " + nest("(amb a ", ")", n, "b") + " done)"),
    (
        "develop, long list",
        lambda n: (
            "!(import! &self develop (develop))\n"
            "!(develop &self (quote ((known Nat zero (succ Nat)) "
            "(plus : Nat -> Nat -> Nat) "
            "(= (plus zero $n) $n) "
            "(= (plus (succ $m) $n) (succ (plus $m $n))))))\n"
            f"!(type:normal (Ref plus {succ_n(n)} zero))"
        ),
    ),
]


def run_relay(binary, source, tmpdir, tag, timeout=60):
    path = Path(tmpdir) / f"{tag}.metta"
    path.write_text(source + "\n")
    proc = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(path)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    check(
        proc.returncode >= 0 and proc.returncode < 128,
        f"{tag}: terminated by signal (rc={proc.returncode}) stderr={proc.stderr[:240]!r}",
    )
    return proc.returncode, proc.stdout, proc.stderr


def check_deep_answer(name, depth, rc, stdout, stderr):
    combined = (stdout + "\n" + stderr).strip()
    if rc == 1 and "stack-exhausted" in combined:
        check(
            name in ("deep application", "develop, long list", "succ typed", "succ normal", "refl of deep")
            and depth >= 3000,
            f"{name}@{depth}: unexpected stack-exhausted: {combined[:200]!r}",
        )
        return "stack-exhausted"

    check(rc == 0 and not stderr, f"{name}@{depth}: rc={rc} stderr={stderr[:240]!r} stdout={stdout[:240]!r}")
    out = stdout.strip()
    if name == "quoted nesting":
        check(out == "[" + nest("(a ", ")", depth, "b") + "]",
              f"{name}@{depth}: unexpected output {out[:80]!r} ... {out[-40:]!r}")
    elif name == "succ typed":
        check(out == "[(Typed Nat)]", f"{name}@{depth}: expected [(Typed Nat)], got {out[:80]!r}")
    elif name == "succ normal":
        check(out.startswith("[(Normal Nat (succ ") and out.count("(succ ") == depth,
              f"{name}@{depth}: unexpected normal form {out[:80]!r}")
    elif name == "refl of deep":
        check(out.startswith("[(Checked"), f"{name}@{depth}: expected Checked, got {out[:80]!r}")
    elif name == "deep product type":
        check(out == "[(Typed (Sort 0))]", f"{name}@{depth}: expected Sort 0, got {out[:80]!r}")
    elif name == "deep lambda":
        check(out.startswith("[(Typed (Pi "), f"{name}@{depth}: expected Pi type, got {out[:80]!r}")
    elif name == "deep application":
        check(out.startswith("[(Normal Nat ") and out.count("(succ ") == depth,
              f"{name}@{depth}: unexpected application normal form {out[:80]!r}")
    elif name == "deep pairs":
        check(out.startswith("[(Typed (Sigma "), f"{name}@{depth}: expected Sigma type, got {out[:80]!r}")
    elif name == "plain recursion":
        check(out == "[done]", f"{name}@{depth}: got {out[:80]!r}")
    elif name == "deep unify":
        check(out == "[same]", f"{name}@{depth}: got {out[:80]!r}")
    elif name == "deep equality":
        check(out == "[True]", f"{name}@{depth}: got {out[:80]!r}")
    elif name == "long tuple":
        check(out == f"[{depth}]", f"{name}@{depth}: got {out[:80]!r}")
    elif name == "many facts":
        check(out == "[1]", f"{name}@{depth}: got {out[:80]!r}")
    elif name == "deep amb":
        check(out == "[" + ", ".join(["done"] * (depth + 1)) + "]",
              f"{name}@{depth}: unexpected amb count (got len={len(out)}, head={out[:60]!r})")
    elif name == "develop, long list":
        lines = [line.strip() for line in out.splitlines() if line.strip()]
        check(
            len(lines) == 2
            and lines[0] == "[((plus Accepted))]"
            and lines[1].startswith("[(Normal Nat ")
            and lines[1].count("(succ ") == depth,
            f"{name}@{depth}: unexpected developed normal form {out[:120]!r}",
        )
    return "ok"


INTERFACE_HEADER = """
!(import! &self interface)
!(import! &self principle)
!(import-as! &self mathematics math)

(: Side (Inductive 0 (Sort 0)
  (Constructors (sunny Side) (rainy Side))))

(: Itinerary (Inductive 2 (Pi W (Sort 0) (Pi C (Sort 0) (Pi n Nat (Sort 0))))
  (Constructors
    (arrive (Pi W (Sort 0) (Pi C (Sort 0) (Itinerary W C zero))))
    (leg    (Pi W (Sort 0) (Pi C (Sort 0) (Pi n Nat (Pi w W (Pi rest (Itinerary W C n) (Itinerary W C (succ n))))))))
    (branch (Pi W (Sort 0) (Pi C (Sort 0) (Pi n Nat (Pi w W (Pi next (Pi c C (Itinerary W C n)) (Itinerary W C (succ n)))))))))))

(: eval (Definition
  (Pi W (Sort 0) (Pi C (Sort 0) (Pi R (Sort 0)
    (Pi step (Pi w W (Pi acc R R)) (Pi base R (Pi pol (Pi k Nat C)
      (Pi n Nat (Pi it (Itinerary W C n) R))))))))
  (fn W (fn C (fn R (fn step (fn base (fn pol (fn n (fn it
    (IndG Itinerary (Params W C) (fn j (fn q R))
      (Cases
        (Case arrive base)
        (Case leg (fn j (fn w (fn r (fn ih (App (App step w) ih))))))
        (Case branch (fn j (fn w (fn nxt (fn ih (App (App step w) (App ih (App pol j)))))))))
      (Indices n) it)))))))))))

(: add (Definition
  (Pi a Nat (Pi b Nat Nat))
  (fn a (fn b
    (IndG Nat (Params) (fn k Nat)
      (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
      (Indices) a)))))

!(bind! &m (math:freeze))
"""


def eval_inline(W, C, R, step, base, pol, k, subj):
    return (
        f"(IndG Itinerary (Params {W} {C}) (fn j (fn q {R})) "
        f"(Cases (Case arrive {base}) "
        f"(Case leg (fn j (fn w0 (fn r0 (fn ih0 (App (App {step} w0) ih0)))))) "
        f"(Case branch (fn j (fn w0 (fn n0 (fn ih0 (App (App {step} w0) (App ih0 (App {pol} j))))))))) "
        f"(Indices {k}) {subj})"
    )


def reweight_inline(W, W2, C, f, k, subj):
    return (
        f"(IndG Itinerary (Params {W} {C}) (fn j (fn q (Itinerary {W2} {C} j))) "
        f"(Cases (Case arrive (arrive {W2} {C})) "
        f"(Case leg (fn j (fn w0 (fn r0 (fn ih0 (leg {W2} {C} j (App {f} w0) ih0)))))) "
        f"(Case branch (fn j (fn w0 (fn n0 (fn ih0 (branch {W2} {C} j (App {f} w0) (fn x {C} (App ih0 x))))))))) "
        f"(Indices {k}) {subj})"
    )


EVAL_LEN_PROOF = INTERFACE_HEADER + """
!(bind! &q (quote (Has
  (fn W (Sort 0) (fn C (Sort 0) (fn pol (Pi k Nat C) (fn n Nat (fn it (Itinerary W C n)
    (IndG Itinerary (Params W C)
      (fn k (fn p (Id Nat (Ref eval W C Nat (fn w W (fn acc Nat (succ acc))) zero pol k p) k)))
      (Cases
        (Case arrive (Refl zero))
        (Case leg (fn k (fn w (fn rest (fn ih
          (J Nat (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k rest)
            (fn y (fn e (Id Nat (succ (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k rest)) (succ y))))
            (Refl (succ (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k rest)))
            k ih))))))
        (Case branch (fn k (fn w (fn nxt (fn ih
          (J Nat (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k (App nxt (App pol k)))
            (fn y (fn e (Id Nat (succ (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k (App nxt (App pol k)))) (succ y))))
            (Refl (succ (Ref eval W C Nat (fn w0 W (fn acc Nat (succ acc))) zero pol k (App nxt (App pol k)))))
            k (App ih (App pol k)))))))))
      (Indices n) it))))))
  (Pi W (Sort 0) (Pi C (Sort 0) (Pi pol (Pi k Nat C) (Pi n Nat (Pi it (Itinerary W C n)
    (Id Nat (Ref eval W C Nat (fn w W (fn acc Nat (succ acc))) zero pol n it) n)))))))))
!(let (Has $t $T) &q (Nat (car-atom (type:check $t $T))))
!(let $r (interface:translate-one &m &q All 5000000)
  (Tr (car-atom $r) (if (== (car-atom $r) Translation) (== $r (interface:replay &m &q $r 5000000)) $r)))
"""

DIRECT_BR_FUSION_PROOF = INTERFACE_HEADER + f"""
!(bind! &q (quote (Has
  (fn W (Sort 0) (fn W2 (Sort 0) (fn C (Sort 0) (fn R (Sort 0)
    (fn f (Pi x W W2) (fn step (Pi y W2 (Pi acc R R)) (fn base R (fn pol (Pi k Nat C)
      (fn n Nat (fn w W (fn nxt (Pi x C (Itinerary W C n))
        (Refl (App (App step (App f w))
          {eval_inline("W2", "C", "R", "step", "base", "pol", "n", reweight_inline("W", "W2", "C", "f", "n", "(App nxt (App pol n))"))})))))))))))))
  (Pi W (Sort 0) (Pi W2 (Sort 0) (Pi C (Sort 0) (Pi R (Sort 0)
    (Pi f (Pi x W W2) (Pi step (Pi y W2 (Pi acc R R)) (Pi base R (Pi pol (Pi k Nat C)
      (Pi n Nat (Pi w W (Pi nxt (Pi x C (Itinerary W C n))
        (Id R
          {eval_inline("W2", "C", "R", "step", "base", "pol", "(succ n)", reweight_inline("W", "W2", "C", "f", "(succ n)", "(branch W C n w nxt)"))}
          (App (App step (App f w))
            {eval_inline("W2", "C", "R", "step", "base", "pol", "n", reweight_inline("W", "W2", "C", "f", "n", "(App nxt (App pol n))"))}))))))))))))))))
!(let (Has $t $T) &q (Nat (car-atom (type:check $t $T))))
!(let $r (interface:translate-one &m &q 5000000)
  (Tr (car-atom $r) (if (== (car-atom $r) Translation) (== $r (interface:replay &m &q $r 5000000)) $r)))
"""


def run_neighboring_and_negative(binary, tmpdir):
    neighbors = [
        (
            "source_write_metta_10000",
            "!(let $s (source:write metta (quote (Source (Record "
            + nest("(a ", ")", 10000, "b")
            + ")))) (let $r (source:read metta $s) (== $r (quote (Source (Record "
            + nest("(a ", ")", 10000, "b")
            + "))))))",
            "[True]",
        ),
        (
            "source_write_metta_30000",
            "!(let $s (source:write metta (quote (Source (Record "
            + nest("(a ", ")", 30000, "b")
            + ")))) (> (str:byte-length $s) 100000))",
            "[True]",
        ),
        (
            "source_write_atoms_10000",
            "!(let $s (source:write atoms (quote (Source (Record "
            + nest("(a ", ")", 10000, "b")
            + ")))) (let $r (source:read atoms $s) (== $r (quote (Source (Record "
            + nest("(a ", ")", 10000, "b")
            + "))))))",
            "[True]",
        ),
        (
            "quote_let_30000",
            "!(let $q (quote " + nest("(let $x 1 ", ")", 30000, "$x") + ") done)",
            "[done]",
        ),
        (
            "deep_let_star_30000",
            "!(let* (" + " ".join("($x 1)" for _ in range(30000)) + ") $x)",
            "[1]",
        ),
        (
            "deep_case_3000",
            "!(case 2999 (" + " ".join(f"({i} (hit {i}))" for i in range(3000)) + "))",
            "[(hit 2999)]",
        ),
        (
            "deep_match_or_30000",
            "(hit 42)\n!(match &self " + nest("(| (miss 0) ", ")", 30000, "(hit $x)") + " $x)",
            "[42]",
        ),
        (
            "deep_match_or_negative_3000",
            "(hit 42)\n!(is-empty (collapse (match &self " + nest("(| (miss 0) ", ")", 3000, "(absent $x)") + " $x)))",
            "[True]",
        ),
        (
            "many_facts_count_3000",
            "\n".join(f"(f {i})" for i in range(3000)) + "\n!(count (collapse (match &self (f $i) $i)))",
            "[3000]",
        ),
        (
            "deep_refl_negative_300",
            RELAY_IMPORT + f"!(car-atom (type:check (Refl {succ_n(300)}) (Id Nat {succ_n(300)} {succ_n(299)})))",
            "[Rejected]",
        ),
    ]
    for tag, src, expected in neighbors:
        rc, out, err = run_relay(binary, src, tmpdir, tag)
        check(rc == 0 and not err, f"{tag}: rc={rc} err={err[:200]!r} out={out[:200]!r}")
        check(out.strip() == expected, f"{tag}: expected {expected!r}, got {out.strip()[:120]!r}")
    return len(neighbors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=str(ROOT / "cetta"))
    parser.add_argument("--depths", default="300,3000,30000")
    args = parser.parse_args()
    binary = Path(args.binary).resolve()
    check(binary.exists(), f"missing binary: {binary}")
    depths = [int(x) for x in args.depths.split(",") if x.strip()]

    with tempfile.TemporaryDirectory() as tmpdir:
        jobs = [(name, fn, d) for name, fn in DEEP_CASES for d in depths]

        def run_one(job):
            name, fn, depth = job
            tag = f"{name.replace(' ', '_').replace(',', '')}_{depth}"
            rc, out, err = run_relay(binary, fn(depth), tmpdir, tag, timeout=90)
            status = check_deep_answer(name, depth, rc, out, err)
            return name, depth, status

        statuses = []
        with ThreadPoolExecutor(max_workers=4) as pool:
            for item in pool.map(run_one, jobs):
                statuses.append(item)

        n_neighbors = run_neighboring_and_negative(binary, tmpdir)

        for tag, src in (("eval_len", EVAL_LEN_PROOF), ("direct_br_fusion", DIRECT_BR_FUSION_PROOF)):
            rc, out, err = run_relay(binary, src, tmpdir, tag, timeout=90)
            check(rc == 0 and not err, f"{tag}: rc={rc} err={err[:240]!r} out={out[:240]!r}")
            lines = [line.strip() for line in out.strip().splitlines() if line.strip()]
            check(lines == ["[(Nat Checked)]", "[(Tr Translation True)]"],
                  f"{tag}: unexpected output {lines!r}")

    ok_count = sum(1 for _, _, s in statuses if s == "ok")
    exh_count = sum(1 for _, _, s in statuses if s == "stack-exhausted")
    print(
        f"PASS: deep Relay inputs ({len(statuses)} matrix cases: {ok_count} ok, "
        f"{exh_count} stack-exhausted; {n_neighbors} neighboring/negative controls; "
        f"2 interface:translate-one proofs)"
    )


if __name__ == "__main__":
    main()
