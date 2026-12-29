"""Positive and negative verification of rho parallel bags via transform:step, transform:order, and dependent Relay."""
import argparse
from itertools import permutations, product
from pathlib import Path

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/parallel_bag.metta"


def check_example(r):
    want = [
        *["()"] * 18,
        "(PermutedBags False (CollectionOrder (2 1 0)) (CollectionOrder (0 1 2)) True (Stepped 1 ((Par (bag z (Done env y))))) True)",
        "(AlphaAndCapture False True True (Par (bag z (Get blue (y_1. (Pair env y y_1))))) (Par (bag z (Get blue (u. (Pair env y u))))) False True)",
        "(RepeatedSends (Stepped 1 ((Par (bag z (Done env y) (Send red y))))) True (CollectionOrder (3 2 0 1)) (CollectionOrder (1 2 0 3)) True (Stepped 2 ((Par (bag z (Done env t) (Send red y))) (Par (bag z (Done env y) (Send red t))))))",
        "(MismatchAndCapturedDep (Stepped 0 ()) (Stepped 1 ((Par (bag z (Done alt y))))) False False (Scope (e. (Par (bag z (Done e y))))) (Scope (d. (Par (bag z (Done d y))))) (Scope (e. (Par (bag z (Done alt y))))) False True False True False)",
        (
            "(DependentFragment "
            "(Normal (Comm (par (get red env-main) (send red val-y)) (done env-main val-y)) (comm-rl red val-y env-main)) "
            "(Normal (Id (Comm (par (send red val-y) (get red env-main)) (done env-main val-y)) (comm-lr red val-y env-main) (comm-lr red val-y env-main)) (Refl (comm-lr red val-y env-main))) "
            "(Rejected not-convertible) (Rejected endpoints) Typed Typed "
            "(Rejected type-mismatch) (Rejected type-mismatch) (Rejected type-mismatch) (Rejected endpoints))"
        ),
        "()",
        "()",
        "(BagSwapRegion Region (Normal (Lam Par2 (idx 0))) Checked (Outside different-forms))",
        "(CarriedSends Checked (fire-first red val-y val-y env-main) "
        "(fire-second red val-y val-y env-main) Checked (Rejected endpoints))",
        "(Communicated (Send (@ (Send (@ Nil) Nil)) (Send (@ Nil) Nil)))",
        "Quiet",
    ]
    r.check(EXAMPLE.read_text(), *want)


def check_all_permutations(r, preamble):
    # All 6 permutations of a 3-element Send/Get/idle bag share the exact same
    # canonical ordered view and step outcome while keeping 6 distinct order permutations.
    items = ["z", "(Get red (x. (Done env x)))", "(Send red y)"]
    canonical = "(" + " ".join(items) + ")"
    lines = [preamble]
    want = ["()"] * 20

    seen_perms = set()
    for perm in permutations(range(3)):
        bag = " ".join(items[k] for k in perm)
        # Expected CollectionOrder places rank 0 (z), then rank 1 (Get), then rank 2 (Send).
        inv = [perm.index(rank) for rank in range(3)]
        seen_perms.add(tuple(inv))
        lines.append(
            f"!(let $m (quote ({bag})) "
            f"(Perm3 (rho:order $m 0) (== (rho:ordered-members $m 0) (quote {canonical})) "
            f"(rho:bag-successors (quote (Par (bag {bag}))))))"
        )
        want.append(
            f"(Perm3 (CollectionOrder ({' '.join(map(str, inv))})) True "
            f"(Stepped 1 ((Par (bag z (Done env y))))))"
        )
    assert len(seen_perms) == 6

    # All 12 distinct arrangements of the repeated-send 4-bag keep 1 canonical
    # post-step state (never 2!) while retaining both distinct send slot indices.
    rep_items = ["z", "(Get red (x. (Done env x)))", "(Send red y)", "(Send red y)"]
    rep_canonical = "(" + " ".join(rep_items) + ")"
    unique_arrangements = sorted(set(permutations(rep_items)))
    assert len(unique_arrangements) == 12
    for arr in unique_arrangements:
        bag = " ".join(arr)
        z_i = arr.index("z")
        g_i = arr.index("(Get red (x. (Done env x)))")
        s_indices = [i for i, elem in enumerate(arr) if elem == "(Send red y)"]
        assert len(s_indices) == 2 and s_indices[0] < s_indices[1]
        expected_order = [z_i, g_i, s_indices[0], s_indices[1]]
        lines.append(
            f"!(let $m (quote ({bag})) "
            f"(Rep4 (rho:order $m 0) (== (rho:ordered-members $m 0) (quote {rep_canonical})) "
            f"(rho:bag-successors (quote (Par (bag {bag}))))))"
        )
        want.append(
            f"(Rep4 (CollectionOrder ({' '.join(map(str, expected_order))})) True "
            f"(Stepped 1 ((Par (bag z (Done env y) (Send red y))))))"
        )

    r.check("\n".join(lines), *want)


def check_alpha_capture_and_controls(r, preamble):
    program = preamble + """
; Capture-avoidance under an outer Scope binder when the sent variable equals the inner binder.
!(let* (((Stepped $n1 ($a))
          (rho:bag-successors (quote (Scope (y. (Par (bag (Send red y) (Get red (x. (Get blue (y. (Pair x y))))) z)))))))
        ((Stepped $n2 ($b))
          (rho:bag-successors (quote (Scope (v. (Par (bag z (Get red (w. (Get blue (u. (Pair w u))))) (Send red v)))))))))
   (NestedScopeCapture $a $b (== $a $b) (rho:alpha-tie $a $b 0)))

; Mismatched channels in both directions and missing partners produce 0 steps.
!(rho:bag-successors (quote (Par (bag (Send blue y) (Get red (x. (Done env x))) z))))
!(rho:bag-successors (quote (Par (bag (Send red y) (Get blue (x. (Done env x))) z))))
!(rho:bag-successors (quote (Par (bag (Send red y) z))))
!(rho:bag-successors (quote (Par (bag (Get red (x. (Done env x))) z))))

; Changed captured dependencies are strictly ordered (never tied) in both argument orders.
!(let* (($a (quote (Get red (x. (Done env x)))))
        ($b (quote (Get red (x. (Done alt x))))))
   (FreeDepOrder (rho:order (cons-atom $a (cons-atom $b ())) 0)
                 (rho:order (cons-atom $b (cons-atom $a ())) 0)
                 (rho:alpha-tie $a $b 0)))
!(let* (($a (quote (e. (Get red (x. (Done e x))))))
        ($b (quote (e. (Get red (x. (Done alt x)))))))
   (BoundDepOrder (rho:order (cons-atom $a (cons-atom $b ())) 1)
                  (rho:order (cons-atom $b (cons-atom $a ())) 1)
                  (rho:alpha-tie $a $b 1)))

; Budget exhaustion in transform:step stays Pending (never misclassified as 0 steps).
!(let* (($rows (transform:step &rho "budget=1" (cons-atom &bag-a ())))
        ($end (index-atom $rows (- (size-atom $rows) 1))))
   $end)
"""
    want = [
        *["()"] * 20,
        "(NestedScopeCapture (Scope (y. (Par (bag z (Get blue (y_1. (Pair y y_1))))))) (Scope (v. (Par (bag z (Get blue (u. (Pair v u))))))) False True)",
        "(Stepped 0 ())",
        "(Stepped 0 ())",
        "(Stepped 0 ())",
        "(Stepped 0 ())",
        "(FreeDepOrder (CollectionOrder (1 0)) (CollectionOrder (0 1)) False)",
        "(BoundDepOrder (CollectionOrder (0 1)) (CollectionOrder (1 0)) False)",
        "(stepped (successors 0) (finished false))",
    ]
    r.check(program, *want)


def check_dependent_and_region(r, preamble):
    program = preamble + """
; Bag-swap preservation in both orientations and across distinct channels/values/envs.
!(type:normal (Ref swap-comm (par (get blue env-alt) (send blue val-t))
                  (done env-alt val-t) (comm-rl blue val-t env-alt)))
!(type:normal (Ref swap-comm-invol (par (get blue env-alt) (send blue val-t))
                  (done env-alt val-t) (comm-rl blue val-t env-alt)))

; Distinct sends in Comm3 land in distinct post-step Par2 bags and refuse swapped targets.
!(car-atom (type:check (fire-first red val-y val-t env-main)
             (Comm3 (par3 (send red val-y) (send red val-t) (get red env-main))
                    (par (done env-main val-y) (send red val-t)))))
!(car-atom (type:check (fire-second red val-y val-t env-main)
             (Comm3 (par3 (send red val-y) (send red val-t) (get red env-main))
                    (par (done env-main val-t) (send red val-y)))))
!(rho:status (type:check (fire-first red val-y val-t env-main)
               (Comm3 (par3 (send red val-y) (send red val-t) (get red env-main))
                      (par (done env-main val-t) (send red val-y)))))

; Additional refused neighbours: reversed mismatch, wrong value, wrong orientation proof.
!(rho:status (type:check (comm-rl red val-y env-main)
               (Comm (par (get red env-main) (send blue val-y)) (done env-main val-y))))
!(rho:status (type:check (comm-lr red val-y env-main)
               (Comm (par (send red val-y) (get red env-main)) (done env-main val-t))))
!(rho:status (type:check (comm-rl red val-y env-main)
               (Comm (par (send red val-y) (get red env-main)) (done env-main val-y))))

; Region monotonicity: an empty region reuses into BagSwap, not conversely.
!(let $plain (region:open &mod PlainPar2 Par2 ())
   (RegionReuse
     (region:reuse &mod $plain &bag-region Conversion)
     (region:reuse &mod &bag-region $plain Conversion)
     (region:reuse &mod $plain &bag-region Normal)))
"""
    want = [
        *["()"] * 20,
        "(Normal (Comm (par (send blue val-t) (get blue env-alt)) (done env-alt val-t)) (comm-lr blue val-t env-alt))",
        "(Normal (Id (Comm (par (get blue env-alt) (send blue val-t)) (done env-alt val-t)) (comm-rl blue val-t env-alt) (comm-rl blue val-t env-alt)) (Refl (comm-rl blue val-t env-alt)))",
        "Checked",
        "Checked",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(RegionReuse Reusable (Recompute (Lam Par2 (Ref swap (Ref swap (idx 0))))) (Recompute (Lam Par2 (Ref swap (Ref swap (idx 0))))))",
    ]
    r.check(program, *want)


def check_finite_communication(r, preamble):
    """Compare native successors and typed firings against one finite relation."""
    lines = [preamble, """
        (= (successors $bag)
           (case (rho:bag-successors $bag)
             (((Stepped $n $ys) (amb (Destinations $n) (superpose $ys)))
              ($other $other))))
    """]
    want = []
    # Comm accepts both orientations. Comm3 has two sends on one
    # channel followed by one receiver. Its two slot proofs can
    # project to a single destination in the machine.
    for roles in ("lr", "rl", "llr"):
        slots = roles.count("l")
        for src, dst, env, values in product(("red", "blue"), ("red", "blue"),
                                              ("env", "alt"), product("ty", repeat=slots)):
            capture = "env-main" if env == "env" else "env-alt"
            terms = [f"(Send {src} {v})" for v in values] + [f"(Get {dst} (x. (Done {env} x)))"]
            typed = [f"(send {src} val-{v})" for v in values] + [f"(get {dst} {capture})"]
            if roles == "rl":
                terms.reverse()
                typed.reverse()
            constructor, relation = ("par", "Comm") if slots == 1 else ("par3", "Comm3")
            source = f"({constructor} {' '.join(typed)})"
            destinations = set()
            checks = []
            for i, v in enumerate(values):
                result, target = f"(Done {env} {v})", f"(done {capture} val-{v})"
                if slots == 1:
                    proof = f"(comm-{roles} {src} val-{v} {capture})"
                else:
                    result += " " + terms[1-i]
                    target = f"(par {target} {typed[1-i]})"
                    fire = ("fire-first", "fire-second")[i]
                    proof = f"({fire} {src} val-{values[0]} val-{values[1]} {capture})"
                if src == dst:
                    destinations.add(f"(Par (bag {result}))")
                checks.append(f"!(rho:status (type:check {proof} ({relation} {source} {target})))")
            lines.append(f"!(successors (quote (Par (bag {' '.join(terms)}))))")
            want.append([f"(Destinations {len(destinations)})", *destinations])
            lines.extend(checks)
            want.extend(["Checked" if src == dst else "(Rejected type-mismatch)"] * slots)
    r.check("\n".join(lines), *want, args=("--quiet",))


def check_quoted_names(r, preamble):
    # Three processes in two alpha-equivalence classes. In the nested
    # continuation the first payload must survive a second input.
    channels = ["(@ (Get (@ Nil) (x. (Send (@ x) Nil))))",
                "(@ (Get (@ Nil) (u. (Send (@ u) Nil))))",
                "(@ (Get (@ Nil) (u. (Send (@ Nil) u))))"]
    lines, want = [preamble], []
    for i, j, payload in product(range(3), range(3), ["Nil", "(Send (@ Nil) Nil)"]):
        body = "(y. (Get (@ Nil) (z. (Send (@ y) z))))"
        lines.append(f"!(rho:pair-step (quote {channels[i]}) (quote {channels[j]}) "
                     f"(quote {payload}) (quote {body}))")
        want.append(f"(Communicated (Get (@ Nil) (z. (Send (@ {payload}) z))))"
                    if (i == 2) == (j == 2) else "Quiet")
    r.check("\n".join(lines), *want, args=("--quiet",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    preamble = r.preamble(EXAMPLE.read_text())
    check_example(r)
    check_all_permutations(r, preamble)
    check_alpha_capture_and_controls(r, preamble)
    check_dependent_and_region(r, preamble)
    check_finite_communication(r, preamble)
    check_quoted_names(r, preamble)
    print(f"PASS: {r.count} rho parallel-bag, native-binder, dependent and region checks")


if __name__ == "__main__":
    main()
