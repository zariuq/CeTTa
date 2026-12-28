"""Positive and negative verification of the Relay modal Galois adjunction and step-preserving transport."""
import argparse
from pathlib import Path

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/observations/modal_adjunction.metta"


def check_example(r):
    unit_ty = "(Sigma Clock (Sigma (Tick-tock tick (idx 0)) (Id Clock (idx 1) tock)))"
    want = [
        *["()"] * 3,
        "(GeneralTheorems Typed Typed Typed Typed Typed Typed Typed Typed)",
        (
            "(AdjunctionWitnesses "
            "(Normal Clock tock) "
            "(Normal (Tick-tock tick tock) forth) "
            "(Normal (Id Clock tick tick) (Refl tick)) "
            "(Normal (Id Clock tock tock) (Refl tock)) "
            "(Normal (Id Clock tick tick) (Refl tick)) "
            "(Normal (Id Clock tock tock) (Refl tock)) "
            f"(Normal {unit_ty} (Pair tock (Pair forth (Refl tock)))) "
            "(Normal (Id Clock tick tick) (Refl tick)))"
        ),
        (
            "(TransportToNumbers 0 1 (Equal (Pi Clock Nat)) "
            "(Normal Nat (succ zero)) "
            "(Normal (NatStep zero (succ zero)) up) "
            "(Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero))) "
            "(Normal Nat zero) "
            "(Normal (NatStep (succ zero) zero) down) "
            "(Normal (Id Nat zero zero) (Refl zero)))"
        ),
        (
            "(DuplicateWitnesses "
            "(Equal Clock) "
            "(Normal (TwoWay tick tock) fast) "
            "(Normal (TwoWay tick tock) slow) "
            "(Rejected not-convertible) "
            "(Rejected endpoints) "
            "Typed "
            "(Normal Nat (succ zero)) "
            "(Normal Nat (succ (succ zero))) "
            "(Equal Nat) "
            "(Normal (NatTwoWay zero (succ zero)) fast-up) "
            "(Normal (NatTwoWay zero (succ zero)) slow-up) "
            "(Rejected not-convertible) "
            "Typed)"
        ),
        (
            "(Refusals "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected endpoints) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "(Rejected type-mismatch) "
            "Typed Typed)"
        ),
    ]
    r.check(EXAMPLE.read_text(), *want)


def check_witness_computation(r, preamble):
    # Inspect produced terms for round-trip identities, duplicate preservation
    # through both over and back, live-elaborated `number` plugged into `carry`,
    # and chained carry composition (Clock -> Nat -> Nat parity flip).
    program = preamble + """
; Round-trip proof terms normalize to explicit reflexivity on the witness outcomes.
!(type:normal (Ref back-over Clock (Ref turns) (Ref is-tock) (Ref is-tick)
                   (Ref only-tick-reaches-tock) tick tock forth (Refl tock)))
!(type:normal (Ref over-back Clock (Ref turns) (Ref is-tick) (Ref is-tock)
                   (Ref tick-from-tock) tick (Refl tick) tock home))

; Both `over` and `back` preserve distinct duplicate witnesses (fast -> 1, slow -> 2).
!(type:normal (Ref back Clock (Ref two-way) (Ref is-tock) (fn c Nat)
                   (Ref over-step-code) tick (Ref tick-fast)))
!(type:normal (Ref back Clock (Ref two-way) (Ref is-tock) (fn c Nat)
                   (Ref over-step-code) tick (Ref tick-slow)))
!(modal:status (type:equal Nat
   (Ref over-step-code tock (Refl tock) tick fast)
   (Ref over-step-code tock (Refl tock) tick slow)))

; Unit applied to duplicate witnesses preserves both distinct step constructors.
!(type:normal (Fst (Snd (Ref unit Clock (Ref two-way) (Ref is-tock) tock (Refl tock) tick fast))))
!(type:normal (Fst (Snd (Ref unit Clock (Ref two-way) (Ref is-tock) tock (Refl tock) tick slow))))

; Plug the elaborated pattern-matched `number` directly into `carry`.
!(let (Elaborated $T $num) (type:elaborate (fn c Clock (number c)))
   (let $c (quote (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
                       $num (Ref keeps-nat) (Ref is-one) tick (Ref tick-can-one)))
     (ElaboratedCarry
       (type:normal (Fst $c))
       (type:normal (Fst (Snd $c)))
       (type:normal (Snd (Snd $c))))))

; Chain two step-preserving transports: Clock --clock-num--> Nat --flip--> Nat.
(: flip-nat (Definition (Pi n Nat Nat)
   (fn n (IndG Nat (Params) (fn k Nat)
     (Cases (Case zero 1) (Case succ (fn m (fn ih 0))))
     (Indices) n))))
(: keeps-flip (Definition
   (Ref Preserves Nat (Ref nat-steps) Nat (Ref nat-steps) (Ref flip-nat))
   (fn x (fn y (fn r
     (IndG NatStep (Params)
       (fn a (fn b (fn s (NatStep (Ref flip-nat a) (Ref flip-nat b)))))
       (Cases (Case up down) (Case down up))
       (Indices x y) r))))))
(: carried-twice (Definition
   (Ref can Nat (Ref nat-steps) (Ref is-zero) (Ref flip-nat (Ref clock-num tick)))
   (Ref carry Nat (Ref nat-steps) Nat (Ref nat-steps)
        (Ref flip-nat) (Ref keeps-flip) (Ref is-zero) (Ref clock-num tick)
        (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
             (Ref clock-num) (Ref keeps-nat)
             (Ref Pullback Nat Nat (Ref flip-nat) (Ref is-zero))
             tick (Pair tock (Pair forth (Refl 0)))))))

!(ChainedCarry
   (type:normal (Fst (Ref carried-twice)))
   (type:normal (Fst (Snd (Ref carried-twice))))
   (type:normal (Snd (Snd (Ref carried-twice)))))

; Duplicate live occurrences keep multiplicity 2 while their witnesses stay distinct.
!(count (collapse (amb (Fst (Ref tick-fast)) (Fst (Ref tick-slow)))))
"""
    want = [
        *["()"] * 3,
        "(Normal (Id (Id Clock tick tick) (Refl tick) (Refl tick)) (Refl (Refl tick)))",
        "(Normal (Id (Id Clock tock tock) (Refl tock) (Refl tock)) (Refl (Refl tock)))",
        "(Normal Nat (succ zero))",
        "(Normal Nat (succ (succ zero)))",
        "(Rejected not-convertible)",
        "(Normal (TwoWay tick tock) fast)",
        "(Normal (TwoWay tick tock) slow)",
        "(ElaboratedCarry (Normal Nat (succ zero)) (Normal (NatStep zero (succ zero)) up) (Normal (Id Nat (succ zero) (succ zero)) (Refl (succ zero))))",
        "(ChainedCarry (Normal Nat zero) (Normal (NatStep (succ zero) zero) down) (Normal (Id Nat zero zero) (Refl zero)))",
        "2",
    ]
    r.check(program, *want)


def check_negative_controls(r, preamble):
    program = preamble + """
; Reversed steps across all three step relations (Tick-tock, TwoWay, NatStep).
!(modal:status (type:check (Pair tick (Pair forth (Refl tick)))
                 (Ref can Clock (Ref turns) (Ref is-tick) tock)))
!(modal:status (type:check (Pair tock (Pair home (Refl tock)))
                 (Ref can Clock (Ref turns) (Ref is-tock) tick)))
!(modal:status (type:check (Pair tick (Pair fast (Refl tick)))
                 (Ref can Clock (Ref two-way) (Ref is-tick) tock)))
!(modal:status (type:check (Pair tick (Pair slow (Refl tick)))
                 (Ref can Clock (Ref two-way) (Ref is-tick) tock)))
!(modal:status (type:check (Pair tock (Pair back-step (Refl tock)))
                 (Ref can Clock (Ref two-way) (Ref is-tock) tick)))
!(modal:status (type:check (Pair 0 (Pair up (Refl 0)))
                 (Ref can Nat (Ref nat-steps) (Ref is-zero) 1)))
!(modal:status (type:check (Pair 1 (Pair down (Refl 1)))
                 (Ref can Nat (Ref nat-steps) (Ref is-one) 0)))

; Wrong endpoints on `can`, `from`, `carry`, `carry-from`, and duplicate `Id`.
!(modal:status (type:check (Pair tick (Pair forth (Refl tick)))
                 (Ref can Clock (Ref turns) (Ref is-tock) tick)))
!(modal:status (type:check (Pair tick (Pair home (Refl tock)))
                 (Ref can Clock (Ref turns) (Ref is-tick) tock)))
!(modal:status (type:infer (Ref tock-from-tick tick (Refl tick) tick forth)))
!(modal:status (type:infer (Ref tock-from-zero-via-nat tock home)))
!(modal:status (type:infer (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
                                (Ref clock-num) (Ref keeps-nat) (Ref is-zero) tick (Ref tick-can-one))))
!(modal:status (type:infer (Ref carry-from Clock (Ref turns) Nat (Ref nat-steps)
                                (Ref clock-num) (Ref keeps-nat) (Ref is-one) tock (Ref one-from-zero))))
!(modal:status (type:check (Refl (Ref carried-fast))
                 (Id (Ref can Nat (Ref nat-two-way) (Ref is-one) 0)
                     (Ref carried-fast) (Ref carried-slow))))

; Invalid maps: const-zero, const-one, bad-num, swapped steps, and bogus carry call.
!(modal:status (type:check (fn x (fn y (fn r up)))
                 (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref const-zero))))
!(modal:status (type:check (fn x (fn y (fn r down)))
                 (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (fn c 1))))
!(modal:status (type:check (fn x (fn y (fn r up)))
                 (Ref Preserves Clock (Ref turns) Nat (Ref nat-steps) (Ref bad-num))))
!(modal:status (type:check
                 (fn x (fn y (fn r
                   (IndG TwoWay (Params)
                     (fn a (fn b (fn s (NatTwoWay (Ref clock-num a) (Ref clock-num b)))))
                     (Cases (Case fast track-down) (Case slow slow-up) (Case back-step fast-up))
                     (Indices x y) r))))
                 (Ref Preserves Clock (Ref two-way) Nat (Ref nat-two-way) (Ref clock-num))))
!(modal:status (type:infer
                 (Ref carry Clock (Ref turns) Nat (Ref nat-steps)
                      (Ref const-zero) (fn x (fn y (fn r up)))
                      (Ref is-zero) tick (Pair tock (Pair forth (Refl 0))))))
!(modal:status (type:check (Ref tick-fast)
                 (Ref can Clock (Ref turns) (Ref is-tock) tick)))
"""
    want = [
        *["()"] * 3,
        *["(Rejected type-mismatch)"] * 7,
        "(Rejected type-mismatch)",
        "(Rejected endpoints)",
        "(Rejected endpoints)",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(Rejected type-mismatch)",
        "(Rejected endpoints)",
        *["(Rejected type-mismatch)"] * 6,
    ]
    r.check(program, *want)


def check_inferred_carriers(r, preamble):
    # Keep the explicit version above as an independent control. The map
    # uses two different carriers. A bad final proof must publish neither.
    r.check(preamble + """
!(type:normal (Ref over (Ref turns) (Ref is-tock) (Ref is-tick)
    (Ref only-tick-reaches-tock) tock (Refl tock) tick forth))
!(type:normal (Ref back (Ref turns) (Ref is-tick) (Ref is-tock)
    (Ref tick-from-tock) tock (Ref tock-can)))
!(let $r (type:normal (Ref carry $S (Ref turns) $T (Ref nat-steps)
    (Ref clock-num) (Ref keeps-nat) (Ref is-one) tick (Ref tick-can-one)))
    (Carriers $S $T $r))
!(let $r (type:normal (Ref carry $S (Ref turns) $T (Ref nat-steps)
    (Ref clock-num) (Ref keeps-nat) (Ref is-one) tick (Ref tock-can-zero)))
    (Conflict (get-metatype $S) (get-metatype $T) (car-atom $r)))
    """, "(Normal (Id Clock tick tick) (Refl tick))",
         "(Normal (Id Clock tock tock) (Refl tock))",
         "(Carriers Clock Nat (Normal (Sigma Nat (Sigma (NatStep zero (idx 0)) "
         "(Id Nat (idx 1) (succ zero)))) (Pair (succ zero) (Pair up (Refl (succ zero))))))",
         "(Conflict Variable Variable Residual)", args=("--quiet",))


def check_clock_order(r):
    source = EXAMPLE.with_name("clock_order.metta").read_text()
    expected = [
        "(End (System (bag (Done a) (Done b))) True (States 4 3))",
        "(Full (Answers (Some (Decided True) (Decided True)) (Every (Decided False) (Decided False))))",
        "(Chosen (Answers (Some (Decided False) (Decided True)) (Every (Decided False) (Decided True))))",
        "(Short (Answers (Some (Pending step) (Pending step)) (Every (Pending step) (Pending step))))",
    ]
    r.check(source, *expected, args=("--quiet",))
    # Moving the bag entries and changing a bound name preserve both
    # successor states, the schedule chosen and the final observation.
    left = "(Clock a (x. (Done x)))"
    right = "(Clock b (y. (Done y)))"
    changed = source.replace(left + " " + right, right + " " + left)
    if changed == source:
        raise ValueError("the clock bag has changed")
    r.check(changed.replace("(x. (Done x))", "(z. (Done z))"), *expected, args=("--quiet",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    preamble = r.preamble(EXAMPLE.read_text())
    check_example(r)
    check_witness_computation(r, preamble)
    check_negative_controls(r, preamble)
    check_inferred_carriers(r, preamble)
    check_clock_order(r)
    print(f"PASS: {r.count} modal adjunction, transport, schedule and witness checks")


if __name__ == "__main__":
    main()
