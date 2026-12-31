#!/usr/bin/env python3
"""Interrupted checks must preserve the order and dependencies of fields."""
import argparse
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
TAG = """(: Tag (Inductive 0 (Pi Nat (Sort 0))
              (Constructors (keyed (Pi n Nat (Tag n))))))"""
DRIVE = """
    (= (finish-read $job $budget $left)
       (let $page (take $job 4 $budget)
         (if (and (== $page (Page () paused)) (> $left 1))
             (finish-read $job $budget (- $left 1)) $page)))
"""


def check_omitted_indices(r):
    # send supplies the index for stamped, which supplies the index for keyed.
    # Interruption during either projection used to publish a type error.
    declarations = TAG + """
        (: Label (Inductive 0 (Pi Nat (Sort 0))
                   (Constructors (stamped (Pi n Nat (Pi f (Tag n) (Label n)))))))
        (: Mail (Inductive 0 (Sort 0)
                  (Constructors (send (Pi n Nat (Pi ticket (Label n) Mail))))))
        (: receive (-> Atom Mail))
    """
    n = "(succ " * 12 + "zero" + ")" * 12
    expected = f"(Seen (send {n} (stamped {n} (keyed {n}))))"
    for label, good in (("(stamped keyed)", True),
                        ("(stamped 13 keyed)", False),
                        ("(stamped (keyed 13))", False),
                        ("(stamped (keyed 12))", True)):
        term = f"(send 12 {label})"
        row = expected if good else f"(Error {term} (TypeMismatch Mail))"
        for budget in (127, 128, 129, 130, 165, 166, 167, 168, 172, 173, 174, 175, 200000):
            r.check(declarations + DRIVE + f"""
                (= (receive $v) (let $_ (add-atom &self ran) {term}))
                !(bind! &read (work:live (let $y (receive 0) (let $_ (add-atom &self used) (Seen $y)))))
                !(finish-read &read {budget} 16)
                !(take &read 4)
                !(count (reify (match &self ran yes)))
                !(count (reify (match &self used yes)))
            """, f"(Page ({row}) complete)", "(Page () complete)", "1", "1" if good else "0",
                args=("--quiet",))


def check_transfer(r):
    # Stop in the first field and in the nested field. Only a permitted
    # continuation with the same declaration may publish the answer.
    declarations = TAG + """
        (: Packet (Inductive 0 (Sort 0)
                    (Constructors (wrap-key (Pi n Nat (Pi f (Tag n) Packet))))))
        (: sample (-> Atom Packet))
        (= (sample $v) (let $_ (add-atom &self ran) (wrap-key 31 (keyed 31))))
    """
    n = "(succ " * 31 + "zero" + ")" * 31
    delivered = f"(Page ((Seen (wrap-key {n} (keyed {n})))) complete)"
    changed = "(Page ((Residual stale-type-check (type:check (wrap-key 31 (keyed 31)) Packet))) complete)"
    revoked = "(Page () (interrupted revoked))"
    for budget in (128, 148, 171):
        setup = DRIVE + declarations + f"""
            !(bind! &room (world:recorded (quote ((Active)))))
            !(bind! &g (world:grant &room (quote (Rule (read (Active)) (,)))))
            !(bind! &p (propose &g))
            !(bind! &job (work:live (let $y (sample 0) (let $_ (add-atom &self used) (Seen $y)))))
            !(work:watch &job &g &p)
            !(take &job 4 {budget})
            !(bind! &next (work:transfer &job))
            !(take &job 4)
        """
        for edit, reply in (
            ("!(add-atom &self unrelated)", delivered),
            ("!(remove-atom &self (: sample (-> Atom Packet))) "
             "!(add-atom &self (: sample (-> Atom (Tag 43))))", changed),
            ("!(world:revoke &room &g)", revoked),
        ):
            r.check(setup + edit + """
                !(finish-read &next 64 32)
                !(take &next 4)
                !(count (reify (match &self ran yes)))
                !(count (reify (match &self used yes)))
                !(work:cancel &next)
            """, "watching", "(Page () paused)", "moved", *(["revoked"] if reply == revoked else []),
                reply, revoked if reply == revoked else "(Page () complete)", "1",
                "1" if reply == delivered else "0", "cancelled", args=("--quiet",))


def check_dependent_fields(r):
    check_omitted_indices(r)
    check_transfer(r)
    workload = ROOT / "benchmarks/relay/dependent_fields.metta"
    for n in (31, 42, 128):
        for key in (n - 1, n, n + 1):
            for fuel in (64, 128, 200000):
                result = subprocess.run([r.binary, "--quiet", "--lang", "relay", workload,
                                         str(fuel), str(n), str(key)],
                                        capture_output=True, text=True, timeout=30)
                outcome = "Delivered" if n == key else (
                    f"(Page ((Error (wrap-key {n} (keyed {key})) (TypeMismatch Packet))) complete)")
                match = re.fullmatch(rf"\[\(Delivery {n} {key} {fuel} (\d+) {re.escape(outcome)} "
                                     rf"\(Steps (\d+)\) \(Issued 1\) \(Effects 1 {int(n == key)}\)\)\]\n",
                                     result.stdout)
                if result.returncode or result.stderr or not match:
                    raise AssertionError(("dependent fields", n, key, fuel, result))
                visits, spent = map(int, match.groups())
                if spent > fuel * visits or (visits == 1) != (fuel == 200000):
                    raise AssertionError(("field budget", result))
                r.count += 1


if __name__ == "__main__":
    from conformance import Relay

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    check_dependent_fields(r)
    print(f"PASS: {r.count} dependent field checks")
