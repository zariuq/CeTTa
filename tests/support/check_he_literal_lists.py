#!/usr/bin/env python3
"""Exercise HE prepared-pure literal list programs, exact marks, and uncovered controls."""
import os
from pathlib import Path
import subprocess
import sys

from compare_answers import compare_he_source


BASE = """
(= (append2 $a $b)
   (if (== $a ()) $b
       (let ($h $t) (decons-atom $a)
         (let $r (append2 $t $b)
           (cons-atom $h $r)))))
(= (app2eq () $b) $b)
(= (app2eq $a $b)
   (if (== $a ()) (empty)
       (let ($h $t) (decons-atom $a)
         (let $r (app2eq $t $b)
           (cons-atom $h $r)))))
(= (upto $n)
   (if (== $n 0) ()
       (let $r (upto (- $n 1))
         (cons-atom $n $r))))
(= (nrev $l)
   (if (== $l ()) ()
       (let ($h $t) (decons-atom $l)
         (append2 (nrev $t) ($h)))))
(= (myid $x) $x)
(: hold (-> Atom Atom))
(= (hold $x) $x)
(= (late $x) (9))
(= (bad-rev $f) ($f))
(= (bad-tail $n)
   (if (== $n 0) 42
       (let $r (bad-tail (- $n 1))
         (cons-atom $n $r))))
(= (up $n) (if (== $n 0) () (cons-atom $n (up (- $n 1)))))
(= (cons-sym $h $t) (cons-atom $h $t))
(item 10)
(= (read-append $a $b)
   (let $v (match &self (item $k) $k)
     (cons-atom $v (append2 $a $b))))
"""


CASES = [
    ("basic-literal-lists", BASE + """
!(upto 5)
!(let $l (upto 20) (let $x (append2 $l (1 2)) (size-atom $x)))
!(let $l (upto 20) (let $x (app2eq $l (1 2)) (size-atom $x)))
!(let $l (upto 12) (let $x (nrev $l) (size-atom $x)))
!(nrev ())
!(nrev (7))
!(nrev (1 2 3))
!(append2 () (1 2))
!(app2eq () (1 2))
!(append2 () (upto 2))
!(app2eq () (upto 2))
!(myid (upto 2))
"""),
    ("atom-operand-quote-and-unevaluated-cons", BASE + """
!(hold ((+ 1 2) 3))
!(append2 (quote (1 2)) (3))
!(let $q (quote (1 2)) (append2 $q (3)))
!(cons-atom 1 (upto 1))
!(up 4)
!(let $u (up 4) (size-atom $u))
"""),
    ("space-read-callable-suffix-and-declines", BASE + """
!(read-append (1 2) (3))
!(append2 (1 late 2) (3))
!(app2eq (1 late 2) (3))
!(nrev (1 late 2))
!(nrev (1 + 2))
!(append2 (ok + 1 2) (3))
!(cons-sym + (1 2))
!(cons-sym late (2))
!(bad-rev +)
!(bad-rev 7)
!(bad-tail 1)
!(append2 ((1 2)) ((3 4)))
!(nrev ((1 2) (3 4)))
"""),
    ("live-add-atom-mixed-marks", BASE + """
!(let $a (upto 2)
  (let $b (append2 (1) (2))
   (let $c (append2 () (1 2))
    (let $d (append2 () (upto 2))
     (let $e (app2eq () (upto 2))
      (let $f (app2eq (1) (2))
       (let $g (nrev (1))
        (let $h (nrev (1 2))
         (let $i (myid (upto 2))
          (let $_1 (add-atom &self (= (2 1) (9)))
           (let $_2 (add-atom &self (= (1 2) (9)))
            (let $_3 (add-atom &self (= (1) (9)))
             (res $a $b $c $d $e $f $g $h $i)))))))))))))
"""),
    ("live-edit-invalidation", BASE + """
!(upto 2)
!(append2 (1) (2))
!(nrev (1 2))
!(add-atom &self (= (1 2) (9)))
!(upto 2)
!(append2 (1) (2))
!(nrev (1 2))
!(remove-atom &self (= (1 2) (9)))
!(append2 (1) (2))
"""),
]


def run(binary, profile, prog, reference=False, debug=False):
    env = dict(
        os.environ,
        CETTA_PREPARED_PURE_REFERENCE="1" if reference else "0",
        CETTA_PREPARED_PURE_DEBUG="1" if debug else "0",
    )
    proc = subprocess.run(
        [binary, "--lang", "he", *profile, "-e", prog],
        capture_output=True,
        text=True,
        timeout=30,
        env=env,
    )
    return proc.returncode, proc.stdout, proc.stderr


def check_fast_path_admitted(binary):
    prog = BASE + """
!(let $l (upto 40) (let $x (append2 $l (1 2)) (size-atom $x)))
!(let $l (upto 20) (let $x (nrev $l) (size-atom $x)))
"""
    rc, out, err = run(binary, (), prog, reference=False, debug=True)
    if rc != 0 or out.splitlines() != ["[42]", "[20]"]:
        raise AssertionError((rc, out, err[-300:]))
    if "bodies lowered to register code" not in err:
        raise AssertionError(("expected prepared-pure register lowering", err[-300:]))

    # Callable suffix and mixed unmarked/cons calls must decline cleanly.
    decline_prog = BASE + """
!(append2 (1 late 2) (3))
!(bad-tail 1)
!(append2 () (upto 2))
"""
    rc_ref, out_ref, _ = run(binary, (), decline_prog, reference=True, debug=False)
    rc_got, out_got, err_got = run(binary, (), decline_prog, reference=False, debug=True)
    if rc_ref != rc_got or not compare_he_source(decline_prog, out_ref, out_got)[0]:
        raise AssertionError((rc_ref, rc_got, out_ref, out_got))
    if "the HE marks of its answers are not decided" not in err_got:
        raise AssertionError(("expected mark decline on uncovered controls", err_got[-300:]))


def main(binary):
    for profile in [(), ("--profile", "extended"), ("--profile", "he-dtt"), ("--profile", "he-compat")]:
        for name, prog in CASES:
            rc_ref, out_ref, _ = run(binary, profile, prog, reference=True)
            rc_got, out_got, err_got = run(binary, profile, prog, reference=False)
            ok = (rc_ref == rc_got) and (
                out_ref == out_got or compare_he_source(prog, out_ref, out_got)[0]
            )
            if not ok:
                raise AssertionError((profile, name, rc_ref, rc_got, out_ref, out_got, err_got[-200:]))
    check_fast_path_admitted(binary)
    print("PASS: HE literal lists prepared-pure parity, marks, live edits, and uncovered controls")


if __name__ == "__main__":
    main(str(Path(sys.argv[1]).resolve()))
