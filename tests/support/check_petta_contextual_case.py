#!/usr/bin/env python3
"""Ordered contextual case observations, including rollback and effect order."""
import argparse
from itertools import product
import os
from pathlib import Path
import re
import subprocess
import tempfile

# Authored observations include language-specific case and Empty behavior.
CASES = {
    "empty-origin": """(: choose-value (-> Atom Atom %Undefined%))
(= (choose-value $pattern $key) (case $key (($pattern yes) ($other no))))
(= (apply-choice $f $x) ($f $x))
(= (empty-pattern) Empty)
(= (computed-choice $key) (case $key (((empty-pattern) computed) ($other no))))
!(choose-value Empty Empty)
!(apply-choice (choose-value Empty) Empty)
!(computed-choice Empty)
!(case Empty ((Empty default) ($other data)))
!(case (empty) ((Empty default) ($other data)))
""",
    'locals': """(= (f $xs) (case $xs (((Box $x $x) (Pair $x $y)) ($z (Pair miss $z)))))
!(collapse (f (Box a a)))
!(collapse (f (Box a b)))
!(collapse (let (Pair a bound) (f (Box a a)) bound))
!(collapse (let $v (f (Box a a)) (Pair $v (f (Box b b)))))
!(collapse (f $open))
""",
    'dynamic-arms': """(: via-arm (-> Atom Atom %Undefined%))
(= (via-arm $key $arm) (case $key ($arm ($other fallback))))
!(via-arm a (a hit))
!(via-arm a (b miss))
(: via-arms (-> Atom Atom %Undefined%))
(= (via-arms $key $arms) (case $key $arms))
!(via-arms b ((a wrong) (b right)))
""",
    'pattern-scope': """(: f (-> Atom Atom %Undefined%))
(= (f $key $pattern) (case $key (($pattern hit) ($other miss))))
!(f (Box a) (Box a))
!(f (Box a) (Box b))
!(collapse (f (Box $x) (Box a)))
!(f Empty Empty)
""",
    'default': """(= (pick $n) (case $n ((0 (empty)) ($other (superpose (a b a))))))
(= (f $n) (case (pick $n) ((a (Pair a $x)) (b (Pair b $y)) (Empty (Pair none $z)))))
!(collapse (f 0))
!(collapse (f 1))
!(collapse (once (f 1)))
!(collapse (let (Pair a shared) (f 1) shared))
""",
    'prepare-effects': """(= (mark $tag $value) (progn (println! $tag) $value))
(= (f $n) (case (mark key $n) (((mark first a) (mark chosen one)) ((mark second b) two))))
(= (g $n) (case (mark key $n) (((mark first a) one) ((mark second b) two) (Empty none))))
!(collapse (f a))
!(collapse (f b))
!(collapse (g a))
!(collapse (g (empty)))
""",
    'key-binding': """(= (f $x) (case (let $x a (Box a)) (((Box $x) (Pair hit $x)) ($other wrong))))
!(collapse (f $open))
!(collapse (f b))
""",
    'cons': """(= (f $xs) (case $xs (((cons $a $tail) (Pair $a $tail)) ($other no))))
!(collapse (f (cons 1 $tail)))
!(collapse (f (1 2 3)))
!(collapse (let $tail (superpose (() (2 3))) (f (cons 1 $tail))))
""",
    'opaque-argument': """(= (opaque-pick $list key-0) (Pair 0 $list))
(= (opaque-pick $list key-1) (Pair 1 $list))
(= (opaque-pick $list key-2) (Pair 2 $list))
(= (opaque-pick $list key-3) (Pair 3 $list))
(= (opaque-pick $list key-4) (Pair 4 $list))
(= (opaque-pick $list key-5) (Pair 5 $list))
(= (opaque-pick $list key-6) (Pair 6 $list))
(= (opaque-pick $list key-7) (Pair 7 $list))
(= (opaque-pick $list key-8) (Pair 8 $list))
(= (opaque-pick $list key-9) (Pair 9 $list))
(= (opaque-pick $list key-10) (Pair 10 $list))
(= (opaque-pick $list key-11) (Pair 11 $list))
(= (opaque-pick $list key-12) (Pair 12 $list))
(= (opaque-pick $list key-13) (Pair 13 $list))
(= (opaque-pick $list key-14) (Pair 14 $list))
(= (opaque-pick $list key-15) (Pair 15 $list))
!(let $xs (cons first $tail) (opaque-pick $xs key-7))
""",
    'opaque-wide': """(= (wide $x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7 $x8 $x9 $x10 $x11 $x12 $x13 $x14 $x15 $x16 $x17 $x18 $x19 $x20 $x21 $x22 $x23 $x24 $x25 $x26 $x27 $x28 $x29 $x30 $x31 $x32 $x33 $x34 $x35 $x36 $x37 $x38 $x39 $x40 $x41 $x42 $x43 $x44 $x45 $x46 $x47 $x48 $x49 $x50 $x51 $x52 $x53 $x54 $x55 $x56 $x57 $x58 $x59 $x60 $x61 $x62 $x63 left) left)
(= (wide $x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7 $x8 $x9 $x10 $x11 $x12 $x13 $x14 $x15 $x16 $x17 $x18 $x19 $x20 $x21 $x22 $x23 $x24 $x25 $x26 $x27 $x28 $x29 $x30 $x31 $x32 $x33 $x34 $x35 $x36 $x37 $x38 $x39 $x40 $x41 $x42 $x43 $x44 $x45 $x46 $x47 $x48 $x49 $x50 $x51 $x52 $x53 $x54 $x55 $x56 $x57 $x58 $x59 $x60 $x61 $x62 $x63 right) right)
!(wide (cons a $tail) value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value value right)
""",
}
EXPECTED = {
    "empty-origin": {"petta": "yes\nyes\ncomputed\ndata\ndefault\n"},'locals': {'petta': '((Pair a $V0))\n'
                     '((Pair miss (Box a b)))\n'
                     '(bound)\n'
                     '((Pair (Pair a $V0) (Pair b $V1)))\n'
                     '((Pair $V0 $V1))\n',
            'he': '[((Pair a $V0))]\n'
                  '[((Pair miss (Box a b)))]\n'
                  '[(bound)]\n'
                  '[((Pair (Pair a $V0) (Pair b $V1)))]\n'
                  '[((Pair $V0 $V1))]\n'},
 'dynamic-arms': {'petta': 'hit\nfallback\nright\n', 'he': '[hit]\n[fallback]\n[right]\n'},
 'pattern-scope': {'petta': 'hit\nmiss\n(hit)\nhit\n', 'he': '[hit]\n[miss]\n[(hit)]\n[hit]\n'},
 'default': {'petta': '((Pair none $V0))\n'
                      '((Pair a $V0) (Pair b $V1) (Pair a $V2))\n'
                      '((Pair a $V0))\n'
                      '(shared shared)\n',
             # HE shares the instantiated equation's $x between the two a
             # answers, as Rust HE prints $x#41 twice; PeTTa's collapse
             # copies each answer.
             'he': '[((Pair none $V0))]\n'
                   '[((Pair a $V0) (Pair b $V1) (Pair a $V0))]\n'
                   '[((once (Pair a $V0)) (once (Pair b $V1)) (once (Pair a $V0)))]\n'
                   '[(shared shared)]\n'},
 # Only a mismatch reaches the next pattern, also with an Empty arm.
 'prepare-effects': {'petta': 'key\n'
                              'first\n'
                              'chosen\n'
                              'key\n'
                              'first\n'
                              'second\n'
                              'key\n'
                              'first\n'
                              '(one)\n'
                              '(two)\n'
                              '(one)\n'
                              '()\n',
                     'he': 'key\nkey\nkey\n[()]\n[()]\n[()]\n[()]\n'},
 # HE switches a case whose key has no answers on Empty, which $other meets
 # (Rust HE 0.2.10); PeTTa's case takes only a written Empty arm.
 'key-binding': {'petta': '((Pair hit a))\n()\n', 'he': '[((Pair hit a))]\n[(wrong)]\n'},
 # A list pattern in PeTTa; in HE cons is a symbol like any other, so the
 # pattern meets only an expression that begins with it.
 'cons': {'petta': '((Pair 1 $V0))\n((Pair 1 (2 3)))\n((Pair 1 ()) (Pair 1 (2 3)))\n',
          'he': '[((Pair 1 $V0))]\n[(no)]\n[((Pair 1 ()) (Pair 1 (2 3)))]\n'},
 'opaque-argument': {'petta': '(Pair 7 (cons first $V0))\n'},
 'opaque-wide': {'petta': 'right\n'}}

CASES["if-sharing"] = """(= (branch $flag $x)
    (if $flag (Pair $x $local $local) (Pair no $x $local)))
!(let (Pair a b b) (branch True a) success)
!(collapse (let (Pair a b c) (branch True a) impossible))
!(collapse (branch False a))
"""
EXPECTED["if-sharing"] = {"petta": "success\n()\n((Pair no a $V0))\n"}

CASES["if-late-local"] = (
    "(= (wide-if $flag) (if $flag (Unused "
    + " ".join(f"$unused{i}" for i in range(96))
    + ") (Last $late $late)))\n"
    "!(let (Last a a) (wide-if False) same)\n"
    "!(collapse (let (Last a b) (wide-if False) impossible))\n"
    "!(collapse (let (Last $x $x) (wide-if False) (Pair $x $x)))\n"
    "!(let (Last Empty Empty) (wide-if False) empty-data)\n"
)
EXPECTED["if-late-local"] = {"petta": "same\n()\n((Pair $V0 $V0))\nempty-data\n"}


IF_RECURSION = """(= (accept-pair $pair $payload) (empty))
(= (accept-pair (Pair $x $x) $payload) (Result $x $payload))
(= (accept-pair (Pair $x $x) $payload) (Result $x $payload))
(= (walk Nil $f $argument $payload) ($f $argument $payload))
(= (walk (Link $rest) $f $argument $payload)
    (if (== go go)
        {recur}
        (progn (println! unselected) (empty))))
"""
CASES["if-recursive"] = IF_RECURSION.format(recur="(walk $rest $f $argument $payload)") + """!(collapse (walk (Link (Link (Link Nil))) accept-pair (Pair $same $same) (Box $same)))
!(collapse (walk (Link (Link Nil)) accept-pair (Pair a b) (Box a)))
!(collapse (let (Result hit (Box hit))
                (walk (Link (Link Nil)) accept-pair (Pair $same $same) (Box $same)) ok))
"""
EXPECTED["if-recursive"] = {
    "petta": "((Result $V0 (Box $V0)) (Result $V1 (Box $V1)))\n()\n(ok ok)\n",
    "he": "[((Result $V0 (Box $V0)) (Result $V0 (Box $V0)))]\n[()]\n[(ok ok)]\n",
}

# Compiled literal-arm laws: call-shaped data stays data across bare-variable,
# call-argument, Empty, and dynamic-arm bodies; key and arm effects run once;
# rejected arms (including (Other $u) with a live side-effecting body) do not run.
CASES["rigid-call-data-and-effects"] = """(= (boom 1) (progn (println! boom) 99))
(= (wrap $z) (Box $z))
(= (dispatch $k $v)
   (case (progn (println! key) (if (== $k none) (empty) $k))
     ((a (progn (println! arm-a) (wrap $v)))
      ((Other $u) (boom 1))
      ((Tag $x) (progn (println! arm-tag) (Pair (wrap $x) (wrap $v))))
      (bare $v)
      (Empty (progn (println! arm-empty) (Default $v))))))
!(dispatch (Tag (quote (boom 1))) (quote (boom 1)))
!(dispatch a (quote (boom 1)))
!(dispatch bare (quote (boom 1)))
!(dispatch none (quote (boom 1)))
(= (via-arm-data $k $arm) (case $k ($arm ($other fallback))))
!(via-arm-data (quote (boom 1)) (quote ($x (wrap $x))))
"""
EXPECTED["rigid-call-data-and-effects"] = {
    "petta": (
        "key\narm-tag\nkey\narm-a\nkey\nkey\narm-empty\n"
        "(Pair (Box (boom 1)) (Box (boom 1)))\n"
        "(Box (boom 1))\n"
        "(boom 1)\n"
        "(Default (boom 1))\n"
        "(wrap (boom 1))\n"
    ),
}

# Aliasing across caller/pre-match/pattern/body, rollback of a failed non-rigid
# arm after rigid skips without leaking partial bindings, superpose rollback,
# and key-bound locals surviving rigid skips.
CASES["rigid-aliasing-and-rollback"] = """(= (alias-step $x $y $k)
   (case (progn (println! step) $k)
     ((nope (RigidSym $x $y))
      ((Other $u) (RigidCtor $x $y $u))
      ((Pair $x $x) (Same $x $y))
      ((Pair $x $z) (Diff $x $y $z))
      (Empty (Def $x $y)))))
(= (rollback-arm $x $y $k)
   (case $k
     ((nope (RigidSym $x $y))
      ((Other $u) (RigidCtor $x $y $u))
      ((Pair $x $x) (Same $x $y))
      ((Pair 1 $z) (FirstOne $x $y $z))
      ((Pair $w $z) (Diff $x $y $w $z)))))
!(collapse (alias-step $a $a (Pair 1 1)))
!(collapse (let $r (alias-step $a $a (Pair 1 2)) (Pair $a $r)))
!(collapse (let $r (rollback-arm $a $a (Pair 1 2)) (Pair $a $r)))
!(collapse (alias-step $a $a (superpose ((Pair 1 2) (Pair 3 3)))))
(= (key-local $k)
   (case (let $y 7 (progn (println! kl) $k))
     ((skip (Bad $y))
      ((Box $y) (Hit $y))
      ($other (Miss $other $y)))))
!(key-local (Box 7))
!(key-local (Box 8))
"""
EXPECTED["rigid-aliasing-and-rollback"] = {
    "petta": (
        "step\nstep\nstep\nstep\nkl\nkl\n"
        "((Same 1 1))\n"
        "((Pair 1 (Diff 1 1 2)))\n"
        "((Pair $V0 (FirstOne $V0 $V0 2)))\n"
        "((Diff 1 1 2) (Same 3 3))\n"
        "(Hit 7)\n"
        "(Miss (Box 8) 7)\n"
    ),
}

# Refusal boundaries where rigid skipping must decline: open and partially open
# keys, nested cons constraints, depth>=2 mismatches, truth/scalar/float/nil
# forms, and bound vs unbound pattern variables.
CASES["rigid-refusal-boundaries"] = """(= (open-and-cons $k $v)
   (case $k
     ((sym (HitSym $v))
      ((Box a (cons $h $t)) (BoxA $h $t $v))
      ((Box b (cons $h $t)) (BoxB $h $t $v))
      ((Pair $x $x) (Same $x $v))
      ((Wrap (Inner (Leaf a))) (DeepA $v))
      ((Wrap (Inner (Leaf b))) (DeepB $v))
      ($other (Fallback $other $v)))))
!(collapse (let $r (open-and-cons $open ok) (Pair $open $r)))
!(collapse (let $r (open-and-cons (Pair $u $v) ok) (Triple $u $v $r)))
!(collapse (open-and-cons (Box b (quote (1 2))) ok))
!(collapse (open-and-cons (Wrap (Inner (Leaf b))) ok))
(= (scalar-case $k $v)
   (case $k
     ((True (T $v))
      (False (F $v))
      (1 (One $v))
      (1.0 (FloatOne $v))
      ("yes" (StrYes $v))
      (() (NilExpr $v))
      ($other (Other $other $v)))))
!(scalar-case true ok)
!(scalar-case false ok)
!(scalar-case 1 ok)
!(scalar-case 1.0 ok)
!(scalar-case "yes" ok)
!(scalar-case () ok)
(= (bound-pat $p $k $v)
   (case $k
     (($p (BoundHit $p $v))
      (alt (Alt $p $v))
      ($other (BoundMiss $other $p $v)))))
!(bound-pat a alt ok)
!(bound-pat a a ok)
!(collapse (let $r (bound-pat $open alt ok) (Pair $open $r)))
"""
EXPECTED["rigid-refusal-boundaries"] = {
    "petta": (
        "((Pair sym (HitSym ok)))\n"
        "((Triple $V0 $V0 (Same $V0 ok)))\n"
        "((BoxB 1 (2) ok))\n"
        "((DeepB ok))\n"
        "(T ok)\n"
        "(F ok)\n"
        "(One ok)\n"
        "(FloatOne ok)\n"
        "(StrYes ok)\n"
        "(NilExpr ok)\n"
        "(Alt a ok)\n"
        "(BoundHit a ok)\n"
        "((Pair alt (BoundHit alt ok)))\n"
    ),
}


CASES["reachable-arms"] = """(= (record $tag $v) (let $_ (add-atom &self (effect $tag)) $v))
!(collapse (case yes ((yes ok) ((record skipped no) dead))))
!(collapse (case yes ((yes ok) ((empty) dead))))
!(collapse (case yes ((yes ok) ((/ 1 0) dead))))
!(collapse (case yes ((yes (empty)) ((record dead yes) bad) (Empty fallback))))
!(collapse (case (empty) (((record dead2 1) bad) (Empty fallback))))
!(collapse (match &self (effect $tag) $tag))
!(collapse (case (record key b)
    (((record p a) a) ((record q b) (record hit c)) (Empty fallback))))
!(collapse (case (superpose (a b b)) ((a first) ((record later b) second))))
!(collapse (case b (((superpose (b a b)) yes) ((record after b) no))))
!(collapse (case yes (((empty) bad) (yes ok) (Empty fallback))))
!(collapse (match &self (effect $tag) $tag))
(= (skip) (case a ((a yes) ((let $_ (cut) b) bad))))
(= (skip) again)
!(collapse (skip))
(= (reach) (case a (((let $_ (cut) b) bad) (a yes))))
(= (reach) again)
!(collapse (reach))
"""
EXPECTED["reachable-arms"] = {
    "petta": "(ok)\n(ok)\n(ok)\n()\n(fallback)\n()\n(c)\n"
             "(first second second)\n(yes yes)\n(ok)\n"
             "(key p q hit later later)\n(yes again)\n(yes again)\n",
}


# A pattern call may bind an outer variable or deliver several answers.
# Its first match commits the arm, while its remaining choices survive.
CASES["first-matching-arm"] = """(= (family ann) bob)
(= (family bob) cid)
(= (family tom) cid)
!(collapse (case cid (((family $x) (child $x)) ($y (other $y)))))
!(collapse (case zoe (((family $x) wrong) ($x (other $x)))))
!(collapse (let no (case zoe (((family $x) wrong) ($x no))) $x))
!(collapse (let no (case cid (((family $x) $x) ($x no))) $x))
!(collapse (let $x ann (case cid (((family $x) wrong) ($y (kept $x))))))
!(collapse (case (superpose (a b b c))
    (((superpose (b a b)) (superpose (x y))) ($z (miss $z)))))
!(collapse (case b (((superpose (a b b c)) (empty)) ($z wrong) (Empty fallback))))
!(collapse (case absent (((empty) dead) (Empty wrong) ($v (later $v)))))
!(collapse (case (Pair b a)
    (((Pair (superpose (a b b)) (superpose (a b a))) hit) ($z miss))))
(= (inner-pattern) (case a (((superpose (a b a)) b) ($x dead))))
(= (nested-trial $v)
   (case $v (((inner-pattern) hit) ($z (miss $z)))))
!(collapse (nested-trial b))
!(collapse (nested-trial d))
(= (cut-pattern) (case b (((let $_ (cut) (superpose (a b b))) yes) ($x wrong))))
(= (cut-pattern) tail)
!(collapse (cut-pattern))
(= (cut-body) (case b (((superpose (a b b)) (let $_ (cut) yes)) ($x wrong))))
(= (cut-body) tail)
!(collapse (cut-body))
(= (cut-key) (case (let $_ (cut) b) (((superpose (a b b)) yes) ($x wrong))))
(= (cut-key) tail)
!(collapse (cut-key))
(= (trace-pattern $x) (let $_ (add-atom &self (trial $x)) $x))
!(collapse (case b (((trace-pattern (superpose (a b c b))) (trace-pattern body))
                    ((trace-pattern later) no))))
!(collapse (match &self (trial $x) $x))
"""
EXPECTED["first-matching-arm"] = {
    "petta": """((child bob) (child tom))
((other zoe))
(zoe)
()
((kept ann))
(x y x y x y x y x y (miss c))
()
((later absent))
(hit hit hit hit)
(hit hit)
((miss d))
(yes yes tail)
(yes)
(yes yes)
(body body)
(a b body c b body)
""",
}


def normalized(text):
    lines = []
    for line in text.splitlines():
        identities = {}
        # Preserve sharing within each result; printed frame IDs may differ.
        lines.append(re.sub(r"\$[A-Za-z_][A-Za-z_0-9]*(?:#[0-9]+)?",
                            lambda match: identities.setdefault(
                                match[0], f"$V{len(identities)}"), line))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve()
    base_env = {
        key: value
        for key, value in os.environ.items()
        if key not in ("CETTA_PETTA_CASE_ARM_VIEWS",
                       "CETTA_PETTA_CASE_RIGID_VIEWS_REFERENCE")
    }
    petta_arm_modes = (
        ("default", {}),
        ("rigid-ref", {"CETTA_PETTA_CASE_RIGID_VIEWS_REFERENCE": "1"}),
        ("arm-views", {"CETTA_PETTA_CASE_ARM_VIEWS": "1"}),
    )
    count = 0
    with tempfile.TemporaryDirectory(prefix="cetta-contextual-case-") as directory:
        for name, source in CASES.items():
            path = Path(directory) / (name + ".metta")
            path.write_text(source)
            for lang in EXPECTED[name]:
                arm_modes = petta_arm_modes if lang == "petta" else (("default", {}),)
                for ordinary in (False, True):
                    for (arm_mode, arm_env), (reference, stress) in product(
                        arm_modes, ((False, False), (True, False), (False, True))
                    ):
                        env = dict(base_env,
                                   CETTA_OPEN_EQUATIONS_REFERENCE=str(int(ordinary)),
                                   CETTA_PREPARED_PURE_REFERENCE=str(int(ordinary)),
                                   CETTA_PETTA_EQUATION_BODY_ACTIVATION_REFERENCE=str(int(reference)),
                                   CETTA_PETTA_COLLECT_STRESS=str(int(stress)),
                                   **arm_env)
                        result = subprocess.run([str(binary), "--lang", lang, str(path)],
                                                env=env, text=True, capture_output=True,
                                                timeout=30)
                        assert result.returncode == 0 and not result.stderr, (
                            name, lang, ordinary, reference, stress, arm_mode, result)
                        assert normalized(result.stdout) == EXPECTED[name][lang], (
                            name, lang, ordinary, reference, stress, arm_mode,
                            result.stdout, EXPECTED[name][lang])
                        count += 1
        # Representation changes preserve the finite-fuel observation too.
        # Pin both sides of the fuel boundary and check the same answers
        # under every representation of the equation body.
        path = Path(directory) / "if-fuel.metta"
        path.write_text(CASES["if-sharing"])
        for ordinary in (False, True):
            for reference in (False, True):
                for fuel in (1, 13, 14, 21, 144):
                    env = dict(base_env,
                               CETTA_OPEN_EQUATIONS_REFERENCE=str(int(ordinary)),
                               CETTA_PREPARED_PURE_REFERENCE=str(int(ordinary)),
                               CETTA_PETTA_EQUATION_BODY_ACTIVATION_REFERENCE=str(int(reference)))
                    result = subprocess.run(
                        [str(binary), "--lang", "petta", "--fuel", str(fuel), str(path)],
                        env=env, text=True, capture_output=True, timeout=30)
                    if fuel < 14:
                        assert result.returncode == 1 and not result.stdout
                        assert result.stderr == "error: observation incomplete: fuel-exhausted\n"
                    else:
                        assert result.returncode == 0 and not result.stderr
                        assert normalized(result.stdout) == EXPECTED["if-sharing"]["petta"]
                    count += 1
        # Rigid-mismatch case selection preserves the exact finite-fuel cutoff
        # between default, rigid-ref, and arm-views.
        path = Path(directory) / "case-rigid-fuel.metta"
        path.write_text(CASES["rigid-call-data-and-effects"])
        for ordinary in (False, True):
            for arm_mode, arm_env in petta_arm_modes:
                for fuel in (11, 12, 19, 20, 29, 30, 33, 34):
                    env = dict(base_env,
                               CETTA_OPEN_EQUATIONS_REFERENCE=str(int(ordinary)),
                               CETTA_PREPARED_PURE_REFERENCE=str(int(ordinary)),
                               **arm_env)
                    result = subprocess.run(
                        [str(binary), "--lang", "petta", "--fuel", str(fuel), str(path)],
                        env=env, text=True, capture_output=True, timeout=30)
                    if fuel < 30:
                        prefix = "" if fuel < 12 else "key\n" if fuel < 20 else "key\narm-tag\n"
                        assert result.returncode == 1 and result.stdout == prefix, (
                            ordinary, arm_mode, fuel, result)
                        assert result.stderr == "error: observation incomplete: fuel-exhausted\n", (
                            ordinary, arm_mode, fuel, result)
                    else:
                        assert result.returncode == 0 and not result.stderr, (
                            ordinary, arm_mode, fuel, result)
                        assert normalized(result.stdout) == EXPECTED["rigid-call-data-and-effects"]["petta"], (
                            ordinary, arm_mode, fuel, result)
                    count += 1
        # Pause after the first recursive branch entered, then take both
        # copies of the shared-variable answer across forced collection.
        path = Path(directory) / "if-suspended.metta"
        path.write_text(IF_RECURSION.format(
            recur="(let $_ (println! entered) (walk $rest $f $argument $payload))") + """
!(let $h (work-new (walk (Link (Link (Link (Link Nil)))) accept-pair (Pair $same $same) (Box $same)))
      (add-atom &self (held $h)))
!(match &self (held $h) (let $_ (work-budget $h 14) (work-take $h 1)))
!(println! cut)
!(match &self (held $h) (let $_ (work-budget $h 100000) (work-take $h 1)))
!(match &self (held $h) (work-take $h 1))
!(match &self (held $h) (work-take $h 1))
""")
        paused = ("entered\ncut\nentered\nentered\nentered\ntrue\n(taken () paused)\ntrue\n"
                  "(taken ((Result $V0 (Box $V0))) more-possible)\n"
                  "(taken ((Result $V0 (Box $V0))) more-possible)\n(taken () complete)\n")
        for views, stress in product((False, True), repeat=2):
            env = dict(base_env, CETTA_PETTA_READY_ARGUMENT_VIEWS=str(int(views)),
                       CETTA_PETTA_COLLECT_STRESS=str(int(stress)))
            result = subprocess.run([str(binary), "--lang", "petta", "--profile", "extended", str(path)],
                                    env=env, text=True, capture_output=True, timeout=30)
            assert (result.returncode, normalized(result.stdout), result.stderr) == (0, paused, ""), (
                views, stress, result)
            count += 1
        # Pause mid-recursion across compiled literal-arm case frames and resume
        # with shared local variables under forced collection.
        path = Path(directory) / "case-rigid-suspended.metta"
        path.write_text("""(= (walk $n $x)
   (if (== $n 0)
       (case (progn (println! leaf) $x)
         ((z (SkipZ $x))
          ((Other $u) (SkipOther $u $x))
          ((Tag $v) (Done $v $loc $loc))
          (Empty (Done none $loc $loc))))
       (case (progn (println! step) $n)
         ((0 unreachable)
          ($k (walk (- $k 1) $x))))))
!(let $h (work-new (walk 3 (Tag a)))
      (add-atom &self (held $h)))
!(match &self (held $h) (let $_ (work-budget $h 20) (work-take $h 1)))
!(println! paused)
!(match &self (held $h) (let $_ (work-budget $h 100000) (work-take $h 1)))
!(match &self (held $h) (work-take $h 1))
""")
        case_paused = ("step\npaused\nstep\nstep\nleaf\ntrue\n(taken () paused)\ntrue\n"
                       "(taken ((Done a $V0 $V0)) more-possible)\n(taken () complete)\n")
        for (arm_mode, arm_env), stress in product(petta_arm_modes, (False, True)):
            env = dict(base_env, CETTA_PETTA_COLLECT_STRESS=str(int(stress)), **arm_env)
            result = subprocess.run([str(binary), "--lang", "petta", "--profile", "extended", str(path)],
                                    env=env, text=True, capture_output=True, timeout=30)
            assert (result.returncode, normalized(result.stdout), result.stderr) == (0, case_paused, ""), (
                arm_mode, stress, result)
            count += 1
    # One argument is opaque, but a different argument still selects a head.
    with tempfile.TemporaryDirectory(prefix="cetta-partial-selector-") as directory:
        path = Path(directory) / "selector.metta"
        path.write_text(CASES["opaque-argument"])
        for mode, expected_candidates in (("default", 1), ("linear", 16)):
            env = dict(os.environ, CETTA_OPEN_EQUATIONS_REFERENCE="1",
                       CETTA_PREPARED_PURE_REFERENCE="1", CETTA_PETTA_MACHINE_STATS="1",
                       CETTA_PETTA_MATCH_DECISION=mode)
            result = subprocess.run([str(binary), "--lang", "petta", str(path)],
                                    env=env, text=True, capture_output=True, timeout=30)
            assert result.returncode == 0 and result.stdout == EXPECTED["opaque-argument"]["petta"]
            records = [dict(field.split("=", 1) for field in line.split()[1:])
                       for line in result.stderr.splitlines()
                       if line.startswith("PETTA_MACHINE_STATS ")]
            assert len(records) == 1 and int(records[0]["equation_candidates"]) == expected_candidates
    print(f"PASS: {count} ordered contextual observations and two selector coverage receipts")


if __name__ == "__main__":
    main()
