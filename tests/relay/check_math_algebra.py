#!/usr/bin/env python3
"""Independent verification suite for GSLT-first equational algebra in Relay.

Covers:
  1. Runtime parsing and assembly of authored GSLT .module presentations
     (Algebra.module in module-core-reader; UnivAlg.module in module_v1),
     plus pushout join-collision refusal and source-mutation tests exercising
     the dependency on source laws.
  2. Birkhoff equational proof checking (positive theorems and
     adversarial forgery controls).
  3. Reusable checked theory maps, structural proof transport, composition,
     and map/theorem smuggling rejections.
  4. Concrete executable carriers differential-checked against independent
     Python reference models:
       - Infinite noncommuting Words (develop + Relay type:check kernel)
       - Infinite additive Nat (develop + Relay type:check kernel)
       - Non-abelian symmetric group S3 (exhaustive closure + law check)
       - Dual-certified abelian group Z3 (exhaustive + develop/kernel)
     including false-law refutations, closure failures, and EvalError controls.
  5. Standalone replay of examples/relay/math/{monoid_words,algebra_tower}.metta
     and proof-cost checks.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALGEBRA_MODULE = ROOT / "langdef/relay/math/Algebra.module"
UNIVALG_MODULE = ROOT / "langdef/relay/math/UnivAlg.module"
LIB_FILE = ROOT / "lib/relay_math_algebra.metta"
EXAMPLES_DIR = ROOT / "examples/relay/math"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def run_example_file(binary: Path, path: Path) -> list[str]:
    res = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", str(path)],
        cwd=ROOT, capture_output=True, text=True, timeout=60,
    )
    check(res.returncode == 0 and not res.stderr, f"{path.name}: {res.returncode}: {res.stderr}")
    return res.stdout.splitlines()


def run_relay(binary: Path, source: str, *, label: str) -> list[str]:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / f"{label}.metta"
        prog.write_text(source)
        lines = run_example_file(binary, prog)
        check(not any("ModuleParseFailed" in s for s in lines), f"{label}: module parse failed: {lines}")
        return lines


def verify_carrier_calls(binary: Path) -> None:
    lines = run_relay(binary, """
!(import! &self algebra)
!(bind! &carrier (quote (Carrier Counter local (("Zero" 0)))))
!(algebra:apply &carrier "Zero" ())
!(== (algebra:apply &carrier "Next" (2))
     (quote (algebra:apply (Carrier Counter local (("Zero" 0))) "Next" (2))))
!(== (algebra:eval &carrier () (quote (App "Next" ((App "Zero" ())))))
     (quote (algebra:apply (Carrier Counter local (("Zero" 0))) "Next" (0))))
!(algebra:check-carrier-ops (quote ((Op "Next" ("N") "N"))) (quote (("Zero" 0))))
!(algebra:check-carrier-ops (quote ((Op "Zero" () "N"))) (quote (("Zero" 0))))
""", label="carrier_calls")
    check(lines == [
        "[0]",
        "[True]", "[True]",
        '[(ModelError (MissingCarrierOp "Next"))]',
        "[Ok]",
    ], f"carrier call and model validation: {lines}")


def verify_held_projections(binary: Path) -> None:
    # A conditional law cannot enter the unguarded proof service. An
    # abstraction field cannot be treated as an ordinary carrier sort.
    module = """Module Probe {
  Theory Base() { Empty Exports { Elem; } }
  Theory Guarded() { Base()
    Terms { A . Elem ::= "a"; }
    Equations { "When" . x:Elem | x ~> "A"() |- x = "A"(); }
  }
  Theory Binder() {
    Base()
    Terms { BindValue . Elem ::= "(" (Bind x Elem) "." (x) Elem ")"; }
  }
  Theory Regular() { Base()
    Terms { A . Elem ::= "a"; }
    Equations { "Id" . x:Elem |- x = x; }
  }
}
"""
    lines = run_relay(binary, f'''
!(import! &self algebra)
!(bind! &sample (algebra:parse-module "Probe" {json.dumps(module)}))
!(bind! &wait (algebra:theory &sample "Guarded"))
!(let $s &sample
  (map-atom ("Guarded" "Binder") $name
    (Result (== (algebra:theory $s $name) (quote (algebra:theory $s $name)))
            (== (algebra:instance-theory $s $name) (quote (algebra:instance-theory $s $name))))))
!(car-atom (algebra:theory &sample "Regular"))
!(car-atom (algebra:theory &sample "Missing"))
!(let $t &wait (== (algebra:prove $t "Try" () (App "A" ()) (App "A" ()) (Refl (App "A" ()))) (quote (algebra:prove $t "Try" () (App "A" ()) (App "A" ()) (Refl (App "A" ()))))))
!(let $t &wait (== (algebra:check-finite-model $t (Carrier test local (("A" 0))) (0)) (quote (algebra:check-finite-model $t (Carrier test local (("A" 0))) (0)))))
!(let $t &wait (== (algebra:check-map $t $t (MapSpec try () () ())) (quote (algebra:check-map $t $t (MapSpec try () () ())))))
!(== (algebra:extract-term (PApp "X" (LCons (BVar 0) LNil)))
     (quote (algebra:extract-term (PApp "X" (LCons (BVar 0) LNil)))))
!(== (algebra:extract-binding (TypeBinding "f" (TArrow (TBase "S") (TBase "T"))))
     (quote (algebra:extract-binding (TypeBinding "f" (TArrow (TBase "S") (TBase "T"))))))
!(== (algebra:extract-eqs (LCons (Equation "guard" LNil (LCons test LNil) (FVar "x") (FVar "x")) LNil))
     (quote (algebra:extract-eqs (LCons (Equation "guard" LNil (LCons test LNil) (FVar "x") (FVar "x")) LNil))))
!(let $t &wait (== (algebra:check-laws $t (Carrier test local (("A" 0))) () Elem ()) (quote (algebra:check-laws $t (Carrier test local (("A" 0))) () Elem ()))))
!(let $t &wait (== (algebra:check-subst $t () () ()) (quote (algebra:check-subst $t () () ()))))
!(algebra:finish-theory "Bad" LNil (LCons Broken LNil) LNil)
!(algebra:finish-theory "Bad" (LCons Broken LNil) LNil LNil)
''', label="held_projections")
    check(lines == [
        "[((Result True True) (Result True True))]", "[Theory]", "[TheoryRefused]",
        *(["[True]"] * 8), '[(TheoryRefused "Bad" (BadRule Broken))]',
        '[(TheoryRefused "Bad" (BadType Broken))]',
    ], f"simple algebra projections: {lines}")


def verify_gslt_modules_and_mutations(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()

    # 1a. Parse and assemble every theory in Algebra.module from disk.
    lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(bind! &mod (algebra:parse-module "Algebra" {json.dumps(alg_text)}))
!(bind! &names (quote ("StdEmptySet" "StdMonoid" "StdOppositeMonoid" "StdDerivedMonoid"
                       "StdCollapsingMonoid" "StdMonoidWithUnit" "StdCommutativeMonoid"
                       "StdCommutativeMonoidWithUnit" "StdGroup" "StdOppositeGroup"
                       "StdAbelianGroup")))
!(map-atom &names $n
   (let $t (algebra:theory &mod $n)
     (Info $n (car-atom $t)
           (size-atom (algebra:theory-sorts $t))
           (size-atom (algebra:theory-ops $t))
           (size-atom (algebra:theory-eqs $t)))))
!(let $bad (algebra:theory &mod "BadSharedRing") (Bad (car-atom $bad) (index-atom (index-atom $bad 2) 1)))
!(let $missing (algebra:theory &mod "NoSuchTheory") (Missing (car-atom $missing)))
!(let $synbad (algebra:parse-module "Broken" "Module Broken {{ invalid syntax") (SynBad (car-atom $synbad)))
""",
        label="gslt_parse",
    )
    expected_counts = [
        '(Info "StdEmptySet" Theory 1 0 0)',
        '(Info "StdMonoid" Theory 1 2 3)',
        '(Info "StdOppositeMonoid" Theory 1 2 3)',
        '(Info "StdDerivedMonoid" Theory 1 2 4)',
        '(Info "StdCollapsingMonoid" Theory 1 2 4)',
        '(Info "StdMonoidWithUnit" Theory 1 3 5)',
        '(Info "StdCommutativeMonoid" Theory 1 2 4)',
        '(Info "StdCommutativeMonoidWithUnit" Theory 1 3 6)',
        '(Info "StdGroup" Theory 1 3 5)',
        '(Info "StdOppositeGroup" Theory 1 3 5)',
        '(Info "StdAbelianGroup" Theory 1 3 6)',
    ]
    for item in expected_counts:
        check(item in lines[0], f"missing expected assembled theory {item} in {lines[0]}")
    check(lines[1] == "[(Bad TheoryRefused declaration-conflict)]", f"BadSharedRing mismatch: {lines[1]}")
    check(lines[2] == "[(Missing TheoryRefused)]", f"missing theory should be refused: {lines[2]}")
    check(lines[3] == "[(SynBad ModuleRejected)]", f"broken module syntax should be rejected: {lines[3]}")

    # 1b. Verify UnivAlg.module (module_v1 grammar) assembles FreeRing and refuses BadSharedRing.
    petta_res = subprocess.run(
        [
            str(binary),
            "--lang",
            "petta",
            "-e",
            '!(import! &self "lib/tcalc_gslt_read.metta")\n'
            '!(let $r (gslt:read-module "langdef/relay/math/UnivAlg.module") (FreeRing (car-atom $r)))\n'
            '!(let $r (gslt:read-module-theory "langdef/relay/math/UnivAlg.module" "BadSharedRing") (BadShared (car-atom $r)))\n',
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    check(petta_res.returncode == 0, f"UnivAlg.module petta read failed: {petta_res.stderr}")
    check("(FreeRing gslt:language)" in petta_res.stdout, f"UnivAlg FreeRing failed: {petta_res.stdout}")
    check("(BadShared gslt:invalid)" in petta_res.stdout, f"UnivAlg BadSharedRing not refused: {petta_res.stdout}")

    # 1c. Adversarial source-mutation tests: prove the interpreter reads the .module, not a hardcoded inventory.
    assoc_line = '"Assoc" . x:Elem, y:Elem, z:Elem |- "Mult"("Mult"(x, y), z) = "Mult"(x, "Mult"(y, z));'
    check(assoc_line in alg_text, "expected Assoc line in Algebra.module")
    no_assoc_text = alg_text.replace(assoc_line, "")
    false_law_text = alg_text.replace(
        assoc_line,
        assoc_line + '\n      "ExtraComm" . x:Elem, y:Elem |- "Mult"(x, y) = "Mult"(y, x);',
    )
    mut_lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(bind! &m-no-assoc (algebra:theory (algebra:parse-module "MutA" {json.dumps(no_assoc_text)}) "StdMonoid"))
!(bind! &m-extra-comm (algebra:theory (algebra:parse-module "MutB" {json.dumps(false_law_text)}) "StdMonoid"))
!(let $p (algebra:prove &m-no-assoc "needs-assoc"
           (quote (("x" "Elem") ("y" "Elem") ("z" "Elem")))
           (quote (App "Mult" ((App "Mult" ((Var "x") (Var "y"))) (Var "z"))))
           (quote (App "Mult" ((Var "x") (App "Mult" ((Var "y") (Var "z"))))))
           (quote (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z"))))))
   (MutA (size-atom (algebra:theory-eqs &m-no-assoc)) $p))
!(new $wsp
   (let* (($_ (add-atom $wsp (quote (= (app nil $ys) $ys))))
          ($_ (add-atom $wsp (quote (= (app (cons $x $xs) $ys) (cons $x (app $xs $ys))))))
          ($c (Carrier "MutWords" $wsp (quote (("One" nil) ("Mult" app))))))
     (MutB (size-atom (algebra:theory-eqs &m-extra-comm))
           (algebra:refute-model &m-extra-comm $c (quote (nil (cons a nil) (cons b nil)))))))
""",
        label="gslt_mutations",
    )
    check(
        mut_lines[0] == '[(MutA 2 (ProofError (UnknownAxiom "Assoc")))]',
        f"Mutation A (deleted Assoc) failed: {mut_lines[0]}",
    )
    check(
        '(MutB 4 (Refuted "StdMonoid" "MutWords" "ExtraComm"' in mut_lines[1],
        f"Mutation B (injected ExtraComm) failed: {mut_lines[1]}",
    )


def verify_proofs_maps_and_forgeries(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()
    lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(bind! &mod (algebra:parse-module "Algebra" {json.dumps(alg_text)}))
!(bind! &M (algebra:theory &mod "StdMonoid"))
!(bind! &OM (algebra:theory &mod "StdOppositeMonoid"))
!(bind! &DM (algebra:theory &mod "StdDerivedMonoid"))
!(bind! &COL (algebra:theory &mod "StdCollapsingMonoid"))
!(bind! &CM (algebra:theory &mod "StdCommutativeMonoid"))
!(bind! &MWU (algebra:theory &mod "StdMonoidWithUnit"))
!(bind! &CMWU (algebra:theory &mod "StdCommutativeMonoidWithUnit"))
!(bind! &G (algebra:theory &mod "StdGroup"))
!(bind! &OG (algebra:theory &mod "StdOppositeGroup"))
!(bind! &AG (algebra:theory &mod "StdAbelianGroup"))

; Positive theorems
!(bind! &reassoc4
   (algebra:prove &M "reassoc-4"
     (quote (("w" "Elem") ("x" "Elem") ("y" "Elem") ("z" "Elem")))
     (quote (App "Mult" ((App "Mult" ((App "Mult" ((Var "w") (Var "x"))) (Var "y"))) (Var "z"))))
     (quote (App "Mult" ((Var "w") (App "Mult" ((Var "x") (App "Mult" ((Var "y") (Var "z"))))))))
     (quote (Trans
       (Axiom "Assoc" (("x" (App "Mult" ((Var "w") (Var "x")))) ("y" (Var "y")) ("z" (Var "z"))))
       (Axiom "Assoc" (("x" (Var "w")) ("y" (Var "x")) ("z" (App "Mult" ((Var "y") (Var "z"))))))))))

!(bind! &dm-ax
   (algebra:prove &DM "dm-unit-sandwich"
     (quote (("x" "Elem")))
     (quote (App "Mult" ((App "Mult" ((App "One" ()) (Var "x"))) (App "One" ()))))
     (quote (Var "x"))
     (quote (Axiom "UnitSandwich" (("x" (Var "x")))))))

!(bind! &inv-one
   (algebra:prove &G "inv-one" (quote ())
     (quote (App "Inv" ((App "One" ())))) (quote (App "One" ()))
     (quote (Trans (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "One" ())))))))
                   (Axiom "LeftInv" (("x" (App "One" ()))))))))

!(bind! &inv-inv
   (algebra:prove &G "inv-inv" (quote (("x" "Elem")))
     (quote (App "Inv" ((App "Inv" ((Var "x")))))) (quote (Var "x"))
     (algebra:chain (quote (
       (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "Inv" ((Var "x")))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Inv" ((Var "x"))))))
                     (Sym (Axiom "LeftInv" (("x" (Var "x")))))))
       (Sym (Axiom "Assoc" (("x" (App "Inv" ((App "Inv" ((Var "x"))))))
                            ("y" (App "Inv" ((Var "x")))) ("z" (Var "x")))))
       (Cong "Mult" ((Axiom "LeftInv" (("x" (App "Inv" ((Var "x")))))) (Refl (Var "x"))))
       (Axiom "LeftUnit" (("x" (Var "x")))))))))

!(bind! &inv-mul
   (algebra:prove &G "inv-mul" (quote (("x" "Elem") ("y" "Elem")))
     (quote (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
     (quote (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x"))))))
     (algebra:chain (quote (
       (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "Mult" ((Var "x") (Var "y")))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Sym (Axiom "RightInv" (("x" (Var "x")))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Sym (Axiom "RightUnit" (("x" (Var "x")))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Cong "Mult" ((Refl (Var "x")) (Sym (Axiom "RightInv" (("x" (Var "y")))))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Sym (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (App "Inv" ((Var "y")))))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Axiom "Assoc" (("x" (App "Mult" ((Var "x") (Var "y"))))
                                     ("y" (App "Inv" ((Var "y")))) ("z" (App "Inv" ((Var "x"))))))))
       (Sym (Axiom "Assoc" (("x" (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                            ("y" (App "Mult" ((Var "x") (Var "y"))))
                            ("z" (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x")))))))))
       (Cong "Mult" ((Axiom "LeftInv" (("x" (App "Mult" ((Var "x") (Var "y"))))))
                     (Refl (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x"))))))))
       (Axiom "LeftUnit" (("x" (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x")))))))))))))

; Checked maps across the full tower
!(bind! &map-dm-m
   (algebra:check-map &DM &M
     (algebra:rename-map "dm->m" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "UnitSandwich"
           (Trans (Axiom "RightUnit" (("x" (App "Mult" ((App "One" ()) (Var "x"))))))
                  (Axiom "LeftUnit" (("x" (Var "x")))))))))))

!(bind! &map-m-om
   (algebra:check-map &M &OM
     (algebra:rename-map "m->opp" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "OppMult" ("x" "y") ("y" "x"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x"))))))))))

!(bind! &map-m-g
   (algebra:check-map &M &G
     (algebra:rename-map "m->g" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x"))))))))))

!(bind! &map-g-og
   (algebra:check-map &G &OG
     (algebra:rename-map "g->og" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "OppMult" ("x" "y") ("y" "x")) ("Inv" "Inv" ("x"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "LeftInv" (Axiom "LeftInv" (("x" (Var "x")))))
         (Obligation "RightInv" (Axiom "RightInv" (("x" (Var "x"))))))))))

!(bind! &map-g-ag
   (algebra:check-map &G &AG
     (algebra:rename-map "g->ag" (quote (("Elem" "Elem")))
       (quote (("One" "Zero" ()) ("Mult" "Plus" ("x" "y")) ("Inv" "Neg" ("x"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "LeftInv" (Axiom "LeftInv" (("x" (Var "x")))))
         (Obligation "RightInv" (Axiom "RightInv" (("x" (Var "x"))))))))))

!(bind! &map-m-ag (algebra:compose-maps "m->ag" &map-m-g &map-g-ag))
!(bind! &tr-dm-m (algebra:transport &map-dm-m &dm-ax))
!(bind! &tr-reassoc-om (algebra:transport &map-m-om &reassoc4))
!(bind! &tr-reassoc-ag (algebra:transport &map-m-ag &reassoc4))
!(bind! &tr-invmul-og (algebra:transport &map-g-og &inv-mul))
!(bind! &tr-invmul-ag (algebra:transport &map-g-ag &inv-mul))

!(Positives
   (Reassoc (car-atom &reassoc4) (algebra:theorem-nodes &reassoc4))
   (TrDM (car-atom &tr-dm-m) (algebra:transport-cost &tr-dm-m))
   (TrReassocOM (car-atom &tr-reassoc-om) (algebra:theorem-lhs &tr-reassoc-om))
   (TrReassocAG (car-atom &tr-reassoc-ag) (algebra:theorem-lhs &tr-reassoc-ag))
   (TrInvMulOG (car-atom &tr-invmul-og) (algebra:theorem-lhs &tr-invmul-og) (algebra:theorem-rhs &tr-invmul-og))
   (TrInvMulAG (car-atom &tr-invmul-ag) (algebra:transport-cost &tr-invmul-ag))
   (CompMAG (car-atom &map-m-ag) (algebra:map-stats &map-m-ag)))

; 10 Birkhoff proof forgery controls
!(ProofNegatives
   (N1 (car-atom (algebra:prove &M "bad-ax" (quote (("x" "Elem"))) (quote (Var "x")) (quote (Var "x"))
                   (quote (Axiom "FakeLaw" (("x" (Var "x"))))))))
   (N2 (car-atom (algebra:prove &M "bad-trans" (quote (("x" "Elem")))
                   (quote (App "Mult" ((App "One" ()) (Var "x")))) (quote (Var "x"))
                   (quote (Trans (Refl (App "Mult" ((App "One" ()) (Var "x")))) (Refl (Var "x")))))))
   (N3 (car-atom (algebra:prove &M "unbound" (quote (("x" "Elem"))) (quote (Var "ghost")) (quote (Var "ghost"))
                   (quote (Refl (Var "ghost"))))))
   (N4 (car-atom (algebra:prove &M "bad-op" (quote (("x" "Elem")))
                   (quote (App "Bogus" ((Var "x")))) (quote (App "Bogus" ((Var "x"))))
                   (quote (Refl (App "Bogus" ((Var "x"))))))))
   (N5 (car-atom (algebra:prove &M "bad-arity" (quote (("x" "Elem")))
                   (quote (App "Mult" ((Var "x")))) (quote (App "Mult" ((Var "x"))))
                   (quote (Cong "Mult" ((Refl (Var "x"))))))))
   (N6 (car-atom (algebra:prove &M "miss-subst" (quote (("x" "Elem")))
                   (quote (App "Mult" ((App "One" ()) (Var "x")))) (quote (Var "x"))
                   (quote (Axiom "LeftUnit" ())))))
   (N7 (car-atom (algebra:prove &M "dup-ctx" (quote (("x" "Elem") ("x" "Elem")))
                   (quote (Var "x")) (quote (Var "x")) (quote (Refl (Var "x"))))))
   (N8 (car-atom (algebra:prove &M "goal-mismatch" (quote (("x" "Elem") ("y" "Elem")))
                   (quote (App "Mult" ((Var "x") (Var "y")))) (quote (App "Mult" ((Var "y") (Var "x"))))
                   (quote (Axiom "LeftUnit" (("x" (Var "x"))))))))
   (N9 (car-atom (algebra:prove &G "comm-in-group" (quote (("x" "Elem") ("y" "Elem")))
                   (quote (App "Mult" ((Var "x") (Var "y")))) (quote (App "Mult" ((Var "y") (Var "x"))))
                   (quote (Axiom "Comm" (("x" (Var "x")) ("y" (Var "y"))))))))
   (N10 (car-atom (algebra:prove &M "inv-in-monoid" (quote (("x" "Elem")))
                    (quote (App "Inv" ((Var "x")))) (quote (App "Inv" ((Var "x"))))
                    (quote (Refl (App "Inv" ((Var "x")))))))))

; 9 Theory-map and smuggling forgery controls
!(bind! &forged-map
   (CheckedMap "forged" &CM &M (quote (("Elem" "Elem")))
     (quote ((OpImage "Zero" () (App "One" ()))
             (OpImage "Plus" ("x" "y") (App "Mult" ((Var "x") (Var "y"))))))
     (quote ()) (MapStats 2 4 0)))
!(bind! &forged-thm
   (Theorem "forged-comm" &M (quote (("x" "Elem") ("y" "Elem")))
     (quote (App "Mult" ((Var "x") (Var "y"))))
     (quote (App "Mult" ((Var "y") (Var "x"))))
     (quote (Refl (Var "x"))) 1))
!(bind! &cm-refl
   (algebra:prove &CM "cm-refl" (quote (("x" "Elem"))) (quote (Var "x")) (quote (Var "x")) (quote (Refl (Var "x")))))
!(new $dummy-sp
   (let* (($_ (add-atom $dummy-sp (quote (= (d-mul $a $b) $a))))
          ($dc (Carrier "Dummy" $dummy-sp (quote (("One" a) ("Mult" d-mul))))))
     (MapNegatives
       (M1 (car-atom (algebra:check-map &CM &M
                       (algebra:rename-map "cm->m-miss" (quote (("Elem" "Elem")))
                         (quote (("Zero" "One" ()) ("Plus" "Mult" ("x" "y"))))
                         (quote ((Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
                                 (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
                                 (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))))))))
       (M2 (car-atom (algebra:check-map &COL &M
                       (algebra:rename-map "col->m-bad" (quote (("Elem" "Elem")))
                         (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y"))))
                         (quote ((Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
                                 (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
                                 (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
                                 (Obligation "Collapse" (Refl (Var "x")))))))))
       (M3 (car-atom (algebra:check-map &M &G
                       (MapSpec "miss-op" (quote (("Elem" "Elem")))
                         (quote ((OpImage "One" () (App "One" ())))) (quote ())))))
       (M4 (car-atom (algebra:check-map &M &G
                       (MapSpec "bad-arity" (quote (("Elem" "Elem")))
                         (quote ((OpImage "One" () (App "One" ()))
                                 (OpImage "Mult" ("x") (Var "x")))) (quote ())))))
       (M5 (car-atom (algebra:check-map &M &G
                       (MapSpec "bad-sort" (quote (("Elem" "GhostSort"))) (quote ()) (quote ())))))
       (M6 (car-atom (algebra:transport &forged-map &cm-refl)))
       (M7 (car-atom (algebra:compose-maps "forged-comp" &forged-map &map-m-g)))
       (M8 (car-atom (algebra:eval-through &forged-map $dc (quote (("x" a))) (quote (Var "x")))))
       (M9 (car-atom (algebra:transport &map-m-g &forged-thm)))
       (M10 (car-atom (algebra:verify-theorem-on-carrier &forged-thm $dc (quote (a)))))
       (M11 (car-atom (algebra:transport &map-m-g &inv-one)))
       (M12 (car-atom (algebra:compose-maps "bad-bdry" &map-dm-m &map-g-ag))))))
""",
        label="proofs_maps_forgeries",
    )

    pos = lines[0]
    check("(Reassoc Theorem 3)" in pos, f"reassoc-4 unexpected: {pos}")
    check("(TrDM TransportedTheorem (TransportCost 1 3))" in pos, f"DM->M cost mismatch: {pos}")
    check(
        '(TrReassocOM TransportedTheorem (App "OppMult" ((Var "z") (App "OppMult" ((Var "y") (App "OppMult" ((Var "x") (Var "w"))))))))' in pos,
        f"OppositeMonoid reassoc4 flip mismatch: {pos}",
    )
    check(
        '(TrReassocAG TransportedTheorem (App "Plus" ((App "Plus" ((App "Plus" ((Var "w") (Var "x"))) (Var "y"))) (Var "z"))))' in pos,
        f"Composed M->AG reassoc4 mismatch: {pos}",
    )
    check(
        '(TrInvMulOG TransportedTheorem (App "Inv" ((App "OppMult" ((Var "y") (Var "x"))))) (App "OppMult" ((App "Inv" ((Var "x"))) (App "Inv" ((Var "y"))))))' in pos,
        f"OppositeGroup inv-mul flip mismatch: {pos}",
    )
    check("(TrInvMulAG TransportedTheorem (TransportCost 43 43))" in pos, f"Group->AG inv-mul mismatch: {pos}")
    check("(CompMAG CheckedMap (MapStats 2 3 3))" in pos, f"Composed M->AG stats mismatch: {pos}")

    pneg = lines[1]
    for i in range(1, 11):
        check(f"(N{i} ProofError)" in pneg, f"Proof forgery N{i} was not rejected: {pneg}")

    mneg = lines[2]
    expected_mneg = {
        "M1": "MapError",
        "M2": "MapError",
        "M3": "MapError",
        "M4": "MapError",
        "M5": "MapError",
        "M6": "TransportError",
        "M7": "MapError",
        "M8": "EvalError",
        "M9": "TransportError",
        "M10": "CarrierTheoremInvalid",
        "M11": "TransportError",
        "M12": "MapError",
    }
    for k, tag in expected_mneg.items():
        check(f"({k} {tag})" in mneg, f"Map/smuggling control {k} expected {tag} in {mneg}")


def verify_carriers_differential(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()

    # Independent Python S3 = C3 |> C2 reference model (as permutations of (0,1,2))
    # r0=id, r1=(0 1 2), r2=(0 2 1); swap=(1 2)
    def py_s3_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        ra, fa = a
        rb, fb = b
        if fa == 0:
            return ((ra + rb) % 3, fb)
        return ((ra - rb) % 3, 1 - fb)

    def py_s3_inv(a: tuple[int, int]) -> tuple[int, int]:
        ra, fa = a
        return ((-ra) % 3, 0) if fa == 0 else (ra, 1)

    s3_elems = [(r, f) for f in (0, 1) for r in (0, 1, 2)]
    rnames = {0: "r0", 1: "r1", 2: "r2"}
    fnames = {0: "keep", 1: "swap"}

    def s3_atom(el: tuple[int, int]) -> str:
        return f"(perm {rnames[el[0]]} {fnames[el[1]]})"

    # Build Relay batch checking all 36 S3 multiplications, 6 inverses, non-abelian order witness,
    # closure failure on non-closed subset, empty-domain failure, Z3 differential, Words differential,
    # and negative kernel-proof witness tests.
    s3_mul_exprs = " ".join(
        f'(algebra:eval $s3 (quote (("x" {s3_atom(a)}) ("y" {s3_atom(b)}))) (quote (App "Mult" ((Var "x") (Var "y")))))'
        for a in s3_elems
        for b in s3_elems
    )
    s3_inv_exprs = " ".join(
        f'(algebra:eval $s3 (quote (("x" {s3_atom(a)}))) (quote (App "Inv" ((Var "x")))))'
        for a in s3_elems
    )

    word_samples = [(), ("a",), ("b",), ("a", "b"), ("b", "a"), ("a", "c", "b")]

    def word_atom(w: tuple[str, ...]) -> str:
        out = "nil"
        for ch in reversed(w):
            out = f"(cons {ch} {out})"
        return out

    word_pairs = [(word_samples[i], word_samples[(i * 2 + 1) % len(word_samples)]) for i in range(len(word_samples))]
    word_evals = " ".join(
        f'(Pair (algebra:eval $words (quote (("x" {word_atom(u)}) ("y" {word_atom(v)}))) (quote (App "Mult" ((Var "x") (Var "y"))))) '
        f'(algebra:eval-through &opp $words (quote (("x" {word_atom(u)}) ("y" {word_atom(v)}))) (quote (App "Mult" ((Var "x") (Var "y"))))))'
        for u, v in word_pairs
    )

    lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(import! &self develop (develop))
!(bind! &mod (algebra:parse-module "Algebra" {json.dumps(alg_text)}))
!(bind! &M (algebra:theory &mod "StdMonoid"))
!(bind! &CM (algebra:theory &mod "StdCommutativeMonoid"))
!(bind! &COL (algebra:theory &mod "StdCollapsingMonoid"))
!(bind! &G (algebra:theory &mod "StdGroup"))
!(bind! &AG (algebra:theory &mod "StdAbelianGroup"))

!(bind! &opp
   (algebra:check-map &M &M
     (algebra:rename-map "opp" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y") ("y" "x"))))
       (quote (
         (Obligation "Assoc" (Sym (Axiom "Assoc" (("x" (Var "z")) ("y" (Var "y")) ("z" (Var "x"))))))
         (Obligation "LeftUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "LeftUnit" (("x" (Var "x"))))))))))

; S3 differential + closure/empty/non-reversed negative controls
!(new $s3-sp
  (let* (($_ (add-atom $s3-sp (quote (= (rot-add r0 $b) $b))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r0) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r1) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r2) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r0) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r1) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r2) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r0) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r1) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r2) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-sub $a $b) (rot-add $a (rot-neg $b))))))
         ($_ (add-atom $s3-sp (quote (= (flip-not keep) swap))))
         ($_ (add-atom $s3-sp (quote (= (flip-not swap) keep))))
         ($_ (add-atom $s3-sp (quote (= (s3-mul (perm $a keep) (perm $b $f)) (perm (rot-add $a $b) $f)))))
         ($_ (add-atom $s3-sp (quote (= (s3-mul (perm $a swap) (perm $b $f)) (perm (rot-sub $a $b) (flip-not $f))))))
         ($_ (add-atom $s3-sp (quote (= (s3-inv (perm $a keep)) (perm (rot-neg $a) keep)))))
         ($_ (add-atom $s3-sp (quote (= (s3-inv (perm $a swap)) (perm $a swap)))))
         ($s3 (Carrier "S3" $s3-sp (quote (("One" (perm r0 keep)) ("Mult" s3-mul) ("Inv" s3-inv)))))
         ($not-closed (algebra:check-finite-model &G $s3 (quote ((perm r0 keep) (perm r1 keep)))))
         ($empty-dom (algebra:check-finite-model &M $s3 (quote ())))
         ($nonrev-l (algebra:eval $s3 (quote (("x" (perm r1 keep)) ("y" (perm r0 swap))))
                      (quote (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))))
         ($nonrev-r (algebra:eval $s3 (quote (("x" (perm r1 keep)) ("y" (perm r0 swap))))
                      (quote (App "Mult" ((App "Inv" ((Var "x"))) (App "Inv" ((Var "y"))))))))
         ($rev-r (algebra:eval $s3 (quote (("x" (perm r1 keep)) ("y" (perm r0 swap))))
                   (quote (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x")))))))))
    (S3Check (LIST {s3_mul_exprs}) (LIST {s3_inv_exprs})
             (car-atom $not-closed) (car-atom $empty-dom)
             (not (== $nonrev-l $nonrev-r)) (== $nonrev-l $rev-r))))

; Words differential + kernel negative witness controls
!(new $w-sp
  (let* (($log (develop $w-sp (quote (
           (given (A : Type))
           (data (List (T : Type)) nil (cons T (List T)))
           (append : List A -> List A -> List A)
           (= (append nil $ys) $ys)
           (= (append (cons $x $xs) $ys) (cons $x (append $xs $ys)))
           (theorem append-left (xs : List A) (== (append nil xs) xs))
           (theorem append-right (xs : List A) (== (append xs nil) xs) (induction xs))
           (theorem append-assoc (xs ys zs : List A)
             (== (append (append xs ys) zs) (append xs (append ys zs))) (induction xs))))))
         ($words (Carrier "Words" $w-sp (quote (("One" nil) ("Mult" append)))))
         ($words-cm (Carrier "WordsCM" $w-sp (quote (("Zero" nil) ("Plus" append)))))
         ($swapped (algebra:check-laws &M $words
                     (quote ((A (Sort 0)))) (quote (List A))
                     (quote (("Assoc" (Ref append-left)) ("LeftUnit" (Ref append-left)) ("RightUnit" (Ref append-right))))))
         ($missing (algebra:check-laws &M $words
                     (quote ((A (Sort 0)))) (quote (List A))
                     (quote (("Assoc" (Ref append-assoc)) ("LeftUnit" (Ref append-left))))))
         ($bad-cm (algebra:check-laws &CM $words-cm
                    (quote ((A (Sort 0)))) (quote (List A))
                    (quote (("Assoc" (Ref append-assoc)) ("LeftUnit" (Ref append-left))
                            ("RightUnit" (Ref append-right)) ("Comm" (Ref append-assoc)))))))
    (WordsCheck (LIST {word_evals}) (car-atom $swapped) (car-atom $missing) (car-atom $bad-cm))))

; EvalError anti-aliasing control (broken theory with unbound var in both sides must not pass!)
!(new $e-sp
  (let* (($c (Carrier "Tiny" $e-sp (quote (("One" z)))))
         ($bad-T (Theory "Broken" (quote ("Elem")) (quote ((Op "One" () "Elem")))
                   (quote ((Eq "Unbound" () (Var "ghost") (Var "ghost"))))))
         ($chk (algebra:check-finite-model $bad-T $c (quote (z)))))
    (EvalAliasCheck (car-atom $chk))))
""",
        label="carriers_diff",
    )

    expected_s3_muls = " ".join(s3_atom(py_s3_mul(a, b)) for a in s3_elems for b in s3_elems)
    expected_s3_invs = " ".join(s3_atom(py_s3_inv(a)) for a in s3_elems)
    expected_s3_line = (
        f"[(S3Check (LIST {expected_s3_muls}) (LIST {expected_s3_invs}) "
        f"ModelNotClosed ModelNotClosed True True)]"
    )
    check(lines[0] == expected_s3_line, f"S3 differential mismatch:\ngot:  {lines[0]}\nwant: {expected_s3_line}")

    expected_words = " ".join(
        f"(Pair {word_atom(u + v)} {word_atom(v + u)})" for u, v in word_pairs
    )
    expected_words_line = (
        f"[(WordsCheck (LIST {expected_words}) ModelProofRejected ModelProofMissing ModelProofRejected)]"
    )
    check(
        lines[1] == expected_words_line,
        f"Words differential/kernel-negative mismatch:\ngot:  {lines[1]}\nwant: {expected_words_line}",
    )
    check(
        lines[2] == "[(EvalAliasCheck ModelError)]",
        f"EvalError anti-aliasing check failed: {lines[2]}",
    )


def verify_examples(binary: Path) -> None:
    mw_lines = run_example_file(binary, EXAMPLES_DIR / "monoid_words.metta")
    check(len(mw_lines) == 2, f"monoid_words.metta expected 2 result lines, got {len(mw_lines)}: {mw_lines}")
    check(
        '(WordsResult CheckedLaws (ModelStats 3 3) (cons a (cons b nil)) (cons b (cons a nil)) True (TransportCost 1 3)'
        in mw_lines[0],
        f"monoid_words WordsResult mismatch: {mw_lines[0]}",
    )
    check(
        '(Refuted "StdCommutativeMonoid" "WordsAdd" "Comm"' in mw_lines[0]
        and '(Refuted "StdCollapsingMonoid" "Words" "Collapse"' in mw_lines[0],
        f"monoid_words missing refutations: {mw_lines[0]}",
    )
    check(
        '(NatResult CheckedLaws (ModelStats 4 4) (succ (succ (succ (succ (succ zero))))) (TransportCost 1 3) (CarrierTested "unit-sandwich" "NatAdd" 3))'
        in mw_lines[1],
        f"monoid_words NatResult mismatch: {mw_lines[1]}",
    )

    at_lines = run_example_file(binary, EXAMPLES_DIR / "algebra_tower.metta")
    check(len(at_lines) == 3, f"algebra_tower.metta expected 3 result lines, got {len(at_lines)}: {at_lines}")
    check(
        at_lines[0]
        == '[(TowerTransport TheoryRefused (App "AltZero" ()) (App "Zero" ()) (TransportCost 16 16) (TransportCost 43 43) Theorem 45)]',
        f"algebra_tower TowerTransport mismatch: {at_lines[0]}",
    )
    check(
        '(S3Result CheckedFiniteModel (ModelStats 5 283) (CarrierTested "inv-mul" "S3" 36) (ModelRefuted "StdAbelianGroup" "S3Add" "Comm"'
        in at_lines[1],
        f"algebra_tower S3Result mismatch: {at_lines[1]}",
    )
    check(
        at_lines[2]
        == '[(Z3Result CheckedFiniteModel (ModelStats 6 61) CheckedLaws (ModelStats 6 6) (CarrierTested "inv-mul" "Z3" 9) (CarrierTested "neg-add-comm" "Z3" 9))]',
        f"algebra_tower Z3Result mismatch: {at_lines[2]}",
    )


def verify_operation_boundary(binary: Path) -> None:
    words = (EXAMPLES_DIR / "monoid_words.metta").read_text().split("; 5.")[0]
    typed = words.replace("(turn : List A -> List A)", """
           (wrong : List A -> List A -> List A)
           (= (wrong nil $ys) nil)
           (= (wrong (cons $x $xs) $ys) nil)
           (turn : List A -> List A)""")
    for op, verdict in [("wrong", "ModelProofRejected"), ("not-append", "ModelProofOpen")]:
        changed = typed.replace('("Mult" append)', f'("Mult" {op})', 1)
        result = run_relay(binary, changed, label=op)
        check(len(result) == 1 and result[0].startswith(f"[(WordsResult {verdict} ")
              and "CarrierCounterexample" in result[0], f"{op}: {result}")
    empty = words.replace("(quote (nil (cons a nil) (cons a (cons b nil))))", "(quote ())")
    out = run_relay(binary, empty, label="no_samples")
    check(len(out) == 1 and '(NoAssignments "unit-sandwich" "Words")' in out[0], str(out))

    multi = """
!(import! &self algebra)
!(new $s (let* (($_ (add-atom $s (quote (= (step $x) x))))
                ($_ (add-atom $s (quote (= (step $x) y))))
                ($t (quote (Theory "test" ("X") ((Op "f" ("X") "X")) ())))
                ($c (Carrier "C" $s (quote (("f" step))))))
             (car-atom (algebra:check-finite-model $t $c (quote (x))))))
"""
    for mode, program in [
        ("other", multi), ("twice", multi.replace("(step $x) y", "(step $x) x")),
        ("none", multi.replace("(step $x) y", "(step $x) (fail)").replace("(step $x) x", "(step $x) (fail)")),
    ]:
        out = run_relay(binary, program, label=mode)
        check(out == ["[ModelClosureError]"], f"{mode}: {out}")
    frozen = """
!(import! &self algebra)
!(new $s (let* (($_ (add-atom $s (quote (= (step $x) $x))))
                ($t (quote (Theory "test" ("X") ((Op "f" ("X") "X")) ())))
                ($c (Carrier "C" $s (quote (("f" step)))))
                ((CheckedFiniteModel $theory $stored $stats) (algebra:check-finite-model $t $c (quote (x y))))
                ($_ (remove-atom $s (quote (= (step $x) $x))))
                ($_ (add-atom $s (quote (= (step $x) y)))))
          (Pair (algebra:apply $stored "f" (quote (x))) (algebra:apply $c "f" (quote (x))))))
"""
    out = run_relay(binary, frozen, label="frozen")
    check(out == ["[(Pair x y)]"], f"edit changed table: {out}")


def verify_instance_scopes(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()
    lines = run_relay(binary, f"""
!(import! &self algebra)
!(bind! &mod (algebra:parse-module "Algebra" {json.dumps(alg_text)}))
!(let $t (algebra:theory &mod "FreeRing") (Global (car-atom $t) (index-atom (index-atom $t 2) 1)))
!(let $t (algebra:instance-theory &mod "BadSharedRing") (Shared (car-atom $t) (index-atom (index-atom $t 2) 1)))
!(map-atom (quote ("StdRig" "FreeRing" "StdAbelianGroup")) $n
   (let (Theory $name $sorts $ops $eqs) (algebra:instance-theory &mod $n)
     (Local $name (size-atom $sorts) (size-atom $ops) (size-atom $eqs)
       (algebra:distinct? (map-atom $eqs $e (index-atom $e 1))))))
""", label="instances")
    check(lines == [
        "[(Global TheoryRefused declaration-conflict)]",
        "[(Shared TheoryRefused declaration-conflict)]",
        '[((Local "StdRig" 1 4 11 True) (Local "FreeRing" 1 5 13 True) '
        '(Local "StdAbelianGroup" 1 3 6 True))]',
    ], f"law identity mismatch: {lines}")


def verify_residues(binary: Path) -> None:
    experiment = EXAMPLES_DIR / "residues.json"
    program = EXAMPLES_DIR / "residues.metta"
    proc = subprocess.run(
        [binary, "--quiet", "--lang", "relay", "--relay-text", "laws", ALGEBRA_MODULE,
         "--relay-text", "experiment", experiment, program],
        cwd=ROOT, text=True, capture_output=True, timeout=30,
    )
    check(not proc.returncode and not proc.stderr and proc.stdout.splitlines() == [
        "[(RingTable 3 (ModelStats 13 164))]",
        '[(Failed "8:LeftUnit@module:8:FreeRing:3:7:Algebra" (("x" 0)) 1 0)]',
    ], f"residue table or wrong multiplicative unit: {proc}")


def verify_triangle(binary: Path) -> None:
    proc = subprocess.run(
        [binary, "--quiet", "--lang", "relay", "--relay-text", "laws", ALGEBRA_MODULE,
         EXAMPLES_DIR / "inverse_product.metta"],
        cwd=ROOT, text=True, capture_output=True, timeout=90,
    )
    # At vertex 0, rotating by 1 after reflecting gives 1; the inverse
    # acts the same way. Reflecting first and rotating by -1 gives 2.
    result = re.fullmatch(r"\[\(Triangle ([1-9][0-9]*) \(ModelStats 5 283\) "
                          r"\(Undo \(Move -1 1\)\) \(Reverse \(Move -1 1\)\) "
                          r"\(Forward \(Move -1 2\)\)\)\]", proc.stdout.strip())
    check(not proc.returncode and not proc.stderr and result, f"triangle mismatch: {proc}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--json", action="store_true", help="run the JSON-backed residue example")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    verify_carrier_calls(binary)
    verify_held_projections(binary)
    verify_gslt_modules_and_mutations(binary)
    verify_proofs_maps_and_forgeries(binary)
    verify_carriers_differential(binary)
    verify_examples(binary)
    verify_operation_boundary(binary)
    verify_instance_scopes(binary)
    verify_triangle(binary)
    if args.json:
        verify_residues(binary)
    elapsed = time.monotonic() - t0

    mw_loc = len((EXAMPLES_DIR / "monoid_words.metta").read_text().splitlines())
    at_loc = len((EXAMPLES_DIR / "algebra_tower.metta").read_text().splitlines())
    alg_loc = len(ALGEBRA_MODULE.read_text().splitlines())
    lib_loc = len(LIB_FILE.read_text().splitlines())
    print(
        f"PASS: math_algebra ({PASSED} checks in {elapsed:.2f}s; "
        f"Algebra.module={alg_loc}L, relay_math_algebra={lib_loc}L, "
        f"monoid_words={mw_loc}L, algebra_tower={at_loc}L)"
    )


if __name__ == "__main__":
    main()
