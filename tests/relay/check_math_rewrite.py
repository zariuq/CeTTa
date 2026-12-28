#!/usr/bin/env python3
"""Independent verification suite for GSLT-driven equational rewriting in Relay.

Uses the registered algebra and rewrite modules directly (no temporary module
registry) and passes langdef/relay/math/Algebra.module via --relay-text.

Covers:
  1. Rule derivation and proof reconstruction over assembled GSLT theories from
     langdef/relay/math/Algebra.module (zero hardcoded law/op names or traces),
     including a source-mutation control proving live GSLT dependence.
  2. Associativity and unit normalization for noncommuting words (including
     deep 140-step chains) cross-checked against an independent Python word
     normalizer and algebra:check-proof.
  3. Substantial group & monoid identities (unit-unique, inv-one, inv-inv,
     inv-mul, inv-triple, mul-cancel) with explicit algebra:check-proof
     re-verification.
  4. Renamed, reversed, and [1, 0]-permuted theories (OppositeMonoid,
     OppositeGroup, WeirdGroup, AbelianGroup alpha-renaming invariance,
     LPO-compatible cycle-free LP, rule x comm HU).
  5. Calculational authoring (rewrite:calc) and automatic map obligation
     synthesis (rewrite:check-map), with positive and adversarial controls.
  6. Noncommutative, absurd, forgery (forged System, cyclic recipe, DAG bomb),
     malformed-input (non-sequence args, ops literally named Var/App,
     multi-sorted theories), and exact insufficient-fuel controls.
  7. Standalone replay of examples/relay/math/rewrite.metta via --relay-text.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALGEBRA_MODULE = ROOT / "langdef/relay/math/Algebra.module"
LIB_FILE = ROOT / "lib/relay_math_rewrite.metta"
EXAMPLE_FILE = ROOT / "examples/relay/math/rewrite.metta"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def run_relay(
    binary: Path,
    source: str,
    *,
    label: str,
    relay_texts: list[tuple[str, Path]] | None = None,
    timeout: int = 30,
) -> list[str]:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td) / f"{label}.metta"
        prog.write_text(source)
        cmd = [str(binary), "--lang", "relay"]
        for name, path in (relay_texts or []):
            cmd.extend(["--relay-text", name, str(path)])
        cmd.append(str(prog))
        res = subprocess.run(
            cmd,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        check(res.returncode == 0, f"{label}: non-zero exit {res.returncode}: {res.stderr}")
        check("ModuleParseFailed" not in res.stdout, f"{label}: module parse failed: {res.stdout}")
        check("ModuleImportCycle" not in res.stdout, f"{label}: module import cycle: {res.stdout}")
        return [line.strip() for line in res.stdout.splitlines() if line.strip() and line.strip() != "[()]"]


def py_right_assoc_word(letters: list[str]) -> str:
    if not letters:
        return '(App "One" ())'
    cur = f'(Var "{letters[-1]}")'
    for ch in reversed(letters[:-1]):
        cur = f'(App "Mult" ((Var "{ch}") {cur}))'
    return cur


def verify_words_and_identities(binary: Path) -> None:
    word_cases = [
        ("word0", "(Mult One One)", []),
        ("word1", "(Mult (Mult One a) One)", ["a"]),
        ("word2", "(Mult (Mult (Mult a b) c) d)", ["a", "b", "c", "d"]),
        ("word3", "(Mult (Mult (Mult One a) (Mult b One)) (Mult One (Mult c d)))", ["a", "b", "c", "d"]),
        ("word4", "(Mult (Mult d c) (Mult One (Mult b (Mult One a))))", ["d", "c", "b", "a"]),
    ]
    word_bindings = "\n".join(
        f"!(bind! &{tag} (rewrite:normalize &sM (quote (a b c d)) (quote {expr}) 50))"
        for tag, expr, _ in word_cases
    )
    word_report = " ".join(
        f"({tag} (car-atom &{tag}) (index-atom &{tag} 1) "
        f"(car-atom (algebra:check-proof &M (quote ((\"a\" \"Elem\") (\"b\" \"Elem\") (\"c\" \"Elem\") (\"d\" \"Elem\"))) "
        f"(rewrite:term &M (quote ((\"a\" \"Elem\") (\"b\" \"Elem\") (\"c\" \"Elem\") (\"d\" \"Elem\"))) (quote {expr})) "
        f"(index-atom &{tag} 1) (index-atom &{tag} 2))))"
        for tag, expr, _ in word_cases
    )

    lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &M (algebra:theory &mod "StdMonoid"))
!(bind! &OM (algebra:theory &mod "StdOppositeMonoid"))
!(bind! &DM (algebra:theory &mod "StdDerivedMonoid"))
!(bind! &MWU (algebra:theory &mod "StdMonoidWithUnit"))
!(bind! &CM (algebra:theory &mod "StdCommutativeMonoid"))
!(bind! &G (algebra:theory &mod "StdGroup"))
!(bind! &OG (algebra:theory &mod "StdOppositeGroup"))
!(bind! &AG (algebra:theory &mod "StdAbelianGroup"))

!(bind! &sM (rewrite:complete &M 100))
!(bind! &sOM (rewrite:complete &OM 100))
!(bind! &sDM (rewrite:complete &DM 100))
!(bind! &sMWU (rewrite:complete &MWU 200))
!(bind! &sCM (rewrite:complete &CM 200))
!(bind! &sG (rewrite:complete &G 700))
!(bind! &sOG (rewrite:complete &OG 700))
!(bind! &sAG (rewrite:complete &AG 700))

!(Stats
   (M (rewrite:system-status &sM) (size-atom (rewrite:system-rules &sM)))
   (OM (rewrite:system-status &sOM) (size-atom (rewrite:system-rules &sOM)))
   (DM (rewrite:system-status &sDM) (size-atom (rewrite:system-rules &sDM)))
   (MWU (rewrite:system-status &sMWU) (size-atom (rewrite:system-rules &sMWU)))
   (CM (rewrite:system-status &sCM) (size-atom (rewrite:system-rules &sCM)) (size-atom (rewrite:system-perms &sCM)))
   (G (rewrite:system-status &sG) (size-atom (rewrite:system-rules &sG)))
   (OG (rewrite:system-status &sOG) (size-atom (rewrite:system-rules &sOG)))
   (AG (rewrite:system-status &sAG) (size-atom (rewrite:system-rules &sAG)) (size-atom (rewrite:system-perms &sAG))))

{word_bindings}
!(Words {word_report})

!(bind! &u1 (rewrite:prove-with &sMWU unit-unique () (quote AltOne) (quote One) 40))
!(bind! &g1 (rewrite:prove-with &sG inv-one () (quote (Inv One)) (quote One) 40))
!(bind! &g2 (rewrite:prove-with &sG inv-inv (quote (x)) (quote (Inv (Inv x))) (quote x) 40))
!(bind! &g3 (rewrite:prove-with &sG inv-mul (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 40))
!(bind! &g4 (rewrite:prove-with &sG inv-triple (quote (x y z)) (quote (Inv (Mult (Mult x y) z))) (quote (Mult (Inv z) (Mult (Inv y) (Inv x)))) 40))
!(bind! &g5 (rewrite:prove-with &sG mul-cancel (quote (x y)) (quote (Mult (Mult x y) (Mult (Inv y) (Inv x)))) (quote One) 40))
!(bind! &og1 (rewrite:prove-with &sOG opp-inv-mul (quote (x y)) (quote (Inv (OppMult x y))) (quote (OppMult (Inv y) (Inv x))) 40))
!(bind! &ag1 (rewrite:prove-with &sAG ag-c1 (quote (x y)) (quote (Plus (Plus y x) (Neg y))) (quote x) 60))
!(bind! &ag2 (rewrite:prove-with &sAG ag-c2 (quote (x y)) (quote (Plus (Plus x y) (Neg x))) (quote y) 60))
!(bind! &ag3 (rewrite:prove-with &sAG ag-neg (quote (x y)) (quote (Neg (Plus x y))) (quote (Plus (Neg x) (Neg y))) 60))
!(bind! &ag4 (rewrite:prove-with &sAG ag-ac (quote (a b c)) (quote (Plus (Plus c Zero) (Neg (Plus b a)))) (quote (Plus (Neg a) (Plus (Neg b) c))) 80))
!(bind! &cm1 (rewrite:prove-with &sCM cm-sort (quote (a b c)) (quote (Plus (Plus c Zero) (Plus b a))) (quote (Plus a (Plus b c))) 60))

(= (recheck $res)
   (let $thm (rewrite:result-theorem $res)
     (car-atom (algebra:check-proof (algebra:theorem-theory $thm) (algebra:theorem-ctx $thm)
                                    (algebra:theorem-lhs $thm) (algebra:theorem-rhs $thm)
                                    (algebra:theorem-proof $thm)))))

!(Identities
   (U1 (car-atom &u1) (recheck &u1))
   (G1 (car-atom &g1) (recheck &g1))
   (G2 (car-atom &g2) (recheck &g2))
   (G3 (car-atom &g3) (recheck &g3))
   (G4 (car-atom &g4) (recheck &g4))
   (G5 (car-atom &g5) (recheck &g5))
   (OG1 (car-atom &og1) (recheck &og1))
   (AG1 (car-atom &ag1) (recheck &ag1))
   (AG2 (car-atom &ag2) (recheck &ag2))
   (AG3 (car-atom &ag3) (recheck &ag3))
   (AG4 (car-atom &ag4) (recheck &ag4))
   (CM1 (car-atom &cm1) (recheck &cm1)))

(= (mk-chain $n) (if (<= $n 0) (Var "x") (App "Mult" ((App "One" ()) (mk-chain (- $n 1))))))
!(Deep140 (let $r (rewrite:normalize &sM (quote (x)) (mk-chain 140) 200)
            ((car-atom $r) (index-atom $r 3) (index-atom $r 4))))
""",
        label="words_identities",
        relay_texts=[("laws", ALGEBRA_MODULE)],
    )

    stats = lines[0]
    for expect in [
        "(M Saturated 3)",
        "(OM Saturated 3)",
        "(DM Saturated 3)",
        "(MWU Saturated 4)",
        "(CM SaturatedOrdered 3 2)",
        "(G Saturated 10)",
        "(OG Saturated 10)",
        "(AG SaturatedOrdered 12 4)",
    ]:
        check(expect in stats, f"expected rule-set stat {expect} in {stats}")

    words_line = lines[1]
    for tag, _, letters in word_cases:
        want = f"({tag} Normalized {py_right_assoc_word(letters)} CheckedProof)"
        check(want in words_line, f"word normalization mismatch for {tag}: want {want} in {words_line}")

    id_line = lines[2]
    for key in ("U1", "G1", "G2", "G3", "G4", "G5", "OG1", "AG1", "AG2", "AG3", "AG4", "CM1"):
        check(f"({key} RewriteProved CheckedProof)" in id_line, f"identity {key} failed check-proof: {id_line}")

    check(lines[3] == "[(Deep140 (Normalized 140 279))]", f"Deep140 mismatch: {lines[3]}")


def verify_source_mutation_and_renamed(binary: Path) -> None:
    alg_text = ALGEBRA_MODULE.read_text()
    assoc_line = '"Assoc" . x:Elem, y:Elem, z:Elem |- "Mult"("Mult"(x, y), z) = "Mult"(x, "Mult"(y, z));'
    check(assoc_line in alg_text, "expected Assoc line in Algebra.module")
    no_assoc_alg = alg_text.replace(assoc_line, "")

    lines = run_relay(
        binary,
        f"""
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &g-no-assoc (algebra:theory (algebra:parse-module "NoAssoc" {json.dumps(no_assoc_alg)}) "StdGroup"))
!(bind! &s-no-assoc (rewrite:complete &g-no-assoc 300))

!(bind! &custom
   (algebra:parse-module "Custom"
     "Module Custom {{
        Theory WeirdGroup() {{
          Empty Exports {{ Carrier; }}
          Terms {{
            E . Carrier ::= \\"e\\";
            Dot . Carrier ::= \\"(\\" Carrier \\".\\" Carrier \\")\\";
            Flip . Carrier ::= \\"~\\" Carrier;
          }}
          Equations {{
            \\"L1\\" . a:Carrier |- a = \\"Dot\\"(a, \\"E\\"());
            \\"L2\\" . a:Carrier, b:Carrier, c:Carrier |- \\"Dot\\"(a, \\"Dot\\"(b, c)) = \\"Dot\\"(\\"Dot\\"(a, b), c);
            \\"L3\\" . a:Carrier |- \\"E\\"() = \\"Dot\\"(a, \\"Flip\\"(a));
            \\"L4\\" . a:Carrier |- a = \\"Dot\\"(\\"E\\"(), a);
            \\"L5\\" . a:Carrier |- \\"E\\"() = \\"Dot\\"(\\"Flip\\"(a), a);
          }}
        }}
        Theory LP() {{
          Empty Exports {{ E; }}
          Terms {{ B . E ::= \\"b\\"; A . E ::= \\"a\\"; F . E ::= \\"(\\" E \\"*\\" E \\")\\"; }}
          Equations {{
            \\"Comm\\" . x:E, y:E |- \\"F\\"(x, y) = \\"F\\"(y, x);
            \\"Bias\\" . |- \\"F\\"(\\"A\\"(), \\"B\\"()) = \\"F\\"(\\"B\\"(), \\"A\\"());
          }}
        }}
        Theory HU() {{
          Empty Exports {{ E; }}
          Terms {{ A . E ::= \\"a\\"; F . E ::= \\"(\\" E \\"*\\" E \\")\\"; }}
          Equations {{
            \\"Comm\\" . x:E, y:E |- \\"F\\"(x, y) = \\"F\\"(y, x);
            \\"LeftUnit\\" . x:E |- \\"F\\"(\\"A\\"(), x) = x;
          }}
        }}
        Theory VA() {{
          Empty Exports {{ Elem; }}
          Terms {{
            E . Elem ::= \\"e\\";
            Var . Elem ::= \\"v(\\" Elem \\")\\";
            App . Elem ::= \\"app(\\" Elem \\",\\" Elem \\")\\";
          }}
          Equations {{
            \\"VId\\" . x:Elem |- \\"Var\\"(x) = x;
            \\"AId\\" . x:Elem |- \\"App\\"(x, \\"E\\"()) = x;
          }}
        }}
        Theory Bi() {{
          Empty Exports {{ A; B; }}
          Terms {{
            One . A ::= \\"1\\";
            Mult . A ::= \\"(\\" A \\"*\\" A \\")\\";
            C . B ::= \\"c\\";
            G . A ::= \\"g(\\" B \\")\\";
          }}
          Equations {{
            \\"RightUnit\\" . x:A |- \\"Mult\\"(x, \\"One\\"()) = x;
          }}
        }}
        Theory Diverge() {{
          Empty Exports {{ E; }}
          Terms {{ A . E ::= \\"a(\\" E \\")\\"; B . E ::= \\"b(\\" E \\")\\"; }}
          Equations {{
            \\"Braid\\" . x:E |- \\"B\\"(\\"A\\"(\\"B\\"(x))) = \\"A\\"(\\"B\\"(\\"A\\"(x)));
          }}
        }}
        Theory Cyclic3() {{
          Empty Exports {{ E; }}
          Terms {{ T . E ::= \\"t(\\" E \\",\\" E \\",\\" E \\")\\"; }}
          Equations {{
            \\"Cyc\\" . x:E, y:E, z:E |- \\"T\\"(x, y, z) = \\"T\\"(y, z, x);
          }}
        }}
        Theory DupBig() {{
          Empty Exports {{ E; }}
          Terms {{ G . E ::= \\"g(\\" E \\")\\"; F . E ::= \\"(\\" E \\"*\\" E \\")\\"; }}
          Equations {{
            \\"Comm\\" . x:E, y:E |- \\"F\\"(x, y) = \\"F\\"(y, x);
            \\"DropBig\\" . x:E, y:E, z:E |- \\"F\\"(\\"G\\"(x), \\"F\\"(y, z)) = \\"G\\"(x);
          }}
        }}
      }}"))

!(bind! &WG (algebra:theory &custom "WeirdGroup"))
!(bind! &LP (algebra:theory &custom "LP"))
!(bind! &HU (algebra:theory &custom "HU"))
!(bind! &VA (algebra:theory &custom "VA"))
!(bind! &Bi (algebra:theory &custom "Bi"))
!(bind! &Div (algebra:theory &custom "Diverge"))
!(bind! &CY (algebra:theory &custom "Cyclic3"))
!(bind! &DB (algebra:theory &custom "DupBig"))

!(bind! &sWG (rewrite:complete &WG 700))
!(bind! &sLP (rewrite:complete &LP 100))
!(bind! &sHU (rewrite:complete &HU 100))
!(bind! &sVA (rewrite:complete &VA 100))
!(bind! &sBi (rewrite:complete &Bi 100))
!(bind! &sDiv (rewrite:complete &Div 60))
!(bind! &sCY (rewrite:complete &CY 100))
!(bind! &sDB (rewrite:complete &DB 100))

!(MutationAndCustom
   (NoAssocInvM (car-atom (rewrite:prove-with &s-no-assoc no-assoc (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 40)))
   (WGStat (rewrite:system-status &sWG) (size-atom (rewrite:system-rules &sWG)))
   (WGInvM (car-atom (rewrite:prove-with &sWG wg-im (quote (a b)) (quote (Flip (Dot a b))) (quote (Dot (Flip b) (Flip a))) 40)))
   (LPStat (rewrite:system-status &sLP))
   (LPNorm (car-atom (rewrite:normalize &sLP () (quote (F A B)) 40)))
   (LPPrv  (car-atom (rewrite:prove-with &sLP lp-eq () (quote (F A B)) (quote (F B A)) 40)))
   (HUStat (rewrite:system-status &sHU))
   (HUPrv  (car-atom (rewrite:prove-with &sHU hu-ru (quote (x)) (quote (F x A)) (quote x) 40)))
   (VAApp  (car-atom (rewrite:prove-with &sVA va-app (quote (x)) (quote (App x E)) (quote x) 40)))
   (VAVar  (car-atom (rewrite:prove-with &sVA va-var (quote (x)) (quote (Var x)) (quote x) 40)))
   (BiShort (car-atom (rewrite:prove-with &sBi bi-sh (quote (x)) (quote x) (quote x) 20)))
   (BiSym   (car-atom (rewrite:prove-with &sBi bi-sym (quote ((x A) (y B))) (quote (Mult x One)) (quote x) 20)))
   (BiCalc  (car-atom (rewrite:calc &sBi bi-c () (quote (G C)) (quote ((By "RightUnit" bwd))) 20)))
   (BiStep  (car-atom (rewrite:calc &sBi bi-s (quote ((x A) (y B))) (quote x) (quote ((Step y))) 20)))
   (DivStat (rewrite:system-status &sDiv))
   (CyFwd   (car-atom (rewrite:prove-with &sCY cy2 (quote (a b c)) (quote (T c a b)) (quote (T a b c)) 40)))
   (CyBwd   (car-atom (rewrite:prove-with &sCY cy1 (quote (a b c)) (quote (T b c a)) (quote (T a b c)) 40)))
   (DBRules (size-atom (rewrite:system-rules &sDB))))
""",
        label="mutation_custom",
    )

    out = lines[0]
    for expect in [
        "(NoAssocInvM NotJoined)",
        "(WGStat Saturated 10)",
        "(WGInvM RewriteProved)",
        "(LPStat SaturatedOrdered)",
        "(LPNorm Normalized)",
        "(LPPrv RewriteProved)",
        "(HUStat SaturatedOrdered)",
        "(HUPrv RewriteProved)",
        "(VAApp RewriteProved)",
        "(VAVar RewriteProved)",
        "(BiShort RewriteError)",
        "(BiSym RewriteProved)",
        "(BiCalc RewriteProved)",
        "(BiStep RewriteError)",
        "(DivStat OutOfFuel)",
        "(CyFwd RewriteProved)",
        "(CyBwd RewriteProved)",
        "(DBRules 2)",
    ]:
        check(expect in out, f"expected {expect} in {out}")


def verify_calc_maps_forgeries_and_fuel(binary: Path) -> None:
    lines = run_relay(
        binary,
        """
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &M (algebra:theory &mod "StdMonoid"))
!(bind! &DM (algebra:theory &mod "StdDerivedMonoid"))
!(bind! &COL (algebra:theory &mod "StdCollapsingMonoid"))
!(bind! &CM (algebra:theory &mod "StdCommutativeMonoid"))
!(bind! &G (algebra:theory &mod "StdGroup"))
!(bind! &AG (algebra:theory &mod "StdAbelianGroup"))

!(bind! &sM (rewrite:complete &M 100))
!(bind! &sCOL (rewrite:complete &COL 100))
!(bind! &sG (rewrite:complete &G 700))

!(bind! &real-sand (rewrite:result-theorem
   (rewrite:prove-with &sM sand (quote (x)) (quote (Mult (Mult One x) One)) (quote x) 40)))
!(bind! &forged-thm
   (Theorem "fake" &M (quote (("x" "Elem") ("y" "Elem")))
     (quote (App "Mult" ((Var "x") (Var "y"))))
     (quote (App "Mult" ((Var "y") (Var "x"))))
     (quote (Refl (Var "x"))) 1))

!(bind! &forged-sys
   (System &M (quote (("One" (Prec 10 0)) ("Mult" (Prec 20 1))))
     (quote ((Rule 1 (("x" "Elem"))
               (App "Mult" ((App "One" ()) (Var "x")))
               (App "One" ())))) ()
     (quote ((1 (RecRefl (App "One" ())))))
     (CompleteStats Saturated 0 0 1 0)))
!(bind! &cyclic-sys
   (System &M (quote (("One" (Prec 10 0)) ("Mult" (Prec 20 1))))
     (quote ((Rule 1 () (App "One" ()) (App "One" ())))) ()
     (quote ((1 (RecRef 2 ())) (2 (RecRef 1 ()))))
     (CompleteStats Saturated 0 0 1 0)))
(= (mk-bomb $n)
   (if (<= $n 0) (quote ((0 (RecRefl (Var "x")))))
     (cons-atom ($n (RecTrans (RecRef (- $n 1) ()) (RecRef (- $n 1) ()))) (mk-bomb (- $n 1)))))

!(bind! &use-real-steps (cons-atom (Use &real-sand fwd) (quote ((Step (Mult a b))))))
!(bind! &use-forged-steps (cons-atom (Use &forged-thm fwd) ()))
!(bind! &use-wrongT-steps (cons-atom (Use &real-sand fwd) ()))

!(CalcAndMaps
   (CalcByStep  (car-atom (rewrite:calc &sM c1 (quote (x)) (quote (Mult (Mult One x) One)) (quote ((By "RightUnit" fwd) (Step x))) 20)))
   (CalcUseFwd  (car-atom (rewrite:calc &sM c2 (quote (a b)) (quote (Mult (Mult (Mult One a) One) b)) &use-real-steps 20)))
   (CalcBareVar (car-atom (rewrite:calc &sM c3 (quote (x)) (quote x) (quote ((By "RightUnit" bwd))) 20)))
   (CalcBadDir  (car-atom (rewrite:calc &sM c4 (quote (x)) (quote (Mult x One)) (quote ((By "RightUnit" banana))) 20)))
   (CalcExtVar  (car-atom (rewrite:calc &sG c5 (quote (y)) (quote One) (quote ((By "LeftInv" bwd))) 20)))
   (CalcForged  (car-atom (rewrite:calc &sM c6 (quote (a b)) (quote (Mult a b)) &use-forged-steps 20)))
   (CalcWrongT  (car-atom (rewrite:calc &sG c7 (quote (x)) (quote (Mult (Mult One x) One)) &use-wrongT-steps 20)))
   (CalcNotThm  (car-atom (rewrite:calc &sM c8 (quote (x)) (quote x) (quote ((Use not-a-thm fwd))) 20)))
   (CalcBadStp  (car-atom (rewrite:calc &sM c9 (quote (x)) (quote x) not-a-list 20)))
   (MapDMtoM    (car-atom (rewrite:check-map &DM &M "dm->m" (quote (("Elem" "Elem")))
                            (quote ((OpImage "One" () (App "One" ()))
                                    (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 100)))
   (MapGtoAG    (car-atom (rewrite:check-map &G &AG "g->ag" (quote (("Elem" "Elem")))
                            (quote ((OpImage "One" () (App "Zero" ()))
                                    (OpImage "Mult" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))
                                    (OpImage "Inv" ("x") (App "Neg" ((Var "x")))))) 700)))
   (MapCMtoM    (car-atom (rewrite:check-map &CM &M "bad-cm->m" (quote (("Elem" "Elem")))
                            (quote ((OpImage "Zero" () (App "One" ()))
                                    (OpImage "Plus" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 100)))
   (MapCOLtoM   (car-atom (rewrite:check-map &COL &M "bad-col->m" (quote (("Elem" "Elem")))
                            (quote ((OpImage "One" () (App "One" ()))
                                    (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 100)))
   (MapBadSrcT  (car-atom (rewrite:check-map NotATheory &M "bad-src" () () 20)))
   (MapMissOp   (car-atom (rewrite:check-map &M &G "miss-op" (quote (("Elem" "Elem")))
                            (quote ((OpImage "One" () (App "One" ())))) 20)))
   (MapBadArity (car-atom (rewrite:check-map &M &G "bad-arity" (quote (("Elem" "Elem")))
                            (quote ((OpImage "One" () (App "One" ()))
                                    (OpImage "Mult" ("x") (Var "x")))) 20))))

!(NegativesAndFuel
   (NCM       (car-atom (rewrite:prove-with &sM nc1 (quote (x y)) (quote (Mult x y)) (quote (Mult y x)) 40)))
   (NCG       (car-atom (rewrite:prove-with &sG nc2 (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv x) (Inv y))) 40)))
   (Abs1      (car-atom (rewrite:prove-with &sG ab1 (quote (x)) (quote One) (quote x) 40)))
   (Abs2      (car-atom (rewrite:prove-with &sM ab2 (quote (x y)) (quote x) (quote y) 40)))
   (ColStat   (rewrite:system-status &sCOL))
   (ColNotJ   (car-atom (rewrite:prove-with &sCOL ab3 (quote (x y)) (quote x) (quote y) 40)))
   (ForgedSys (car-atom (rewrite:prove-with &forged-sys f1 (quote (x)) (quote (Mult One x)) (quote One) 10)))
   (CyclicSys (car-atom (rewrite:prove-with &cyclic-sys f2 () (quote One) (quote One) 1)))
   (Bomb20    (rewrite:expand-checked (mk-bomb 20) (RecRef 20 ())))
   (BadCtx1   (car-atom (rewrite:prove-with &sM bc1 (quote x) (quote x) (quote x) 10)))
   (BadCtx2   (car-atom (rewrite:prove-with &sM bc2 (quote (x 42)) (quote x) (quote x) 10)))
   (BadTerm   (car-atom (rewrite:prove-with &sM bt1 (quote (x)) (quote (App "Mult" x)) (quote x) 10)))
   (Fuel1Ok   (car-atom (rewrite:normalize &sM (quote (x)) (quote (Mult One x)) 1)))
   (Fuel0Fail (car-atom (rewrite:normalize &sM (quote (x)) (quote (Mult One x)) 0)))
   (Fuel2Ok   (car-atom (rewrite:normalize &sM (quote (x)) (quote (Mult One (Mult One x))) 2)))
   (Fuel1Fail (car-atom (rewrite:normalize &sM (quote (x)) (quote (Mult One (Mult One x))) 1)))
   (Calc0     (car-atom (rewrite:calc &sM cz (quote (x)) (quote x) () 0)))
   (CalcNeg   (car-atom (rewrite:calc &sM cn (quote (x)) (quote x) () -5)))
   (LowComp   (car-atom (rewrite:prove &G lf (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 10)))
   (ZeroComp  (car-atom (rewrite:prove &G zf (quote (x)) (quote x) (quote x) 0))))
""",
        label="calc_maps_forgeries_fuel",
        relay_texts=[("laws", ALGEBRA_MODULE)],
    )

    cm_line = lines[0]
    for expect in [
        "(CalcByStep RewriteProved)",
        "(CalcUseFwd RewriteProved)",
        "(CalcBareVar RewriteProved)",
        "(CalcBadDir RewriteError)",
        "(CalcExtVar RewriteError)",
        "(CalcForged RewriteError)",
        "(CalcWrongT RewriteError)",
        "(CalcNotThm RewriteError)",
        "(CalcBadStp RewriteError)",
        "(MapDMtoM CheckedMap)",
        "(MapGtoAG CheckedMap)",
        "(MapCMtoM OblSynthFailed)",
        "(MapCOLtoM OblSynthFailed)",
        "(MapBadSrcT RewriteError)",
        "(MapMissOp MapError)",
        "(MapBadArity MapError)",
    ]:
        check(expect in cm_line, f"expected {expect} in {cm_line}")

    nf_line = lines[1]
    for expect in [
        "(NCM NotJoined)",
        "(NCG NotJoined)",
        "(Abs1 NotJoined)",
        "(Abs2 NotJoined)",
        "(ColStat Partial)",
        "(ColNotJ NotJoined)",
        "(ForgedSys RewriteError)",
        "(CyclicSys OutOfFuel)",
        "(Bomb20 (ExpandError NodeBudgetExceeded))",
        "(BadCtx1 RewriteError)",
        "(BadCtx2 RewriteError)",
        "(BadTerm RewriteError)",
        "(Fuel1Ok Normalized)",
        "(Fuel0Fail OutOfFuel)",
        "(Fuel2Ok Normalized)",
        "(Fuel1Fail OutOfFuel)",
        "(Calc0 OutOfFuel)",
        "(CalcNeg OutOfFuel)",
        "(LowComp OutOfFuel)",
        "(ZeroComp OutOfFuel)",
    ]:
        check(expect in nf_line, f"expected {expect} in {nf_line}")

    cyc_lines = run_relay(
        binary,
        """
!(import! &self algebra)
!(import! &self rewrite)
!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &M (algebra:theory &mod "StdMonoid"))
!(bind! &G (algebra:theory &mod "StdGroup"))
!(bind! &AG (algebra:theory &mod "StdAbelianGroup"))
!(bind! &sG (rewrite:complete &G 700))
!(bind! &sAG (rewrite:complete &AG 700))
!(bind! &inv-mul (rewrite:result-theorem (rewrite:prove-with &sG inv-mul (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 40)))
!(bind! &m-g-ag (rewrite:check-map &G &AG "g->ag" (quote (("Elem" "Elem")))
                  (quote ((OpImage "One" () (App "Zero" ()))
                          (OpImage "Mult" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))
                          (OpImage "Inv" ("x") (App "Neg" ((Var "x")))))) 700))
!(bind! &tr-inv (algebra:transport &m-g-ag &inv-mul))
!(bind! &tr-steps (cons-atom (Use &tr-inv fwd) (quote ((By "Comm" fwd)))))

!(CycCheck (rewrite:expand-checked (quote ((1 (RecRef 2 ())) (2 (RecRef 1 ())))) (RecRef 1 ())))
!(MissRec  (rewrite:expand-checked (quote ()) (RecRef 99 ())))
!(Pass2Guards
   (BadCong   (car-atom (rewrite:expand-checked (quote ()) (RecCong "Mult" 42))))
   (BadChain  (car-atom (rewrite:expand-checked (quote ()) (RecChain 42))))
   (BadTable  (car-atom (rewrite:expand-checked 42 (RecRef 1 ()))))
   (BadEntry  (rewrite:lookup "x" (quote (("a" 1 2) ("x" 99)))))
   (TruncComp (car-atom (rewrite:complete (Theory "bad") 20)))
   (TruncMap  (car-atom (rewrite:check-map (Theory "bad") &M "m" () () 20)))
   (BadSM3    (car-atom (rewrite:check-map &M &M "m" (quote (("Elem" "Elem" "Extra"))) (quote ((OpImage "One" () (App "One" ())) (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 50)))
   (BadOMPar  (car-atom (rewrite:check-map &M &M "m" (quote (("Elem" "Elem"))) (quote ((OpImage "One" 42 (App "One" ())) (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 50)))
   (BadMapNm  (car-atom (rewrite:check-map &M &M 42 (quote (("Elem" "Elem"))) (quote ((OpImage "One" () (App "One" ())) (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 50)))
   (CalcTrThm (car-atom (rewrite:calc &sAG tr-c (quote (x y)) (quote (Neg (Plus x y))) &tr-steps 20))))
""",
        label="cyclic_expand_pass2",
        relay_texts=[("laws", ALGEBRA_MODULE)],
    )
    check(cyc_lines[0] == "[(CycCheck (ExpandError DepthExceeded))]", f"cyclic expand mismatch: {cyc_lines[0]}")
    check(cyc_lines[1] == "[(MissRec (ExpandError (UnknownRecipe 99)))]", f"missing recipe mismatch: {cyc_lines[1]}")
    for expect in [
        "(BadCong ExpandError)",
        "(BadChain ExpandError)",
        "(BadTable ExpandError)",
        "(BadEntry (Found 99))",
        "(TruncComp RewriteError)",
        "(TruncMap RewriteError)",
        "(BadSM3 RewriteError)",
        "(BadOMPar RewriteError)",
        "(BadMapNm RewriteError)",
        "(CalcTrThm RewriteProved)",
    ]:
        check(expect in cyc_lines[2], f"Pass 2 guard mismatch: expected {expect} in {cyc_lines[2]}")


def verify_standalone_example(binary: Path) -> None:
    res = subprocess.run(
        [
            str(binary),
            "--lang",
            "relay",
            "--relay-text",
            "laws",
            str(ALGEBRA_MODULE),
            str(EXAMPLE_FILE),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=30,
    )
    check(res.returncode == 0, f"rewrite.metta failed ({res.returncode}): {res.stderr}")
    ex_lines = [line.strip() for line in res.stdout.splitlines() if line.strip() and line.strip() != "[()]"]
    check(len(ex_lines) == 2, f"rewrite.metta expected 2 result lines, got {len(ex_lines)}: {ex_lines}")
    for expect in [
        '(WordNF Normalized (App "Mult" ((Var "a") (App "Mult" ((Var "b") (Var "c")))))',
        "(UnitUnique RewriteProved",
        "(InvOne RewriteProved",
        "(InvInv RewriteProved",
        "(InvMul RewriteProved",
        "(OppInvMul RewriteProved",
        "(WeirdInvM RewriteProved",
        "(AbelianNeg RewriteProved",
        "(CalcSand RewriteProved",
        "(MapDMtoM CheckedMap (MapStats 2 4 8))",
    ]:
        check(expect in ex_lines[0], f"example positive missing {expect}: {ex_lines[0]}")
    check(
        ex_lines[1]
        == "[(RewriteDemoControls (NonCommMonoid NotJoined) (NonCommGroup NotJoined) (Absurd NotJoined) (LowFuel OutOfFuel))]",
        f"example controls mismatch: {ex_lines[1]}",
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    verify_words_and_identities(binary)
    verify_source_mutation_and_renamed(binary)
    verify_calc_maps_forgeries_and_fuel(binary)
    verify_standalone_example(binary)
    elapsed = time.monotonic() - t0

    lib_loc = len(LIB_FILE.read_text().splitlines())
    ex_loc = len(EXAMPLE_FILE.read_text().splitlines())
    print(
        f"PASS: math_rewrite ({PASSED} checks in {elapsed:.2f}s; "
        f"relay_math_rewrite={lib_loc}L, example_rewrite={ex_loc}L)"
    )


if __name__ == "__main__":
    main()
