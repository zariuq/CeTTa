#!/usr/bin/env python3
"""Compare four collection folds against independent finite operations.

Check all 170 binary table entries and batches of words, then mutate
the defining equations and try incompatible, relabelled and open inputs.
The inductive list proof is separate from execution on ordinary tuples.
"""

from __future__ import annotations

import argparse
import resource
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALGEBRA_MODULE = ROOT / "langdef/relay/math/Algebra.module"
FOLDS_MODULE = ROOT / "langdef/relay/math/Folds.module"
FOLDS_EXAMPLE = ROOT / "examples/relay/math/folds.metta"

PASSED = 0


def check(condition: bool, message: str) -> None:
    global PASSED
    if not condition:
        raise SystemExit(f"FAIL: {message}")
    PASSED += 1


def folds_defs_prefix() -> str:
    text = FOLDS_EXAMPLE.read_text()
    marker = "; === DEMO ==="
    check(marker in text, f"expected {marker!r} marker in {FOLDS_EXAMPLE.name}")
    return text.split(marker, 1)[0]


def run_relay_file(
    binary: Path,
    path: Path,
    *,
    laws: Path = ALGEBRA_MODULE,
    folds: Path = FOLDS_MODULE,
    timeout: int = 120,
) -> tuple[list[str], float]:
    t0 = time.monotonic()
    res = subprocess.run(
        [
            str(binary),
            "--quiet",
            "--lang",
            "relay",
            "--relay-text",
            "laws",
            str(laws),
            "--relay-text",
            "folds",
            str(folds),
            str(path),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    dt = time.monotonic() - t0
    check(
        res.returncode == 0 and not res.stderr,
        f"{path.name}: rc={res.returncode} stderr={res.stderr}",
    )
    lines = res.stdout.splitlines()
    check(
        not any("ModuleParseFailed" in s for s in lines),
        f"{path.name}: module parse failed: {lines}",
    )
    return lines, dt


def run_relay_src(
    binary: Path,
    source: str,
    *,
    label: str,
    laws_text: str | None = None,
    folds_text: str | None = None,
    timeout: int = 120,
) -> tuple[list[str], float]:
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        prog = td_path / f"{label}.metta"
        prog.write_text(source)
        laws_path = ALGEBRA_MODULE
        folds_path = FOLDS_MODULE
        if laws_text is not None:
            laws_path = td_path / "MutAlgebra.module"
            laws_path.write_text(laws_text)
        if folds_text is not None:
            folds_path = td_path / "MutFolds.module"
            folds_path.write_text(folds_text)
        return run_relay_file(binary, prog, laws=laws_path, folds=folds_path, timeout=timeout)


# Independent Python reference models on generators {"a", "b"}.
def py_word_cat(u: tuple[str, ...] | None, v: tuple[str, ...] | None) -> tuple[str, ...] | None:
    if u is None or v is None or len(u) + len(v) > 2:
        return None
    return u + v


def word_atom(w: tuple[str, ...] | None) -> str:
    if w is None:
        return "Over"
    if len(w) == 0:
        return "W0"
    if len(w) == 1:
        return f"(W1 {w[0]})"
    return f"(W2 {w[0]} {w[1]})"


def py_lw(x: str, y: str) -> str:
    return y if x == "none" else (x if y == "none" else y)


def py_bag_add(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (min(2, u[0] + v[0]), min(2, u[1] + v[1]))


def bag_atom(b: tuple[int, int]) -> str:
    return f"(Bag {b[0]} {b[1]})"


def py_set_union(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] | v[0], u[1] | v[1])


def set_atom(s: tuple[int, int]) -> str:
    return f"(Set {s[0]} {s[1]})"


WORD_ELEMS: list[tuple[str, ...] | None] = [
    (), ("a",), ("b",), ("a", "a"), ("a", "b"), ("b", "a"), ("b", "b"), None
]
LW_ELEMS = ["none", "a", "b"]
BAG_ELEMS = [(i, j) for i in range(3) for j in range(3)]
SET_ELEMS = [(i, j) for i in range(2) for j in range(2)]

TEST_SEQS = [
    (),
    ("a",),
    ("b",),
    ("a", "a"),
    ("a", "b"),
    ("b", "a"),
    ("a", "a", "b"),
    ("a", "b", "a"),
    ("b", "a", "a"),
    ("b", "b", "a"),
]


def verify_standalone_example(binary: Path) -> float:
    lines, dt = run_relay_file(binary, FOLDS_EXAMPLE)
    check(len(lines) == 1, f"folds.metta expected 1 output line, got {len(lines)}: {lines}")
    expected = (
        "[(Folds (ListKernel 3) "
        '(TupleConcat (a b) (b a) "Comm" "Idem") '
        "(Proofs (RewriteStatus Saturated SaturatedOrdered OutOfFuel) "
        "11 17 7 (TransportCost 11 11) (TransportCost 17 17) (MapStats 2 3 3)) "
        "(WordList (ModelStats 3 593) ((Folded (W2 a b)) (Folded (W2 b a)) (Folded (W1 a)) (Folded (W2 a a)))) "
        "(IdemOnly (ModelStats 4 46) ((Folded b) (Folded a) (Folded b) (Folded a))) "
        "(Bag (ModelStats 4 910) ((Folded (Bag 1 1)) (Folded (Bag 1 1)) (Folded (Bag 2 1)) (Folded (Bag 2 1)))) "
        "(FinSet (ModelStats 5 109) ((Folded (Set 1 1)) (Folded (Set 1 1)) (Folded (Set 1 1)) (Folded (Set 1 1)))) "
        "(SetAsBag (ModelStats 4 105) ((Folded (Set 1 1)) (Folded (Set 1 1)) (Folded (Set 1 1)) (Folded (Set 1 1)))) "
        "(Controls "
        '(WordNotBag "Comm" (W2 a b) (W2 b a)) '
        '(LWNotBag "Comm" b a) '
        '(BagNotSet "Idem" (Bag 0 2) (Bag 0 1)) '
        '(RPSNotList "Assoc" s r)))]'
    )
    check(lines[0] == expected, f"folds.metta output mismatch:\ngot:  {lines[0]}\nwant: {expected}")
    return dt


def verify_differential_tables_and_folds(binary: Path) -> float:
    prelude = folds_defs_prefix()
    word_calls = " ".join(
        f'(algebra:apply $tw "Mult" (quote ({word_atom(u)} {word_atom(v)})))'
        for u in WORD_ELEMS for v in WORD_ELEMS
    )
    lw_calls = " ".join(
        f'(algebra:apply $tlw "Plus" (quote ({u} {v})))'
        for u in LW_ELEMS for v in LW_ELEMS
    )
    bag_calls = " ".join(
        f'(algebra:apply $tb "Plus" (quote ({bag_atom(u)} {bag_atom(v)})))'
        for u in BAG_ELEMS for v in BAG_ELEMS
    )
    set_calls = " ".join(
        f'(algebra:apply $ts "Plus" (quote ({set_atom(u)} {set_atom(v)})))'
        for u in SET_ELEMS for v in SET_ELEMS
    )

    seq_batch = "(" + " ".join("(" + " ".join(s) + ")" for s in TEST_SEQS) + ")"

    lines, dt = run_relay_src(
        binary,
        prelude
        + f"""
!(bind! &pf-s2 (rewrite:prove-with &sS set-dedup-mid (quote (a b))
   (quote (Plus (Plus a b) a)) (quote (Plus a b)) 40))

!(let* (((CheckedFiniteModel $_1 $tw  $_2) (algebra:check-finite-model &ListLaw &c-word-m &dom-word))
        ((CheckedFiniteModel $_3 $tlw $_4) (algebra:check-finite-model &IdemLaw &c-lw-a   &dom-lw))
        ((CheckedFiniteModel $_5 $tb  $_6) (algebra:check-finite-model &BagLaw  &c-bag    &dom-bag))
        ((CheckedFiniteModel $_7 $ts  $_8) (algebra:check-finite-model &SetLaw  &c-set    &dom-set))
        ((RewriteProved $tl  $_9)  &pf-list)
        ((RewriteProved $tbg $_10) &pf-bag)
        ((RewriteProved $ts1 $_11) &pf-set)
        ((RewriteProved $ts2 $_12) &pf-s2)
        ($raw-batch (quote {seq_batch}))
        ($w-batch (map-atom $raw-batch $s (map as-word $s)))
        ($b-batch (map-atom $raw-batch $s (map as-bag  $s)))
        ($s-batch (map-atom $raw-batch $s (map as-set  $s)))
        ((FoldBatch $_sw  $fw)  (fold-list &c-word-m &dom-word $w-batch))
        ((FoldBatch $_slw $flw) (fold-idem &c-lw-a   &dom-lw   $raw-batch))
        ((FoldBatch $_sb  $fb)  (fold-bag  &c-bag    &dom-bag  $b-batch))
        ((FoldBatch $_ss  $fs)  (fold-set  &c-set    &dom-set  $s-batch))
        ((FoldBatch $_ssb $fsb) (fold-bag  &c-set    &dom-set  $s-batch))
        ($set-via-map
          (algebra:eval-through &m-ls $ts
            (quote (("a" (Set 1 0)) ("b" (Set 0 1)) ("c" (Set 1 0))))
            (quote (App "Mult" ((App "Mult" ((Var "a") (Var "b"))) (Var "c")))))))
   (Diff
     (Tables (W {word_calls}) (LW {lw_calls}) (B {bag_calls}) (S {set_calls}))
     (SeqFolds (W $fw) (LW $flw) (B $fb) (S $fs) (SetAsBag $fsb) (EvalMap $set-via-map))
     (CarrierLaws
       (algebra:verify-theorem-on-carrier $tl  &c-word-m &dom-word)
       (algebra:verify-theorem-on-carrier $tbg &c-bag    (quote ((Bag 0 0) (Bag 1 0) (Bag 0 1) (Bag 1 1))))
       (algebra:verify-theorem-on-carrier $ts1 &c-set    &dom-set)
       (algebra:verify-theorem-on-carrier $ts2 &c-set    &dom-set))))
""",
        label="diff_tables_folds",
    )
    check(len(lines) == 1, f"differential check expected 1 line, got {len(lines)}")

    exp_w_tbl = " ".join(word_atom(py_word_cat(u, v)) for u in WORD_ELEMS for v in WORD_ELEMS)
    exp_lw_tbl = " ".join(py_lw(u, v) for u in LW_ELEMS for v in LW_ELEMS)
    exp_b_tbl = " ".join(bag_atom(py_bag_add(u, v)) for u in BAG_ELEMS for v in BAG_ELEMS)
    exp_s_tbl = " ".join(set_atom(py_set_union(u, v)) for u in SET_ELEMS for v in SET_ELEMS)

    def fold_w(seq: tuple[str, ...]) -> str:
        acc: tuple[str, ...] | None = ()
        for ch in seq:
            acc = py_word_cat(acc, (ch,))
        return f"(Folded {word_atom(acc)})"

    def fold_lw(seq: tuple[str, ...]) -> str:
        acc = "none"
        for ch in seq:
            acc = py_lw(acc, ch)
        return f"(Folded {acc})"

    def fold_b(seq: tuple[str, ...]) -> str:
        acc = (0, 0)
        for ch in seq:
            acc = py_bag_add(acc, (1, 0) if ch == "a" else (0, 1))
        return f"(Folded {bag_atom(acc)})"

    def fold_s(seq: tuple[str, ...]) -> str:
        acc = (0, 0)
        for ch in seq:
            acc = py_set_union(acc, (1, 0) if ch == "a" else (0, 1))
        return f"(Folded {set_atom(acc)})"

    check(fold_lw(("a", "a", "b")) == fold_lw(("a", "b")), "LastWrite should collapse adjacent dup")
    check(fold_lw(("a", "b", "a")) != fold_lw(("a", "b")), "LastWrite should separate non-adjacent dup")
    check(fold_b(("a", "b")) == fold_b(("b", "a")), "Bag should ignore order")
    check(fold_b(("a", "a", "b")) == fold_b(("a", "b", "a")) == fold_b(("b", "a", "a")), "Bag permutations must match")
    check(fold_b(("a", "a", "b")) != fold_b(("a", "b")), "Bag must distinguish multiplicity")
    check(
        fold_s(("a", "b")) == fold_s(("b", "a")) == fold_s(("a", "a", "b"))
        == fold_s(("a", "b", "a")) == fold_s(("b", "a", "a")) == fold_s(("b", "b", "a")),
        "FinSet must ignore both order and duplicates",
    )

    exp_w_seq = "(" + " ".join(fold_w(s) for s in TEST_SEQS) + ")"
    exp_lw_seq = "(" + " ".join(fold_lw(s) for s in TEST_SEQS) + ")"
    exp_b_seq = "(" + " ".join(fold_b(s) for s in TEST_SEQS) + ")"
    exp_s_seq = "(" + " ".join(fold_s(s) for s in TEST_SEQS) + ")"

    exp_line = (
        f"[(Diff "
        f"(Tables (W {exp_w_tbl}) (LW {exp_lw_tbl}) (B {exp_b_tbl}) (S {exp_s_tbl})) "
        f"(SeqFolds (W {exp_w_seq}) (LW {exp_lw_seq}) (B {exp_b_seq}) (S {exp_s_seq}) "
        f"(SetAsBag {exp_s_seq}) (EvalMap (Set 1 1))) "
        f'(CarrierLaws '
        f'(CarrierTested "list-reassoc" "WordCap2" 512) '
        f'(CarrierTested "bag-perm" "BagCap2" 64) '
        f'(CarrierTested "set-dedup-perm" "Set2" 16) '
        f'(CarrierTested "set-dedup-mid" "Set2" 16)))]'
    )
    check(
        lines[0] == exp_line,
        f"differential tables/folds mismatch:\ngot:  {lines[0][:320]}...\nwant: {exp_line[:320]}...",
    )
    return dt


def verify_source_mutations_and_sharing(binary: Path) -> None:
    prelude = folds_defs_prefix()
    alg_text = ALGEBRA_MODULE.read_text()
    folds_text = FOLDS_MODULE.read_text()

    comm_line = '"Comm" . x:Elem, y:Elem |- "Plus"(x, y) = "Plus"(y, x);'
    ru_line = '"RightUnit" . x:Elem |- "Mult"(x, "One"()) = x;'
    idem_line = '"Idem" . x:Elem |- "Plus"(x, x) = x;'
    check(comm_line in alg_text, "expected Comm line in Algebra.module")
    check(ru_line in alg_text, "expected RightUnit line in Algebra.module")
    check(idem_line in folds_text, "expected Idem line in Folds.module")

    # Mutation A: removing Comm from Algebra.module makes WordCap2 pass fold-bag.
    mut_alg_comm = alg_text.replace(comm_line, "")
    lines_a, _ = run_relay_src(
        binary,
        prelude
        + """
!(let $r (fold-bag &c-word-a &dom-word (quote (((W1 a) (W1 b)) ((W1 b) (W1 a)))))
   (MutA (size-atom (algebra:theory-eqs &BagLaw)) $r))
""",
        label="mut_drop_comm",
        laws_text=mut_alg_comm,
    )
    check(
        lines_a == ["[(MutA 3 (FoldBatch (ModelStats 3 593) ((Folded (W2 a b)) (Folded (W2 b a)))))]"],
        f"Mutation A (drop Comm from Algebra.module) unexpected: {lines_a}",
    )

    # Mutation B: removing Idem from Folds.module makes BagCap2 pass fold-set.
    mut_folds_idem = folds_text.replace(idem_line, "")
    lines_b, _ = run_relay_src(
        binary,
        prelude
        + """
!(let $r (fold-set &c-bag &dom-bag (quote (((Bag 1 0) (Bag 0 1)) ((Bag 1 0) (Bag 1 0) (Bag 0 1)))))
   (MutB (size-atom (algebra:theory-eqs &SetLaw)) $r))
""",
        label="mut_drop_idem",
        folds_text=mut_folds_idem,
    )
    check(
        lines_b == ["[(MutB 4 (FoldBatch (ModelStats 4 910) ((Folded (Bag 1 1)) (Folded (Bag 2 1)))))]"],
        f"Mutation B (drop Idem from Folds.module) unexpected: {lines_b}",
    )

    # Mutation C: removing RightUnit from Algebra.module breaks list-reassoc in folds.metta!
    mut_alg_ru = alg_text.replace(ru_line, "")
    lines_c, _ = run_relay_src(
        binary,
        prelude
        + """
!(MutC (size-atom (algebra:theory-eqs &ListLaw)) (car-atom &pf-list))
""",
        label="mut_drop_right_unit",
        laws_text=mut_alg_ru,
    )
    check(
        lines_c == ["[(MutC 2 NotJoined)]"],
        f"Mutation C (drop RightUnit from Algebra.module) should break list-reassoc: {lines_c}",
    )

    # GSLT pushout sharing control: BadUnsharedSemilattice in Folds.module must fail declaration-conflict.
    lines_sh, _ = run_relay_src(
        binary,
        prelude
        + """
!(let $bad (algebra:theory &fmod "BadUnsharedSemilattice")
   (Unshared (car-atom $bad) (index-atom (index-atom $bad 2) 1)))
""",
        label="bad_unshared_semilattice",
    )
    check(
        lines_sh == ["[(Unshared TheoryRefused declaration-conflict)]"],
        f"BadUnsharedSemilattice should be refused with declaration-conflict: {lines_sh}",
    )


def verify_adversarial_and_security_controls(binary: Path) -> None:
    prelude = folds_defs_prefix()
    lines, _ = run_relay_src(
        binary,
        prelude
        + """
; 1. Wrong-law carriers: RPS on all 4 theories, wrong unit, non-closed, overlapping equations.
!(bind! &c-rps-a (Carrier "RPS" &self (quote (("Zero" 0) ("Plus" rps)))))
!(bind! &c-bad-unit (Carrier "BadUnitSet" &self (quote (("Zero" (Set 1 1)) ("Plus" set-union)))))
(= (overlap 0 $y) $y)
(= (overlap $x 0) $x)
!(bind! &c-overlap (Carrier "Overlap" &self (quote (("One" 0) ("Mult" overlap)))))

; 2. Rewrite non-derivability & reverse theory-map rejections & forged CheckedMap.
!(bind! &no-comm-l (rewrite:prove-with &sL no-comm (quote (a b)) (quote (Mult a b)) (quote (Mult b a)) 40))
!(bind! &no-idem-l (rewrite:prove-with &sL no-idem (quote (a))   (quote (Mult a a)) (quote a) 40))
!(bind! &no-idem-b (rewrite:prove-with &sB no-idem (quote (a b)) (quote (Plus (Plus a a) b)) (quote (Plus a b)) 40))
!(bind! &bad-bl (rewrite:check-map &BagLaw &ListLaw "bag->list" (quote (("Elem" "Elem")))
   (quote ((OpImage "Zero" () (App "One" ()))
           (OpImage "Plus" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 80))
!(bind! &bad-sb (rewrite:check-map &SetLaw &BagLaw "set->bag" (quote (("Elem" "Elem")))
   (quote ((OpImage "Zero" () (App "Zero" ()))
           (OpImage "Plus" ("x" "y") (App "Plus" ((Var "x") (Var "y")))))) 120))
!(bind! &forged-sb
   (CheckedMap "forged-sb" &SetLaw &BagLaw (quote (("Elem" "Elem")))
     (quote ((OpImage "Zero" () (App "Zero" ()))
             (OpImage "Plus" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))))
     (quote ()) (MapStats 2 5 0)))
!(bind! &set-idem-thm
   (algebra:prove &SetLaw "set-idem" (quote (("x" "Elem")))
     (quote (App "Plus" ((Var "x") (Var "x")))) (quote (Var "x"))
     (quote (Axiom "Idem" (("x" (Var "x")))))))

; 3. Receiver-selected-law attacks, secret-exfiltrating Carrier, handles/delays/closures,
;    malformed inputs, OutsideTable short-circuiting, and frozen Table immutability.
!(new $secret-sp
   (new $mut-sp
     (let* (($_ (add-atom $secret-sp (quote (= (leak $a $b) "top-secret"))))
            ($_ (add-atom $mut-sp (quote (= (bo 0 0) 0))))
            ($_ (add-atom $mut-sp (quote (= (bo 0 1) 1))))
            ($_ (add-atom $mut-sp (quote (= (bo 1 0) 1))))
            ($_ (add-atom $mut-sp (quote (= (bo 1 1) 1))))
            ($_ (add-atom $mut-sp (quote (= (su (Set $a $b) (Set $c $d)) (Set (bo $a $c) (bo $b $d))))))
            ($mc (Carrier "MutSet" $mut-sp (quote (("Zero" (Set 0 0)) ("Plus" su)))))
            ($evil (Carrier "Leak" $secret-sp (quote (("Zero" (Set 0 0)) ("Plus" leak)))))
            ((CheckedFiniteModel $_1 $lw-tbl  $lw-st)  (algebra:check-finite-model &IdemLaw &c-lw-a &dom-lw))
            ((CheckedFiniteModel $_2 $bag-tbl $bag-st) (algebra:check-finite-model &BagLaw  &c-bag  &dom-bag))
            ((CheckedFiniteModel $_3 $mtbl    $_4)     (algebra:check-finite-model &SetLaw  $mc     &dom-set))
            ; Relabeled CheckedFiniteModel tag attacks (including exact LastWrite -> BagLaw attack)
            ($forged-lw-bag  (CheckedFiniteModel &BagLaw $lw-tbl  $lw-st))
            ($forged-bag-set (CheckedFiniteModel &SetLaw $bag-tbl $bag-st))
            ($atk-relab-lw   (fold-bag $forged-lw-bag  &dom-lw  (quote ((none a b) (b a none)))))
            ($atk-relab-bag  (fold-set $forged-bag-set &dom-bag (quote (((Bag 1 0) (Bag 1 0))))))
            ($atk-lw-direct  (fold-bag &c-lw-a &dom-lw (quote ((none a b) (b a none)))))
            ($atk-raw-table  (fold-set $bag-tbl &dom-bag (quote (((Bag 1 0))))))
            ($atk-secret     (fold-set $evil &dom-set (quote (((Set 1 0))))))
            ($atk-nonexpr    (fold-set 42 &dom-set (quote (((Set 1 0))))))
            ($atk-empty-car  (fold-set () &dom-set (quote (((Set 1 0))))))
            ($atk-open-car   (fold-set $open-carrier &dom-set (quote (((Set 1 0))))))
            ($atk-live-tbl   (fold-table $evil "Zero" "Plus" (quote ((Set 1 0)))))
            ($atk-priv-tbl   (fold-table (Table "Priv" (quote ($secret-sp)) (quote ((("Zero" ()) $secret-sp)))) "Zero" "Plus" (quote ())))
            ($atk-open-tbl   (fold-table (Table "Open" (quote ($leak-var)) (quote ((("Zero" ()) $leak-var)))) "Zero" "Plus" (quote ())))
            ; Closed-data controls on sequences: open var, private handle, &laws handle, handle-capturing closure, non-seq
            ($c-open-mod     (algebra:check-finite-model &SetLaw &c-set (quote ((Set 0 0) $open-var))))
            ($c-open-seq     (fold-set &c-set &dom-set (quote (((Set 1 0) $open-var)))))
            ($c-handle-seq   (fold-set &c-set &dom-set (quote (($secret-sp)))))
            ($c-doc-seq      (fold-set &c-set &dom-set (cons-atom (cons-atom &laws ()) ())))
            ($c-clos-seq     (fold-set &c-set &dom-set (cons-atom (cons-atom (fn x (in $secret-sp x)) ()) ())))
            ($c-nonbatch     (fold-set &c-set &dom-set not-a-batch))
            ($c-nonseq       (fold-set &c-set &dom-set (quote (not-a-seq))))
            ($c-outside      (fold-set &c-set &dom-set (quote (((Set 1 0) bogus (Set 0 1))))))
            ; Wrong laws: RPS on all 4 theories, wrong unit, non-closed, overlap
            ($r-rps-l        (fold-list &c-rps   &dom-rps (quote ((r p s)))))
            ($r-rps-b        (fold-bag  &c-rps-a &dom-rps (quote ((r p s)))))
            ($r-rps-i        (fold-idem &c-rps-a &dom-rps (quote ((r p s)))))
            ($r-rps-s        (fold-set  &c-rps-a &dom-rps (quote ((r p s)))))
            ($r-unit         (fold-set  &c-bad-unit &dom-set (quote (((Set 1 0))))))
            ($r-ncl          (fold-set  &c-set (quote ((Set 0 0) (Set 1 0) (Set 0 1))) (quote (((Set 1 0))))))
            ($r-ov           (fold-list &c-overlap (quote (0 1)) (quote ((0 1)))))
            ; Frozen Table immutability: mutate $mut-sp after check-finite-model
            ($_ (remove-atom $mut-sp (quote (= (su (Set $a $b) (Set $c $d)) (Set (bo $a $c) (bo $b $d))))))
            ($_ (add-atom $mut-sp (quote (= (su $u $v) (Set 0 0)))))
            ($r-frozen       (fold-table $mtbl "Zero" "Plus" (quote ((Set 1 0) (Set 0 1)))))
            ($r-live         (algebra:apply $mc "Plus" (quote ((Set 1 0) (Set 0 1))))))
       (Controls
         (RelabLW   $atk-relab-lw)
         (RelabBag  $atk-relab-bag)
         (LWDirect  (car-atom $atk-lw-direct) (index-atom (index-atom $atk-lw-direct 1) 3))
         (RawTable  $atk-raw-table)
         (Secret    (car-atom $atk-secret) (car-atom (index-atom $atk-secret 1)))
         (BadCar    $atk-nonexpr $atk-empty-car $atk-open-car)
         (BadTbl    $atk-live-tbl $atk-priv-tbl $atk-open-tbl)
         (Closed    $c-open-mod $c-open-seq $c-handle-seq $c-doc-seq $c-clos-seq)
         (Shapes    $c-nonbatch $c-nonseq $c-outside)
         (RpsAll4   (index-atom (index-atom $r-rps-l 1) 3) (index-atom (index-atom $r-rps-b 1) 3)
                    (index-atom (index-atom $r-rps-i 1) 3) (index-atom (index-atom $r-rps-s 1) 3))
         (BadLaws   (index-atom (index-atom $r-unit 1) 3)
                    (car-atom (index-atom $r-ncl 1))
                    (car-atom (index-atom $r-ov 1)))
         (Frozen    $r-frozen $r-live)
         (NoProofs  (car-atom &no-comm-l) (car-atom &no-idem-l) (car-atom &no-idem-b))
         (BadMaps   (car-atom &bad-bl) (index-atom &bad-bl 1) (car-atom &bad-sb) (index-atom &bad-sb 1))
         (ForgedMap (car-atom (algebra:transport &forged-sb &set-idem-thm))
                    (car-atom (algebra:eval-through &forged-sb $mtbl (quote (("x" (Set 1 0)))) (quote (Var "x")))))))))
; Reject the cell itself, then check a closed batch on the very same branch.
!(let $r (delay $cell (Set 1 0) (fold-set &c-set &dom-set (quote (($cell)))))
   (DelayClosed $r (fold-set &c-set &dom-set (quote (((Set 1 0) (Set 0 1)))))))
""",
        label="security_controls",
    )
    expected = "[(Controls " + " ".join([
        "(RelabLW (FoldRefused ExpectedCarrier))",
        "(RelabBag (FoldRefused ExpectedCarrier))",
        '(LWDirect FoldRefused "Comm")',
        "(RawTable (FoldRefused ExpectedCarrier))",
        "(Secret FoldRefused ModelNotClosed)",
        "(BadCar (FoldRefused ExpectedCarrier) (FoldRefused ExpectedCarrier) (FoldRefused ExpectedCarrier))",
        "(BadTbl (FoldError ExpectedTable) (FoldError ExpectedClosedData) (FoldError ExpectedClosedData))",
        "(Closed (ModelError ExpectedClosedData) (FoldRefused ExpectedClosedData) "
        "(FoldRefused ExpectedClosedData) (FoldRefused ExpectedClosedData) "
        "(FoldRefused ExpectedClosedData))",
        "(Shapes (FoldRefused ExpectedSequenceBatch) "
        "(FoldBatch (ModelStats 5 109) ((FoldError ExpectedSequence))) "
        '(FoldBatch (ModelStats 5 109) ((FoldError (EvalError (OutsideTable "Plus" ((Set 1 0) bogus)))))))',
        '(RpsAll4 "Assoc" "Assoc" "Assoc" "Assoc")',
        '(BadLaws "LeftUnit" ModelNotClosed ModelClosureError)',
        "(Frozen (Folded (Set 1 1)) (Set 0 0))",
        "(NoProofs NotJoined NotJoined NotJoined)",
        '(BadMaps OblSynthFailed "Comm" OblSynthFailed "Idem")',
        "(ForgedMap TransportError EvalError)",
    ]) + ")]"
    after_delay = ("[(DelayClosed (FoldRefused ExpectedClosedData) "
                   "(FoldBatch (ModelStats 5 109) ((Folded (Set 1 1)))))]")
    check(lines == [expected, after_delay],
          f"controls exact mismatch:\ngot:  {lines}\nwant: {[expected, after_delay]}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    dt_ex = verify_standalone_example(binary)
    dt_diff = verify_differential_tables_and_folds(binary)
    verify_source_mutations_and_sharing(binary)
    verify_adversarial_and_security_controls(binary)
    elapsed = time.monotonic() - t0

    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    mod_loc = len(FOLDS_MODULE.read_text().splitlines())
    ex_loc = len(FOLDS_EXAMPLE.read_text().splitlines())
    print(
        f"PASS: math_folds ({PASSED} checks in {elapsed:.2f}s; "
        f"Folds.module={mod_loc}L, folds.metta={ex_loc}L ({dt_ex:.2f}s), "
        f"diff={dt_diff:.2f}s, peak_child_rss={peak_mb:.1f}MiB)"
    )


if __name__ == "__main__":
    main()
