#!/usr/bin/env python3
"""Randomized differential check for activation frame-direct structural readers.

Verifies the Part C law:
    frame-direct result == materialize-then-call result == freshening reference

across all 6 table entries (get-metatype, size-atom, car-atom, cdr-atom, ==,
cons-atom) plus nested call-operand combinations, over generated terms spanning:
  - shared DAGs with open variables
  - open variables (caller and activation-local)
  - empty ()
  - nested expressions (including ints/floats/bools/strings/symbols/resolve-name)
  - repeated locals (sharing within one activation, distinctness across firings)
  - open-cons cells (unbound tail and non-list tail)
  - CeTTa List forms via (library list)

Also checks escapes (returned answers, space writes, println! effect operands)
and backtracking rollback with the reader reference
(CETTA_PETTA_ACTIVATION_STRUCTURAL_READER_REFERENCE=1) and by default (unset,
with and without COLLECT_STRESS=1), for both tier=0 and tier=1.
"""

from __future__ import annotations

import argparse
import os
import random
import re
import subprocess
import sys
import tempfile

VAR_RE = re.compile(r"\$[A-Za-z0-9_#-]+")


def alpha_normalize_line(line: str) -> str:
    mapping: dict[str, str] = {}

    def repl(match: re.Match[str]) -> str:
        tok = match.group(0)
        if tok not in mapping:
            mapping[tok] = f"$A{len(mapping)}"
        return mapping[tok]

    return VAR_RE.sub(repl, line)


def alpha_normalize(text: str) -> list[str]:
    return [alpha_normalize_line(ln) for ln in text.splitlines()]


def gen_term(rng: random.Random, depth: int, allow_list: bool) -> str:
    if depth <= 0:
        choice = rng.choice([
            "empty", "sym", "int", "float", "bool", "str",
            "caller_var", "local_var", "local_var2", "resolve_name",
        ])
        if choice == "empty":
            return "()"
        if choice == "sym":
            return rng.choice(["Foo", "Bar", "Nil", "x", "y"])
        if choice == "int":
            return rng.choice(["0", "1", "2", "42"])
        if choice == "float":
            return rng.choice(["1.0", "2.5"])
        if choice == "bool":
            return rng.choice(["True", "False"])
        if choice == "str":
            return rng.choice(['"hi"', '""'])
        if choice == "caller_var":
            return rng.choice(["$o1", "$o2"])
        if choice == "local_var":
            return "$loc1"
        if choice == "local_var2":
            return "$loc2"
        return "(resolve-name (quote &self))"

    shape = rng.choice([
        "expr", "shared_dag", "repeated_local", "open_cons_var",
        "open_cons_atom", "list_form" if allow_list else "expr",
        "var_headed", "empty", "nested_pair",
    ])
    if shape == "empty":
        return "()"
    if shape == "repeated_local":
        tag = rng.choice(["Rep", "Pair", "Twin"])
        return f"({tag} $loc1 $loc1)"
    if shape == "shared_dag":
        sub = gen_term(rng, depth - 1, allow_list)
        return f"(let $sh {sub} (Dag $sh (Box $sh) $sh))"
    if shape == "open_cons_var":
        hd = gen_term(rng, depth - 1, allow_list)
        return f"(cons-atom {hd} $otail)"
    if shape == "open_cons_atom":
        hd = gen_term(rng, depth - 1, allow_list)
        tl = rng.choice(["42", "TailSym", "True"])
        return f"(cons-atom {hd} {tl})"
    if shape == "list_form":
        n = rng.randint(0, 3)
        if n == 0:
            return "(list:from ())"
        elems = " ".join(gen_term(rng, depth - 1, False) for _ in range(n))
        return f"(list:from ({elems}))"
    if shape == "var_headed":
        a = gen_term(rng, depth - 1, allow_list)
        return f"($loc1 {a})"
    if shape == "nested_pair":
        a = gen_term(rng, depth - 1, allow_list)
        b = gen_term(rng, depth - 1, allow_list)
        return f"(P {a} {b})"
    n = rng.randint(1, 4)
    head = rng.choice(["A", "B", "Node", "Cons"])
    elems = " ".join(gen_term(rng, depth - 1, allow_list) for _ in range(n - 1))
    return f"({head} {elems})" if elems else f"({head})"


def build_batch_program(
    rng: random.Random,
    batch_id: int,
    cases_per_batch: int,
    with_effects: bool,
) -> str:
    lines: list[str] = [
        "!(import! &self (library list))",
        "!(bind! &esc (new-space))",
    ]
    if with_effects:
        lines.append("!(bind! &st (new-state 0))")

    # Shared structural observer entered via activation-frame reads (with or
    # without state mutation).
    # (state mutation + println!) activation, reading $t and $u through all 6
    # table entries plus nested calls and escaping to space + answer.
    eff_prefix = (
        "($_st (change-state! &st (+ (get-state &st) 1)))\n"
        "          ($_pr (println! (Eff $cid (get-metatype $t) (car-atom $t))))\n"
        if with_effects
        else ""
    )
    lines.append(
        f"""
(= (obs-{batch_id} $cid $t $u $o1 $o2)
   (let* ({eff_prefix}
          ($mt (get-metatype $t))
          ($mu (get-metatype $u))
          ($ml (get-metatype $loc1))
          ($st (size-atom $t))
          ($su (size-atom $u))
          ($ct (car-atom $t))
          ($rt (cdr-atom $t))
          ($cu (car-atom $u))
          ($ru (cdr-atom $u))
          ($eq-tu (== $t $u))
          ($eq-tt (== $t $t))
          ($eq-empty (== $t ()))
          ($eq-ll (== $loc1 $loc1))
          ($eq-l12 (== $loc1 $loc2))
          ($eq-mt (== (get-metatype $t) Expression))
          ($eq-sz (== (size-atom $t) (size-atom $u)))
          ($cadr (car-atom (cdr-atom $t)))
          ($cddr (cdr-atom (cdr-atom $t)))
          ($cons-pair (cons-atom ($loc1 $loc1) $t))
          ($cons-rec (cons-atom (car-atom $t) (cdr-atom $t)))
          ($_w (add-atom &esc (Esc $cid $ct $rt $cons-pair))))
     (Res $cid $mt $mu $ml $st $su $ct $rt $cu $ru
          $eq-tu $eq-tt $eq-empty $eq-ll $eq-l12 $eq-mt $eq-sz
          $cadr $cddr $cons-pair $cons-rec)))

(= (rb-{batch_id} $t $o1)
   (let $_ (get-metatype $t)
     (superpose
       ((let* (($loc1 Bad) (1 2)) Never)
        (let* (($h (car-atom (Pair $loc1 $t)))
               ($r (cdr-atom (Pair $loc1 $t)))
               ($m (get-metatype $h)))
          (Rb $m $h $r (== $h $loc1)))))))
"""
    )

    for c in range(cases_per_batch):
        t1 = gen_term(rng, rng.randint(1, 3), True)
        t2 = gen_term(rng, rng.randint(1, 3), True)
        # Construct terms inside a caller activation so $t and $u arrive both as
        # contextual and materialized/shared DAG values.
        lines.append(
            f"""
(= (mk-{batch_id}-{c} $o1 $o2)
   (let* (($t {t1})
          ($u {t2}))
     (obs-{batch_id} {c} $t $u $o1 $o2)))
!(mk-{batch_id}-{c} $q1_{c} $q2_{c})
!(collapse (rb-{batch_id} {gen_term(rng, 2, True)} $qr_{c}))
"""
        )

    # Space-escape readback + distinctness check across two cases
    lines.append(
        f"""
!(let* (((Esc 0 $c0 $r0 $p0) (match &esc (Esc 0 $x0 $y0 $z0) (Esc 0 $x0 $y0 $z0)))
        ((Esc 1 $c1 $r1 $p1) (match &esc (Esc 1 $x1 $y1 $z1) (Esc 1 $x1 $y1 $z1))))
   (EscCheck (get-metatype $p0) (size-atom $p0) (== $p0 $p0) (== $p0 $p1)
             (car-atom $p0) (car-atom $p1)))
"""
    )
    return "\n".join(lines)


def build_targeted_edge_program() -> str:
    """Explicit negative/corner controls for every subtle semantic edge."""
    return r"""
!(import! &self (library list))
!(bind! &esc2 (new-space))
!(bind! &st2 (new-state 0))

; 1. Int vs Float, NaN-free numbers, symbols, bools, strings, empty (), open vars
(= (edge-eq $a $b $o)
   (let $_ (get-metatype $loc)
     (EqOut (== $a $b) (== $a $a) (== $b $b) (== $loc $loc) (== $loc $loc2)
            (== $a ()) (== $a $loc))))
!(edge-eq 1 1.0 $o1)
!(edge-eq 1 2 $o2)
!(edge-eq () () $o3)
!(edge-eq (A $x) (A $x) $o4)
!(edge-eq (A $x) (A $y) $o5)
!(edge-eq (list:from (1 2)) (1 2) $o6)
!(edge-eq (list:from (1 2)) (list:from (1 2)) $o7)
!(edge-eq (cons-atom 1 $t) (cons-atom 1 $t) $o8)
!(edge-eq (cons-atom 1 (2)) (1 2) $o9)

; 2. Shared DAG equality, size, car, cdr, metatype, cons without copying
(= (mk-d $n)
   (if (<= $n 0) (Leaf $v)
     (let $s (mk-d (- $n 1)) (Tri $s (Box $s) $s))))
(= (dag-ops $d $o)
   (let* (($_ (change-state! &st2 (+ (get-state &st2) 1)))
          ($mt (get-metatype $d))
          ($sz (size-atom $d))
          ($hd (car-atom $d))
          ($tl (cdr-atom $d))
          ($c2 (car-atom (cdr-atom $d)))
          ($eq-self (== $d $d))
          ($eq-empty (== $d ()))
          ($prep (cons-atom ($loc $loc) $tl))
          ($_w (add-atom &esc2 (DagEsc $hd $c2 (car-atom $prep)))))
     (DagOut $mt $sz $hd (size-atom $tl) (get-metatype $c2) $eq-self $eq-empty (size-atom $prep))))
!(let $d (mk-d 4) (dag-ops $d $o10))

; 3. Post-escape variable sharing and cross-activation distinctness under car/cdr/cons
(= (proj-escape $tag $o)
   (let* (($_ (change-state! &st2 (+ (get-state &st2) 1)))
          ($pair (Pair ($loc $loc) (Tail $loc)))
          ($h (car-atom $pair))
          ($r (cdr-atom $pair))
          ($c (cons-atom $h $r))
          ($_w (add-atom &esc2 (ProjEsc $tag $h $r))))
     (ProjOut $tag $h $r $c)))
!(let* (((ProjOut one ($a1 $a2) ((Tail $a3)) $c1) (proj-escape one $o11))
        ((ProjOut two ($b1 $b2) ((Tail $b3)) $c2) (proj-escape two $o12))
        ($mb-before (get-metatype $b1))
        ($a1 777)
        ($mb-after (get-metatype $b1))
        ($b2 888))
   (ProjCheck $a2 $a3 $mb-before $mb-after $b1 $b3 (size-atom $c1) (size-atom $c2)))

; 4. List forms (empty, singleton, multi-element, open elements)
(= (list-ops $xs $o)
   (let $_ (get-metatype $xs)
     (ListOut (get-metatype $xs) (size-atom $xs) (car-atom $xs) (cdr-atom $xs)
              (get-metatype (cdr-atom $xs)) (cons-atom Z $xs) (get-metatype (cons-atom Z $xs)))))
!(list-ops (list:from ()) $o13)
!(list-ops (list:from (10)) $o14)
!(list-ops (list:from (10 $v 30)) $o15)

; 5. Open-cons and non-sequence values (symbols, ints, empty (), resolve-name)
(= (misc-ops $x $o)
   (let $_ (get-metatype $x)
     (MiscOut (get-metatype $x) (size-atom $x) (car-atom $x) (cdr-atom $x))))
!(misc-ops () $o16)
!(misc-ops Sym $o17)
!(misc-ops 42 $o18)
!(misc-ops (cons-atom Head $open_t) $o19)
!(misc-ops (cons-atom Head 99) $o20)
!(misc-ops (resolve-name (quote &self)) $o21)

; 6. Live program edit inside an activation before structural reader operand
(= (live-before-sr $o)
   (let $_ (add-atom &self (= (late-sr 1) (A B C)))
     (LiveSR (get-metatype (late-sr 1)) (size-atom (late-sr 1))
             (car-atom (late-sr 1)) (cdr-atom (late-sr 1)))))
!(live-before-sr $o22)
"""


def run_cetta(
    cetta: str,
    prog_path: str,
    ref: int,
    tier: int,
    stress: int,
    timeout: int = 30,
) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["CETTA_OPEN_EQUATIONS_REFERENCE"] = str(tier)
    if ref:
        env["CETTA_PETTA_ACTIVATION_STRUCTURAL_READER_REFERENCE"] = "1"
    else:
        env.pop("CETTA_PETTA_ACTIVATION_STRUCTURAL_READER_REFERENCE", None)
    if stress:
        env["CETTA_PETTA_COLLECT_STRESS"] = "1"
    else:
        env.pop("CETTA_PETTA_COLLECT_STRESS", None)
    proc = subprocess.run(
        [cetta, "--lang", "petta", "--profile", "extended", prog_path],
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def check_program(cetta: str, name: str, source: str, tiers: list[int],
                  expected: list[str] | None = None) -> int:
    with tempfile.NamedTemporaryFile("w", suffix=".metta", delete=False) as tf:
        tf.write(source)
        path = tf.name
    checks = 0
    try:
        routes = [
            ("reader-ref", 1, 0),
            ("default", 0, 0),
            ("default stress", 0, 1),
        ]
        for tier in tiers:
            baseline_norm: list[str] | None = None
            baseline_raw = ""
            for label, ref, stress in routes:
                rc, out, err = run_cetta(cetta, path, ref, tier, stress)
                if rc != 0:
                    sys.stderr.write(
                        f"FAIL [{name} tier={tier} {label}]: rc={rc}\nstderr:\n{err}\n"
                    )
                    raise SystemExit(1)
                norm = alpha_normalize(out)
                if expected is not None and norm != expected:
                    raise SystemExit(
                        f"FAIL [{name} tier={tier} {label}]: got {norm!r}, expected {expected!r}"
                    )
                if baseline_norm is None:
                    baseline_norm = norm
                    baseline_raw = out
                elif norm != baseline_norm:
                    sys.stderr.write(
                        f"DIVERGENCE [{name} tier={tier} {label}] vs reader-ref!\n"
                    )
                    for idx, (a, b) in enumerate(zip(baseline_norm, norm), 1):
                        if a != b:
                            sys.stderr.write(
                                f"  line {idx}:\n    reader-ref: {a}\n    {label}: {b}\n"
                            )
                            break
                    if len(baseline_norm) != len(norm):
                        sys.stderr.write(
                            f"  line counts: reader-ref={len(baseline_norm)} vs {label}={len(norm)}\n"
                        )
                    sys.stderr.write(f"  raw reader-ref len={len(baseline_raw)} raw {label} len={len(out)}\n")
                    raise SystemExit(1)
                checks += 1
    finally:
        os.unlink(path)
    return checks


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--seed", type=int, default=20261214)
    ap.add_argument("--batches", type=int, default=10)
    ap.add_argument("--cases-per-batch", type=int, default=8)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    total_runs = 0
    total_cases = 0

    # The imported equation forwards its module to a structured pattern.
    # An unrelated caller binding must never decide whether that pattern fits.
    total_runs += check_program(args.cetta, "scoped_shape", """
!(import! &self (library tcalc_gslt_read))
!(let $unused other (gslt:entry-of (gmodule LNil "ABC" LNil noentry) "Middle"))
!(let $unused (gmodule p q r s) (gslt:entry-of (gmodule LNil "ABC" LNil noentry) "Middle"))
""", [0, 1], ["true", '(gentry (LCons "Middle" LNil) LNil)', '(gentry (LCons "Middle" LNil) LNil)'])
    total_cases += 2

    total_runs += check_program(
        args.cetta, "targeted_edges", build_targeted_edge_program(), [0, 1]
    )
    total_cases += 22

    # Projecting a sequence can deliver a callable, a repeated coordinate
    # or a held value. The last event comes from the bound binder head,
    # whose call must survive even when its pattern eventually fails.
    total_runs += check_program(args.cetta, "projection_spine", """
!(bind! &events (new-space))
(= (emit $x) (let $_ (add-atom &events (event $x)) (sent $x)))
(= (twice $x) (gave-left $x))
(= (twice $x) (gave-right $x))
(= (split $s) (if (== $s ()) skip
   (let (($a $b) $tail) ((car-atom $s) (cdr-atom $s))
      (result $a $b $tail))))
(= (share $s) (if (== $s ()) skip
   (let (($a $a) $tail) ((car-atom $s) (cdr-atom $s))
      (result $a $tail))))
(= (apply-split $s) (if (== $s ()) skip ((car-atom $s) (cdr-atom $s))))
(= (reverse-split $s) (if (== $s ()) skip ((cdr-atom $s) (car-atom $s) (cdr-atom $s))))
(= (mixed $s $t) (if (== $s ()) skip ((car-atom $s) (cdr-atom $t))))
(= (bound $h $s) (if (== $s ()) skip
   (let ($h $x) ((car-atom $s) (cdr-atom $s)) $x)))
!(split ((a b) c d))
!(split ((a $v) $v d))
!(share ((a b) c))
!(share ((a a) c))
!(share ((a $z) $z))
!(split (superpose (((a b) c) ((a b) c) ((e f) g))))
!(apply-split (quote (twice a b)))
!(apply-split (quote (emit k)))
!(reverse-split ((a $k) $k b))
!(mixed ((a b) c) (other d e))
!(bound emit ((a b) c d))
!(collapse (match &events (event $w) $w))
""", [0, 1], [
        "(result a b (c d))", "(result a $A0 ($A0 d))", "(result a (c))",
        "(result a (a))", "(result a b (c))", "(result a b (c))", "(result e f (g))",
        "(gave-left (a b))", "(gave-right (a b))", "(sent (k))",
        "(($A0 b) (a $A0) ($A0 b))", "((a b) (d e))", "((k) $A0)",
    ])
    total_cases += 13

    # Open values keep the activation reader in play. The two projections
    # read different variables. In the last call the earlier let has put a
    # function in the binder's head position, so the failing match must
    # still execute that function once.
    total_runs += check_program(args.cetta, "projection_refusals", """
!(bind! &events (new-space))
(= (emit $x) (let $_ (add-atom &events (event $x)) (sent $x)))
(= (mixed $s $t) (if (== $s ()) skip ((car-atom $s) (cdr-atom $t))))
(= (bind-head $s $f) (if (== $s ()) skip
   (let $h (car-atom $f)
     (let (($h $x) $q) ((car-atom $s) (cdr-atom $s)) $x))))
!(mixed ((a b) $u c) (other $u e))
!(mixed ((a $u) b c) (other d e))
!(bind-head ((a $u) c d) (quote (emit)))
!(collapse (match &events (event $w) $w))
""", [0, 1], ["((a b) ($A0 e))", "((a $A0) (d e))", "($A0)"])
    total_cases += 3

    for b in range(args.batches):
        with_effects = (b % 2 == 1)
        src = build_batch_program(rng, b, args.cases_per_batch, with_effects)
        total_runs += check_program(
            args.cetta, f"rand_batch_{b}_eff{int(with_effects)}", src, [0, 1]
        )
        total_cases += args.cases_per_batch

    print(
        f"PASS: structural-reader randomized differential "
        f"(seed={args.seed}, {total_cases} cases across {args.batches + 4} programs, "
        f"{total_runs} route executions across reader-ref/default/default+stress, tier=0/1)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
