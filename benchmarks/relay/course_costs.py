#!/usr/bin/env python3
"""Isolate course declaration-frame, discovery and replay costs, and test sharing.

Measures QTree family-course readings over one immutable declaration and one
changed subject using existing Relay operations only.

Conditions for comparing the measurements
- Every shared route is verified before timing against independent
  interface:course on the exact stamp, head, accepted arguments and full
  argument domain list, with return types proved definitionally equal in the
  module (type:equal at Sort 0 and matching normal forms).
- factored-full (S1, strict GSLT comparability): certifies every prefix course
  via interface:course without unfolding AskType, proves all subject
  type-normalizations once via a shared interface:translate-one Refl equality
  bundle at Sort 0, and proves every query suffix via closed ExplicitPaths
  questions. Rejects head/prefix aliasing identically to independent.
- factored-native-prefix (S2, relaxed prefix trust): replaces the separate
  prefix courses with a single interface:translate-one typing bundle proving
  each folded prefix application has its normalized type, paired with
  receiver-side native type:spine domain extraction and stamp check on both
  discovery and replay, plus closed ExplicitPaths questions for every suffix.
  Because the GSLT Translation pins only the folded applied term, it does not
  independently reject head/prefix aliasing without the native type:spine check.
- Changed-subject, changed-declaration, bundle-tampering and aliasing controls
  are verified before timing.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_branch_questions import EXAMPLE
from transport_support import ROOT, check, measure_cmd


BASE_SOURCE = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0]
QTREE_HEAD = BASE_SOURCE.split("(: AskType", 1)[0]

HELPERS = """
!(import! &self relay (reverse))
!(import! &self interface)
!(import! &self theory)
!(import! &self principle)
!(import! &self judgment)

(= (norm-type $m $t)
   (let (Judged $k $q (Normal $s $nf)) (math:review $m (quote (type:normal $t))) $nf))
(= (fields-of $xs)
   (foldl-atom (reverse $xs) NoFields $tail $x (quote (Field $x $tail))))
(= (unfields $fs)
   (case $fs
     ((NoFields ())
      ((Field $x $rest) (cons-atom $x (unfields $rest))))))
(= (list-append $xs $ys)
   (foldl-atom (reverse $xs) $ys $acc $x (cons-atom $x $acc)))
(= (fold-app $h $xs)
   (foldl-atom $xs $h $g $x (quote (App $g $x))))
(= (spine-domains $m $h $xs)
   (let (Judged $k $q (Spine $path $T Done)) (math:review $m (quote (type:spine $h $xs)))
     (SpineInfo $k (map-atom $path $s (judgment:domain $s)) $T)))
(= (same-type $m $a $b)
   (case (math:review $m (quote (type:equal (Sort 0) $a $b)))
     (((Judged $k $q (Equal (Sort 0))) True) ($bad False))))
(= (factor-suffix $B $suf $budget)
   (let $fs (fields-of $suf)
     (theory:select-shared ExplicitPaths (quote (questions Here $B $fs)) $budget)))
(= (replay-suffix $B $suf $ds $U $pf $budget)
   (let* (($fs (fields-of $suf)) ($dfs (fields-of $ds)))
     (theory:replay ExplicitPaths (quote (questions Here $B $fs $dfs $U)) $pf $budget)))
"""

CHANGED_SUBJECT = """
!(bind! &t-branch-alt
   (quote (branch (succ zero) (fn c Nat (step zero (succ (succ c)) (leaf (succ (succ (succ c)))))))))
!(bind! &args-br-alt
   (let* (($t &t-branch-alt) ($w &w3)) (quote ((succ (succ zero)) $t (succ zero) $w))))
"""

TREE = BASE_SOURCE + HELPERS + CHANGED_SUBJECT


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def witness(n):
    k = nat(n)
    return f"(Pair {k} (Refl {k}))"


def run_program(binary, source):
    with tempfile.TemporaryDirectory() as tmpdir:
        script = Path(tmpdir) / "probe.metta"
        script.write_text(source)
        proc = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", str(script)],
            cwd=ROOT, text=True, capture_output=True, timeout=180,
        )
        check(proc.returncode == 0 and not proc.stderr,
              f"rc={proc.returncode} stderr={proc.stderr[:300]} stdout={proc.stdout[:300]}")
        return proc.stdout.splitlines()


def measure_program(binary, source, runs, expected_lines):
    with tempfile.TemporaryDirectory() as tmpdir:
        script = Path(tmpdir) / "bench.metta"
        script.write_text(source)
        cmd = [str(binary), "--quiet", "--lang", "relay", str(script)]
        return measure_cmd(cmd, runs, expected_lines)


def serialize_bytes(binary, source_with_expr):
    lines = run_program(binary, source_with_expr)
    check(len(lines) == 1, f"expected 1 serialized line, got {len(lines)}")
    text, = json.loads(lines[0])
    return len(text.encode())


def proof_anatomy(binary):
    theory_lines = run_program(binary, "!(import! &self theory)\n!(theory:text ScopedEquations)\n")
    theory_text, = json.loads(theory_lines[-1])
    rule_names = re.findall(r"(?m)^\(infer\s+([A-Za-z0-9_:-]+)", theory_text)
    check(len(rule_names) > 200, f"unexpected ScopedEquations rule count: {len(rule_names)}")

    probes = (
        ("args-leaf (Using ())", "(interface:course &m &head &args-leaf 2000000)"),
        ("args-leaf (Using AskType)", "(interface:course &m &head &args-leaf (Using (AskType)) 2000000)"),
        ("args-br2 (Using AskType)", "(interface:course &m &head &args-br2 2000000)"),
    )
    rows = []
    for label, expr in probes:
        lines = run_program(binary, TREE + f"""
!(let (Reviewed $k $c (Using $u $s $p)) {expr}
   (let* (($hdr (car-atom (cdr-atom $p)))
          ($rows (cdr-atom (cdr-atom $p)))
          ($tags (unique-atom (map-atom $rows $r (car-atom $r))))
          ($steps (map-atom $rows $r
                    (if (== (car-atom $r) inference)
                        (Step (index-atom $r 2) (cdr-atom (index-atom $r 4)))
                        (Assump)))))
     (Anatomy (car-atom $hdr) (size-atom $rows) $tags $steps)))
""")
        raw = lines[-1]
        m = re.match(r"^\[\(Anatomy terms (\d+) \(([^)]*)\) \((.*)\)\)\]$", raw)
        check(m is not None, f"unexpected anatomy output for {label}: {raw[:160]}")
        n_rows = int(m.group(1))
        tags = set(m.group(2).split())
        check(tags <= {"inference", "assumption"}, f"unexpected row tags in {label}: {tags}")
        steps = re.findall(r"\(Step (\d+) \(([^)]*)\)\)|\(Assump\)", m.group(3))
        check(len(steps) == n_rows, f"step parse count mismatch in {label}: {len(steps)} vs {n_rows}")

        rnames = []
        parents = []
        for rid, ps in steps:
            if rid:
                idx = int(rid)
                check(0 <= idx < len(rule_names), f"rule id out of range in {label}: {idx}")
                rnames.append(rule_names[idx])
                p_list = [int(x) for x in ps.split()] if ps.strip() else []
                for p in p_list:
                    check(1 <= p <= n_rows, f"parent index out of range in {label}: {p}")
                parents.append(p_list)
            else:
                rnames.append("assumption")
                parents.append([])

        ask_ids = [i for i, n in enumerate(rnames) if n == "AskClient"]
        check(len(ask_ids) == 1, f"expected unique AskClient in {label}, got {len(ask_ids)}")
        ask_idx = ask_ids[0]
        spine_ids = {i for i, n in enumerate(rnames) if n.startswith("Observe") or n == "ReadInputs"}

        # Derivation rows are 1-indexed in parent links.
        def ancestors(idx):
            seen, stack = set(), [idx]
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                seen.add(cur)
                for p in parents[cur]:
                    stack.append(p - 1)
            return seen

        ask_steps = ancestors(ask_idx)
        check(not (ask_steps & spine_ids), f"AskClient overlaps spine in {label}")
        elim_op = [i for i, n in enumerate(rnames) if n == "ObserveOperation"]
        body_op = [i for i, n in enumerate(rnames) if n == "ObserveBody"]
        check(len(elim_op) <= 1 and len(body_op) <= 1,
              f"unexpected ObserveOperation/ObserveBody counts in {label}: {len(elim_op)}, {len(body_op)}")
        elim_anc = ancestors(parents[elim_op[0]][0] - 1) if elim_op else set()
        body_anc = (ancestors(parents[body_op[0]][0] - 1) | ancestors(parents[body_op[0]][1] - 1)
                    if body_op else set())
        check(not (elim_anc & body_anc) and not (elim_anc & ask_steps) and not (body_anc & ask_steps)
              and not (elim_anc & spine_ids) and not (body_anc & spine_ids),
              f"overlapping proof subtrees in {label}")

        frame_steps = set(range(n_rows)) - ask_steps - spine_ids
        check((elim_anc | body_anc) <= frame_steps, f"frame subtrees outside frame_steps in {label}")
        proof_bytes = serialize_bytes(binary, TREE + f"""
!(let (Reviewed $k $c (Using $u $s $p)) {expr}
   (source:write metta (Source (Record $p))))
""")
        rows.append((label, n_rows, len(frame_steps), len(elim_anc), len(body_anc),
                     len(ask_steps), len(spine_ids), proof_bytes))
    return rows


def verify_comparability_and_refusals(binary, max_count):
    # 1. Exact comparability across all 6 QTree queries, the changed subject,
    #    and every generated same-subject query 0..max_count-1.
    extra_checks = []
    for i in range(max_count):
        if i in (0, 2):
            continue
        suf = f"({nat(i)} {witness(i + 1)})"
        full = f"((succ (succ zero)) $t2 {nat(i)} {witness(i + 1)})"
        extra_checks.append(
            f"(check-agree (quote ((succ (succ zero)) $t2)) (quote {suf}) (quote {full}))"
        )

    agree_src = TREE + f"""
(= (check-agree $pre $suf $full)
   (let* (($h &head)
          ((Reviewed $k0 (Course $h0 $u0 $ds0 $T0) $pp0) (interface:course &m $h $pre 2000000))
          ($B (norm-type &m $T0))
          ($bq (quote (Has (Refl $B) (Id (Sort 0) $T0 $B))))
          ($bp (interface:translate-one &m $bq 2000000))
          ($ok-bp (== $bp (interface:replay &m $bq $bp 2000000)))
          ((SpineInfo $ks $ds-sp $Ts) (spine-domains &m $h $pre))
          ($ap (fold-app $h $pre))
          ($tbq (quote (Has $ap $B)))
          ($tbp (interface:translate-one &m $tbq 2000000))
          ((Translation $kt $_sl $_src $_dst $_pf) $tbp)
          ($ok-tbp (and (== $ks $kt) (== $tbp (interface:replay &m $tbq $tbp 2000000))))
          ((Derived ExplicitPaths (questions Here $_b $_i $dfs $U) $ps) (factor-suffix $B $suf 2000000))
          ($ok-ps (== (Checked ExplicitPaths) (replay-suffix $B $suf (unfields $dfs) $U $ps 2000000)))
          ($ds-all (list-append $ds0 (unfields $dfs)))
          ($ds-s2  (list-append $ds-sp (unfields $dfs)))
          ($xs-all (list-append $u0 $suf))
          ((Reviewed $k1 (Course $oh $ox $od $oU) $op) (interface:course &m $h $full 2000000)))
     (Ok (== $k0 $k1) (== $ks $k1) (== $h0 $oh) (== $xs-all $ox) (== $ds-all $od) (== $ds-s2 $od)
         (== (norm-type &m $U) (norm-type &m $oU)) (same-type &m $oU $U) $ok-bp $ok-tbp $ok-ps)))

!(let* (($t1 &t-step) ($t2 &t-branch) ($t3 &t-nested) ($t4 &t-branch-alt)
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($leaf-r (interface:course &m &head &args-leaf 2000000))
        ($leaf-ok (== $leaf-r (interface:replay-course &m &head &args-leaf $leaf-r 2000000))))
   (AgreeAll $leaf-ok
     (check-agree (quote ((succ (succ zero)) $t1)) (quote ($w2 (succ zero))) &args-step)
     (check-agree (quote ((succ (succ zero)) $t1)) (quote ($w2c (succ zero))) &args-step-conv)
     (check-agree (quote ((succ (succ zero)) $t2)) (quote (zero $w1)) &args-br0)
     (check-agree (quote ((succ (succ zero)) $t2)) (quote ((succ (succ zero)) $w3)) &args-br2)
     (check-agree (quote ((succ (succ zero)) $t3)) (quote ((succ zero) (succ (succ zero)))) &args-nest)
     (check-agree (quote ((succ (succ zero)) $t4)) (quote ((succ zero) $w3)) &args-br-alt)
     {' '.join(extra_checks)}))
"""
    total_checked = 6 + len(extra_checks)
    ok11 = "(Ok True True True True True True True True True True True)"
    check(run_program(binary, agree_src) == [f"[(AgreeAll True {' '.join([ok11] * total_checked)})]"],
          "factored comparability verification failed")

    # 2. Changed-subject, sibling-suffix, forged-domain, aliasing and multi-subject
    #    Sigma-bundle refusal checks on immutable &m.
    subj_refusal_src = TREE + """
!(let* (($h &head) ($t1 &t-step) ($t2 &t-branch) ($t3 &t-nested) ($t4 &t-branch-alt)
        ($pre1 (quote ((succ (succ zero)) $t1)))
        ($pre2 (quote ((succ (succ zero)) $t2)))
        ($pre3 (quote ((succ (succ zero)) $t3)))
        ($pre4 (quote ((succ (succ zero)) $t4)))
        ($pp (interface:course &m $h $pre2 2000000))
        ((Reviewed $k0 (Course $_h $_u $_d $A2) $_p0) $pp)
        ($A1 (quote (App (App (Ref AskType) (succ (succ zero))) $t1)))
        ($A3 (quote (App (App (Ref AskType) (succ (succ zero))) $t3)))
        ($A4 (quote (App (App (Ref AskType) (succ (succ zero))) $t4)))
        ($B1 (norm-type &m $A1)) ($B2 (norm-type &m $A2)) ($B3 (norm-type &m $A3)) ($B4 (norm-type &m $A4))
        ($bq (quote (Has (Refl $B2) (Id (Sort 0) $A2 $B2))))
        ($bp (interface:translate-one &m $bq 2000000))
        ($ap2 (fold-app $h $pre2))
        ($tbq (quote (Has $ap2 $B2)))
        ($tbp (interface:translate-one &m $tbq 2000000))
        ($bq-alt (quote (Has (Refl $B4) (Id (Sort 0) $A4 $B4))))
        ($ap4 (fold-app $h $pre4))
        ($tbq-alt (quote (Has $ap4 $B4)))
        ($w1 &w1) ($w3 &w3)
        ($s0 (quote (zero $w1)))
        ($s2 (quote ((succ (succ zero)) $w3)))
        ((Derived ExplicitPaths (questions Here $_b0 $_i0 $d0 $u0) $pf0) (factor-suffix $B2 $s0 2000000))
        ((Derived ExplicitPaths (questions Here $_b2 $_i2 $d2 $u2) $pf2) (factor-suffix $B2 $s2 2000000))
        ; Head/prefix aliasing contrast: h_alias = (App (Ref answer) 2), pre_alias = ($t2).
        ($h-alias (quote (App (Ref answer) (succ (succ zero)))))
        ($pre-alias (quote ($t2)))
        ($ap-alias (fold-app $h-alias $pre-alias))
        ($ref-alias-s1 (interface:replay-course &m $h-alias $pre-alias $pp 2000000))
        ($s2-alias-same-term (== $tbp (interface:replay &m (quote (Has $ap-alias $B2)) $tbp 2000000)))
        ((SpineInfo $_ka $ds-alias $_Ta) (spine-domains &m $h-alias $pre-alias))
        ((SpineInfo $_ko $ds-orig  $_To) (spine-domains &m $h $pre2))
        ($s2-native-catches-alias (not (== $ds-alias $ds-orig)))
        ; Multi-subject 4-way Sigma bundles (the exact shape timed in portfolio_programs)
        ($mbq1 (quote (Has (Pair (Refl $B1) (Pair (Refl $B2) (Pair (Refl $B3) (Refl $B4))))
                           (Sigma s1 (Id (Sort 0) $A1 $B1)
                             (Sigma s2 (Id (Sort 0) $A2 $B2)
                               (Sigma s3 (Id (Sort 0) $A3 $B3) (Id (Sort 0) $A4 $B4)))))))
        ($mbp1 (interface:translate-one &m $mbq1 4000000))
        ($mbq1-swap (quote (Has (Pair (Refl $B2) (Pair (Refl $B1) (Pair (Refl $B3) (Refl $B4))))
                                (Sigma s1 (Id (Sort 0) $A2 $B2)
                                  (Sigma s2 (Id (Sort 0) $A1 $B1)
                                    (Sigma s3 (Id (Sort 0) $A3 $B3) (Id (Sort 0) $A4 $B4)))))))
        ($mbq1-cross (quote (Has (Pair (Refl $B1) (Pair (Refl $B2) (Pair (Refl $B3) (Refl $B4))))
                                 (Sigma s1 (Id (Sort 0) $A2 $B1)
                                   (Sigma s2 (Id (Sort 0) $A1 $B2)
                                     (Sigma s3 (Id (Sort 0) $A3 $B3) (Id (Sort 0) $A4 $B4)))))))
        ((Translation $mk $msl $msrc $mdst (Focused $_mpf)) $mbp1)
        ($mbp1-tamper (quote (Translation $mk $msl $msrc $mdst (Focused (derivation bogus)))))
        ($e1 (fold-app $h $pre1)) ($e2 (fold-app $h $pre2)) ($e3 (fold-app $h $pre3)) ($e4 (fold-app $h $pre4))
        ($mbq2 (quote (Has (Pair $e1 (Pair $e2 (Pair $e3 $e4)))
                           (Sigma s1 $B1 (Sigma s2 $B2 (Sigma s3 $B3 $B4))))))
        ($mbp2 (interface:translate-one &m $mbq2 4000000))
        ($mbq2-swap (quote (Has (Pair $e2 (Pair $e1 (Pair $e3 $e4)))
                                (Sigma s1 $B2 (Sigma s2 $B1 (Sigma s3 $B3 $B4))))))
        ($mbq2-cross (quote (Has (Pair $e1 (Pair $e2 (Pair $e3 $e4)))
                                 (Sigma s1 $B2 (Sigma s2 $B1 (Sigma s3 $B3 $B4))))))
        ((Translation $mk2 $msl2 $msrc2 $mdst2 (Focused $_mpf2)) $mbp2)
        ($mbp2-tamper (quote (Translation $mk2 $msl2 $msrc2 $mdst2 (Focused (derivation bogus))))))
   (SubjectRefusals
     (PreSubj    (interface:replay-course &m $h $pre4 $pp 2000000))
     (BrSubj     (interface:replay &m $bq-alt $bp 2000000))
     (TbSubj     (interface:replay &m $tbq-alt $tbp 2000000))
     (SufSib     (replay-suffix $B2 $s2 (unfields $d2) $u2 $pf0 2000000))
     (SufForgeU  (replay-suffix $B2 $s2 (unfields $d2) $u0 $pf2 2000000))
     (SufForgeDs (replay-suffix $B2 $s2 (unfields $d0) $u2 $pf2 2000000))
     (SufForgeB  (replay-suffix $B4 $s2 (unfields $d2) $u2 $pf2 2000000))
     (AltBadWit  (factor-suffix $B4 $s2 2000000))
     (AltGoodWit (car-atom (factor-suffix $B4 (quote ((succ zero) $w3)) 2000000)))
     (Alias      $ref-alias-s1 $s2-alias-same-term $s2-native-catches-alias)
     (BundleS1   (== $mbp1 (interface:replay &m $mbq1 $mbp1 4000000))
                 (interface:replay &m $mbq1-swap $mbp1 4000000)
                 (car-atom (interface:replay &m $mbq1-cross $mbp1 4000000))
                 (interface:replay &m $mbq1 $mbp1-tamper 4000000))
     (BundleS2   (== $mbp2 (interface:replay &m $mbq2 $mbp2 4000000))
                 (interface:replay &m $mbq2-swap $mbp2 4000000)
                 (car-atom (interface:replay &m $mbq2-cross $mbp2 4000000))
                 (interface:replay &m $mbq2 $mbp2-tamper 4000000))))
"""
    check(
        run_program(binary, subj_refusal_src)
        == ["[(SubjectRefusals "
            "(PreSubj (Rejected question)) "
            "(BrSubj (Rejected source)) "
            "(TbSubj (Rejected source)) "
            "(SufSib (Rejected article)) "
            "(SufForgeU (Rejected article)) "
            "(SufForgeDs (Rejected article)) "
            "(SufForgeB (Rejected article)) "
            "(AltBadWit (Pending selection)) "
            "(AltGoodWit Derived) "
            "(Alias (Rejected question) True True) "
            "(BundleS1 True (Rejected source) SourceRefused (Outside response)) "
            "(BundleS2 True (Rejected source) SourceRefused (Outside response)))]"],
        "changed-subject and bundle refusal verification failed",
    )

    # 3. Changed-declaration refusals: harmless extension vs altered AskType requirement,
    #    including positive acceptance of the shifted witness in &m-rev.
    decl_refusal_src = QTREE_HEAD + HELPERS + f"""
!(bind! &m-orig
  (module:install (math:document (quote (
    (Record (: AskType (Definition (Pi d Nat (Pi q (QTree d) (Sort 0)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (Sort 0)))
          (Cases
            (Case leaf   (fn exp (Sigma out Nat (Id Nat out exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (Pi w (Sigma m Nat (Id Nat m req)) ih))))))
            (Case branch (fn k (fn ch (fn ih (Pi choice Nat (App ih choice)))))))
          (Indices d) q))))))
    (Record (: answer (Definition (Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (App (App (Ref AskType) k) t)))
          (Cases
            (Case leaf   (fn exp (Pair exp (Refl exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (fn w (Sigma m Nat (Id Nat m req)) ih))))))
            (Case branch (fn k (fn ch (fn ih (fn choice Nat (App ih choice)))))))
          (Indices d) q))))))
  )))))
!(bind! &m-ext
  (module:install (math:document (quote (
    (Record (: AskType (Definition (Pi d Nat (Pi q (QTree d) (Sort 0)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (Sort 0)))
          (Cases
            (Case leaf   (fn exp (Sigma out Nat (Id Nat out exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (Pi w (Sigma m Nat (Id Nat m req)) ih))))))
            (Case branch (fn k (fn ch (fn ih (Pi choice Nat (App ih choice)))))))
          (Indices d) q))))))
    (Record (: answer (Definition (Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (App (App (Ref AskType) k) t)))
          (Cases
            (Case leaf   (fn exp (Pair exp (Refl exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (fn w (Sigma m Nat (Id Nat m req)) ih))))))
            (Case branch (fn k (fn ch (fn ih (fn choice Nat (App ih choice)))))))
          (Indices d) q))))))
    (Record (: note (Definition Nat (succ zero))))
  )))))
!(bind! &m-rev
  (module:install (math:document (quote (
    (Record (: AskType (Definition (Pi d Nat (Pi q (QTree d) (Sort 0)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (Sort 0)))
          (Cases
            (Case leaf   (fn exp (Sigma out Nat (Id Nat out exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (Pi w (Sigma m Nat (Id Nat m (succ req))) ih))))))
            (Case branch (fn k (fn ch (fn ih (Pi choice Nat (App ih choice)))))))
          (Indices d) q))))))
    (Record (: answer (Definition (Pi d Nat (Pi q (QTree d) (App (App (Ref AskType) d) q)))
      (fn d Nat (fn q (QTree d)
        (IndG QTree (Params) (fn k (fn t (App (App (Ref AskType) k) t)))
          (Cases
            (Case leaf   (fn exp (Pair exp (Refl exp))))
            (Case step   (fn k (fn req (fn nx (fn ih (fn w (Sigma m Nat (Id Nat m (succ req))) ih))))))
            (Case branch (fn k (fn ch (fn ih (fn choice Nat (App ih choice)))))))
          (Indices d) q))))))
  )))))
!(bind! &head (quote (Ref answer)))
!(bind! &t-branch (quote (branch (succ zero) (fn c Nat (step zero (succ c) (leaf (succ (succ c))))))))
!(bind! &w3 (quote {witness(3)}))
!(bind! &w4 (quote {witness(4)}))

!(let* (($h &head) ($t &t-branch) ($w3 &w3) ($w4 &w4)
        ($pre (quote ((succ (succ zero)) $t)))
        ($full-old (quote ((succ (succ zero)) $t (succ (succ zero)) $w3)))
        ($full-rev (quote ((succ (succ zero)) $t (succ (succ zero)) $w4)))
        ($pp (interface:course &m-orig $h $pre 2000000))
        ((Reviewed $k0 (Course $_h $_u $_d $A) $_p0) $pp)
        ($B (norm-type &m-orig $A))
        ($bq (quote (Has (Refl $B) (Id (Sort 0) $A $B))))
        ($bp (interface:translate-one &m-orig $bq 2000000))
        ($ap (fold-app $h $pre))
        ($tbq (quote (Has $ap $B)))
        ($tbp (interface:translate-one &m-orig $tbq 2000000))
        ($s-orig (math:stamp &m-orig))
        ($s-ext  (math:stamp &m-ext))
        ($s-rev  (math:stamp &m-rev))
        ($B-rev  (norm-type &m-rev $A))
        ($rep-rev  (interface:replay &m-rev $bq $bp 2000000))
        ($car-rev  (interface:carry &m-orig &m-rev $bq $bp 2000000))
        ($trep-rev (interface:replay &m-rev $tbq $tbp 2000000))
        ($tcar-rev (interface:carry &m-orig &m-rev $tbq $tbp 2000000))
        ; Positive/negative live witness checks on &m-rev itself
        ((Stopped $rev-why $_rest $_part) (interface:course &m-rev $h $full-old 2000000))
        ($rev-ok-w4 (car-atom (interface:course &m-rev $h $full-rev 2000000)))
        ($carry-pre-ext (car-atom (interface:carry-course &m-orig &m-ext $h $pre $pp 2000000))))
   (DeclRefusals
     (Installed (car-atom $s-orig) (car-atom $s-ext) (car-atom $s-rev))
     (Distinct  (not (== $s-orig $s-ext)) (not (== $s-orig $s-rev)) (not (== $B $B-rev)))
     (ReplayExt   (interface:replay &m-ext $bq $bp 2000000))
     (ReplayRev   (car-atom $rep-rev))
     (TReplayExt  (interface:replay &m-ext $tbq $tbp 2000000))
     (TReplayRev  (car-atom $trep-rev))
     (PreExt      (interface:replay-course &m-ext $h $pre $pp 2000000))
     (PreRev      (interface:replay-course &m-rev $h $pre $pp 2000000))
     (CarryPreExt $carry-pre-ext)
     (CarryExt    (car-atom (interface:carry &m-orig &m-ext $bq $bp 2000000)))
     (CarryRev    (car-atom $car-rev))
     (TCarryExt   (car-atom (interface:carry &m-orig &m-ext $tbq $tbp 2000000)))
     (TCarryRev   (car-atom $tcar-rev))
     (RevWitness  (car-atom $rev-why) $rev-ok-w4)))
"""
    check(
        run_program(binary, decl_refusal_src)
        == ["[(DeclRefusals (Installed Signature Signature Signature) (Distinct True True True) "
            "(ReplayExt ChangedSignature) (ReplayRev SourceRefused) "
            "(TReplayExt ChangedSignature) (TReplayRev SourceRefused) "
            "(PreExt ChangedSignature) (PreRev ChangedSignature) "
            "(CarryPreExt Reviewed) "
            "(CarryExt Translation) (CarryRev SourceRefused) "
            "(TCarryExt Translation) (TCarryRev SourceRefused) "
            "(RevWitness Rejected Reviewed))]"],
        "changed-declaration refusal verification failed",
    )
    return total_checked + 1


def phase_isolation(binary, runs):
    cold_pkts = {}
    for key, expr in (
        ("leaf", "(interface:course &m &head &args-leaf 2000000)"),
        ("leaf_frame", "(interface:course &m &head &args-leaf (Using (AskType)) 2000000)"),
        ("br2", "(interface:course &m &head &args-br2 2000000)"),
    ):
        raw, = run_program(binary, TREE + f"!(source:write metta (Source (Record {expr})))")
        cold_pkts[key] = json.loads(raw)[0].strip()

    probes = (
        ("baseline_setup", TREE + "!(Ok)", ["[(Ok)]"]),
        ("native_spine_and_uses", TREE + """
!(let* (($h &head) ($xs &args-br2)
        ($full (fold-app $h $xs))
        ((Judged $k $q (Spine $path $T Done)) (math:review &m (quote (type:spine $h $xs))))
        ((Answers ((Uses $ns))) (module:query &m (quote (type:uses $full Infer (Opening () (Without ())))))))
   (Native (size-atom $path) $ns))
""", ["[(Native 4 (AskType))]"]),
        ("relay_principle_compile", TREE + """
!(let (Operation $lay $has $laws) (principle:compile &m QTree 1 (leaf step branch) All)
   (Compiled (size-atom $laws)))
""", ["[(Compiled 3)]"]),
        ("leaf_no_unfold_discover", TREE + """
!(let (Reviewed $k $c (Using $u $s $p)) (interface:course &m &head &args-leaf 2000000)
   (Stat $u (size-atom $s) (size-atom $p)))
""", ["[(Stat () 4 116)]"]),
        ("leaf_no_unfold_parse_only", TREE + f"""
!(let $p (quote {cold_pkts['leaf']}) (car-atom $p))
""", ["[Reviewed]"]),
        ("leaf_no_unfold_replay_cold", TREE + f"""
!(let $p (quote {cold_pkts['leaf']})
   (Eq (== $p (interface:replay-course &m &head &args-leaf $p 2000000))))
""", ["[(Eq True)]"]),
        ("leaf_no_unfold_disc_and_replay", TREE + """
!(let* (($p (interface:course &m &head &args-leaf 2000000))
        ($r (interface:replay-course &m &head &args-leaf $p 2000000)))
   (Eq (== $p $r)))
""", ["[(Eq True)]"]),
        ("leaf_AskType_frame_discover", TREE + """
!(let (Reviewed $k $c (Using $u $s $p)) (interface:course &m &head &args-leaf (Using (AskType)) 2000000)
   (Stat $u (size-atom $s) (size-atom $p)))
""", ["[(Stat (AskType) 7 604)]"]),
        ("leaf_AskType_frame_parse_only", TREE + f"""
!(let $p (quote {cold_pkts['leaf_frame']}) (car-atom $p))
""", ["[Reviewed]"]),
        ("leaf_AskType_frame_replay_cold", TREE + f"""
!(let $p (quote {cold_pkts['leaf_frame']})
   (Eq (== $p (interface:replay-course &m &head &args-leaf $p 2000000))))
""", ["[(Eq True)]"]),
        ("leaf_AskType_frame_disc_and_replay", TREE + """
!(let* (($p (interface:course &m &head &args-leaf (Using (AskType)) 2000000))
        ($r (interface:replay-course &m &head &args-leaf $p 2000000)))
   (Eq (== $p $r)))
""", ["[(Eq True)]"]),
        ("br2_discover", TREE + """
!(let (Reviewed $k $c (Using $u $s $p)) (interface:course &m &head &args-br2 2000000)
   (Stat $u (size-atom $s) (size-atom $p)))
""", ["[(Stat (AskType) 7 749)]"]),
        ("br2_parse_only", TREE + f"""
!(let $p (quote {cold_pkts['br2']}) (car-atom $p))
""", ["[Reviewed]"]),
        ("br2_replay_cold", TREE + f"""
!(let $p (quote {cold_pkts['br2']})
   (Eq (== $p (interface:replay-course &m &head &args-br2 $p 2000000))))
""", ["[(Eq True)]"]),
        ("br2_disc_and_replay", TREE + """
!(let* (($p (interface:course &m &head &args-br2 2000000))
        ($r (interface:replay-course &m &head &args-br2 $p 2000000)))
   (Eq (== $p $r)))
""", ["[(Eq True)]"]),
    )
    results = []
    for name, src, expected in probes:
        ins, rss, sec = measure_program(binary, src, runs, expected)
        results.append((name, int(ins), int(rss), sec))
    return results


def same_subject_programs(k):
    sufs = [f"({nat(i)} {witness(i + 1)})" for i in range(k)]
    fulls = [f"((succ (succ zero)) $t {nat(i)} {witness(i + 1)})" for i in range(k)]
    trues = " ".join(["True"] * k)

    ind_disc_rep = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($qs (quote ({' '.join(fulls)})))
        ($pkts (map-atom $qs $a (interface:course &m $h $a 2000000)))
        ($reps (map-atom (range-atom 0 {k}) $i
                 (let* (($a (index-atom $qs $i)) ($p (index-atom $pkts $i)))
                   (== $p (interface:replay-course &m $h $a $p 2000000))))))
   (Ind {k} $reps))
"""
    ind_bytes = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($qs (quote ({' '.join(fulls)})))
        ($pkts (map-atom $qs $a (interface:course &m $h $a 2000000))))
   (source:write metta (Source (Record $pkts))))
"""

    s1_disc_rep = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($pre (quote ((succ (succ zero)) $t)))
        ($sufs (quote ({' '.join(sufs)})))
        ($pp (interface:course &m $h $pre 2000000))
        ((Reviewed $k0 (Course $h0 $u0 $ds0 $T0) $_p0) $pp)
        ($B (norm-type &m $T0))
        ($bq (quote (Has (Refl $B) (Id (Sort 0) $T0 $B))))
        ($bp (interface:translate-one &m $bq 2000000))
        ($sp (map-atom $sufs $s (factor-suffix $B $s 2000000)))
        ($ok-pre (== $pp (interface:replay-course &m $h $pre $pp 2000000)))
        ($ok-br  (== $bp (interface:replay &m $bq $bp 2000000)))
        ($ok-sfs (map-atom (range-atom 0 {k}) $i
                   (let* (($s (index-atom $sufs $i))
                          ((Derived ExplicitPaths (questions Here $_b $_i $dfs $U) $pf) (index-atom $sp $i)))
                     (== (Checked ExplicitPaths) (replay-suffix $B $s (unfields $dfs) $U $pf 2000000))))))
   (S1 {k} $ok-pre $ok-br $ok-sfs))
"""
    s1_bytes = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($pre (quote ((succ (succ zero)) $t)))
        ($sufs (quote ({' '.join(sufs)})))
        ($pp (interface:course &m $h $pre 2000000))
        ((Reviewed $k0 (Course $h0 $u0 $ds0 $T0) $_p0) $pp)
        ($B (norm-type &m $T0))
        ($bq (quote (Has (Refl $B) (Id (Sort 0) $T0 $B))))
        ($bp (interface:translate-one &m $bq 2000000))
        ($sp (map-atom $sufs $s (factor-suffix $B $s 2000000))))
   (source:write metta (Source (Record (Bundle $pp $bp $sp)))))
"""

    s2_disc_rep = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($pre (quote ((succ (succ zero)) $t)))
        ($sufs (quote ({' '.join(sufs)})))
        ((SpineInfo $k0 $ds0 $T0) (spine-domains &m $h $pre))
        ($B (norm-type &m $T0))
        ($ap (fold-app $h $pre))
        ($bq (quote (Has $ap $B)))
        ($bp (interface:translate-one &m $bq 2000000))
        ((Translation $kt $_sl $_src $_dst $_pf) $bp)
        ($ok-stamp (== $k0 $kt))
        ($sp (map-atom $sufs $s (factor-suffix $B $s 2000000)))
        ; Replay: re-check native prefix spine/domains/stamp alongside GSLT replay.
        ((SpineInfo $kr $dsr $Tr) (spine-domains &m $h $pre))
        ($ok-sp  (and (== $kr $kt) (and (== $dsr $ds0) (== $Tr $T0))))
        ($ok-br  (== $bp (interface:replay &m $bq $bp 2000000)))
        ($ok-sfs (map-atom (range-atom 0 {k}) $i
                   (let* (($s (index-atom $sufs $i))
                          ((Derived ExplicitPaths (questions Here $_b $_i $dfs $U) $pf) (index-atom $sp $i)))
                     (== (Checked ExplicitPaths) (replay-suffix $B $s (unfields $dfs) $U $pf 2000000))))))
   (S2 {k} $ok-stamp $ok-sp $ok-br $ok-sfs))
"""
    s2_bytes = TREE + f"""
!(let* (($h &head) ($t &t-branch)
        ($pre (quote ((succ (succ zero)) $t)))
        ($sufs (quote ({' '.join(sufs)})))
        ((SpineInfo $k0 $ds0 $T0) (spine-domains &m $h $pre))
        ($B (norm-type &m $T0))
        ($ap (fold-app $h $pre))
        ($bq (quote (Has $ap $B)))
        ($bp (interface:translate-one &m $bq 2000000))
        ($sp (map-atom $sufs $s (factor-suffix $B $s 2000000))))
   (source:write metta (Source (Record (Bundle $bp $sp)))))
"""
    return (
        ("independent", ind_disc_rep, [f"[(Ind {k} ({trues}))]"], ind_bytes),
        ("factored-full", s1_disc_rep, [f"[(S1 {k} True True ({trues}))]"], s1_bytes),
        ("factored-native-prefix", s2_disc_rep, [f"[(S2 {k} True True True ({trues}))]"], s2_bytes),
    )


def portfolio_programs(include_changed):
    if include_changed:
        label = "portfolio_6_plus_changed"
        arg_binds = (
            "($a1 &args-leaf) ($a2 &args-step) ($a3 &args-step-conv) "
            "($a4 &args-br0) ($a5 &args-br2) ($a6 &args-nest) ($a7 &args-br-alt)"
        )
        arg_vars = "$a1 $a2 $a3 $a4 $a5 $a6 $a7"
        n = 7
        subj_binds = "($t1 &t-step) ($t2 &t-branch) ($t3 &t-nested) ($t4 &t-branch-alt)"
        pre_binds = """
        ($pre1 (quote ((succ (succ zero)) $t1)))
        ($pre2 (quote ((succ (succ zero)) $t2)))
        ($pre3 (quote ((succ (succ zero)) $t3)))
        ($pre4 (quote ((succ (succ zero)) $t4)))
        """
        s1_pre_disc = """
        ($pp1 (interface:course &m $h $pre1 2000000))
        ($pp2 (interface:course &m $h $pre2 2000000))
        ($pp3 (interface:course &m $h $pre3 2000000))
        ($pp4 (interface:course &m $h $pre4 2000000))
        ((Reviewed $_k1 (Course $_h1 $_u1 $_d1 $A1) $_x1) $pp1)
        ((Reviewed $_k2 (Course $_h2 $_u2 $_d2 $A2) $_x2) $pp2)
        ((Reviewed $_k3 (Course $_h3 $_u3 $_d3 $A3) $_x3) $pp3)
        ((Reviewed $_k4 (Course $_h4 $_u4 $_d4 $A4) $_x4) $pp4)
        ($B1 (norm-type &m $A1)) ($B2 (norm-type &m $A2)) ($B3 (norm-type &m $A3)) ($B4 (norm-type &m $A4))
        ($bq (quote (Has (Pair (Refl $B1) (Pair (Refl $B2) (Pair (Refl $B3) (Refl $B4))))
                         (Sigma s1 (Id (Sort 0) $A1 $B1)
                           (Sigma s2 (Id (Sort 0) $A2 $B2)
                             (Sigma s3 (Id (Sort 0) $A3 $B3) (Id (Sort 0) $A4 $B4)))))))
        ($bp (interface:translate-one &m $bq 4000000))
        """
        s1_pre_rep = """
        ($rp1 (== $pp1 (interface:replay-course &m $h $pre1 $pp1 2000000)))
        ($rp2 (== $pp2 (interface:replay-course &m $h $pre2 $pp2 2000000)))
        ($rp3 (== $pp3 (interface:replay-course &m $h $pre3 $pp3 2000000)))
        ($rp4 (== $pp4 (interface:replay-course &m $h $pre4 $pp4 2000000)))
        ($rb  (== $bp  (interface:replay &m $bq $bp 4000000)))
        """
        s1_pre_res = "$rp1 $rp2 $rp3 $rp4 $rb"
        s1_pre_pack = "(Pre $pp1 $pp2 $pp3 $pp4 $bp)"
        s2_pre_disc = """
        ((SpineInfo $k1 $ds1 $A1) (spine-domains &m $h $pre1))
        ((SpineInfo $k2 $ds2 $A2) (spine-domains &m $h $pre2))
        ((SpineInfo $k3 $ds3 $A3) (spine-domains &m $h $pre3))
        ((SpineInfo $k4 $ds4 $A4) (spine-domains &m $h $pre4))
        ($B1 (norm-type &m $A1)) ($B2 (norm-type &m $A2)) ($B3 (norm-type &m $A3)) ($B4 (norm-type &m $A4))
        ($e1 (fold-app $h $pre1)) ($e2 (fold-app $h $pre2)) ($e3 (fold-app $h $pre3)) ($e4 (fold-app $h $pre4))
        ($bq (quote (Has (Pair $e1 (Pair $e2 (Pair $e3 $e4)))
                         (Sigma s1 $B1 (Sigma s2 $B2 (Sigma s3 $B3 $B4))))))
        ($bp (interface:translate-one &m $bq 4000000))
        ((Translation $kt $_sl $_src $_dst $_pf) $bp)
        """
        s2_pre_rep = """
        ((SpineInfo $rk1 $rds1 $rA1) (spine-domains &m $h $pre1))
        ((SpineInfo $rk2 $rds2 $rA2) (spine-domains &m $h $pre2))
        ((SpineInfo $rk3 $rds3 $rA3) (spine-domains &m $h $pre3))
        ((SpineInfo $rk4 $rds4 $rA4) (spine-domains &m $h $pre4))
        ($rsp (and (== (quote ($k1 $k2 $k3 $k4 $rk1 $rk2 $rk3 $rk4))
                       (quote ($kt $kt $kt $kt $kt $kt $kt $kt)))
                   (== (quote ($rds1 $rds2 $rds3 $rds4 $rA1 $rA2 $rA3 $rA4))
                       (quote ($ds1 $ds2 $ds3 $ds4 $A1 $A2 $A3 $A4)))))
        ($rb (== $bp (interface:replay &m $bq $bp 4000000)))
        """
        s2_pre_res = "$rsp $rb"
        suf_disc = """
        ($s1 (quote ($w2 (succ zero))))
        ($s2 (quote ($w2c (succ zero))))
        ($s3 (quote (zero $w1)))
        ($s4 (quote ((succ (succ zero)) $w3)))
        ($s5 (quote ((succ zero) (succ (succ zero)))))
        ($s6 (quote ((succ zero) $w3)))
        ($q1 (factor-suffix $B1 $s1 2000000))
        ($q2 (factor-suffix $B1 $s2 2000000))
        ($q3 (factor-suffix $B2 $s3 2000000))
        ($q4 (factor-suffix $B2 $s4 2000000))
        ($q5 (factor-suffix $B3 $s5 2000000))
        ($q6 (factor-suffix $B4 $s6 2000000))
        """
        suf_unpack = """
        ((Derived ExplicitPaths (questions Here $_1a $_1b $d1 $u1) $f1) $q1)
        ((Derived ExplicitPaths (questions Here $_2a $_2b $d2 $u2) $f2) $q2)
        ((Derived ExplicitPaths (questions Here $_3a $_3b $d3 $u3) $f3) $q3)
        ((Derived ExplicitPaths (questions Here $_4a $_4b $d4 $u4) $f4) $q4)
        ((Derived ExplicitPaths (questions Here $_5a $_5b $d5 $u5) $f5) $q5)
        ((Derived ExplicitPaths (questions Here $_6a $_6b $d6 $u6) $f6) $q6)
        """
        suf_rep = """
        ($rs1 (== (Checked ExplicitPaths) (replay-suffix $B1 $s1 (unfields $d1) $u1 $f1 2000000)))
        ($rs2 (== (Checked ExplicitPaths) (replay-suffix $B1 $s2 (unfields $d2) $u2 $f2 2000000)))
        ($rs3 (== (Checked ExplicitPaths) (replay-suffix $B2 $s3 (unfields $d3) $u3 $f3 2000000)))
        ($rs4 (== (Checked ExplicitPaths) (replay-suffix $B2 $s4 (unfields $d4) $u4 $f4 2000000)))
        ($rs5 (== (Checked ExplicitPaths) (replay-suffix $B3 $s5 (unfields $d5) $u5 $f5 2000000)))
        ($rs6 (== (Checked ExplicitPaths) (replay-suffix $B4 $s6 (unfields $d6) $u6 $f6 2000000)))
        """
        suf_res = "$rs1 $rs2 $rs3 $rs4 $rs5 $rs6"
        suf_bytes = "(Sufs $q1 $q2 $q3 $q4 $q5 $q6)"
        s1_trues = " ".join(["True"] * 12)
        s2_trues = " ".join(["True"] * 9)
    else:
        label = "portfolio_6_immutable"
        arg_binds = (
            "($a1 &args-leaf) ($a2 &args-step) ($a3 &args-step-conv) "
            "($a4 &args-br0) ($a5 &args-br2) ($a6 &args-nest)"
        )
        arg_vars = "$a1 $a2 $a3 $a4 $a5 $a6"
        n = 6
        subj_binds = "($t1 &t-step) ($t2 &t-branch) ($t3 &t-nested)"
        pre_binds = """
        ($pre1 (quote ((succ (succ zero)) $t1)))
        ($pre2 (quote ((succ (succ zero)) $t2)))
        ($pre3 (quote ((succ (succ zero)) $t3)))
        """
        s1_pre_disc = """
        ($pp1 (interface:course &m $h $pre1 2000000))
        ($pp2 (interface:course &m $h $pre2 2000000))
        ($pp3 (interface:course &m $h $pre3 2000000))
        ((Reviewed $_k1 (Course $_h1 $_u1 $_d1 $A1) $_x1) $pp1)
        ((Reviewed $_k2 (Course $_h2 $_u2 $_d2 $A2) $_x2) $pp2)
        ((Reviewed $_k3 (Course $_h3 $_u3 $_d3 $A3) $_x3) $pp3)
        ($B1 (norm-type &m $A1)) ($B2 (norm-type &m $A2)) ($B3 (norm-type &m $A3))
        ($bq (quote (Has (Pair (Refl $B1) (Pair (Refl $B2) (Refl $B3)))
                         (Sigma s1 (Id (Sort 0) $A1 $B1)
                           (Sigma s2 (Id (Sort 0) $A2 $B2) (Id (Sort 0) $A3 $B3))))))
        ($bp (interface:translate-one &m $bq 3000000))
        """
        s1_pre_rep = """
        ($rp1 (== $pp1 (interface:replay-course &m $h $pre1 $pp1 2000000)))
        ($rp2 (== $pp2 (interface:replay-course &m $h $pre2 $pp2 2000000)))
        ($rp3 (== $pp3 (interface:replay-course &m $h $pre3 $pp3 2000000)))
        ($rb  (== $bp  (interface:replay &m $bq $bp 3000000)))
        """
        s1_pre_res = "$rp1 $rp2 $rp3 $rb"
        s1_pre_pack = "(Pre $pp1 $pp2 $pp3 $bp)"
        s2_pre_disc = """
        ((SpineInfo $k1 $ds1 $A1) (spine-domains &m $h $pre1))
        ((SpineInfo $k2 $ds2 $A2) (spine-domains &m $h $pre2))
        ((SpineInfo $k3 $ds3 $A3) (spine-domains &m $h $pre3))
        ($B1 (norm-type &m $A1)) ($B2 (norm-type &m $A2)) ($B3 (norm-type &m $A3))
        ($e1 (fold-app $h $pre1)) ($e2 (fold-app $h $pre2)) ($e3 (fold-app $h $pre3))
        ($bq (quote (Has (Pair $e1 (Pair $e2 $e3)) (Sigma s1 $B1 (Sigma s2 $B2 $B3)))))
        ($bp (interface:translate-one &m $bq 3000000))
        ((Translation $kt $_sl $_src $_dst $_pf) $bp)
        """
        s2_pre_rep = """
        ((SpineInfo $rk1 $rds1 $rA1) (spine-domains &m $h $pre1))
        ((SpineInfo $rk2 $rds2 $rA2) (spine-domains &m $h $pre2))
        ((SpineInfo $rk3 $rds3 $rA3) (spine-domains &m $h $pre3))
        ($rsp (and (== (quote ($k1 $k2 $k3 $rk1 $rk2 $rk3))
                       (quote ($kt $kt $kt $kt $kt $kt)))
                   (== (quote ($rds1 $rds2 $rds3 $rA1 $rA2 $rA3))
                       (quote ($ds1 $ds2 $ds3 $A1 $A2 $A3)))))
        ($rb (== $bp (interface:replay &m $bq $bp 3000000)))
        """
        s2_pre_res = "$rsp $rb"
        suf_disc = """
        ($s1 (quote ($w2 (succ zero))))
        ($s2 (quote ($w2c (succ zero))))
        ($s3 (quote (zero $w1)))
        ($s4 (quote ((succ (succ zero)) $w3)))
        ($s5 (quote ((succ zero) (succ (succ zero)))))
        ($q1 (factor-suffix $B1 $s1 2000000))
        ($q2 (factor-suffix $B1 $s2 2000000))
        ($q3 (factor-suffix $B2 $s3 2000000))
        ($q4 (factor-suffix $B2 $s4 2000000))
        ($q5 (factor-suffix $B3 $s5 2000000))
        """
        suf_unpack = """
        ((Derived ExplicitPaths (questions Here $_1a $_1b $d1 $u1) $f1) $q1)
        ((Derived ExplicitPaths (questions Here $_2a $_2b $d2 $u2) $f2) $q2)
        ((Derived ExplicitPaths (questions Here $_3a $_3b $d3 $u3) $f3) $q3)
        ((Derived ExplicitPaths (questions Here $_4a $_4b $d4 $u4) $f4) $q4)
        ((Derived ExplicitPaths (questions Here $_5a $_5b $d5 $u5) $f5) $q5)
        """
        suf_rep = """
        ($rs1 (== (Checked ExplicitPaths) (replay-suffix $B1 $s1 (unfields $d1) $u1 $f1 2000000)))
        ($rs2 (== (Checked ExplicitPaths) (replay-suffix $B1 $s2 (unfields $d2) $u2 $f2 2000000)))
        ($rs3 (== (Checked ExplicitPaths) (replay-suffix $B2 $s3 (unfields $d3) $u3 $f3 2000000)))
        ($rs4 (== (Checked ExplicitPaths) (replay-suffix $B2 $s4 (unfields $d4) $u4 $f4 2000000)))
        ($rs5 (== (Checked ExplicitPaths) (replay-suffix $B3 $s5 (unfields $d5) $u5 $f5 2000000)))
        """
        suf_res = "$rs1 $rs2 $rs3 $rs4 $rs5"
        suf_bytes = "(Sufs $q1 $q2 $q3 $q4 $q5)"
        s1_trues = " ".join(["True"] * 10)
        s2_trues = " ".join(["True"] * 8)

    ind_trues = " ".join(["True"] * n)
    ind_disc_tags = " ".join(["Reviewed"] * n)
    ind_disc_src = TREE + f"""
!(let* (($h &head) {arg_binds}
        ($qs (quote ({arg_vars})))
        ($pkts (map-atom $qs $a (interface:course &m $h $a 2000000))))
   (IndD {n} (map-atom $pkts $p (car-atom $p))))
"""
    ind_src = TREE + f"""
!(let* (($h &head) {arg_binds}
        ($qs (quote ({arg_vars})))
        ($pkts (map-atom $qs $a (interface:course &m $h $a 2000000)))
        ($reps (map-atom (range-atom 0 {n}) $i
                 (let* (($a (index-atom $qs $i)) ($p (index-atom $pkts $i)))
                   (== $p (interface:replay-course &m $h $a $p 2000000))))))
   (IndP {n} $reps))
"""
    ind_bytes = TREE + f"""
!(let* (($h &head) {arg_binds}
        ($qs (quote ({arg_vars})))
        ($pkts (map-atom $qs $a (interface:course &m $h $a 2000000))))
   (source:write metta (Source (Record $pkts))))
"""
    s1_disc_src = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s1_pre_disc}
        {suf_disc})
   (S1D (car-atom $pl) (car-atom $bp) (car-atom $q1) (car-atom $q2) (car-atom $q3) (car-atom $q4) (car-atom $q5)))
"""
    s1_src = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s1_pre_disc}
        {suf_disc}
        ($rl (== $pl (interface:replay-course &m $h &args-leaf $pl 2000000)))
        {s1_pre_rep}
        {suf_unpack}
        {suf_rep})
   (S1P $rl {s1_pre_res} {suf_res}))
"""
    s1_bytes = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s1_pre_disc}
        {suf_disc})
   (source:write metta (Source (Record (Pack $pl {s1_pre_pack} {suf_bytes})))))
"""
    s2_disc_src = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s2_pre_disc}
        ($ok-st (== (quote ($k1 $k2 $k3)) (quote ($kt $kt $kt))))
        {suf_disc})
   (S2D $ok-st (car-atom $pl) (car-atom $bp) (car-atom $q1) (car-atom $q2) (car-atom $q3) (car-atom $q4) (car-atom $q5)))
"""
    s2_src = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s2_pre_disc}
        {suf_disc}
        ($rl (== $pl (interface:replay-course &m $h &args-leaf $pl 2000000)))
        {s2_pre_rep}
        {suf_unpack}
        {suf_rep})
   (S2P $rl {s2_pre_res} {suf_res}))
"""
    s2_bytes = TREE + f"""
!(let* (($h &head) {subj_binds}
        ($w1 &w1) ($w2 &w2) ($w2c &w2-conv) ($w3 &w3)
        ($pl (interface:course &m $h &args-leaf 2000000))
        {pre_binds}
        {s2_pre_disc}
        {suf_disc})
   (source:write metta (Source (Record (Pack $pl $bp {suf_bytes})))))
"""
    disc_only = None if include_changed else (
        ("independent", ind_disc_src, [f"[(IndD {n} ({ind_disc_tags}))]"]),
        ("factored-full", s1_disc_src, ["[(S1D Reviewed Translation Derived Derived Derived Derived Derived)]"]),
        ("factored-native-prefix", s2_disc_src,
         ["[(S2D True Reviewed Translation Derived Derived Derived Derived Derived)]"]),
    )
    return label, disc_only, (
        ("independent", ind_src, [f"[(IndP {n} ({ind_trues}))]"], ind_bytes),
        ("factored-full", s1_src, [f"[(S1P {s1_trues})]"], s1_bytes),
        ("factored-native-prefix", s2_src, [f"[(S2P {s2_trues})]"], s2_bytes),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--counts", type=int, nargs="+", default=[1, 2, 4, 6])
    args = parser.parse_args()
    check(args.repeat > 0 and len(args.counts) > 0 and min(args.counts) > 0,
          "positive --repeat and --counts required")
    binary = args.binary.resolve(strict=True)

    max_count = max(args.counts)
    checked_queries = verify_comparability_and_refusals(binary, max_count)
    print(f"PASS: exact comparability ({checked_queries} queries, incl. 0..{max_count - 1}), "
          "multi-subject Sigma bundles, aliasing boundary, and changed-context refusals",
          flush=True)

    print("\n# Proof anatomy (ScopedEquations courseUnder)", flush=True)
    print("case total_steps frame_steps elim_qtree_steps asktype_body_steps ask_client_steps spine_steps proof_bytes",
          flush=True)
    for row in proof_anatomy(binary):
        print(f"{row[0]!r} {row[1]} {row[2]} {row[3]} {row[4]} {row[5]} {row[6]} {row[7]}", flush=True)

    print("\n# Phase isolation (median over repeats; parse_only separates literal parse from cold replay)", flush=True)
    print("phase instructions peak_KiB peak_MiB seconds", flush=True)
    for name, ins, rss, sec in phase_isolation(binary, args.repeat):
        print(f"{name} {ins} {rss} {rss / 1024:.1f} {sec:.4f}", flush=True)

    print("\n# Same-subject repeated readings (&t-branch, discover + replay)", flush=True)
    print("# Note: factored-full certifies prefix+bridge+suffix in GSLT; factored-native-prefix uses native type:spine for prefix",
          flush=True)
    print("queries route packet_bytes instructions peak_KiB peak_MiB seconds ins_speedup rss_ratio",
          flush=True)
    for k in args.counts:
        base_ins = base_rss = None
        for route, src, expected, bytes_src in same_subject_programs(k):
            pbytes = serialize_bytes(binary, bytes_src)
            ins, rss, sec = measure_program(binary, src, args.repeat, expected)
            ins, rss = int(ins), int(rss)
            if base_ins is None:
                base_ins, base_rss = ins, rss
            print(f"{k} {route} {pbytes} {ins} {rss} {rss / 1024:.1f} {sec:.4f} "
                  f"{base_ins / ins:.2f}x {base_rss / rss:.2f}x", flush=True)

    print("\n# Multi-subject portfolio over one immutable declaration (+ one changed subject)",
          flush=True)
    print("# Note: factored-full certifies prefix+bridge+suffix in GSLT; factored-native-prefix uses native type:spine for prefix",
          flush=True)
    print("workload mode route packet_bytes instructions peak_KiB peak_MiB seconds ins_speedup rss_ratio",
          flush=True)
    for include_changed in (False, True):
        wlabel, disc_only, routes = portfolio_programs(include_changed)
        pbytes_by_route = {route: serialize_bytes(binary, bytes_src) for route, _, _, bytes_src in routes}
        if disc_only is not None:
            base_ins = base_rss = None
            for route, src, expected in disc_only:
                ins, rss, sec = measure_program(binary, src, args.repeat, expected)
                ins, rss = int(ins), int(rss)
                if base_ins is None:
                    base_ins, base_rss = ins, rss
                print(f"{wlabel} discover {route} {pbytes_by_route[route]} {ins} {rss} {rss / 1024:.1f} "
                      f"{sec:.4f} {base_ins / ins:.2f}x {base_rss / rss:.2f}x", flush=True)
        base_ins = base_rss = None
        for route, src, expected, _ in routes:
            ins, rss, sec = measure_program(binary, src, args.repeat, expected)
            ins, rss = int(ins), int(rss)
            if base_ins is None:
                base_ins, base_rss = ins, rss
            print(f"{wlabel} disc+replay {route} {pbytes_by_route[route]} {ins} {rss} {rss / 1024:.1f} "
                  f"{sec:.4f} {base_ins / ins:.2f}x {base_rss / rss:.2f}x", flush=True)


if __name__ == "__main__":
    main()
