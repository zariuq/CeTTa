#!/usr/bin/env python3
"""Independent positive/negative correctness probe for direct scoped judgment firings.

Generates ScopedSwitch.module (theory Switch) in WORK covering:
  - named fresh binders and local `with` hypotheses,
  - higher-order calls capturing an outer variable across two nested binders,
  - two local facts for the same subject,
  - alpha-renaming, weakening, and shadowing,
  - attempted escape of a fresh binder into an outer output,
  - scope ending (non-leakage, outer-scope survival, sibling isolation), and
  - equality and apartness comparisons after calls (both top-level and inside scopes).

Reference validation compiles Switch through lib/tcalc_gslt_proofs.metta with
`gslt:compile-contexts ... declared` and `proofs` (checking petta/he parity)
and verifies every positive and negative query.

Direct validation compiles Switch through tools/compile_module.metta and sends
`(goal CALL (@ (answer ...)))` via `--lang tcalc --profile budget=250000`,
asserting true direct expectations including refusals and entry sort checks.
"""

import argparse
import json
from pathlib import Path
import subprocess

from guest_derivations import display, forms

ROOT = Path(__file__).resolve().parents[2]
COMPILER = ROOT / "tools/compile_module.metta"
PROOFS_LIB = ROOT / "lib/tcalc_gslt_proofs.metta"
THEORY = "Switch"
BUDGET = 250000

MODULE_TEXT = """Module ScopedSwitch {
  Theory Switch() {
    Types { Term; Tag; }
    Terms {
      A . |- "a" : Tag;
      B . |- "b" : Tag;
      C . |- "c" : Tag;
      Unit . |- "unit" : Term;
      Wrap . t:Term |- "wrap" t : Term;
      Box . ^body:[Term -> Term] |- "box" body : Term;
      Lam . a:Tag, ^body:[Term -> Term] |- "lam" a body : Term;
    }
    Judgments {
      has(Term) -> (Tag);
      read(Term) -> (Tag);
      apply2(Term -> Term, Term) -> (Tag);
      cross2(Term) -> (Tag);
      dual(Tag, Tag) -> (Tag);
      distinct(Tag, Tag) -> (Tag, Tag);
      matches(Term, Tag);
      differs(Term, Tag);
      sameTag(Term, Term);
      matchInside(Tag, Tag);
      echo(Term) -> (Term);
      leave(Term) -> (Term);
      leak(Tag) -> (Tag, Tag);
      survive(Tag, Tag) -> (Tag, Tag);
      siblings(Tag, Tag) -> (Tag, Tag);
    }
    Inferences {
      ReadHas . t:Term, k:Tag | has(t, k) |- read(t, k);
      ReadUnit . |- read("Unit"(), "C"());
      ReadWrap . t:Term, k:Tag | read(t, k) |- read("Wrap"(t), k);
      ReadLam . a:Tag, body:Term -> Term, k:Tag |
        fresh x:Term in { with has(x, a) in { read(?body[x], k) } }
        |- read("Lam"(a, ^v.?body[v]), k);

      ApplyFun . f:Term -> Term, t:Term, k:Tag |
        read(?f[t], k) |- apply2(^u.?f[u], t, k);

      CrossTwo . a:Tag, b:Tag, c:Tag, f:Term -> Term -> Term -> Term, k:Tag |
        fresh x:Term in {
          with has(x, a) in {
            fresh y:Term in {
              with has(y, b) in {
                fresh z:Term in {
                  with has(z, c) in {
                    apply2(^u.?f[x, y, u], z, k)
                  }
                }
              }
            }
          }
        }
        |- cross2("Lam"(a, ^x."Lam"(b, ^y."Lam"(c, ^z.?f[x, y, z]))), k);

      TwoFacts . a:Tag, b:Tag, k:Tag |
        fresh x:Term in { with has(x, a) in { with has(x, b) in { read(x, k) } } }
        |- dual(a, b, k);

      BothDistinct . a:Tag, b:Tag, k1:Tag, k2:Tag |
        fresh x:Term in {
          with has(x, a) in {
            with has(x, b) in {
              read(x, k1), read(x, k2), [Tag] k1 /= k2
            }
          }
        }
        |- distinct(a, b, k1, k2);

      MatchTag . t:Term, want:Tag, k:Tag | read(t, k), [Tag] k == want |- matches(t, want);
      DifferTag . t:Term, ban:Tag, k:Tag | read(t, k), [Tag] k /= ban |- differs(t, ban);
      SameTag . t:Term, u:Term, k1:Tag, k2:Tag |
        read(t, k1), read(u, k2), [Tag] k1 == k2 |- sameTag(t, u);
      InScopeEq . a:Tag, want:Tag, k:Tag |
        fresh x:Term in { with has(x, a) in { read(x, k), [Tag] k == want } }
        |- matchInside(a, want);

      EchoUnit . |- echo("Unit"(), "Unit"());
      EchoHas . t:Term, k:Tag | has(t, k) |- echo(t, t);
      EchoWrap . t:Term, r:Term | echo(t, r) |- echo("Wrap"(t), "Wrap"(r));
      TryEscape . body:Term -> Term, out:Term |
        fresh x:Term in { with has(x, "A"()) in { echo(?body[x], out) } }
        |- leave("Box"(^v.?body[v]), out);

      LeakAfter . a:Tag, k1:Tag, k2:Tag |
        fresh x:Term in {
          with has(x, a) in { read(x, k1) },
          read(x, k2)
        }
        |- leak(a, k1, k2);

      SurviveAfter . a:Tag, b:Tag, k1:Tag, k2:Tag |
        fresh x:Term in {
          with has(x, a) in {
            with has(x, b) in { read(x, k1) },
            read(x, k2)
          }
        }
        |- survive(a, b, k1, k2);

      SiblingScopes . a:Tag, b:Tag, k1:Tag, k2:Tag |
        fresh x:Term in {
          with has(x, a) in { read(x, k1) },
          with has(x, b) in { read(x, k2) }
        }
        |- siblings(a, b, k1, k2);
    }
  }
  theory Switch()
}
"""

TA, TB, TC = '("A")', '("B")', '("C")'
UNIT = '("Unit")'


def wrap(t):
    return f'("Wrap" {t})'


def box(v, body):
    return f'("Box" ({v}. {body}))'


def lam(tag, v, body):
    return f'("Lam" {tag} ({v}. {body}))'


def parse_one(text):
    [tree] = forms(text)
    return tree


def write_module(work):
    work = Path(work).resolve()
    work.mkdir(parents=True, exist_ok=True)
    module = work / "ScopedSwitch.module"
    module.write_text(MODULE_TEXT)
    return module


def compile_context_reference(binary, module, out_path, mode, lang="petta"):
    script = (
        f'!(import! &self {json.dumps(str(PROOFS_LIB))})\n'
        f'!(case (gslt:compile-contexts {json.dumps(str(module))} {json.dumps(THEORY)} LNil {mode})\n'
        f'  (((Compiled $rules $frames $text) (fs:write {json.dumps(str(out_path))} $text))\n'
        f'   ($bad (Refused {json.dumps(mode)} $bad))))\n'
    )
    out_path.unlink(missing_ok=True)
    res = subprocess.run(
        [str(binary), "--lang", lang, "-e", script],
        cwd=ROOT, text=True, capture_output=True, timeout=180,
    )
    if res.returncode != 0 or res.stderr or not out_path.is_file():
        raise AssertionError((mode, lang, res.returncode, res.stdout[:400], res.stderr[:300]))
    return out_path.read_text()


def compile_direct(binary, module, out_path, *options):
    out_path.unlink(missing_ok=True)
    res = subprocess.run(
        [str(binary), "--no-results", "--lang", "petta", str(COMPILER), str(out_path), str(module), THEORY, *options],
        cwd=ROOT, text=True, capture_output=True, timeout=120,
    )
    if res.returncode == 0 and out_path.is_file():
        return True, out_path.read_text()
    return False, (res.stdout + "\n" + res.stderr).strip()


def run_tcalc(binary, program, request, *, budget=BUDGET, allow_error=False):
    res = subprocess.run(
        [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        cwd=ROOT, input=program + "\n" + request + "\n",
        text=True, capture_output=True, timeout=90,
    )
    if not allow_error and (res.returncode != 0 or res.stderr):
        raise AssertionError((res.returncode, res.stderr[:300], request[:180]))
    return res.returncode, res.stdout, res.stderr


def run_infer_queries(binary, program, queries, *, budget=BUDGET):
    _, stdout, _ = run_tcalc(binary, program, "\n".join(queries), budget=budget)
    results, current = [], []
    for row in forms(stdout):
        if row and row[0] == "answer":
            payload = () if row[2] == "arguments" else row[2][1:]
            current.append(payload)
        elif row and row[0] == "queried":
            results.append((row[2], current))
            current = []
    assert len(results) == len(queries) and not current, (len(results), len(queries))
    return results


def run_direct_goal(binary, program, goal_line, *, budget=BUDGET):
    _, stdout, _ = run_tcalc(binary, program, goal_line, budget=budget)
    rows = forms(stdout)
    outcomes = [r for r in rows if r and r[0] == "outcome"]
    explored = [r for r in rows if r and r[0] == "explored"]
    assert len(explored) == 1, (goal_line[:140], explored)
    summary = dict(explored[0][1:])
    return outcomes, summary


def waiting(item):
    # Only the active body counts. A quoted continuation may mention a goal
    # that will never run. An exit depending on its own binder cannot return.
    while isinstance(item, tuple) and len(item) == 3 and item[0] == "@scope":
        binder, item = item[2]
        assert binder.endswith(".")
    return isinstance(item, tuple) and item and item[0] in ("goal", "@exit")


def goal_free_outcomes(outcomes):
    return [o for o in outcomes if not any(waiting(item) for item in o[1:])]


def declared_and_direct_cases():
    """Shared semantic cases: (id, declared_query, direct_goal, expected_answer_tuples_or_None).

    expected is:
      - None for a refusal,
      - a set of parsed answer tuples matching the direct `(answer ...)` payload
        (for closed/predicate queries expecting `(answer ok)`, use `{("ok",)}` on direct
         and `()` on declared).
    """
    lam_x = lam(TA, "x", "x")
    lam_v = lam(TA, "v", "v")
    lam_z = lam(TA, "z", "z")
    weaken = lam(TA, "x", lam(TB, "y", "x"))
    weaken_alpha = lam(TA, "u", lam(TB, "w", "u"))
    shadow = lam(TA, "x", lam(TB, "x", "x"))
    shadow_weaken_3 = lam(TA, "x", lam(TB, "x", lam(TC, "y", "x")))
    nested_outer = lam(TA, "x", lam(TB, "y", lam(TC, "z", "x")))
    nested_outer_alpha = lam(TA, "p", lam(TB, "q", lam(TC, "r", "p")))
    nested_mid = lam(TA, "x", lam(TB, "y", lam(TC, "z", "y")))
    nested_inner = lam(TA, "x", lam(TB, "y", lam(TC, "z", "z")))
    nested_outer_wrap = lam(TA, "x", lam(TB, "y", lam(TC, "z", wrap("x"))))
    nested_shadow_mid = lam(TA, "u", lam(TB, "u", lam(TC, "v", "u")))
    nested_shadow_inner = lam(TA, "x", lam(TB, "y", lam(TC, "x", "x")))

    a, b, c = parse_one(TA), parse_one(TB), parse_one(TC)
    unit, wunit = parse_one(UNIT), parse_one(wrap(UNIT))

    return [
        # Named fresh binder, local `with`, alpha, weakening, shadowing
        ("read_fresh_x", f'(query read {lam_x})',
         f'(goal (read {lam_x} $k) (@ (answer $k)))', {(a,)}),
        ("read_alpha_v", f'(query read {lam_v})',
         f'(goal (read {lam_v} $k) (@ (answer $k)))', {(a,)}),
        ("read_alpha_z", f'(query read {lam_z})',
         f'(goal (read {lam_z} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken", f'(query read {weaken})',
         f'(goal (read {weaken} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken_alpha", f'(query read {weaken_alpha})',
         f'(goal (read {weaken_alpha} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken_wrong_refused", f'(query read {weaken} (out {TB}))',
         f'(goal (read {weaken} {TB}) (@ (answer ok)))', None),
        ("read_shadow", f'(query read {shadow})',
         f'(goal (read {shadow} $k) (@ (answer $k)))', {(b,)}),
        ("read_shadow_outer_refused", f'(query read {shadow} (out {TA}))',
         f'(goal (read {shadow} {TA}) (@ (answer ok)))', None),
        ("read_shadow_weaken_3", f'(query read {shadow_weaken_3})',
         f'(goal (read {shadow_weaken_3} $k) (@ (answer $k)))', {(b,)}),
        ("read_shadow_weaken_3_outer_refused", f'(query read {shadow_weaken_3} (out {TA}))',
         f'(goal (read {shadow_weaken_3} {TA}) (@ (answer ok)))', None),
        ("read_unit_under_binders", f'(query read {lam(TA, "x", lam(TB, "y", UNIT))})',
         f'(goal (read {lam(TA, "x", lam(TB, "y", UNIT))} $k) (@ (answer $k)))', {(c,)}),
        ("has_outside_scope_refused", f'(query has {UNIT})',
         f'(goal (has {UNIT} $k) (@ (answer $k)))', None),

        # Higher-order calls using outer variable across two nested binders
        ("cross2_outer_x", f'(query cross2 {nested_outer})',
         f'(goal (cross2 {nested_outer} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_alpha", f'(query cross2 {nested_outer_alpha})',
         f'(goal (cross2 {nested_outer_alpha} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_wrap", f'(query cross2 {nested_outer_wrap})',
         f'(goal (cross2 {nested_outer_wrap} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_wrong_refused", f'(query cross2 {nested_outer} (out {TB}))',
         f'(goal (cross2 {nested_outer} {TB}) (@ (answer ok)))', None),
        ("cross2_mid_y", f'(query cross2 {nested_mid})',
         f'(goal (cross2 {nested_mid} $k) (@ (answer $k)))', {(b,)}),
        ("cross2_inner_z", f'(query cross2 {nested_inner})',
         f'(goal (cross2 {nested_inner} $k) (@ (answer $k)))', {(c,)}),
        ("cross2_shadow_mid", f'(query cross2 {nested_shadow_mid})',
         f'(goal (cross2 {nested_shadow_mid} $k) (@ (answer $k)))', {(b,)}),
        ("cross2_shadow_mid_outer_refused", f'(query cross2 {nested_shadow_mid} (out {TA}))',
         f'(goal (cross2 {nested_shadow_mid} {TA}) (@ (answer ok)))', None),
        ("cross2_shadow_inner", f'(query cross2 {nested_shadow_inner})',
         f'(goal (cross2 {nested_shadow_inner} $k) (@ (answer $k)))', {(c,)}),

        # Two facts for the same subject (both reachable; neither overwrites the other)
        ("dual_both_answers", f'(query dual {TA} {TB})',
         f'(goal (dual {TA} {TB} $k) (@ (answer $k)))', {(a,), (b,)}),
        ("dual_first_closed", f'(query dual {TA} {TB} (out {TA}))',
         f'(goal (dual {TA} {TB} {TA}) (@ (answer ok)))', {("ok",)}),
        ("dual_second_closed", f'(query dual {TA} {TB} (out {TB}))',
         f'(goal (dual {TA} {TB} {TB}) (@ (answer ok)))', {("ok",)}),
        ("dual_missing_c_refused", f'(query dual {TA} {TB} (out {TC}))',
         f'(goal (dual {TA} {TB} {TC}) (@ (answer ok)))', None),
        ("dual_same_tag", f'(query dual {TA} {TA})',
         f'(goal (dual {TA} {TA} $k) (@ (answer $k)))', {(a,)}),

        # Two facts for the same subject + comparison after calls inside nested `with`
        ("distinct_ab_both_orders", f'(query distinct {TA} {TB})',
         f'(goal (distinct {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(a, b), (b, a)}),
        ("distinct_ab_equal_refused", f'(query distinct {TA} {TB} (out {TA} {TA}))',
         f'(goal (distinct {TA} {TB} {TA} {TA}) (@ (answer ok)))', None),
        ("distinct_aa_refused", f'(query distinct {TA} {TA})',
         f'(goal (distinct {TA} {TA} $k1 $k2) (@ (answer $k1 $k2)))', None),

        # Comparisons (`==` and `/=`) after scoped calls (top-level and inside `with`)
        ("matches_ok", f'(query matches {lam_x} {TA})',
         f'(goal (matches {lam_x} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matches_weaken_ok", f'(query matches {weaken} {TA})',
         f'(goal (matches {weaken} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matches_shadow_wrong_refused", f'(query matches {shadow} {TA})',
         f'(goal (matches {shadow} {TA}) (@ (answer ok)))', None),
        ("differs_ok", f'(query differs {lam_x} {TB})',
         f'(goal (differs {lam_x} {TB}) (@ (answer ok)))', {("ok",)}),
        ("differs_equal_refused", f'(query differs {lam_x} {TA})',
         f'(goal (differs {lam_x} {TA}) (@ (answer ok)))', None),
        ("sameTag_alpha_ok", f'(query sameTag {lam_x} {lam_z})',
         f'(goal (sameTag {lam_x} {lam_z}) (@ (answer ok)))', {("ok",)}),
        ("sameTag_weaken_ok", f'(query sameTag {weaken} {lam_z})',
         f'(goal (sameTag {weaken} {lam_z}) (@ (answer ok)))', {("ok",)}),
        ("sameTag_shadow_refused", f'(query sameTag {shadow} {lam_z})',
         f'(goal (sameTag {shadow} {lam_z}) (@ (answer ok)))', None),
        ("matchInside_ok", f'(query matchInside {TA} {TA})',
         f'(goal (matchInside {TA} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matchInside_wrong_refused", f'(query matchInside {TA} {TB})',
         f'(goal (matchInside {TA} {TB}) (@ (answer ok)))', None),

        # Attempted escape of a fresh binder into an outer output
        ("leave_closed_ok", f'(query leave {box("v", UNIT)})',
         f'(goal (leave {box("v", UNIT)} $out) (@ (answer $out)))', {(unit,)}),
        ("leave_closed_wrap_ok", f'(query leave {box("v", wrap(UNIT))})',
         f'(goal (leave {box("v", wrap(UNIT))} $out) (@ (answer $out)))', {(wunit,)}),
        ("leave_escape_var_refused", f'(query leave {box("v", "v")})',
         f'(goal (leave {box("v", "v")} $out) (@ (answer $out)))', None),
        ("leave_escape_wrap_refused", f'(query leave {box("v", wrap("v"))})',
         f'(goal (leave {box("v", wrap("v"))} $out) (@ (answer $out)))', None),
        ("leave_escape_closed_refused", f'(query leave {box("v", "v")} (out {UNIT}))',
         f'(goal (leave {box("v", "v")} {UNIT}) (@ (answer ok)))', None),

        # Scope ending: non-leakage after `with`, outer survival, sibling isolation
        ("leak_after_scope_refused", f'(query leak {TA})',
         f'(goal (leak {TA} $k1 $k2) (@ (answer $k1 $k2)))', None),
        ("leak_after_closed_refused", f'(query leak {TA} (out {TA} {TA}))',
         f'(goal (leak {TA} {TA} {TA}) (@ (answer ok)))', None),
        ("survive_outer_open", f'(query survive {TA} {TB})',
         f'(goal (survive {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(b, a), (a, a)}),
        ("survive_ba_closed_ok", f'(query survive {TA} {TB} (out {TB} {TA}))',
         f'(goal (survive {TA} {TB} {TB} {TA}) (@ (answer ok)))', {("ok",)}),
        ("survive_inner_leaked_bb_refused", f'(query survive {TA} {TB} (out {TB} {TB}))',
         f'(goal (survive {TA} {TB} {TB} {TB}) (@ (answer ok)))', None),
        ("survive_inner_leaked_ab_refused", f'(query survive {TA} {TB} (out {TA} {TB}))',
         f'(goal (survive {TA} {TB} {TA} {TB}) (@ (answer ok)))', None),
        ("siblings_isolated_open", f'(query siblings {TA} {TB})',
         f'(goal (siblings {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(a, b)}),
        ("siblings_first_leaked_refused", f'(query siblings {TA} {TB} (out {TA} {TA}))',
         f'(goal (siblings {TA} {TB} {TA} {TA}) (@ (answer ok)))', None),
        ("siblings_second_leaked_refused", f'(query siblings {TA} {TB} (out {TB} {TB}))',
         f'(goal (siblings {TA} {TB} {TB} {TB}) (@ (answer ok)))', None),
    ]


def proof_cases():
    """Positive and negative proof-checking queries for `gslt:compile-contexts ... proofs`."""
    p_a = f'("proof:ReadLam" {TA} (x. (h. ("proof:ReadHas" h))))'
    p_b = f'("proof:ReadLam" {TB} (z. (h. ("proof:ReadHas" h))))'
    p_weaken = f'("proof:ReadLam" {TA} (x. (hx. ("proof:ReadLam" {TB} (y. (hy. ("proof:ReadHas" hx)))))))'
    p_shadow = f'("proof:ReadLam" {TA} (x. (hx. ("proof:ReadLam" {TB} (y. (hy. ("proof:ReadHas" hy)))))))'
    p_cross_x = (
        f'("proof:CrossTwo" {TA} {TB} {TC} '
        f'(x. (hx. (y. (hy. (z. (hz. ("proof:ApplyFun" (u. x) z ("proof:ReadHas" hx)))))))))'
    )
    p_cross_y = (
        f'("proof:CrossTwo" {TA} {TB} {TC} '
        f'(x. (hx. (y. (hy. (z. (hz. ("proof:ApplyFun" (u. y) z ("proof:ReadHas" hy)))))))))'
    )
    p_cross_z = (
        f'("proof:CrossTwo" {TA} {TB} {TC} '
        f'(x. (hx. (y. (hy. (z. (hz. ("proof:ApplyFun" (u. u) z ("proof:ReadHas" hz)))))))))'
    )
    p_cross_wrap = (
        f'("proof:CrossTwo" {TA} {TB} {TC} '
        f'(x. (hx. (y. (hy. (z. (hz. ("proof:ApplyFun" (u. ("Wrap" x)) z ("proof:ReadWrap" ("proof:ReadHas" hx))))))))))'
    )
    return [
        ("proof_read_single", f'(query read {p_a})', True),
        ("proof_read_weaken", f'(query read {p_weaken})', True),
        ("proof_read_shadow", f'(query read {p_shadow})', True),
        ("proof_cross2_outer_x", f'(query cross2 {p_cross_x})', True),
        ("proof_cross2_mid_y", f'(query cross2 {p_cross_y})', True),
        ("proof_cross2_inner_z", f'(query cross2 {p_cross_z})', True),
        ("proof_cross2_outer_wrap", f'(query cross2 {p_cross_wrap})', True),
        ("proof_dual_first", f'(query dual ("proof:TwoFacts" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha))))))', True),
        ("proof_dual_second", f'(query dual ("proof:TwoFacts" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb))))))', True),
        ("proof_distinct_ab_ok",
         f'(query distinct ("proof:BothDistinct" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" hb))))))',
         True),
        ("proof_distinct_same_refused",
         f'(query distinct ("proof:BothDistinct" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" ha))))))',
         False),
        ("proof_distinct_aa_refused",
         f'(query distinct ("proof:BothDistinct" {TA} {TA} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" hb))))))',
         False),
        ("proof_matches_ok", f'(query matches ("proof:MatchTag" {TA} {p_a}))', True),
        ("proof_matches_refused", f'(query matches ("proof:MatchTag" {TB} {p_a}))', False),
        ("proof_differs_ok", f'(query differs ("proof:DifferTag" {TB} {p_a}))', True),
        ("proof_differs_refused", f'(query differs ("proof:DifferTag" {TA} {p_a}))', False),
        ("proof_sameTag_ok", f'(query sameTag ("proof:SameTag" {p_a} {p_a}))', True),
        ("proof_sameTag_refused", f'(query sameTag ("proof:SameTag" {p_a} {p_b}))', False),
        ("proof_matchInside_ok", f'(query matchInside ("proof:InScopeEq" {TA} {TA} (x. (h. ("proof:ReadHas" h)))))', True),
        ("proof_matchInside_refused", f'(query matchInside ("proof:InScopeEq" {TA} {TB} (x. (h. ("proof:ReadHas" h)))))', False),
        ("proof_leave_closed_ok", f'(query leave ("proof:TryEscape" (x. (h. ("proof:EchoUnit")))))', True),
        ("proof_leave_escape_refused", f'(query leave ("proof:TryEscape" (x. (h. ("proof:EchoHas" h)))))', False),
        ("proof_leave_escape_wrap_refused", f'(query leave ("proof:TryEscape" (x. (h. ("proof:EchoWrap" ("proof:EchoHas" h))))))', False),
        ("proof_survive_ba_ok",
         f'(query survive ("proof:SurviveAfter" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb)))) (x. (ha. ("proof:ReadHas" ha)))))',
         True),
        ("proof_survive_wrong_out_refused",
         f'(query survive ("proof:SurviveAfter" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb)))) (x. (ha. ("proof:ReadHas" ha)))) (out {TA} {TB} {TB} {TB}))',
         False),
        ("proof_siblings_ok",
         f'(query siblings ("proof:SiblingScopes" {TA} {TB} (x. (ha. ("proof:ReadHas" ha))) (x. (hb. ("proof:ReadHas" hb)))))',
         True),
        ("proof_siblings_wrong_out_refused",
         f'(query siblings ("proof:SiblingScopes" {TA} {TB} (x. (ha. ("proof:ReadHas" ha))) (x. (hb. ("proof:ReadHas" hb)))) (out {TA} {TB} {TA} {TA}))',
         False),
        ("proof_leak_refused",
         f'(query leak ("proof:LeakAfter" {TA} (x. (ha. ("proof:ReadHas" ha))) (x. ("proof:ReadUnit"))))',
         False),
    ]


def direct_sort_boundary_cases():
    """Ill-sorted inputs, open inputs, and bad partial outputs must block at entry."""
    return [
        ("ill_sorted_read_input", f'(goal (read {TA} $k) (@ (answer $k)))'),
        ("ill_sorted_read_output", f'(goal (read {lam(TA, "x", "x")} {UNIT}) (@ (answer ok)))'),
        ("ill_sorted_cross2_input", f'(goal (cross2 {TA} $k) (@ (answer $k)))'),
        ("open_read_input", '(goal (read $t $k) (@ (answer $t $k)))'),
        ("ill_sorted_survive_partial_out", f'(goal (survive {TA} {TB} {UNIT} $k2) (@ (answer $k2)))'),
        ("ill_sorted_leave_partial_out", f'(goal (leave {box("v", UNIT)} ("Wrap" {TA})) (@ (answer ok)))'),
    ]


def check_reference(binary, module, work):
    decl_petta = compile_context_reference(binary, module, work / "switch_declared_petta.tcalc", "declared", "petta")
    decl_he = compile_context_reference(binary, module, work / "switch_declared_he.tcalc", "declared", "he")
    assert decl_petta == decl_he, "declared compile-contexts output differs between petta and he"

    proofs_petta = compile_context_reference(binary, module, work / "switch_proofs_petta.tcalc", "proofs", "petta")
    proofs_he = compile_context_reference(binary, module, work / "switch_proofs_he.tcalc", "proofs", "he")
    assert proofs_petta == proofs_he, "proofs compile-contexts output differs between petta and he"

    cases = declared_and_direct_cases()
    decl_results = run_infer_queries(binary, decl_petta, [q for _, q, _, _ in cases])
    for (cid, q, _, expected), (verdict, answers) in zip(cases, decl_results, strict=True):
        if expected is None:
            assert verdict == "refused" and not answers, (cid, verdict, answers, q)
        else:
            assert verdict == "answered", (cid, verdict, q)
            if expected == {("ok",)}:
                # Closed-output or zero-output query: check verdict answered (with empty or matching output tuple).
                assert len(answers) >= 1, (cid, answers, q)
            else:
                assert set(answers) == expected, (cid, set(answers), expected, q)

    p_cases = proof_cases()
    proof_results = run_infer_queries(binary, proofs_petta, [q for _, q, _ in p_cases])
    for (cid, q, should_pass), (verdict, answers) in zip(p_cases, proof_results, strict=True):
        if should_pass:
            assert verdict == "answered" and len(answers) == 1, (cid, verdict, answers, q)
        else:
            assert verdict == "refused" and not answers, (cid, verdict, answers, q)

    return len(cases), len(p_cases)


def firings(binary, module, target, *options):
    ok, program = compile_direct(binary, module, target, *options)
    if not ok:
        raise AssertionError(f"direct compilation of {THEORY} refused: {program}")

    prog_forms = forms(program)
    assert any(r and r[0] == "transform" for r in prog_forms), "direct output has no transform rules"
    assert not any(r and r[0] in ("infer", "mode") for r in prog_forms), "direct output fell back to infer/mode"
    return program


def check_proof_firings(binary, module, work, reference):
    program = firings(binary, module, work / "switch_proof_firings.tcalc", "--proofs")
    # A proof determines every field of the original judgment. Only
    # closed proposals supply the fields to the checker in advance.
    widths = {"read": 2, "cross2": 2, "dual": 3, "distinct": 4, "matches": 2,
              "differs": 2, "sameTag": 2, "matchInside": 2, "leave": 2,
              "survive": 4, "siblings": 4, "leak": 3}
    replay = []
    for cid, question, expected in proof_cases():
        _, head, proof, *proposed = parse_one(question)
        if proposed:
            [(tag, *fields)] = proposed
            assert tag == "out" and len(fields) == widths[head]
        else:
            fields = [f"$r{i}" for i in range(widths[head])]
        request = display(("goal", (head, proof, *fields), ("@", ("answer", *fields))))
        outcomes, summary = run_direct_goal(binary, program, request)
        assert summary.get("finished") == "true" and summary.get("cycle") == "false", (cid, summary)
        clean = goal_free_outcomes(outcomes)
        answers = [a for _, *state in outcomes for a in state if a[0] == "answer"]
        assert len(clean) == len(answers) == int(expected), (cid, clean, answers)
        if expected:
            [answer] = answers
            assert clean == [("outcome", answer)] and len(answer) == widths[head] + 1, (cid, clean)
            replay.append(display(("query", head, proof, ("out", *answer[1:]))))
    if reference:
        original = (work / "switch_proofs_petta.tcalc").read_text()
        for request, (verdict, _) in zip(replay, run_infer_queries(binary, original, replay), strict=True):
            assert verdict == "answered", (request, verdict)
    return len(proof_cases())


def check_direct(binary, module, work):
    program = firings(binary, module, work / "switch_direct.tcalc")

    cases = declared_and_direct_cases()
    for cid, _, goal_line, expected in cases:
        outcomes, summary = run_direct_goal(binary, program, goal_line, budget=BUDGET)
        assert summary.get("finished") == "true" and summary.get("cycle") == "false", (cid, summary, goal_line)
        clean = goal_free_outcomes(outcomes)
        stuck = [o for o in outcomes if o not in clean]
        assert not any(
            isinstance(item, tuple) and item and item[0] == "answer"
            for o in stuck for item in o[1:]
        ), (cid, "answer leaked into stuck outcome", stuck)

        if expected is None:
            assert not clean, (cid, "expected refusal, got completed outcomes", clean)
        else:
            answers = set()
            for o in clean:
                assert len(o) == 2 and isinstance(o[1], tuple) and o[1][0] == "answer", (
                    cid, "completed outcome has leaked atoms or non-answer shape", o
                )
                answers.add(o[1][1:])
            assert answers == expected, (cid, answers, expected, goal_line)

    boundaries = direct_sort_boundary_cases()
    for cid, goal_line in boundaries:
        outcomes, summary = run_direct_goal(binary, program, goal_line, budget=BUDGET)
        assert summary.get("finished") == "true" and summary.get("cycle") == "false", (cid, summary)
        assert summary.get("states") == "1" and len(outcomes) == 1, (cid, summary, outcomes)
        [(_, item)] = outcomes
        assert isinstance(item, tuple) and item and item[0] == "goal", (cid, outcomes)

    return len(cases), len(boundaries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reference-only", action="store_true", help="Run only gslt:compile-contexts declared/proofs validation.")
    mode.add_argument("--direct-only", action="store_true", help="Run only direct tools/compile_module.metta firing validation.")
    options = parser.parse_args()

    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    module = write_module(work)

    parts = []
    if not options.direct_only:
        n_decl, n_proof = check_reference(binary, module, work)
        parts.append(f"reference {n_decl} declared + {n_proof} proof cases (petta==he)")
    if not options.reference_only:
        n_direct, n_bounds = check_direct(binary, module, work)
        n_proofs = check_proof_firings(binary, module, work, not options.direct_only)
        parts.append(f"direct {n_direct} scoped cases + {n_bounds} sort-boundary controls + {n_proofs} proofs")

    print("PASS: ScopedSwitch " + ", ".join(parts))


if __name__ == "__main__":
    main()
