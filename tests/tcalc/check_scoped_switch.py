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

Reference validation uses the proof recording and checking projections
on both hosts. Direct validation exercises the command line compiler,
including the typed goal boundary.
"""

import argparse
from pathlib import Path

from guest_derivations import forms
from firing_observations import emit, observe, project, recorded, request, selected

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


# Number of result fields in the written declarations. The proof checker
# reconstructs the original inputs as well.
OUTPUTS = {'"read"': 1, "has": 1, "apply2": 1, "cross2": 1, "dual": 1, "distinct": 2,
           "matches": 0, "differs": 0, "sameTag": 0, "matchInside": 0, "echo": 1,
           "leave": 1, "leak": 2, "survive": 2, "siblings": 2}
WIDTHS = {'"read"': 2, "cross2": 2, "dual": 3, "distinct": 4, "matches": 2,
          "differs": 2, "sameTag": 2, "matchInside": 2, "leave": 2,
          "survive": 4, "siblings": 4, "leak": 3}


def declared_and_direct_cases():
    """Shared semantic cases: (id, statement, direct_goal, expected_answer_tuples_or_None).

    expected is:
      - None for no solution,
      - a set of parsed answer tuples matching the direct `(answer ...)` payload
        (for closed/predicate queries expecting `(answer ok)`, use `{("ok",)}` on direct
         and the proposed fields on proof recording).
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
        ("read_fresh_x", f'("read" {lam_x})',
         f'(goal ("read" {lam_x} $k) (@ (answer $k)))', {(a,)}),
        ("read_alpha_v", f'("read" {lam_v})',
         f'(goal ("read" {lam_v} $k) (@ (answer $k)))', {(a,)}),
        ("read_alpha_z", f'("read" {lam_z})',
         f'(goal ("read" {lam_z} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken", f'("read" {weaken})',
         f'(goal ("read" {weaken} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken_alpha", f'("read" {weaken_alpha})',
         f'(goal ("read" {weaken_alpha} $k) (@ (answer $k)))', {(a,)}),
        ("read_weaken_wrong_empty", f'("read" {weaken} (out {TB}))',
         f'(goal ("read" {weaken} {TB}) (@ (answer ok)))', None),
        ("read_shadow", f'("read" {shadow})',
         f'(goal ("read" {shadow} $k) (@ (answer $k)))', {(b,)}),
        ("read_shadow_outer_empty", f'("read" {shadow} (out {TA}))',
         f'(goal ("read" {shadow} {TA}) (@ (answer ok)))', None),
        ("read_shadow_weaken_3", f'("read" {shadow_weaken_3})',
         f'(goal ("read" {shadow_weaken_3} $k) (@ (answer $k)))', {(b,)}),
        ("read_shadow_weaken_3_outer_empty", f'("read" {shadow_weaken_3} (out {TA}))',
         f'(goal ("read" {shadow_weaken_3} {TA}) (@ (answer ok)))', None),
        ("read_unit_under_binders", f'("read" {lam(TA, "x", lam(TB, "y", UNIT))})',
         f'(goal ("read" {lam(TA, "x", lam(TB, "y", UNIT))} $k) (@ (answer $k)))', {(c,)}),
        ("has_outside_scope_empty", f'(has {UNIT})',
         f'(goal (has {UNIT} $k) (@ (answer $k)))', None),

        # Higher-order calls using outer variable across two nested binders
        ("cross2_outer_x", f'(cross2 {nested_outer})',
         f'(goal (cross2 {nested_outer} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_alpha", f'(cross2 {nested_outer_alpha})',
         f'(goal (cross2 {nested_outer_alpha} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_wrap", f'(cross2 {nested_outer_wrap})',
         f'(goal (cross2 {nested_outer_wrap} $k) (@ (answer $k)))', {(a,)}),
        ("cross2_outer_wrong_empty", f'(cross2 {nested_outer} (out {TB}))',
         f'(goal (cross2 {nested_outer} {TB}) (@ (answer ok)))', None),
        ("cross2_mid_y", f'(cross2 {nested_mid})',
         f'(goal (cross2 {nested_mid} $k) (@ (answer $k)))', {(b,)}),
        ("cross2_inner_z", f'(cross2 {nested_inner})',
         f'(goal (cross2 {nested_inner} $k) (@ (answer $k)))', {(c,)}),
        ("cross2_shadow_mid", f'(cross2 {nested_shadow_mid})',
         f'(goal (cross2 {nested_shadow_mid} $k) (@ (answer $k)))', {(b,)}),
        ("cross2_shadow_mid_outer_empty", f'(cross2 {nested_shadow_mid} (out {TA}))',
         f'(goal (cross2 {nested_shadow_mid} {TA}) (@ (answer ok)))', None),
        ("cross2_shadow_inner", f'(cross2 {nested_shadow_inner})',
         f'(goal (cross2 {nested_shadow_inner} $k) (@ (answer $k)))', {(c,)}),

        # Two facts for the same subject (both reachable; neither overwrites the other)
        ("dual_both_answers", f'(dual {TA} {TB})',
         f'(goal (dual {TA} {TB} $k) (@ (answer $k)))', {(a,), (b,)}),
        ("dual_first_closed", f'(dual {TA} {TB} (out {TA}))',
         f'(goal (dual {TA} {TB} {TA}) (@ (answer ok)))', {("ok",)}),
        ("dual_second_closed", f'(dual {TA} {TB} (out {TB}))',
         f'(goal (dual {TA} {TB} {TB}) (@ (answer ok)))', {("ok",)}),
        ("dual_missing_c_empty", f'(dual {TA} {TB} (out {TC}))',
         f'(goal (dual {TA} {TB} {TC}) (@ (answer ok)))', None),
        ("dual_same_tag", f'(dual {TA} {TA})',
         f'(goal (dual {TA} {TA} $k) (@ (answer $k)))', {(a,)}),

        # Two facts for the same subject + comparison after calls inside nested `with`
        ("distinct_ab_both_orders", f'(distinct {TA} {TB})',
         f'(goal (distinct {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(a, b), (b, a)}),
        ("distinct_ab_equal_empty", f'(distinct {TA} {TB} (out {TA} {TA}))',
         f'(goal (distinct {TA} {TB} {TA} {TA}) (@ (answer ok)))', None),
        ("distinct_aa_empty", f'(distinct {TA} {TA})',
         f'(goal (distinct {TA} {TA} $k1 $k2) (@ (answer $k1 $k2)))', None),

        # Comparisons (`==` and `/=`) after scoped calls (top-level and inside `with`)
        ("matches_ok", f'(matches {lam_x} {TA})',
         f'(goal (matches {lam_x} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matches_weaken_ok", f'(matches {weaken} {TA})',
         f'(goal (matches {weaken} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matches_shadow_wrong_empty", f'(matches {shadow} {TA})',
         f'(goal (matches {shadow} {TA}) (@ (answer ok)))', None),
        ("differs_ok", f'(differs {lam_x} {TB})',
         f'(goal (differs {lam_x} {TB}) (@ (answer ok)))', {("ok",)}),
        ("differs_equal_empty", f'(differs {lam_x} {TA})',
         f'(goal (differs {lam_x} {TA}) (@ (answer ok)))', None),
        ("sameTag_alpha_ok", f'(sameTag {lam_x} {lam_z})',
         f'(goal (sameTag {lam_x} {lam_z}) (@ (answer ok)))', {("ok",)}),
        ("sameTag_weaken_ok", f'(sameTag {weaken} {lam_z})',
         f'(goal (sameTag {weaken} {lam_z}) (@ (answer ok)))', {("ok",)}),
        ("sameTag_shadow_empty", f'(sameTag {shadow} {lam_z})',
         f'(goal (sameTag {shadow} {lam_z}) (@ (answer ok)))', None),
        ("matchInside_ok", f'(matchInside {TA} {TA})',
         f'(goal (matchInside {TA} {TA}) (@ (answer ok)))', {("ok",)}),
        ("matchInside_wrong_empty", f'(matchInside {TA} {TB})',
         f'(goal (matchInside {TA} {TB}) (@ (answer ok)))', None),

        # Attempted escape of a fresh binder into an outer output
        ("leave_closed_ok", f'(leave {box("v", UNIT)})',
         f'(goal (leave {box("v", UNIT)} $out) (@ (answer $out)))', {(unit,)}),
        ("leave_closed_wrap_ok", f'(leave {box("v", wrap(UNIT))})',
         f'(goal (leave {box("v", wrap(UNIT))} $out) (@ (answer $out)))', {(wunit,)}),
        ("leave_escape_var_empty", f'(leave {box("v", "v")})',
         f'(goal (leave {box("v", "v")} $out) (@ (answer $out)))', None),
        ("leave_escape_wrap_empty", f'(leave {box("v", wrap("v"))})',
         f'(goal (leave {box("v", wrap("v"))} $out) (@ (answer $out)))', None),
        ("leave_escape_closed_empty", f'(leave {box("v", "v")} (out {UNIT}))',
         f'(goal (leave {box("v", "v")} {UNIT}) (@ (answer ok)))', None),

        # Scope ending: non-leakage after `with`, outer survival, sibling isolation
        ("leak_after_scope_empty", f'(leak {TA})',
         f'(goal (leak {TA} $k1 $k2) (@ (answer $k1 $k2)))', None),
        ("leak_after_closed_empty", f'(leak {TA} (out {TA} {TA}))',
         f'(goal (leak {TA} {TA} {TA}) (@ (answer ok)))', None),
        ("survive_outer_open", f'(survive {TA} {TB})',
         f'(goal (survive {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(b, a), (a, a)}),
        ("survive_ba_closed_ok", f'(survive {TA} {TB} (out {TB} {TA}))',
         f'(goal (survive {TA} {TB} {TB} {TA}) (@ (answer ok)))', {("ok",)}),
        ("survive_inner_leaked_bb_empty", f'(survive {TA} {TB} (out {TB} {TB}))',
         f'(goal (survive {TA} {TB} {TB} {TB}) (@ (answer ok)))', None),
        ("survive_inner_leaked_ab_empty", f'(survive {TA} {TB} (out {TA} {TB}))',
         f'(goal (survive {TA} {TB} {TA} {TB}) (@ (answer ok)))', None),
        ("siblings_isolated_open", f'(siblings {TA} {TB})',
         f'(goal (siblings {TA} {TB} $k1 $k2) (@ (answer $k1 $k2)))', {(a, b)}),
        ("siblings_first_leaked_empty", f'(siblings {TA} {TB} (out {TA} {TA}))',
         f'(goal (siblings {TA} {TB} {TA} {TA}) (@ (answer ok)))', None),
        ("siblings_second_leaked_empty", f'(siblings {TA} {TB} (out {TB} {TB}))',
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
        ("proof_read_single", f'("read" {p_a})', True),
        ("proof_read_weaken", f'("read" {p_weaken})', True),
        ("proof_read_shadow", f'("read" {p_shadow})', True),
        ("proof_cross2_outer_x", f'(cross2 {p_cross_x})', True),
        ("proof_cross2_mid_y", f'(cross2 {p_cross_y})', True),
        ("proof_cross2_inner_z", f'(cross2 {p_cross_z})', True),
        ("proof_cross2_outer_wrap", f'(cross2 {p_cross_wrap})', True),
        ("proof_dual_first", f'(dual ("proof:TwoFacts" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha))))))', True),
        ("proof_dual_second", f'(dual ("proof:TwoFacts" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb))))))', True),
        ("proof_distinct_ab_ok",
         f'(distinct ("proof:BothDistinct" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" hb))))))',
         True),
        ("proof_distinct_same_empty",
         f'(distinct ("proof:BothDistinct" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" ha))))))',
         False),
        ("proof_distinct_aa_empty",
         f'(distinct ("proof:BothDistinct" {TA} {TA} (x. (ha. (hb. ("proof:ReadHas" ha)))) (x. (ha. (hb. ("proof:ReadHas" hb))))))',
         False),
        ("proof_matches_ok", f'(matches ("proof:MatchTag" {TA} {p_a}))', True),
        ("proof_matches_empty", f'(matches ("proof:MatchTag" {TB} {p_a}))', False),
        ("proof_differs_ok", f'(differs ("proof:DifferTag" {TB} {p_a}))', True),
        ("proof_differs_empty", f'(differs ("proof:DifferTag" {TA} {p_a}))', False),
        ("proof_sameTag_ok", f'(sameTag ("proof:SameTag" {p_a} {p_a}))', True),
        ("proof_sameTag_empty", f'(sameTag ("proof:SameTag" {p_a} {p_b}))', False),
        ("proof_matchInside_ok", f'(matchInside ("proof:InScopeEq" {TA} {TA} (x. (h. ("proof:ReadHas" h)))))', True),
        ("proof_matchInside_empty", f'(matchInside ("proof:InScopeEq" {TA} {TB} (x. (h. ("proof:ReadHas" h)))))', False),
        ("proof_leave_closed_ok", f'(leave ("proof:TryEscape" (x. (h. ("proof:EchoUnit")))))', True),
        ("proof_leave_escape_empty", f'(leave ("proof:TryEscape" (x. (h. ("proof:EchoHas" h)))))', False),
        ("proof_leave_escape_wrap_empty", f'(leave ("proof:TryEscape" (x. (h. ("proof:EchoWrap" ("proof:EchoHas" h))))))', False),
        ("proof_survive_ba_ok",
         f'(survive ("proof:SurviveAfter" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb)))) (x. (ha. ("proof:ReadHas" ha)))))',
         True),
        ("proof_survive_wrong_out_empty",
         f'(survive ("proof:SurviveAfter" {TA} {TB} (x. (ha. (hb. ("proof:ReadHas" hb)))) (x. (ha. ("proof:ReadHas" ha)))) (out {TA} {TB} {TB} {TB}))',
         False),
        ("proof_siblings_ok",
         f'(siblings ("proof:SiblingScopes" {TA} {TB} (x. (ha. ("proof:ReadHas" ha))) (x. (hb. ("proof:ReadHas" hb)))))',
         True),
        ("proof_siblings_wrong_out_empty",
         f'(siblings ("proof:SiblingScopes" {TA} {TB} (x. (ha. ("proof:ReadHas" ha))) (x. (hb. ("proof:ReadHas" hb)))) (out {TA} {TB} {TA} {TA}))',
         False),
        ("proof_leak_empty",
         f'(leak ("proof:LeakAfter" {TA} (x. (ha. ("proof:ReadHas" ha))) (x. ("proof:ReadUnit"))))',
         False),
    ]


def direct_sort_boundary_cases():
    """Ill-sorted inputs, open inputs, and bad partial outputs must block at entry."""
    return [
        ("ill_sorted_read_input", f'(goal ("read" {TA} $k) (@ (answer $k)))'),
        ("ill_sorted_read_output", f'(goal ("read" {lam(TA, "x", "x")} {UNIT}) (@ (answer ok)))'),
        ("ill_sorted_cross2_input", f'(goal (cross2 {TA} $k) (@ (answer $k)))'),
        ("open_read_input", '(goal ("read" $t $k) (@ (answer $t $k)))'),
        ("ill_sorted_survive_partial_out", f'(goal (survive {TA} {TB} {UNIT} $k2) (@ (answer $k2)))'),
        ("ill_sorted_leave_partial_out", f'(goal (leave {box("v", UNIT)} ("Wrap" {TA})) (@ (answer ok)))'),
    ]


def check_proofs(binary, program, reference=None):
    """Check independent trees and resubmit inferred operands as closed proposals."""
    for cid, statement, expected in proof_cases():
        head, proof, *proposal = parse_one(statement)
        width = WIDTHS[head]
        if proposal:
            [(tag, *fields)] = proposal
            assert tag == "out" and len(fields) == width
        else:
            fields = [f"$r{i}" for i in range(width)]
        job = request(head, [proof, *fields], fields)
        answers = list(selected(binary, program, job, BUDGET))
        assert len(answers) == int(expected), (cid, answers)
        if expected:
            [answer] = answers
            assert len(answer) == width, (cid, answer)
            closed = request(head, [proof, *answer], ["ok"])
            assert list(selected(binary, reference or program, closed, BUDGET)) == [("ok",)], (cid, answer)
    return len(proof_cases())


def check_reference(binary, module, work):
    images = {}
    for projection in ("recording", "with-proofs"):
        pair = [project(binary, module, THEORY, work / f"switch-{projection}-{lang}.tcalc", projection, lang)
                for lang in ("petta", "he")]
        assert pair[0] == pair[1], projection
        images[projection] = pair[0]
    reader = images["with-proofs"]
    cases = declared_and_direct_cases()
    for cid, claim, _, expected in cases:
        results = set(recorded(binary, images["recording"], reader, claim, OUTPUTS, BUDGET))
        if expected == {("ok",)}:
            # A fully proposed result has the requested values. Predicates
            # have zero result fields and give a single empty tuple.
            last = parse_one(claim)[-1]
            expected = {last[1:] if last[0] == "out" else ()}
        assert results == (expected or set()), (cid, results, expected, claim)
    return len(cases), check_proofs(binary, reader), reader


def check_direct(binary, module, work, reader=None):
    ok, program = emit(binary, module, THEORY, work / "switch.tcalc")
    assert ok, program[:300]
    ok, checked = emit(binary, module, THEORY, work / "switch-checked.tcalc", "--checked")
    assert ok, checked[:300]
    ok, proofs = emit(binary, module, THEORY, work / "switch-proofs.tcalc", "--proofs")
    assert ok, proofs[:300]
    if reader is not None:
        assert reader == proofs

    cases = declared_and_direct_cases()
    for cid, _, goal, expected in cases:
        for image in (program, checked):
            actual = set(selected(binary, image, goal, BUDGET))
            assert actual == (expected or set()), (cid, actual, expected, goal)

    boundaries = direct_sort_boundary_cases()
    for cid, goal in boundaries:
        outcomes, summary = observe(binary, checked, goal, BUDGET)
        assert summary["finished"] == "true" and summary["cycle"] == "false", (cid, summary)
        assert summary["states"] == "1" and len(outcomes) == 1, (cid, summary, outcomes)
        [(_, item)] = outcomes
        assert item[0] == "goal" and item[1][0] == parse_one(goal)[1][0], (cid, outcomes)

    return len(cases), len(boundaries), check_proofs(binary, proofs, reader)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reference-only", action="store_true", help="Run only recording and proof reading on both hosts.")
    mode.add_argument("--direct-only", action="store_true", help="Run only direct tools/compile_module.metta firing validation.")
    options = parser.parse_args()

    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    module = write_module(work)

    parts = []
    reader = None
    if not options.direct_only:
        n_decl, n_proof, reader = check_reference(binary, module, work)
        parts.append(f"reference {n_decl} declared + {n_proof} proof cases (petta==he)")
    if not options.reference_only:
        n_direct, n_bounds, n_proofs = check_direct(binary, module, work, reader)
        parts.append(f"direct {n_direct} scoped cases + {n_bounds} sort-boundary controls + {n_proofs} proofs")

    print("PASS: ScopedSwitch " + ", ".join(parts))


if __name__ == "__main__":
    main()
