#!/usr/bin/env python3
"""Second-language correctness test for direct GSLT firing compilation on Matrix.module.

Uses examples/atp/Matrix.module (theory Connections): 10 plain sorts, 28 constructors
including the higher-order binder Universal, 8 ordinary declared judgments, and 24 pure
Horn-style inferences including the higher-order substitution rule Open.

Compiles with tools/compile_module.metta in both default firing mode and explicit
--inferences mode, verifies all well-formed answers and well-sorted refusals agree,
and checks binder renaming, concurrent/shared firings, and edited-definition controls.

Ill-typed and open-input controls check admission on the actual occurrence.
"""
import argparse
from pathlib import Path
import subprocess

from guest_derivations import forms

ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "examples/atp/Matrix.module"
COMPILER = ROOT / "tools/compile_module.metta"
THEORY = "Connections"

# Reusable Matrix.module terms (tcalc syntax)
Z = '("Z")'
S1 = '("S" ("Z"))'
S2 = '("S" ("S" ("Z")))'
NIL = '("Nil")'
STOP = '("Stop")'
HALT = '("Halt")'
EMPTY = '("EmptyRows")'

OBJ_A = f'("ObjectOf" {Z} {NIL})'
OBJ_B = f'("ObjectOf" {S1} {NIL})'
OBJ_C = f'("ObjectOf" {S2} {NIL})'


def P(t):
    return f'("ObjectOf" {Z} ("Cons" {t} {NIL}))'


def Q(t):
    return f'("ObjectOf" {S1} ("Cons" {t} {NIL}))'


def R(t, u):
    return f'("ObjectOf" {S2} ("Cons" {t} ("Cons" {u} {NIL})))'


def POS(o):
    return f'("Pos" {o})'


def NEG(o):
    return f'("Neg" {o})'


def EITHER(a, b):
    return f'("Either" {a} {b})'


def FORM(f):
    return f'("Formula" {f})'


def UNIV(v, body):
    return f'("Universal" ({v}. {body}))'


def CONS(a, ts):
    return f'("Cons" {a} {ts})'


def ENTRY(r, rs):
    return f'("Entry" {r} {rs})'


def EXTEND(i, args, route, more):
    return f'("Extend" {i} {args} {route} {more})'


def REDUCE(i, more):
    return f'("Reduce" {i} {more})'


# Matrices and connection articles exercising repeated Open, Extension, Ancestor/Reduce,
# binder renaming, wrong instantiation/route/ancestor index, and unsound split.
M1 = ENTRY(FORM(EITHER(NEG(P(OBJ_A)), NEG(P(OBJ_B)))),
           ENTRY(UNIV("x", FORM(POS(P("x")))), EMPTY))
M1_RENAMED = ENTRY(FORM(EITHER(NEG(P(OBJ_A)), NEG(P(OBJ_B)))),
                   ENTRY(UNIV("z", FORM(POS(P("z")))), EMPTY))
ART_M1_OK = f'("Split" {EXTEND(S1, CONS(OBJ_A, NIL), STOP, EXTEND(S1, CONS(OBJ_B, NIL), STOP, HALT))})'
ART_M1_BAD_ARG = f'("Split" {EXTEND(S1, CONS(OBJ_A, NIL), STOP, EXTEND(S1, CONS(OBJ_A, NIL), STOP, HALT))})'
ART_M1_EXTRA_ARG = (
    f'("Split" {EXTEND(S1, CONS(OBJ_A, NIL), STOP, EXTEND(S1, CONS(OBJ_B, CONS(OBJ_C, NIL)), STOP, HALT))})'
)

M2 = ENTRY(FORM(POS(P(OBJ_A))),
           ENTRY(FORM(EITHER(NEG(P(OBJ_A)), POS(Q(OBJ_A)))),
                 ENTRY(FORM(EITHER(NEG(Q(OBJ_A)), NEG(P(OBJ_A)))), EMPTY)))
ART_M2_OK = EXTEND(S1, NIL, '("L" ("Stop"))',
                   EXTEND(S2, NIL, '("L" ("Stop"))', REDUCE(S1, HALT)))
ART_M2_WRONG_RED = EXTEND(S1, NIL, '("L" ("Stop"))',
                          EXTEND(S2, NIL, '("L" ("Stop"))', REDUCE(Z, HALT)))
ART_M2_WRONG_ROUTE = EXTEND(S1, NIL, '("R" ("Stop"))',
                            EXTEND(S2, NIL, '("L" ("Stop"))', REDUCE(S1, HALT)))

M3 = ENTRY(UNIV("x", FORM(EITHER(POS(P("x")), POS(Q("x"))))),
           ENTRY(FORM(NEG(P(OBJ_A))),
                 ENTRY(FORM(NEG(Q(OBJ_B))), EMPTY)))
ART_M3_UNSOUND = f'("Split" {EXTEND(S1, NIL, STOP, EXTEND(S2, NIL, STOP, HALT))})'


def parse_one(text):
    [tree] = forms(text)
    return tree


def compile_module(binary, mod_path, out_path, *, inferences=False):
    cmd = [
        str(binary), "--no-results", "--lang", "petta",
        str(COMPILER), str(out_path), str(mod_path), THEORY,
    ]
    if inferences:
        cmd.append("--inferences")
    res = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=90)
    if res.returncode == 0 and out_path.is_file():
        return True, out_path.read_text()
    return False, (res.stdout + "\n" + res.stderr).strip()


def check_relay_image(binary, module, image, count):
    """The public Relay book and the standalone compiler must emit identical rules."""
    code = """!(import! &self guest)
!(let (Compiled $n $frames $text) (guest:firings (document:text &source) "Connections")
   (Same $n (== $text (document:text &image))))"""
    out = subprocess.run([binary, "--quiet", "--lang", "relay", "--relay-text", "source", module,
                          "--relay-text", "image", image, "-e", code],
                         cwd=ROOT, text=True, capture_output=True, timeout=90, check=True)
    if out.stderr or out.stdout.strip() != f"[(Same {count} True)]":
        raise AssertionError((module.name, out.stderr[:160], out.stdout[:160]))


def run_tcalc(binary, program, request, *, budget=100000, allow_error=False):
    res = subprocess.run(
        [str(binary), "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
        cwd=ROOT, input=program + "\n" + request + "\n",
        text=True, capture_output=True, timeout=90,
    )
    if not allow_error and (res.returncode != 0 or res.stderr):
        raise AssertionError((res.returncode, res.stderr[:300], request[:160]))
    return res.returncode, res.stdout, res.stderr


def run_infer(binary, infer_prog, query_line, *, budget=100000):
    _, stdout, _ = run_tcalc(binary, infer_prog, query_line, budget=budget)
    rows = forms(stdout)
    queried = [r for r in rows if r and r[0] == "queried"]
    answers = [r for r in rows if r and r[0] == "answer"]
    assert len(queried) == 1, (query_line, queried)
    return queried[0], answers


def run_firing(binary, firing_prog, job, *, budget=100000):
    _, stdout, _ = run_tcalc(binary, firing_prog, job, budget=budget)
    rows = forms(stdout)
    outcomes = [r for r in rows if r and r[0] == "outcome"]
    explored = [r for r in rows if r and r[0] == "explored"]
    assert len(explored) == 1, (job[:120], explored)
    summary = dict(explored[0][1:])
    return outcomes, summary


def goal_free_outcomes(outcomes):
    """Outcomes in which every (goal ...) has been discharged."""
    return [o for o in outcomes if all(not (isinstance(item, tuple) and item and item[0] == "goal")
                                       for item in o[1:])]


def single_goal_cases():
    return [
        # Binder renaming & higher-order Open
        ("ho_rename_u",
         f'(query instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)})',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(P(OBJ_A))})')),
        ("ho_rename_w",
         f'(query instantiate {UNIV("w", FORM(POS(P("w"))))} {CONS(OBJ_A, NIL)})',
         f'(goal (instantiate {UNIV("w", FORM(POS(P("w"))))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(P(OBJ_A))})')),
        ("ho_rule_formal_names",
         f'(query instantiate {UNIV("a", UNIV("next", FORM(EITHER(POS("a"), NEG("next")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("a", UNIV("next", FORM(EITHER(POS("a"), NEG("next")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {EITHER(POS(OBJ_A), NEG(OBJ_B))})')),
        ("ho_nested_swap_uv",
         f'(query instantiate {UNIV("u", UNIV("v", FORM(POS(R("u", "v")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", UNIV("v", FORM(POS(R("u", "v")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(R(OBJ_A, OBJ_B))})')),
        ("ho_nested_swap_vu",
         f'(query instantiate {UNIV("v", UNIV("u", FORM(POS(R("v", "u")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("v", UNIV("u", FORM(POS(R("v", "u")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(R(OBJ_A, OBJ_B))})')),
        ("ho_shadow_inner_wins",
         f'(query instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(OBJ_B)})')),
        ("ho_shadow_wrong_outer",
         f'(query instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} (out {POS(OBJ_A)}))',
         f'(goal (instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} {POS(OBJ_A)}) (@ (answer ok)))',
         None),

        # Well-sorted wrong bodies & arity mismatches
        ("neg_wrong_body_term",
         f'(query instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} (out {POS(P(OBJ_B))}))',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} {POS(P(OBJ_B))}) (@ (answer ok)))',
         None),
        ("neg_wrong_body_pol",
         f'(query instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} (out {NEG(P(OBJ_A))}))',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} {NEG(P(OBJ_A))}) (@ (answer ok)))',
         None),
        ("neg_too_few_args",
         f'(query instantiate {UNIV("u", FORM(POS("u")))} {NIL})',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {NIL} $x) (@ (answer $x)))',
         None),
        ("neg_too_many_args",
         f'(query instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         None),

        # Multi-firing connection proofs (repeated Open/Extension, Ancestor/Reduce, wrong proofs)
        ("conn_m1_repeated_open_ext",
         f'(query connection {M1} {Z} {NIL} {ART_M1_OK})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m1_binder_renamed",
         f'(query connection {M1_RENAMED} {Z} {NIL} {ART_M1_OK})',
         f'(goal (connection {M1_RENAMED} {Z} {NIL} {ART_M1_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m1_wrong_second_arg",
         f'(query connection {M1} {Z} {NIL} {ART_M1_BAD_ARG})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_BAD_ARG}) (@ (answer ok)))',
         None),
        ("conn_m1_extra_arg",
         f'(query connection {M1} {Z} {NIL} {ART_M1_EXTRA_ARG})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_EXTRA_ARG}) (@ (answer ok)))',
         None),
        ("conn_m2_ancestor_reduce",
         f'(query connection {M2} {Z} {NIL} {ART_M2_OK})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m2_wrong_reduce_idx",
         f'(query connection {M2} {Z} {NIL} {ART_M2_WRONG_RED})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_WRONG_RED}) (@ (answer ok)))',
         None),
        ("conn_m2_wrong_route",
         f'(query connection {M2} {Z} {NIL} {ART_M2_WRONG_ROUTE})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_WRONG_ROUTE}) (@ (answer ok)))',
         None),
        ("conn_m3_unsound_split",
         f'(query connection {M3} {Z} {CONS(OBJ_A, NIL)} {ART_M3_UNSOUND})',
         f'(goal (connection {M3} {Z} {CONS(OBJ_A, NIL)} {ART_M3_UNSOUND}) (@ (answer ok)))',
         None),
    ]


def check_order_and_sharing(binary, firing_prog):
    """Verify concurrent premises, multiset multiplicity, and shared vs distinct variables."""
    # 1. Two independent concurrent Open firings using the same bound name u
    conc_same_u = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer first $x)))\n'
        f'(goal (instantiate {UNIV("u", FORM(NEG("u")))} {CONS(OBJ_B, NIL)} $y) (@ (answer second $y)))'
    )
    outs, summary = run_firing(binary, firing_prog, conc_same_u)
    assert summary["finished"] == "true" and summary["cycle"] == "false", summary
    assert len(outs) == 1, outs
    assert set(outs[0][1:]) == {
        parse_one(f'(answer first {POS(OBJ_A)})'),
        parse_one(f'(answer second {NEG(OBJ_B)})'),
    }, outs

    # 2. Repeated identical premise preserves multiset multiplicity
    conc_repeat = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))\n'
        f'(goal (instantiate {UNIV("v", FORM(POS("v")))} {CONS(OBJ_A, NIL)} $y) (@ (answer $y)))'
    )
    outs, summary = run_firing(binary, firing_prog, conc_repeat)
    assert summary["finished"] == "true" and summary["cycle"] == "false", summary
    expected_ans = parse_one(f'(answer {POS(OBJ_A)})')
    assert outs == [("outcome", expected_ans, expected_ans)], outs

    # 3. One succeeding + one failing concurrent premise leaves only the failing goal residual
    conc_mixed = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer good $x)))\n'
        f'(goal (instantiate {UNIV("v", FORM(POS("v")))} {CONS(OBJ_A, NIL)} {POS(OBJ_B)}) (@ (answer bad)))'
    )
    outs, summary = run_firing(binary, firing_prog, conc_mixed)
    assert summary["finished"] == "true" and len(outs) == 1, (outs, summary)
    assert parse_one(f'(answer good {POS(OBJ_A)})') in outs[0][1:], outs
    assert not goal_free_outcomes(outs), outs
    assert not any(isinstance(t, tuple) and t[:2] == ("answer", "bad") for t in outs[0][1:]), outs

    # 4. Both arguments of opposite are inputs. Each is the result of a
    # different instantiation, shared through the quoted continuation.
    seq_ok = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) '
        f'(@ (goal (instantiate {UNIV("v", FORM(NEG("v")))} {CONS(OBJ_A, NIL)} $y) '
        f'(@ (goal (opposite $x $y) (@ (answer $x $y)))))))'
    )
    outs, summary = run_firing(binary, firing_prog, seq_ok)
    assert summary["finished"] == "true" and summary["cycle"] == "false", summary
    assert outs == [("outcome", parse_one(f'(answer {POS(OBJ_A)} {NEG(OBJ_A)})'))], outs

    # 5. Conflicting sequential sharing of $x across two instantiate firings
    seq_conflict = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) '
        f'(@ (goal (instantiate {UNIV("v", FORM(POS("v")))} {CONS(OBJ_B, NIL)} $x) (@ (answer $x)))))'
    )
    outs, summary = run_firing(binary, firing_prog, seq_conflict)
    assert summary["finished"] == "true" and not goal_free_outcomes(outs), (outs, summary)

    # 6. Concurrent top-level sharing of $x: compatible vs conflicting
    conc_compat = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer inst $x)))\n'
        f'(goal (instantiate {UNIV("v", FORM(NEG("v")))} {CONS(OBJ_A, NIL)} $y) (@ (answer inst $y)))\n'
        f'(goal (opposite $x $y) (@ (answer opp $x $y)))'
    )
    outs, summary = run_firing(binary, firing_prog, conc_compat)
    assert summary["finished"] == "true" and summary["cycle"] == "false", summary
    clean = goal_free_outcomes(outs)
    assert len(clean) == 1 and set(clean[0][1:]) == {
        parse_one(f'(answer inst {POS(OBJ_A)})'),
        parse_one(f'(answer inst {NEG(OBJ_A)})'),
        parse_one(f'(answer opp {POS(OBJ_A)} {NEG(OBJ_A)})'),
    }, (clean, outs)

    conc_conflict = (
        f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer first $x)))\n'
        f'(goal (instantiate {UNIV("v", FORM(POS("v")))} {CONS(OBJ_B, NIL)} $x) (@ (answer second $x)))'
    )
    outs, summary = run_firing(binary, firing_prog, conc_conflict)
    assert summary["finished"] == "true" and not goal_free_outcomes(outs), (outs, summary)
    return 7


def check_edited_definitions(binary, work):
    """Verify semantic flips, continuation-name hygiene, and compiler-gate refusals."""
    orig = MODULE.read_text()

    # S1: Remove Open -> ground Body still passes, quantified Open flips to refused
    s1_src = orig.replace(
        '      Open . f:Object -> Row, a:Object, ts:Args, x:Form |\n'
        '        instantiate(?f[a],ts,x) |- instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),x);\n',
        '',
    )
    assert s1_src != orig
    s1_mod = work / "s1_no_open.module"
    s1_mod.write_text(s1_src)
    ok_f, s1_f = compile_module(binary, s1_mod, work / "s1_firings.tcalc")
    ok_i, s1_i = compile_module(binary, s1_mod, work / "s1_infers.tcalc", inferences=True)
    assert ok_f and ok_i, (s1_f, s1_i)
    assert sum(1 for r in forms(s1_f) if r and r[0] == "transform") == 23
    outs, _ = run_firing(binary, s1_f, f'(goal (instantiate {FORM(POS(OBJ_A))} {NIL} $x) (@ (answer $x)))')
    assert outs == [("outcome", parse_one(f'(answer {POS(OBJ_A)})'))], outs
    outs, _ = run_firing(binary, s1_f, f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))')
    assert not goal_free_outcomes(outs), outs
    q_s1, _ = run_infer(binary, s1_i, f'(query instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)})')
    assert q_s1 == ("queried", "instantiate", "refused"), q_s1

    # S2: Corrupt Open to substitute fixed OBJ_A instead of a -> A passes, B flips to refused
    s2_src = orig.replace(
        'instantiate(?f[a],ts,x) |- instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),x);',
        'instantiate(?f["ObjectOf"("Z"(),"Nil"())],ts,x) |- instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),x);',
    )
    assert s2_src != orig
    s2_mod = work / "s2_const_open.module"
    s2_mod.write_text(s2_src)
    ok_f, s2_f = compile_module(binary, s2_mod, work / "s2_firings.tcalc")
    ok_i, s2_i = compile_module(binary, s2_mod, work / "s2_infers.tcalc", inferences=True)
    assert ok_f and ok_i, (s2_f, s2_i)
    outs, _ = run_firing(binary, s2_f, f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} {POS(OBJ_A)}) (@ (answer ok)))')
    assert outs == [("outcome", parse_one('(answer ok)'))], outs
    outs, _ = run_firing(binary, s2_f, f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_B, NIL)} {POS(OBJ_B)}) (@ (answer ok)))')
    assert not goal_free_outcomes(outs), outs
    q_s2, _ = run_infer(binary, s2_i, f'(query instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_B, NIL)} (out {POS(OBJ_B)}))')
    assert q_s2 == ("queried", "instantiate", "refused"), q_s2

    # S3: Corrupt PN to Pos/Pos -> M2 connection proof flips from answered to refused
    s3_src = orig.replace('      PN . i:Object |- opposite("Pos"(i),"Neg"(i));',
                          '      PN . i:Object |- opposite("Pos"(i),"Pos"(i));')
    assert s3_src != orig
    s3_mod = work / "s3_bad_pn.module"
    s3_mod.write_text(s3_src)
    ok_f, s3_f = compile_module(binary, s3_mod, work / "s3_firings.tcalc")
    ok_i, s3_i = compile_module(binary, s3_mod, work / "s3_infers.tcalc", inferences=True)
    assert ok_f and ok_i, (s3_f, s3_i)
    outs, _ = run_firing(binary, s3_f, f'(goal (connection {M2} {Z} {NIL} {ART_M2_OK}) (@ (answer ok)))')
    assert not goal_free_outcomes(outs), outs
    q_s3, _ = run_infer(binary, s3_i, f'(query connection {M2} {Z} {NIL} {ART_M2_OK})')
    assert q_s3 == ("queried", "connection", "refused"), q_s3

    # R6: Rename Open's formal x:Form -> next:Form -> continuation variable avoids $next clash
    r6_src = orig.replace(
        'Open . f:Object -> Row, a:Object, ts:Args, x:Form |\n'
        '        instantiate(?f[a],ts,x) |- instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),x);',
        'Open . f:Object -> Row, a:Object, ts:Args, next:Form |\n'
        '        instantiate(?f[a],ts,next) |- instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),next);',
    )
    assert r6_src != orig
    r6_mod = work / "r6_formal_next.module"
    r6_mod.write_text(r6_src)
    ok_f, r6_f = compile_module(binary, r6_mod, work / "r6_firings.tcalc")
    assert ok_f, r6_f
    [open_rule] = [r for r in forms(r6_f) if r and r[0] == "transform" and r[1] == '"Open"']
    # (transform "Open" (take (goal (instantiate ... $next) $cont)) (make ...))
    take_goal = open_rule[2][1]
    assert take_goal[1][3] == "$next" and take_goal[2] != "$next", open_rule
    outs, _ = run_firing(binary, r6_f, f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))')
    assert outs == [("outcome", parse_one(f'(answer {POS(OBJ_A)})'))], outs

    # Compare opening a fresh name with using the actual argument.
    # A constant body is independent of the name in either reading.
    for label, body in [
        ("r3_fresh_open", 'fresh v:Object in { instantiate(?f[v],ts,x) }'),
        ("r4_local_with", 'with opposite("Pos"(a),"Neg"(a)) in { instantiate(?f[a],ts,x) }'),
    ]:
        mod = work / f"{label}.module"
        mod.write_text(orig.replace('instantiate(?f[a],ts,x)', body, 1))
        ok, program = compile_module(binary, mod, work / f"{label}.tcalc")
        assert ok, (label, program[:160])
        for value in (OBJ_A, "u"):
            call = f'(instantiate {UNIV("u", FORM(POS(value)))} {CONS(OBJ_A, NIL)} $x)'
            rows, summary = run_firing(binary, program, f'(goal {call} (@ (answer $x)))')
            assert summary["finished"] == "true" and summary["cycle"] == "false", (call, summary)
            actual = [r[1:] for r in rows if r[1][0] == "answer"]
            expected = [] if value == "u" and label == "r3_fresh_open" else [(parse_one(f'(answer {POS(OBJ_A)})'),)]
            assert actual == expected and all(len(r) == 2 for r in rows), (label, call, rows)

    # Compiler-gate refusals on edited modules
    refusals = [
        ("r1_equations",
         orig.replace("    Judgments {", '    Equations { Eq . x:Object |- x = x; }\n    Judgments {', 1),
         "the firing target needs rules for rewrites or equations"),
        ("r2_rewrites",
         orig.replace("    Judgments {", '    Rewrites { Rw . x:Object |- "Pos"(x) ~> "Neg"(x); }\n    Judgments {', 1),
         "the firing target needs rules for rewrites or equations"),
        ("unknown_open_sort",
         orig.replace('instantiate(?f[a],ts,x)', 'fresh v:Ghost in { instantiate(?f[a],ts,x) }', 1),
         "a fresh variable has an undeclared sort"),
        ("wrong_local_sort",
         orig.replace('instantiate(?f[a],ts,x)', 'with opposite(a,"Neg"(a)) in { instantiate(?f[a],ts,x) }', 1),
         "a judgment argument has the wrong sort"),
        ("r5a_undeclared_j",
         orig.replace('lookup(s,i,y)', 'ghost(s,i,y)', 1),
         "an inference calls an undeclared judgment"),
        ("r5b_wrong_arity",
         orig.replace('opposite(x,y)', 'opposite(x)', 1),
         "an inference call has the wrong number of arguments"),
        ("r5c_wrong_sort",
         orig.replace('opposite(x,y)', 'opposite(m,y)', 1),
         "a judgment argument has the wrong sort"),
        ("r5d_dup_formal",
         orig.replace('PN . i:Object', 'PN . i:Object, i:Object', 1),
         "an inference declares a name twice"),
        ("r5e_undecl_sort",
         orig.replace('PN . i:Object', 'PN . i:Object, g:Ghost', 1),
         "an inference has a name of an undeclared sort"),
    ]
    for tag, src, reason in refusals:
        assert src != orig, tag
        mod = work / f"{tag}.module"
        mod.write_text(src)
        ok, msg = compile_module(binary, mod, work / f"{tag}.tcalc")
        assert not ok, (tag, "expected compiler refusal")
        parsed = forms(msg)
        assert parsed and parsed[0][0] == "gslt:refused" and parsed[0][1] == f'"{reason}"', (tag, msg[:200])

    return 6 + len(refusals)


def check_inputs(binary, firing_prog, infer_prog):
    """Malformed inputs cannot consume a goal or manufacture an answer."""
    # Positive controls: must continue to answer under the strict typed goal check.
    for cid, q_fire, expected in [
        ("strict_pos_open",
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(P(OBJ_A))})')),
        ("strict_pos_conn_m1",
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
    ]:
        outs, summary = run_firing(binary, firing_prog, q_fire)
        assert summary["finished"] == "true" and summary["cycle"] == "false", (cid, summary)
        assert outs == [("outcome", expected)], (cid, outs)

    # Ill-typed goals (verified refused by --inferences oracle) and open-input goals.
    invalid_cases = [
        ("ill_sorted_opposite",
         '(query opposite ("Pos" ("Z")) ("Neg" ("Z")))',
         '(goal (opposite ("Pos" ("Z")) ("Neg" ("Z"))) (@ (answer ok)))',
         "refused"),
        ("ill_sorted_complete",
         '(query complete ("Z") ("Done") ("Halt"))',
         '(goal (complete ("Z") ("Done") ("Halt")) (@ (answer ok)))',
         "refused"),
        ("ill_sorted_open_arg",
         '(query instantiate ("Universal" (u. ("Formula" ("Pos" u)))) ("Cons" ("Z") ("Nil")))',
         '(goal (instantiate ("Universal" (u. ("Formula" ("Pos" u)))) ("Cons" ("Z") ("Nil")) $x) (@ (answer $x)))',
         "refused"),
        ("open_source_index",
         '(query source $m $i (out ("Formula" ("Bottom"))))',
         '(goal (source $m $i ("Formula" ("Bottom"))) (@ (answer $m $i)))',
         "error"),
        ("open_opposite_input",
         '(query opposite $x $y)',
         '(goal (opposite $x $y) (@ (answer $x $y)))',
         "error"),
        ("half_open_opposite",
         f'(query opposite {POS(OBJ_A)} $y)',
         f'(goal (opposite {POS(OBJ_A)} $y) (@ (answer $y)))',
         "error"),
    ]
    for cid, q_inf, q_fire, oracle in invalid_cases:
        rc_i, out_i, _ = run_tcalc(binary, infer_prog, q_inf, budget=50000, allow_error=True)
        if oracle == "refused":
            assert rc_i == 0 and any(r == ("queried", r[1], "refused") for r in forms(out_i) if r and r[0] == "queried"), (cid, out_i)
        else:
            assert rc_i > 0, (cid, "inferences oracle should reject open input")

        outcomes, summary = run_firing(binary, firing_prog, q_fire, budget=50000)
        assert summary["finished"] == "true" and summary["cycle"] == "false", (cid, summary)
        assert summary["states"] == "1" and len(outcomes) == 1, (cid, summary, outcomes)
        [(_, goal)] = outcomes
        assert goal[0] == "goal" and goal[1][0] == parse_one(q_fire)[1][0], (cid, goal)
    return len(invalid_cases)


def check_results(binary, work):
    """Only proposed answers can supply the fresh object in this rule."""
    text = MODULE.read_text().replace("Judgments {", "Judgments { witness(Index) -> (Form);")
    rule = 'Witness . i:Index, x:Object |- witness(i,"Pos"(x));'
    module = work / "witness.module"
    module.write_text(text.replace("Inferences {", "Inferences { " + rule))
    ok, program = compile_module(binary, module, work / "witness.tcalc")
    ok_i, oracle = compile_module(binary, module, work / "witness_infers.tcalc", inferences=True)
    assert ok and ok_i, (program[-160:], oracle[-160:])
    check_relay_image(binary, module, work / "witness.tcalc", 25)
    cases = [(OBJ_A, True), (P(OBJ_B), True), (Z, False), ('("Missing")', False),
             (f'("ObjectOf" {Z} {Z})', False), ('$x', False), ('("Other" $x)', False)]
    for value, valid in cases:
        proposed = POS(value)
        request = f'(goal (witness {Z} {proposed}) (@ (answer ok)))'
        outcomes, info = run_firing(binary, program, request)
        assert info["finished"] == "true" and info["cycle"] == "false", (request, info)
        if "$" not in proposed:
            queried, _ = run_infer(binary, oracle, f'(query witness {Z} (out {proposed}))')
            # A bounded search for an arbitrary Object can exhaust its
            # enumeration before it reaches the nested proposal. The
            # derivation reader must settle the exact supplied instance.
            if queried[2] == "incomplete" and value == P(OBJ_B):
                print("Witness discovery incomplete for nested Object, checking the supplied instance")
            else:
                assert queried[2] == ("answered" if valid else "refused"), (request, queried)
            checked, answers = run_infer(binary, oracle,
                f'(derive (witness {Z} {proposed}) (suggest {value}))')
            assert checked[2] == ("answered" if valid else "refused"), (request, checked)
            if valid:
                assert any(a[2] == ("arguments", parse_one(proposed)) for a in answers), (request, answers)
        if valid:
            assert outcomes == [("outcome", ("answer", "ok"))], (request, outcomes)
        else:
            assert len(outcomes) == 1 and len(outcomes[0]) == 2 and outcomes[0][1][0] == "goal", outcomes

    # A missing answer can arrive later from another goal.
    wait = f'(goal (witness {Z} $w) (@ (answer done)))'
    pending, info = run_firing(binary, program, wait)
    assert info["finished"] == "true" and len(pending) == 1 and pending[0][1][0] == "goal"
    supply = f'(goal (instantiate {FORM(POS(OBJ_A))} {NIL} $w) (@ (answer supplied)))'
    rows, info = run_firing(binary, program, wait + "\n" + supply)
    assert info["finished"] == "true" and len(rows) == 1 and len(rows[0]) == 3, (info, rows)
    assert set(rows[0][1:]) == {("answer", "supplied"), ("answer", "done")}, rows
    return len(cases) + 2


def check_partial_outputs(binary, work):
    """Invalid parts stop even a recursive call before it can diverge."""
    module = work / "Partial.module"
    module.write_text("""Module Partial {
  Theory Connections() {
    Types { A; B; }
    Terms {
      A0 . |- "a" : A;
      Next . x:A |- "next" x : A;
      B0 . |- "b" : B;
      Pair . x:B, y:B |- "pair" x y : B;
      Mix . x:A, y:B |- "mix" x y : B;
    }
    Judgments { loop(A) -> (B); find(A) -> (B); both(A) -> (A,B); }
    Inferences {
      More . x:A, y:B | loop("Next"(x),y) |- loop(x,y);
      Two . x:A, u:A, y:B | both("Next"(x),u,y) |- both(x,u,y);
      Less . x:A, y:B | find(x,y) |- find("Next"(x),y);
      End . |- find("A0"(),"Pair"("B0"(),"B0"()));
    }
  }
}
""")
    ok, program = compile_module(binary, module, work / "partial.tcalc")
    assert ok, program[-200:]
    check_relay_image(binary, module, work / "partial.tcalc", 4)
    bad = ['("A0")', '("Missing")', '("Next" $x)', '("Missing" $x)',
           '("Pair" ("A0") $x)', '("Pair" $x ("A0"))', '("Pair" $x ("Next" $y))',
           '("Pair" $x)', '("Pair" $x $y $z)', '("Mix" $x $x)']
    calls = [f'(loop ("A0") {x})' for x in bad] + ['(both ("A0") $one $one)']
    for call in calls:
        rows, info = run_firing(binary, program, f'(goal {call} (@ (answer bad)))', budget=2000)
        assert info["finished"] == "true" and info["states"] == "1", (call, info)
        assert len(rows) == 1 and len(rows[0]) == 2 and rows[0][1][0] == "goal", rows
    # Valid proposals can still run out of work or acquire the missing fields.
    for value in ['$x', '("Pair" $x $x)']:
        rows, info = run_firing(binary, program, f'(goal (loop ("A0") {value}) (@ (answer ok)))', budget=2000)
        assert info["finished"] == "false" and int(info["states"]) > 1, (rows, info)
        request = f'(goal (find ("Next" ("A0")) {value}) (@ (answer {value})))'
        rows, info = run_firing(binary, program, request, budget=2000)
        assert info["finished"] == "true" and rows == [
            ("outcome", parse_one('(answer ("Pair" ("B0") ("B0")))'))], (request, info, rows)
    return len(calls) + 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    options = parser.parse_args()
    binary = options.cetta.resolve(strict=True)
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    ok_f, firing_prog = compile_module(binary, MODULE, work / "matrix_firings.tcalc")
    ok_i, infer_prog = compile_module(binary, MODULE, work / "matrix_infers.tcalc", inferences=True)
    assert ok_f and ok_i, (firing_prog, infer_prog)
    check_relay_image(binary, MODULE, work / "matrix_firings.tcalc", 24)

    firing_forms = forms(firing_prog)
    assert firing_forms[:2] == [("step", "one"), ("native-binder", "lam")], firing_forms[:4]
    assert sum(1 for r in firing_forms if r and r[0] == "transform") == 24
    assert not any(r and r[0] in ("infer", "mode") for r in firing_forms)

    infer_forms = forms(infer_prog)
    assert sum(1 for r in infer_forms if r and r[0] == "mode") == 8
    assert sum(1 for r in infer_forms if r and r[0] == "infer") == 24
    assert any(r and r[0] == "object-signature" for r in infer_forms)

    cases = single_goal_cases()
    for cid, q_inf, q_fire, expected in cases:
        queried, infer_answers = run_infer(binary, infer_prog, q_inf)
        outcomes, summary = run_firing(binary, firing_prog, q_fire)
        assert summary["finished"] == "true" and summary["cycle"] == "false", (cid, summary)
        clean = goal_free_outcomes(outcomes)
        if expected is None:
            assert queried[2] == "refused", (cid, queried)
            assert not clean, (cid, clean)
            assert not any(isinstance(t, tuple) and t and t[0] == "answer"
                           for o in outcomes for t in o[1:]), (cid, outcomes)
        else:
            assert queried[2] == "answered", (cid, queried)
            assert outcomes == [("outcome", expected)], (cid, outcomes, expected)
            if expected != ("answer", "ok"):
                assert any(a[2] == ("arguments", expected[1]) for a in infer_answers), (cid, infer_answers, expected)

    n_order = check_order_and_sharing(binary, firing_prog)
    n_edits = check_edited_definitions(binary, work)
    n_strict = check_inputs(binary, firing_prog, infer_prog)
    n_results = check_results(binary, work)
    n_partial = check_partial_outputs(binary, work)
    print(f"PASS: Matrix Connections ({len(cases)} single-goal, {n_order} order/sharing, "
          f"{n_edits} edited controls, {n_strict} input checks), "
          f"{n_results} proposed results, {n_partial} recursive calls with open outputs")


if __name__ == "__main__":
    main()
