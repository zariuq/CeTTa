#!/usr/bin/env python3
"""Second-language correctness test for direct GSLT firing compilation on Matrix.module.

Uses examples/atp/Matrix.module (theory Connections): 10 plain sorts, 28 constructors
including the higher-order binder Universal, 8 ordinary declared judgments, and 24 pure
Horn-style inferences including the higher-order substitution rule Open.

Compare ordinary and checked public goals with the independent recording
and receiving projections. Test scope, sharing, edits and input checks.
"""
import argparse
import json
from pathlib import Path
import subprocess

from guest_derivations import forms
from firing_observations import COMPILER, ROOT, emit, observe, recorded, selected

MODULE = ROOT / "examples/atp/Matrix.module"
THEORY = "Connections"
OUTPUTS = {"lookup": 1, "source": 1, "instantiate": 1, "select": 2, "pending": 1,
           "opposite": 0, "complete": 0, "connection": 0}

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


def compile_module(binary, module, target, flag="--checked"):
    return emit(binary, module, THEORY, target, *([flag] if flag else []))


def projections(binary, module, work):
    result = []
    for option in ("recording", "proofs"):
        ok, image = compile_module(binary, module, work / f"{module.stem}-{option}.tcalc", "--" + option)
        assert ok, (option, image[:200])
        result.append(image)
    return result


def check_relay_image(binary, module, image, *, checked=True):
    """The public Relay book and the standalone compiler must emit identical rules."""
    entry = "compile-checked" if checked else "compile"
    code = f"""!(import! &self guest)
!(let (Compiled $n $frames $text) (guest:{entry} (document:text &source) "Connections")
   (Same $n (== $text (document:text &image))))"""
    count = sum(row[0] == "transform" for row in forms(image.read_text()))
    out = subprocess.run([binary, "--quiet", "--lang", "relay", "--relay-text", "source", module,
                          "--relay-text", "image", image, "-e", code],
                         cwd=ROOT, text=True, capture_output=True, timeout=180, check=True)
    if out.stderr or out.stdout.strip() != f"[(Same {count} True)]":
        raise AssertionError((module.name, out.stderr[:160], out.stdout[:160]))


def check_labels(image, ordinary, expected):
    rules = forms(image)
    assert rules[:2] == [("step", "one"), ("native-binder", "lam")], rules[:4]
    labels = [json.loads(row[1]) for row in rules if row[0] == "transform"]
    assert len(set(labels)) == len(labels)
    if ordinary:
        assert set(labels) == expected
        return
    guards = {f"admit.{name}" for name in OUTPUTS}
    assert set(labels) == expected | guards | {"Return"}, set(labels) ^ expected
    for row in rules:
        if row[0] != "transform" or json.loads(row[1]) not in guards:
            continue
        [ports] = [item for item in row[2:] if item[0] == "ports"]
        assert len(ports[3]) == 1 + OUTPUTS[json.loads(row[1])[6:]], row


def check_signature(binary, work):
    """Inspect constructor and judgment ports separately from the executable proof image."""
    signature, program = work / "matrix.signature", work / "matrix.session"
    for path in (signature, program):
        path.unlink(missing_ok=True)
    run = subprocess.run([binary, "--no-results", "--lang", "petta", COMPILER,
                          "--signature", signature, program, MODULE, THEORY],
                         cwd=ROOT, capture_output=True, text=True, timeout=180)
    assert not run.returncode and not run.stderr and program.is_file(), (run.stdout, run.stderr)
    declarations = forms(signature.read_text())
    ports = [row for row in declarations if row[0] == "ports"]
    assert len(ports) == 8 and {r[1]: len(r[3]) - 1 for r in ports} == OUTPUTS
    assert sum(r[0] == "result-sort" for r in declarations) == 28
    clauses = [row[1] for row in declarations if row[0] == "clause"]
    assert len(clauses) == len(set(clauses)) == 24
    return set(clauses)


def check_sorts(binary, module, cases):
    """Check each closed claim against the declared telescope, independently of firing it."""
    claims = " ".join(f"(test $lang $page {statement})" for statement, _ in cases)
    driver = f'''!(import! &self "lib/tcalc_gslt_every_proof.metta")
(= (test $lang $page $claim) (stage:form-claim $lang $page $claim "budget=40000"))
!(let (Ok (StageProgram $_ $_stage (StageActions $_code $lang $page $_rows)))
      (gslt:compile-probe-stage (stage {json.dumps(str(module))} "{THEORY}") LNil)
      (println! ({claims})))'''
    result = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "--no-results", "-e", driver],
                            cwd=ROOT, text=True, capture_output=True, timeout=180)
    assert result.returncode == 0 and not result.stderr, result.stderr[:300]
    [rows] = forms(result.stdout)
    for (claim, valid), row in zip(cases, rows, strict=True):
        assert (row[:3] == ("Found", "formed", "none") if valid else row[0] == "Exhausted"), (claim, row)


def run_firing(binary, program, job, *, budget=100000):
    return observe(binary, program, job, budget)


def goal_free_outcomes(outcomes):
    """Only final answers discharge every goal and internal continuation."""
    return [row for row in outcomes if len(row) > 1 and all(item[0] == "answer" for item in row[1:])]


def single_goal_cases():
    return [
        # Binder renaming & higher-order Open
        ("ho_rename_u",
         f'(instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)})',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(P(OBJ_A))})')),
        ("ho_rename_w",
         f'(instantiate {UNIV("w", FORM(POS(P("w"))))} {CONS(OBJ_A, NIL)})',
         f'(goal (instantiate {UNIV("w", FORM(POS(P("w"))))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(P(OBJ_A))})')),
        ("ho_rule_formal_names",
         f'(instantiate {UNIV("a", UNIV("next", FORM(EITHER(POS("a"), NEG("next")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("a", UNIV("next", FORM(EITHER(POS("a"), NEG("next")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {EITHER(POS(OBJ_A), NEG(OBJ_B))})')),
        ("ho_nested_swap_uv",
         f'(instantiate {UNIV("u", UNIV("v", FORM(POS(R("u", "v")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", UNIV("v", FORM(POS(R("u", "v")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(R(OBJ_A, OBJ_B))})')),
        ("ho_nested_swap_vu",
         f'(instantiate {UNIV("v", UNIV("u", FORM(POS(R("v", "u")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("v", UNIV("u", FORM(POS(R("v", "u")))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(R(OBJ_A, OBJ_B))})')),
        ("ho_shadow_inner_wins",
         f'(instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         parse_one(f'(answer {POS(OBJ_B)})')),
        ("ho_shadow_wrong_outer",
         f'(instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} (out {POS(OBJ_A)}))',
         f'(goal (instantiate {UNIV("u", UNIV("u", FORM(POS("u"))))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} {POS(OBJ_A)}) (@ (answer ok)))',
         None),

        # Well-sorted wrong bodies & arity mismatches
        ("neg_wrong_body_term",
         f'(instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} (out {POS(P(OBJ_B))}))',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} {POS(P(OBJ_B))}) (@ (answer ok)))',
         None),
        ("neg_wrong_body_pol",
         f'(instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} (out {NEG(P(OBJ_A))}))',
         f'(goal (instantiate {UNIV("u", FORM(POS(P("u"))))} {CONS(OBJ_A, NIL)} {NEG(P(OBJ_A))}) (@ (answer ok)))',
         None),
        ("neg_too_few_args",
         f'(instantiate {UNIV("u", FORM(POS("u")))} {NIL})',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {NIL} $x) (@ (answer $x)))',
         None),
        ("neg_too_many_args",
         f'(instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, CONS(OBJ_B, NIL))})',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, CONS(OBJ_B, NIL))} $x) (@ (answer $x)))',
         None),

        # Multi-firing connection proofs (repeated Open/Extension, Ancestor/Reduce, wrong proofs)
        ("conn_m1_repeated_open_ext",
         f'(connection {M1} {Z} {NIL} {ART_M1_OK})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m1_binder_renamed",
         f'(connection {M1_RENAMED} {Z} {NIL} {ART_M1_OK})',
         f'(goal (connection {M1_RENAMED} {Z} {NIL} {ART_M1_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m1_wrong_second_arg",
         f'(connection {M1} {Z} {NIL} {ART_M1_BAD_ARG})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_BAD_ARG}) (@ (answer ok)))',
         None),
        ("conn_m1_extra_arg",
         f'(connection {M1} {Z} {NIL} {ART_M1_EXTRA_ARG})',
         f'(goal (connection {M1} {Z} {NIL} {ART_M1_EXTRA_ARG}) (@ (answer ok)))',
         None),
        ("conn_m2_ancestor_reduce",
         f'(connection {M2} {Z} {NIL} {ART_M2_OK})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_OK}) (@ (answer ok)))',
         parse_one('(answer ok)')),
        ("conn_m2_wrong_reduce_idx",
         f'(connection {M2} {Z} {NIL} {ART_M2_WRONG_RED})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_WRONG_RED}) (@ (answer ok)))',
         None),
        ("conn_m2_wrong_route",
         f'(connection {M2} {Z} {NIL} {ART_M2_WRONG_ROUTE})',
         f'(goal (connection {M2} {Z} {NIL} {ART_M2_WRONG_ROUTE}) (@ (answer ok)))',
         None),
        ("conn_m3_unsound_split",
         f'(connection {M3} {Z} {CONS(OBJ_A, NIL)} {ART_M3_UNSOUND})',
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


def check_edited_definitions(binary, work, labels):
    """Check semantic changes, fresh continuations, mixed declarations and diagnostics."""
    orig = MODULE.read_text()
    opened = ('      Open(f:Object -> Row, a:Object, ts:Args, x:Form):\n'
              '        if instantiate(?f[a],ts,x) then instantiate("Universal"(^u.?f[u]),"Cons"(a,ts),x);')
    assert orig.count(opened) == 1
    edits = [
        ("remove-open", orig.replace(opened, ""),
         f'(instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)})',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} $x) (@ (answer $x)))'),
        ("replace-argument", orig.replace("instantiate(?f[a],ts,x)",
             'instantiate(?f["ObjectOf"("Z"(),"Nil"())],ts,x)'),
         f'(instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_B, NIL)} (out {POS(OBJ_B)}))',
         f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_B, NIL)} {POS(OBJ_B)}) (@ (answer ok)))'),
        ("replace-opposite", orig.replace('PN(i:Object): opposite("Pos"(i),"Neg"(i));',
                                        'PN(i:Object): opposite("Pos"(i),"Pos"(i));'),
         f'(connection {M2} {Z} {NIL} {ART_M2_OK})', f'(goal (connection {M2} {Z} {NIL} {ART_M2_OK}) (@ (answer ok)))'),
    ]
    for name, text, statement, job in edits:
        assert text != orig, name
        module = work / f"{name}.module"
        module.write_text(text)
        ok, image = compile_module(binary, module, work / f"{name}.tcalc")
        assert ok and not list(selected(binary, image, job, 100000)), (name, image[:200])
        recorder, reader = projections(binary, module, work)
        assert not list(recorded(binary, recorder, reader, statement, OUTPUTS, 100000)), name
        if name == "remove-open":
            check_labels(image, False, labels - {"Open"})
            ground = f'(goal (instantiate {FORM(POS(OBJ_A))} {NIL} $x) (@ (answer $x)))'
            assert list(selected(binary, image, ground, 100000)) == [(parse_one(POS(OBJ_A)),)]
        if name == "replace-argument":
            valid = f'(goal (instantiate {UNIV("u", FORM(POS("u")))} {CONS(OBJ_A, NIL)} {POS(OBJ_A)}) (@ (answer ok)))'
            assert list(selected(binary, image, valid, 100000)) == [("ok",)]

    # Rename Open's last formal to the conventional continuation name.
    renamed = opened.replace("x:Form", "next:Form").replace(",x)", ",next)")
    r6_src = orig.replace(opened, renamed)
    assert r6_src != orig
    r6_mod = work / "r6_formal_next.module"
    r6_mod.write_text(r6_src)
    ok_f, r6_f = compile_module(binary, r6_mod, work / "r6_firings.tcalc", "")
    assert ok_f, r6_f
    [open_rule] = [r for r in forms(r6_f) if r and r[0] == "transform" and r[1] == '"Open"']
    # (transform "Open" (take (goal (instantiate ... $next) $cont)) (make ...))
    [take_goal] = [row[1] for row in open_rule[2:] if row[0] == "take"]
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

    # A mixed image must keep its ordinary redex or conversion as well
    # as the independently observable judgment.
    mixed = [
        ("r1_equations",
         orig.replace("    Judgments {", '    Equations { Eq . x:Object |- x = x; }\n    Judgments {', 1),
         f'(exchange (e. "Object") (e. {OBJ_A}) (r. (@ (answer (@apply r unit)))))', OBJ_A),
        ("r2_rewrites",
         orig.replace("    Judgments {", '    Rewrites { Rw . x:Object |- "Pos"(x) ~> "Neg"(x); }\n    Judgments {', 1),
         f'(focus "Form" (e. {POS(OBJ_A)}) (r. (@ (answer (@apply r unit)))))', NEG(OBJ_A)),
    ]
    for name, src, job, expected in mixed:
        assert src != orig
        module = work / f"{name}.module"
        module.write_text(src)
        for flag in ("", "--checked"):
            ok, program = compile_module(binary, module, work / f"{name}{flag}.tcalc", flag)
            assert ok, program[:220]
            assert list(selected(binary, program, job, 100000)) == [(parse_one(expected),)]
            ask = f'(goal (opposite {POS(OBJ_A)} {NEG(OBJ_A)}) (@ (answer ok)))'
            assert list(selected(binary, program, ask, 100000)) == [("ok",)]

    invalid = [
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
         orig.replace('PN(i:Object)', 'PN(i:Object, i:Object)', 1),
         "an inference declares a name twice"),
        ("r5e_undecl_sort",
         orig.replace('PN(i:Object)', 'PN(i:Object, g:Ghost)', 1),
         "an inference has a name of an undeclared sort"),
    ]
    for tag, src, reason in invalid:
        assert src != orig, tag
        mod = work / f"{tag}.module"
        mod.write_text(src)
        ok, msg = compile_module(binary, mod, work / f"{tag}.tcalc")
        assert not ok, (tag, "expected invalid declaration")
        parsed = forms(msg)
        assert parsed and parsed[0][0] == "gslt:invalid" and parsed[0][1] == f'"{reason}"', (tag, msg[:200])

    return 6 + len(mixed) + len(invalid)


def check_inputs(binary, firing_prog):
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

    # Separate closed malformed terms from unresolved input variables.
    invalid_cases = [
        ("ill_sorted_opposite",
         '(opposite ("Pos" ("Z")) ("Neg" ("Z")))',
         '(goal (opposite ("Pos" ("Z")) ("Neg" ("Z"))) (@ (answer ok)))',
         "ill-sorted"),
        ("ill_sorted_complete",
         '(complete ("Z") ("Done") ("Halt"))',
         '(goal (complete ("Z") ("Done") ("Halt")) (@ (answer ok)))',
         "ill-sorted"),
        ("ill_sorted_open_arg",
         '(instantiate ("Universal" (u. ("Formula" ("Pos" u)))) ("Cons" ("Z") ("Nil")))',
         '(goal (instantiate ("Universal" (u. ("Formula" ("Pos" u)))) ("Cons" ("Z") ("Nil")) $x) (@ (answer $x)))',
         "ill-sorted"),
        ("open_source_index",
         '(source $m $i (out ("Formula" ("Bottom"))))',
         '(goal (source $m $i ("Formula" ("Bottom"))) (@ (answer $m $i)))',
         "open"),
        ("open_opposite_input",
         '(opposite $x $y)',
         '(goal (opposite $x $y) (@ (answer $x $y)))',
         "open"),
        ("half_open_opposite",
         f'(opposite {POS(OBJ_A)} $y)',
         f'(goal (opposite {POS(OBJ_A)} $y) (@ (answer $y)))',
         "open"),
    ]
    checks = [(f"(opposite {POS(OBJ_A)} {NEG(OBJ_A)})", True)]
    for cid, claim, q_fire, kind in invalid_cases:
        if kind == "ill-sorted":
            assert "$" not in claim
            if claim.startswith("(instantiate "):
                claim = claim[:-1] + f" {POS(OBJ_A)})"
            checks.append((claim, False))
        else:
            assert kind == "open" and "$" in claim
        outcomes, summary = run_firing(binary, firing_prog, q_fire, budget=50000)
        assert summary["finished"] == "true" and summary["cycle"] == "false", (cid, summary)
        assert summary["states"] == "1" and len(outcomes) == 1, (cid, summary, outcomes)
        [(_, goal)] = outcomes
        assert goal[0] == "goal" and goal[1][0] == parse_one(q_fire)[1][0], (cid, goal)
    check_sorts(binary, MODULE, checks)
    return len(invalid_cases)


def check_results(binary, work):
    """Only proposed answers can supply the fresh object in this rule."""
    text = MODULE.read_text().replace("Judgments {", "Judgments { witness(Index) -> (Form);")
    rule = 'Witness . i:Index, x:Object |- witness(i,"Pos"(x));'
    module = work / "witness.module"
    module.write_text(text.replace("Inferences {", "Inferences { " + rule))
    ok, program = compile_module(binary, module, work / "witness.tcalc")
    assert ok, program[:200]
    _, reader = projections(binary, module, work)
    checks = []
    check_relay_image(binary, module, work / "witness.tcalc")
    cases = [(OBJ_A, True), (P(OBJ_B), True), (Z, False), ('("Missing")', False),
             (f'("ObjectOf" {Z} {Z})', False), ('$x', False), ('("Other" $x)', False)]
    for value, valid in cases:
        proposed = POS(value)
        request = f'(goal (witness {Z} {proposed}) (@ (answer ok)))'
        outcomes, info = run_firing(binary, program, request)
        assert info["finished"] == "true" and info["cycle"] == "false", (request, info)
        if "$" not in proposed:
            checks.append((f'(witness {Z} {proposed})', valid))
            if valid:
                # Supply the exact proof operand, including a nested object.
                claim = f'(goal (witness ("proof:Witness" {Z} {value}) {Z} $result) (@ (answer $result)))'
                assert list(selected(binary, reader, claim, 100000)) == [(parse_one(proposed),)]
        if valid:
            assert outcomes == [("outcome", ("answer", "ok"))], (request, outcomes)
        else:
            assert len(outcomes) == 1 and len(outcomes[0]) == 2 and outcomes[0][1][0] == "goal", outcomes

    check_sorts(binary, module, checks)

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
    check_relay_image(binary, module, work / "partial.tcalc")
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

    ordinary, checked = work / "matrix.tcalc", work / "matrix_checked.tcalc"
    ok, program = compile_module(binary, MODULE, ordinary, "")
    assert ok, program[:300]
    ok, firing_prog = compile_module(binary, MODULE, checked)
    assert ok, firing_prog[:300]
    check_relay_image(binary, MODULE, ordinary, checked=False)
    check_relay_image(binary, MODULE, checked)
    recorder, reader = projections(binary, MODULE, work)
    names = check_signature(binary, work)
    check_labels(program, True, names)
    check_labels(firing_prog, False, names)

    cases = single_goal_cases()
    for cid, statement, goal, expected in cases:
        verified = list(recorded(binary, recorder, reader, statement, OUTPUTS, 100000))
        assert verified == ([] if expected is None else [() if expected == ("answer", "ok") else expected[1:]]), cid
        for image in (program, firing_prog):
            actual = list(selected(binary, image, goal, 100000))
            assert actual == ([] if expected is None else [expected[1:]]), (cid, actual, expected)
    n_order = check_order_and_sharing(binary, firing_prog)
    n_edits = check_edited_definitions(binary, work, names)
    n_strict = check_inputs(binary, firing_prog)
    n_results = check_results(binary, work)
    n_partial = check_partial_outputs(binary, work)
    print(f"PASS: Matrix Connections ({len(cases)} single-goal, {n_order} order/sharing, "
          f"{n_edits} edited controls, {n_strict} input checks), "
          f"{n_results} proposed results, {n_partial} recursive calls with open outputs")


if __name__ == "__main__":
    main()
