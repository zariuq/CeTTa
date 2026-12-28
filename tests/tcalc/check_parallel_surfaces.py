#!/usr/bin/env python3
"""Parity and adversarial checks for non-Lean shared parallel-prefix surfaces:
  1. Transform CLI: `cetta --lang tcalc -j N FILE.tcalc` (explicit -j 1/2/4/8)
  2. MeTTa library: `(tcalc:batch PROGRAM PROFILE COMMANDS THREADS)` in PeTTa & HE
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

THREADS = (1, 2, 4, 8)


def run_cmd(cmd, *, cwd=None, timeout=120):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def make_tcalc_mixed_file(n_per_wave: int = 80) -> str:
    """Multi-wave Transform judgment file with (fire ...) barriers interleaved with
    (query ...) and (derive ...) read-only waves."""
    lines = [
        '(step one)',
        '(budget 100000)',
        '(item 0)',
        '(edge 0 1)',
        '(edge 1 2)',
        '(edge 2 3)',
        '(mode items (in $x))',
        '(infer items (read (item $x)) --- (items $x))',
        '(mode reach (in $x) (out $y))',
        '(infer step (read (edge $x $y)) --- (reach $x $y))',
        '(infer trans (read (edge $x $z)) (reach $z $y) --- (reach $x $y))',
        '(admit turn (read (set $x)) (take (item $old)) --- (item $x))',
        '(admit link (read (add $x $y)) --- (edge $x $y))',
    ]
    for wave in range(3):
        lines.append(f'(fire set {wave + 1})')
        lines.append(f'(fire add {wave + 3} {wave + 4})')
        for i in range(n_per_wave):
            if i % 3 == 0:
                lines.append(f'(query items {wave + 1})')
            elif i % 3 == 1:
                lines.append(f'(query items {wave + 99})')
            else:
                lines.append(f'(derive reach {i % (wave + 3)})')
    return '\n'.join(lines) + '\n'


def test_tcalc_cli_parity(cetta: str):
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)

        # 1. Mixed barriers + read-only waves across -j 1/2/4/8 and default (no -j).
        mixed = td_path / "mixed.tcalc"
        mixed.write_text(make_tcalc_mixed_file(80))
        rc_def, out_def, err_def = run_cmd([cetta, "--lang", "tcalc", str(mixed)])
        assert rc_def == 0 and not err_def, (rc_def, err_def)
        for j in THREADS:
            rc, out, err = run_cmd([cetta, "--lang", "tcalc", "-j", str(j), str(mixed)])
            assert (rc, out, err) == (rc_def, out_def, err_def), (
                f"tcalc CLI mixed mismatch at -j {j}", rc, err, out[:200], out_def[:200]
            )

        # 2. Pure state-exploration file falls back cleanly to exact serial output under -j 4.
        explore = td_path / "explore.tcalc"
        explore.write_text('(step one)\n(a 1)\n(rule go (take (a 1)) (make (b 2)))\n')
        r1 = run_cmd([cetta, "--lang", "tcalc", "-j", "1", str(explore)])
        r4 = run_cmd([cetta, "--lang", "tcalc", "-j", "4", str(explore)])
        assert r1 == r4 and r1[0] == 0, (r1, r4)

        # 3. --space-engine with -j > 1 is explicitly declined with exit 2.
        rc_sp, _, err_sp = run_cmd(
            [cetta, "--lang", "tcalc", "--space-engine", "native", "-j", "4", str(mixed)]
        )
        assert rc_sp == 2 and "multi-threaded" in err_sp, (rc_sp, err_sp)

        # 4. Syntax error in file gives identical exit code & error across -j 1 and -j 4.
        bad = td_path / "bad.tcalc"
        bad.write_text('(step one)\n(mode p (in $x))\n(query p\n')
        b1 = run_cmd([cetta, "--lang", "tcalc", "-j", "1", str(bad)])
        b4 = run_cmd([cetta, "--lang", "tcalc", "-j", "4", str(bad)])
        assert b1 == b4 and b1[0] == 2, (b1, b4)

        # 5. Repeated HO absence-context determinism gate (absence_of_an_answer.tcalc
        #    20x at j=4 and j=8, plus query-order independence under serial j=1).
        absence = Path(__file__).resolve().parent / "absence_of_an_answer.tcalc"
        if absence.is_file():
            ref_abs = run_cmd([cetta, "--lang", "tcalc", "-j", "1", str(absence)])
            assert ref_abs[0] == 0 and not ref_abs[2], ref_abs
            expected = absence.with_suffix(".expected")
            if expected.is_file():
                assert ref_abs[1] == expected.read_text(), "absence_of_an_answer expected drift"
            for j in (4, 8):
                for rep in range(20):
                    cur = run_cmd([cetta, "--lang", "tcalc", "-j", str(j), str(absence)])
                    assert cur == ref_abs, (f"absence_of_an_answer drift at j={j} rep={rep}", cur, ref_abs)
            # Serial query-order independence: Q3 before Q5 must yield the exact same
            # missing-elsewhere context as Q5 alone.
            body = "\n".join(l for l in absence.read_text().splitlines() if not l.startswith("(query "))
            q5_only = td_path / "q5_only.tcalc"
            q3_q5 = td_path / "q3_q5.tcalc"
            q5_only.write_text(body + '\n(query (below "at another place"))\n')
            q3_q5.write_text(body + '\n(query (below "it, and nothing is given"))\n(query (below "at another place"))\n')
            o_alone = [l for l in run_cmd([cetta, "--lang", "tcalc", "-j", "1", str(q5_only)])[1].splitlines()
                       if "missing-elsewhere" in l]
            o_after = [l for l in run_cmd([cetta, "--lang", "tcalc", "-j", "1", str(q3_q5)])[1].splitlines()
                       if "missing-elsewhere" in l]
            assert o_alone == o_after and len(o_alone) == 1, (o_alone, o_after)

        # 6. Order-independent assumption lookup in both stack (query) and ordinary
        #    queue (derive + absent probe under scoped_context) for both map orders.
        places_ref = Path(__file__).resolve().parent / "assumptions_in_their_places.tcalc"
        if places_ref.is_file():
            exp_places = places_ref.with_suffix(".expected").read_text()
            for j in (None, *THREADS):
                cmd = [cetta, "--lang", "tcalc"] + ([] if j is None else ["-j", str(j)]) + [str(places_ref)]
                rc, out, err = run_cmd(cmd)
                assert rc == 0 and not err and out == exp_places, (j, rc, err, out)
        for tag, first_m, second_m in (("ba", '("b") ("b")', '("a") ("a")'),
                                       ("ab", '("a") ("a")', '("b") ("b")')):
            prog = td_path / f"assumptions_both_{tag}.tcalc"
            prog.write_text(
                '(budget 10000)\n'
                '(native-binder lam)\n'
                '(result-sort "P" "Sort")\n'
                '(result-sort "a" "P") (result-sort "b" "P") (result-sort "c" "P")\n'
                '(mode image (in 0) (out 1) (sorts "P" "P"))\n'
                '(family Map image)\n'
                '(mode pick (in 0) (out 1) (sorts "P" "P"))\n'
                '(mode missing (in 0) (out) (sorts "P"))\n'
                f'(infer selects (($x "P") ($y "P"))\n'
                f'  (with (Map {first_m}) (with (Map {second_m}) (image $x $y)))\n'
                f'  --- (pick $x $y))\n'
                f'(infer misses (($x "P"))\n'
                f'  (with (Map {first_m}) (with (Map {second_m}) (absent (image $x ("b")))))\n'
                f'  --- (missing $x))\n'
                f'(admit fire-pick (read (ask-pick $x))\n'
                f'  (with (Map {first_m}) (with (Map {second_m}) (image $x $y)))\n'
                f'  --- (got $x $y))\n'
                '(query pick ("a"))\n'
                '(query pick ("b"))\n'
                '(query pick ("c"))\n'
                '(query (pick ("a") ("b")))\n'
                '(query (pick ("b") ("b")))\n'
                '(derive pick ("a"))\n'
                '(derive pick ("b"))\n'
                '(derive pick ("c"))\n'
                '(query missing ("a"))\n'
                '(query missing ("b"))\n'
                '(query missing ("c"))\n'
                '(derive missing ("a"))\n'
                '(derive missing ("b"))\n'
                '(derive missing ("c"))\n'
                '(fire ask-pick ("a"))\n'
                '(fire ask-pick ("b"))\n'
                '(fire ask-pick ("c"))\n'
            )
            r0 = run_cmd([cetta, "--lang", "tcalc", str(prog)])
            assert r0[0] == 0 and not r0[2], (tag, r0)
            # Check exact expected verdicts on stack + queue (own_names & !own_names) + absent probes:
            # pick("a")->("a"), pick("b")->("b"), pick("c")->refused,
            # (pick "a" "b")->refused, (pick "b" "b")->("b"),
            # missing("a")->answered, missing("b")->refused, missing("c")->answered,
            # fire ask-pick("a")->got a a, ("b")->got b b, ("c")->refused.
            assert '(answer pick (arguments ("a"))' in r0[1], (tag, r0[1])
            assert '(answer pick (arguments ("b"))' in r0[1], (tag, r0[1])
            assert r0[1].count('(queried pick answered)') == 5, (tag, r0[1])
            assert r0[1].count('(queried pick refused)') == 3, (tag, r0[1])
            assert r0[1].count('(queried missing answered)') == 4, (tag, r0[1])
            assert r0[1].count('(queried missing refused)') == 2, (tag, r0[1])
            assert '(got ("a") ("a"))' in r0[1] and '(got ("b") ("b"))' in r0[1], (tag, r0[1])
            assert r0[1].count('(fired ask-pick published)') == 2, (tag, r0[1])
            assert r0[1].count('(fired ask-pick refused)') == 1, (tag, r0[1])
            for j in THREADS:
                rj = run_cmd([cetta, "--lang", "tcalc", "-j", str(j), str(prog)])
                assert rj == r0, (tag, j, rj, r0)


def make_metta_batch_script(dialect: str, threads: int, *, include_refusal: bool = False) -> str:
    header = "!(import! &self tcalc)\n"
    logic = (
        '((budget 40000) (step one) (native-binder lam)\n'
        ' (result-sort "P" "Sort") (result-sort "T" "Sort")\n'
        ' (result-sort "a" "P")\n'
        ' (telescope "s" (Pi ("P") (x. (result ("P")))))\n'
        ' (telescope "p" (Pi ("P") (x. (result ("T")))))\n'
        ' (mode ok (in 0) (out) (sorts "T")) (family ok ok)\n'
        ' (infer 0-p (($x ("P"))) --- (ok ("p" $x))))'
    )
    if not include_refusal:
        cmds = [
            '(given base0 (ok ("p" ("a"))))',
            '(given base1 (ok ("p" ("s" ("a")))))',
        ]
        for i in range(40):
            if i % 2 == 0:
                cmds.append('(proof (ok ("p" ("a"))) (derivation (inference (sequent 0 (arguments ("p" ("a"))) (context)) 0)))')
            else:
                cmds.append('(line base1)')
        cmds.append('(given base2 (ok ("p" ("s" ("s" ("a"))))))')
        for i in range(40):
            if i % 2 == 0:
                cmds.append('(proof (ok ("p" ("s" ("s" ("a"))))) (derivation (inference (sequent 0 (arguments ("p" ("s" ("s" ("a"))))) (context)) (line base2))))')
            else:
                cmds.append('(line base2)')
    else:
        cmds = [
            '(given base0 (ok ("p" ("a"))))',
            '(line base0)',
            '(line base0)',
            '(not-a-command early-fail)',
            '(line base0)',
            '(not-a-command late-fail)',
        ]
    cmds_expr = "(" + " ".join(cmds) + ")"
    return f'{header}!(tcalc:batch {logic} "" {cmds_expr} {threads})\n'


def test_metta_tcalc_batch(cetta: str):
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for lang in ("petta", "he"):
            # 1. Mixed barriers + parallel proof/line waves: 1 == 2 == 4 == 8 byte-identical!
            ref = None
            for j in THREADS:
                f = td_path / f"batch_{lang}_{j}.metta"
                f.write_text(make_metta_batch_script(lang, j, include_refusal=False))
                rc, out, err = run_cmd([cetta, "--lang", lang, str(f)])
                assert rc == 0 and not err, (lang, j, rc, out, err)
                assert "(given base0)" in out and "(proof checked)" in out, (lang, j, out[:200])
                if ref is None:
                    ref = out
                else:
                    assert out == ref, (f"tcalc:batch {lang} parity mismatch at {j}", out[:200], ref[:200])

            # 2. Earliest-refusal determinism across 1/2/4/8 threads.
            ref_err = None
            for j in THREADS:
                f = td_path / f"refuse_{lang}_{j}.metta"
                f.write_text(make_metta_batch_script(lang, j, include_refusal=True))
                rc, out, err = run_cmd([cetta, "--lang", lang, str(f)])
                assert rc == 0 and not err, (lang, j, rc, out, err)
                assert "(Error (tcalc:batch" in out, (lang, j, out)
                if ref_err is None:
                    ref_err = out
                else:
                    # Output includes the thread count argument in the Error form;
                    # verify the error message string itself is identical.
                    msg_ref = ref_err.rsplit('"', 2)[1]
                    msg_cur = out.rsplit('"', 2)[1]
                    assert msg_cur == msg_ref, (lang, j, msg_cur, msg_ref)

            # 3. Invalid thread count (0) returns clean Error.
            bad_j = td_path / f"bad_j_{lang}.metta"
            bad_j.write_text('!(import! &self tcalc)\n!(tcalc:batch ((step one)) "" () 0)\n')
            rc, out, err = run_cmd([cetta, "--lang", lang, str(bad_j)])
            assert rc == 0 and "(Error (tcalc:batch" in out and "positive thread count" in out, (lang, rc, out, err)


def test_tcalc_single_worker_region(cetta: str):
    """Verify opt-in single-worker TcTerms overlay region-drop (CETTA_TCALC_REGION=1),
    tight-budget fallback, and large-context O(n log n) context_of_facts sorting."""
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)

        # 1. HO beta-reduction formation check drops temporary terms in overlay and
        #    produces byte-identical stdout vs default.
        ho_file = td_path / "ho_region.metta"
        ho_file.write_text(
            '!(import! &self tcalc)\n'
            '!(bind! &s (new-state none))\n'
            '!(change-state! &s (tcalc:open\n'
            '  ((budget 50000) (step one) (native-binder lam)\n'
            '   (result-sort "T" "Sort") (result-sort Arrow "Sort")\n'
            '   (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")\n'
            '   (result-sort "a" "T") (result-sort "b" "T")\n'
            '   (telescope "f" (Pi ("T") (x. (Pi ("T") (y. (result ("T")))))))\n'
            '   (telescope "g" (Pi ("T") (x. (result ("T")))))\n'
            '   (mode eval (in 0) (out 1) (sorts "T" "T")) (family eval eval)\n'
            '   (infer 0-beta (($fn (Arrow ("T") ("T"))) ($x ("T"))) --- (eval ("g" (@apply $fn $x)) (@apply $fn $x)))) ""))\n'
            '!(tcalc:ask (get-state &s) q (eval ("g" (@apply (lam ("f" ^0 ("a"))) ("b"))) ("g" ("a"))))\n'
            '!(tcalc:ask (get-state &s) q (eval ("g" (@apply (lam ("f" ^0 ("b"))) ("a"))) ("g" ("a"))))\n'
        )
        env0 = dict(os.environ)
        env0.pop("CETTA_TCALC_REGION", None)
        env0["CETTA_TCALC_POOL_STATS"] = "1"
        env1 = dict(env0)
        env1["CETTA_TCALC_REGION"] = "1"
        p0 = subprocess.run([cetta, "--lang", "petta", str(ho_file)], capture_output=True, text=True, env=env0, timeout=60)
        p1 = subprocess.run([cetta, "--lang", "petta", str(ho_file)], capture_output=True, text=True, env=env1, timeout=60)
        assert p0.returncode == 0 and p1.returncode == 0 and p0.stdout == p1.stdout, (p0, p1)
        assert "region_calls=2 " in p1.stderr and "region_nodes_dropped=" in p1.stderr, p1.stderr
        assert "region_nodes_dropped=0 " not in p1.stderr, p1.stderr

        # 2. Tight-budget interruption falls back cleanly to base with exact parity,
        #    and a prior query that saved formation steps must NOT leak phantom
        #    formation budget credit across an overlay reset into a later query.
        tight = td_path / "tight_budget.tcalc"
        tight.write_text(
            '(budget 4)\n'
            '(native-binder lam)\n'
            '(result-sort "T" "Sort") (result-sort Arrow "Sort")\n'
            '(congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")\n'
            '(result-sort "a" "T")\n'
            '(telescope "f" (Pi "T" (x. (Pi "T" (y. (result "T"))))))\n'
            '(mode ok (in 0) (out) (sorts "T"))\n'
            '(infer ok (($x "T")) --- (ok $x))\n'
            '(query ok (@apply (lam ^0) ("a")))\n'
            '(query ok (@apply (lam ("f" ^0 ("f" ^0 ("a")))) ("a")))\n'
        )
        t0 = subprocess.run([cetta, "--lang", "tcalc", str(tight)], capture_output=True, text=True, env=env0, timeout=60)
        t1 = subprocess.run([cetta, "--lang", "tcalc", str(tight)], capture_output=True, text=True, env=env1, timeout=60)
        assert t0.returncode == t1.returncode == 0 and t0.stdout == t1.stdout, (t0, t1)
        assert "(queried ok answered)" in t1.stdout and "(queried ok incomplete)" in t1.stdout, t1.stdout
        assert "region_calls=2 " in t1.stderr and "region_fallbacks=1)" in t1.stderr, t1.stderr

        # 3. Large reversed-order context (> 16 assumptions, exercising O(n log n)
        #    merge sort in context_of_facts + binary search in find_context_assumption)
        #    agrees across serial, -j 4, and CETTA_TCALC_REGION=1.
        n_facts = 64
        lines = [
            "(budget 500000)",
            "(native-binder lam)",
            '(result-sort "P" "Sort")',
            *[f'(result-sort "k{i:03d}" "P")' for i in range(n_facts)],
            '(mode image (in 0) (out 1) (sorts "P" "P"))',
            "(family Map image)",
            '(mode pick (in 0) (out 1) (sorts "P" "P"))',
        ]
        body = "(image $x $y)"
        for i in range(n_facts):
            body = f'(with (Map ("k{i:03d}") ("k{i:03d}")) {body})'
        lines.append(f'(infer selects (($x "P") ($y "P")) {body} --- (pick $x $y))')
        for idx in (0, 1, 17, 31, 48, 63):
            lines.append(f'(query pick ("k{idx:03d}"))')
        lines.append('(query (pick ("k000") ("k063")))')
        large = td_path / "large_ctx.tcalc"
        large.write_text("\n".join(lines) + "\n")
        l0 = run_cmd([cetta, "--lang", "tcalc", str(large)])
        assert l0[0] == 0 and not l0[2], l0
        assert l0[1].count("(queried pick answered)") == 6 and l0[1].count("(queried pick refused)") == 1, l0[1]
        for idx in (0, 1, 17, 31, 48, 63):
            assert f'(answer pick (arguments ("k{idx:03d}"))' in l0[1], (idx, l0[1])
        l4 = run_cmd([cetta, "--lang", "tcalc", "-j", "4", str(large)])
        assert l4 == l0, (l4, l0)
        lr = subprocess.run([cetta, "--lang", "tcalc", str(large)], capture_output=True, text=True, env=env1, timeout=60)
        assert lr.returncode == 0 and lr.stdout == l0[1], (lr, l0)


def main():
    if len(sys.argv) not in (2, 3):
        print(f"usage: {sys.argv[0]} /path/to/cetta [work_dir]", file=sys.stderr)
        sys.exit(2)
    cetta = sys.argv[1]
    test_tcalc_cli_parity(cetta)
    test_metta_tcalc_batch(cetta)
    test_tcalc_single_worker_region(cetta)
    print("PASS: non-Lean shared parallel-prefix surfaces (--lang tcalc -j 1/2/4/8 + MeTTa tcalc:batch PeTTa/HE 1/2/4/8 + single-worker region)")


if __name__ == "__main__":
    main()
