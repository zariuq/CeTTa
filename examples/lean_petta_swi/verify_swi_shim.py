#!/usr/bin/env python3
"""Comprehensive differential, adversarial, and structural verification for the SWI-PeTTa stdlib shim.

Checks:
  1. Static + runtime Shim Completeness, Arity & Fresh-Out Wrapper Coverage Guard across
     the transitive import closure of lib/lean_{kernel,check,search}.metta and
     tests/lean/metta_kernel/*.metta, plus every public function registered in
     lib/petta/swi_stdlib_shim.metta (with a planted uncovered-function negative control).
  2. 139-case CeTTa PeTTa vs SWI-PeTTa differential stdlib suite (integer, str, json, fs, system),
     plus 6 system:exit exit-code parity checks (0, 1, 2, 3, 4, 255).
  3. 36-case adversarial probe suite plus the explicit cyclic-case known-difference check.
  4. Untrusted variable-witness replay negative controls ($x, (Step $x), (Proof $x $x ()), cyclic).
  5. Pre-bound-output differential checks across all 19 affected shim functions (classes a-e).
  6. Planted pre-bound-output regression controls (one planted unwrapped function per class a-e).
  7. Static + runtime known_results kernel rule check (known_results.pl & known_results.metta)
     on the live tree and 8 planted kernel clauses.
"""
import argparse
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "tests/lean/metta_kernel"))
from check_lean_kernel import parse  # noqa: E402

LIB_PREFIXES = ("integer:", "str:", "json:", "fs:", "system:", "work:", "float:", "bytes:")
SWI_BUILTINS = {"current_working_dir", "consult"}

# Planted kernel clauses for known_results.pl: (title, relative_file, metta_clauses, violates_rule)
KERNEL_PLANTS = [
    ("a numeral with blanks", "lib/lean_check.metta",
     '(= (check:numeral $text) (let "0" (str:trim $text) 0))', True),
    ("an empty rest", "lib/lean_kernel.metta",
     "(= (kernel:done $xs) (let () (cdr-atom $xs) true))", True),
    ("a known argument", "lib/lean_kernel.metta",
     '(= (kernel:named $n $m) (let $n (str:concat $m ".rec") true))', True),
    ("known by an earlier step", "lib/lean_kernel.metta",
     '(= (kernel:named $n) (let* (($m (kernel:first $n)) ($m (str:concat "a" "b"))) true))', True),
    ("handed on by another function", "lib/lean_kernel.metta",
     '(= (kernel:joined $n $m) (if (== $n "") $m (str:concat $n $m)))\n'
     '(= (kernel:named $n) (let "a.rec" (kernel:joined $n ".rec") true))', True),
    ("in a table", "lib/proof/LiteralLaws.metta",
     '(= (literal:named $n) (let "Nat.add" (str:concat "Nat." $n) true))', True),
    ("out of sight in a lambda", "lib/lean_kernel.metta",
     "(= (kernel:trimmed $xs) (map-atom $xs $x (str:trim $x)))", True),
    ("compared afterwards", "lib/lean_kernel.metta",
     '(= (kernel:named $n $m) (let $k (str:concat $m ".rec") (== $k $n)))', False),
]


def metta_str(s):
    """Format Python string s as a MeTTa double-quoted string literal."""
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def run_cmd(cmd, cwd, timeout=60, input_text=None):
    """Run subprocess in its own process group so timeouts never orphan child processes."""
    p = subprocess.Popen(
        cmd,
        cwd=cwd,
        stdin=subprocess.PIPE if input_text is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        errors="replace",
        start_new_session=True,
    )
    try:
        out, err = p.communicate(input=input_text, timeout=timeout)
        return subprocess.CompletedProcess(cmd, p.returncode, out, err)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            out, err = p.communicate(timeout=5)
        except Exception:
            out, err = "", ""
        return subprocess.CompletedProcess(cmd, 124, out, err)


def registered_shim_functions(shim_metta_path):
    """Extract all public Prolog function names registered by swi_stdlib_shim.metta."""
    names = []
    for top in parse(shim_metta_path.read_text()):
        if isinstance(top, list) and len(top) == 2 and top[0] == "import_prolog_function":
            name = str(top[1])
            if name not in SWI_BUILTINS:
                names.append(name)
    assert names, f"no import_prolog_function declarations found in {shim_metta_path}"
    return names


def check_wrapper_coverage(petta_dir, shim_metta_path, work, tag):
    """Check that every public function imported by shim_metta_path is wrapped by swi_shim_wrapped/2."""
    pub_names = registered_shim_functions(shim_metta_path)
    guard_pl = work / f"wrap_guard_{tag}.pl"
    checks = ",\n  ".join(
        f"( (fun('{name}'), arity('{name}', A_{i}), swi_shim_wrapped('{name}', A_{i})) -> true "
        f"; format('UNWRAPPED: ~w~n', ['{name}']), fail )"
        for i, name in enumerate(pub_names)
    )
    guard_pl.write_text(f"check_all_wrapped_{tag}(ok) :-\n  {checks}.\n")
    guard_metta = work / f"wrap_guard_{tag}.metta"
    guard_metta.write_text(
        f"!(import! &self {metta_str(str(shim_metta_path))})\n"
        f"!(import_prolog_function consult)\n"
        f"!(let {metta_str(str(guard_pl))} (consult) true)\n"
        f"!(import_prolog_function check_all_wrapped_{tag})\n"
        f"!(println! (WrapGuard (check_all_wrapped_{tag})))\n"
    )
    r = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(guard_metta)], cwd=REPO, timeout=30)
    ok = r.returncode == 0 and "(WrapGuard ok)" in r.stdout
    return ok, len(pub_names), r.stdout, r.stderr


SHIM_STDLIB_MODULES = {"integer", "str", "json", "fs", "system"}


def portable_kernel_closure():
    """Return the transitive quoted-import closure of the portable PeTTa Lean kernel."""
    roots = [
        REPO / "lib/lean_kernel.metta",
        REPO / "lib/lean_check.metta",
        REPO / "lib/lean_search.metta",
        *sorted((REPO / "tests/lean/metta_kernel").glob("*.metta")),
    ]
    seen = {}
    bare_imports = {}
    queue = [p.resolve() for p in roots]

    def collect_imports(expr, cur_file):
        if isinstance(expr, list) and expr:
            if len(expr) == 3 and expr[0] == "import!" and isinstance(expr[2], str):
                target = expr[2]
                if len(target) >= 2 and target[0] == '"' and target[-1] == '"':
                    rel = target[1:-1]
                    resolved = (cur_file.parent / rel).resolve()
                    assert resolved.is_file(), (
                        f"missing imported file {rel!r} referenced from {cur_file.relative_to(REPO)}"
                    )
                    if resolved not in seen:
                        queue.append(resolved)
                else:
                    bare_imports.setdefault(target, set()).add(str(cur_file.relative_to(REPO)))
            for sub in expr:
                collect_imports(sub, cur_file)

    while queue:
        f = queue.pop(0)
        if f in seen:
            continue
        tops = parse(f.read_text())
        seen[f] = tops
        for top in tops:
            collect_imports(top, f)

    return sorted(seen), seen, bare_imports


def check_shim_completeness(petta_dir, work):
    scan_files, parsed_by_file, bare_imports = portable_kernel_closure()
    unshimmed_modules = sorted(set(bare_imports) - SHIM_STDLIB_MODULES)
    calls = {}

    def walk(expr, fname):
        if isinstance(expr, list) and expr:
            head = expr[0]
            if isinstance(head, str) and any(head.startswith(p) for p in LIB_PREFIXES):
                calls.setdefault((head, len(expr) - 1), set()).add(fname)
            for sub in expr:
                walk(sub, fname)

    for f in scan_files:
        for top in parsed_by_file[f]:
            walk(top, str(f.relative_to(REPO)))

    guard_pl = work / "shim_guard.pl"
    guard_pl.write_text(
        "check_all_shim_calls(ok) :-\n  "
        + ",\n  ".join(
            f"( (fun('{name}'), arity('{name}', {ar + 1})) -> true "
            f"; format('MISSING: ~w/~w~n', ['{name}', {ar}]), fail )"
            for (name, ar) in sorted(calls)
        )
        + ".\n"
    )
    guard_metta = work / "shim_guard.metta"
    guard_metta.write_text(
        f'!(import! &self "{REPO}/lib/petta/swi_stdlib_shim.metta")\n'
        f"!(import_prolog_function consult)\n"
        f'!(let "{guard_pl}" (consult) true)\n'
        f"!(import_prolog_function check_all_shim_calls)\n"
        f"!(println! (Guard (check_all_shim_calls)))\n"
    )
    r = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(guard_metta)], cwd=REPO, timeout=30)
    ok_calls = (not unshimmed_modules) and r.returncode == 0 and "(Guard ok)" in r.stdout

    # Check 100% fresh-Out wrapper coverage across every registered public shim function.
    ok_wrap, n_pub, w_out, w_err = check_wrapper_coverage(
        petta_dir, REPO / "lib/petta/swi_stdlib_shim.metta", work, "live"
    )

    # Planted uncovered public function MUST fail the coverage guard.
    plant_dir = work / "plant_uncovered"
    plant_dir.mkdir()
    (plant_dir / "swi_stdlib_shim.pl").write_text(
        (REPO / "lib/petta/swi_stdlib_shim.pl").read_text()
        + "\n'str:planted-uncovered'(X, Out) :- string_concat(X, \"b\", Out).\n"
    )
    (plant_dir / "swi_stdlib_shim.metta").write_text(
        (REPO / "lib/petta/swi_stdlib_shim.metta").read_text()
        + "\n!(import_prolog_function str:planted-uncovered)\n"
    )
    bad_ok, _, bad_out, _ = check_wrapper_coverage(
        petta_dir, plant_dir / "swi_stdlib_shim.metta", work, "planted_uncovered"
    )
    ok_plant = (not bad_ok) and ("UNWRAPPED: str:planted-uncovered" in bad_out)

    ok = ok_calls and ok_wrap and ok_plant
    print(
        f"[1/7] Shim completeness ({len(calls)} call pairs across {len(scan_files)} closure files), "
        f"fresh-Out wrapper coverage ({n_pub}/{n_pub} public names), "
        f"and planted-uncovered control -> {'PASS' if ok else 'FAIL'}"
    )
    if unshimmed_modules:
        print("  FAIL unshimmed stdlib imports:", {m: sorted(bare_imports[m]) for m in unshimmed_modules})
    if not ok_calls and not unshimmed_modules:
        print("  FAIL call completeness:", r.stdout, r.stderr)
    if not ok_wrap:
        print("  FAIL wrapper coverage:", w_out, w_err)
    if not ok_plant:
        print("  FAIL planted-uncovered control did not fail as expected:", bad_out)
    return ok


def run_diff_suite(cetta_bin, petta_dir, work, title, cases, shim_metta=None, input_text=None):
    shim = shim_metta or (REPO / "lib/petta/swi_stdlib_shim.metta")
    body = "\n".join(f'!(println! (Case "{name}" (catch {expr})))' for name, expr, _ in cases)
    fc = work / f"{title}_cetta.metta"
    fs = work / f"{title}_swi.metta"
    fc.write_text(
        "!(import! &self integer)\n!(import! &self str)\n!(import! &self json)\n"
        "!(import! &self fs)\n!(import! &self system)\n"
        + body + "\n"
    )
    fs.write_text(
        f"!(import! &self {metta_str(str(shim))})\n"
        f"!(swi:set-entry-dir {metta_str(str(work))})\n"
        + body + "\n"
    )
    rc_c = run_cmd([str(cetta_bin), "--lang", "petta", "--no-results", str(fc)], cwd=REPO, timeout=60, input_text=input_text)
    rc_s = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(fs)], cwd=REPO, timeout=60, input_text=input_text)

    def parse_out(out):
        d = {}
        for line in out.splitlines():
            if line.startswith('(Case "'):
                q = line.index('"', 7)
                d[line[7:q]] = line[q + 2:-1]
        return d

    mc, ms = parse_out(rc_c.stdout), parse_out(rc_s.stdout)
    ok = 0
    diffs = []
    for name, _, mode in cases:
        vc, vs = mc.get(name, "<MISSING>"), ms.get(name, "<MISSING>")
        if mode == "exact":
            match = vc == vs
        elif mode == "list_eq":
            match = vc.replace("[", "(").replace("]", ")") == vs
        elif mode == "is_error":
            match = vc.startswith("(Error ") and vs.startswith("(Error ")
        elif mode == "is_json_fail":
            match = vc.startswith("(JsonFailureV1 ") and vs.startswith("(JsonFailureV1 ")
        else:
            match = False
        if match:
            ok += 1
        else:
            diffs.append((name, mode, vc, vs))
    return ok, len(cases), not diffs, diffs


def check_exit_codes(cetta_bin, petta_dir, work, shim_metta=None):
    """system:exit leaves with the given exit code immediately on both engines."""
    shim = shim_metta or (REPO / "lib/petta/swi_stdlib_shim.metta")
    good = True
    for code in (0, 1, 2, 3, 4, 255):
        body = f"!(println! before)\n!(system:exit {code})\n!(println! after)\n"
        a, b = work / f"exit_cetta_{code}.metta", work / f"exit_swi_{code}.metta"
        a.write_text("!(import! &self system)\n" + body)
        b.write_text(f"!(import! &self {metta_str(str(shim))})\n" + body)
        runs = [
            run_cmd([str(cetta_bin), "--lang", "petta", "--no-results", str(a)], cwd=REPO, timeout=30),
            run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(b)], cwd=REPO, timeout=30),
        ]
        for engine, run in zip(("CETTA", "SWI"), runs):
            if run.returncode != code or "after" in run.stdout or "before" not in run.stdout:
                good = False
                print(f"  DIFF exit-{code}: {engine} rc={run.returncode} out={run.stdout!r}")
    return good


def check_cyclic_case_known_diff(cetta_bin, petta_dir, work):
    """Verify the documented occurs-check difference in `case` between CeTTa and SWI-PeTTa."""
    prog = "!(println! (Cyclic (collapse (case ($y $y) ((($x (F $x)) ok) ($_ no))))))\n"
    fc, fs = work / "cyc_c.metta", work / "cyc_s.metta"
    fc.write_text(prog)
    fs.write_text(prog)
    rc_c = run_cmd([str(cetta_bin), "--lang", "petta", "--no-results", str(fc)], cwd=REPO, timeout=30)
    rc_s = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(fs)], cwd=REPO, timeout=30)
    ok = ("(Cyclic (no))" in rc_c.stdout) and ("(Cyclic (ok))" in rc_s.stdout)
    if not ok:
        print(f"  UNEXPECTED cyclic-case behavior: CETTA={rc_c.stdout.strip()!r} SWI={rc_s.stdout.strip()!r}")
    return ok


def check_var_witness_replay(petta_dir, work):
    export = REPO / "tests/lean/metta_kernel/data/small.ndjson"
    ok = True
    for label, content in [
        ("bare-var", "$x\n"),
        ("step-var", "(Step $x)\n"),
        ("proof-var", "(Step (Sort (Succ Zero) (Succ Zero)))\n(Proof $x $x ())\n"),
        ("cyclic-var", "(Step (Trans $x (Symm $x)))\n"),
    ]:
        wf = work / f"wit_{label}.txt"
        wf.write_text(content)
        prog = work / f"replay_{label}.metta"
        prog.write_text(
            f'!(import! &self "{REPO}/lib/petta/swi_stdlib_shim.metta")\n'
            f'!(import! &self "{REPO}/lib/lean_check.metta")\n'
            f'!(check:main "{export}" "{wf}")\n'
        )
        r = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(prog)], cwd=REPO, timeout=30)
        last = next((l for l in reversed(r.stdout.splitlines()) if l.strip()), "")
        passed = r.returncode == 2 and last.startswith("(Unproved 0 ")
        if not passed:
            print(f"  FAIL var-witness {label}: rc={r.returncode} last={last!r}")
            ok = False
    print(f"[4/7] Untrusted variable-witness replay negative controls (4/4): {'PASS' if ok else 'FAIL'}")
    return ok


def prebound_cases(sample_path, work_dir):
    """Pre-bound output checks covering classes (a), (b), (d), and (e) across all affected shim functions."""
    sp = metta_str(str(sample_path))
    wd = metta_str(str(work_dir))
    return [
        # Class (a): fs:read-text
        ("pre:a-read-text-err", f"(collapse (let (Error x y) (fs:read-text {sp}) yes))", "exact"),
        ("pre:a-read-text-wrong", f'(collapse (let "other" (fs:read-text {sp}) yes))', "exact"),
        ("pre:a-read-text-ok", f'(collapse (let "hello world" (fs:read-text {sp}) yes))', "exact"),
        # Class (b): text/codepoint/JSON functions returning strings or symbols
        ("pre:b-concat-atom", '(collapse (let ab (str:concat "a" "b") yes))', "exact"),
        ("pre:b-concat-str", '(collapse (let "ab" (str:concat "a" "b") yes))', "exact"),
        ("pre:b-trim-atom", '(collapse (let hi (str:trim " hi ") yes))', "exact"),
        ("pre:b-bslice-atom", '(collapse (let bc (str:byte-slice "abcd" 1 3) yes))', "exact"),
        ("pre:b-from-cp-atom", "(collapse (let a (str:from-codepoints (97)) yes))", "exact"),
        ("pre:b-from-bytes-atom", "(collapse (let a (str:from-bytes (97)) yes))", "exact"),
        ("pre:b-codepoints-atom", '(collapse (let (a b) (str:codepoints "ab") yes))', "exact"),
        ("pre:b-split-atom", '(collapse (let (a b) (str:split "," "a,b") yes))', "exact"),
        ("pre:b-split-ws-atom", '(collapse (let (a b) (str:split-whitespace "a b") yes))', "exact"),
        ("pre:b-sym2str-atom", "(collapse (let foo (str:symbol->string foo) yes))", "exact"),
        ("pre:b-str2sym-str", '(collapse (let "foo" (str:string->symbol "foo") yes))', "exact"),
        ("pre:b-num2str-num", "(collapse (let 42 (str:number->string 42) yes))", "exact"),
        ("pre:b-json-stringify-atom", "(collapse (let null (json:stringify JsonNull) yes))", "exact"),
        # Class (d): system:entry-directory type, match, wrong-dir, and atom mismatch
        ("pre:d-entry-dir-type", "(get-type (system:entry-directory))", "exact"),
        ("pre:d-entry-dir-match", f"(collapse (let {wd} (system:entry-directory) yes))", "exact"),
        ("pre:d-entry-dir-other", '(collapse (let "/no/such/other/dir" (system:entry-directory) yes))', "exact"),
        ("pre:d-entry-dir-atom", "(collapse (let foo (system:entry-directory) yes))", "exact"),
        # Class (e): wrong-type pre-bound outputs that previously raised Prolog type_error
        ("pre:e-byte-length-str", '(collapse (let "3" (str:byte-length "abc") yes))', "exact"),
        ("pre:e-cp-count-str", '(collapse (let "3" (str:codepoint-count "abc") yes))', "exact"),
        ("pre:e-str2num-str", '(collapse (let "42" (str:string->number "42") yes))', "exact"),
    ]


def check_prebound_suite(cetta_bin, petta_dir, work, shim_metta=None, title="prebound", verbose=True):
    """Run all pre-bound-Out differential checks (classes a, b, c, d, e) including read-line and exit."""
    shim = shim_metta or (REPO / "lib/petta/swi_stdlib_shim.metta")
    sample = work / f"{title}_sample.txt"
    sample.write_text("hello world")

    n_ok, n_tot, ok_main, diffs = run_diff_suite(
        cetta_bin, petta_dir, work, title, prebound_cases(sample, work), shim_metta=shim
    )
    if verbose and diffs:
        for d in diffs:
            print(f"  DIFF {d[0]} [{d[1]}]:\n    CETTA: {d[2]}\n    SWI  : {d[3]}")

    # Class (b) stdin: system:read-line with pre-bound atom must not coerce string to atom.
    rl_cases = [("pre:b-read-line-atom", "(collapse (let hello (system:read-line) yes))", "exact")]
    n_rl, tot_rl, ok_rl, diffs_rl = run_diff_suite(
        cetta_bin, petta_dir, work, f"{title}_rl", rl_cases, shim_metta=shim, input_text="hello"
    )
    if verbose and diffs_rl:
        for d in diffs_rl:
            print(f"  DIFF {d[0]} [{d[1]}]:\n    CETTA: {d[2]}\n    SWI  : {d[3]}")

    # Class (c): (let () (system:exit 3) yes) MUST halt with exit 3 on both engines!
    body_c = "!(println! (should-not-print (collapse (let () (system:exit 3) yes))))\n"
    fc_c = work / f"{title}_exit_c.metta"
    fs_c = work / f"{title}_exit_s.metta"
    fc_c.write_text("!(import! &self system)\n" + body_c)
    fs_c.write_text(f"!(import! &self {metta_str(str(shim))})\n" + body_c)
    r_cc = run_cmd([str(cetta_bin), "--lang", "petta", "--no-results", str(fc_c)], cwd=REPO, timeout=30)
    r_cs = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(fs_c)], cwd=REPO, timeout=30)
    ok_exit = (r_cc.returncode == 3 and r_cc.stdout.strip() == ""
               and r_cs.returncode == 3 and r_cs.stdout.strip() == "")
    if verbose and not ok_exit:
        print(f"  FAIL pre:c-system-exit: CETTA(rc={r_cc.returncode}, out={r_cc.stdout!r}) "
              f"SWI(rc={r_cs.returncode}, out={r_cs.stdout!r})")

    ok = ok_main and ok_rl and ok_exit
    return n_ok + n_rl + (1 if ok_exit else 0), n_tot + tot_rl + 1, ok


def check_planted_prebound_faults(cetta_bin, petta_dir, work):
    """Plant one unwrapped old-form function per class (a-e) and confirm check_prebound_suite fails on every one."""
    base_pl = (REPO / "lib/petta/swi_stdlib_shim.pl").read_text()
    base_metta = (REPO / "lib/petta/swi_stdlib_shim.metta").read_text()
    hook = "    \\+ sub_atom(F, 0, 9, _, 'swi_impl_'),"
    assert hook in base_pl, "term_expansion hook not found in swi_stdlib_shim.pl"

    old_ed = (
        "'system:entry-directory'(Out) :-\n"
        "    ( findall(D, working_dir(D), Ds), last(Ds, Raw)\n"
        "    -> true\n"
        "    ;  current_working_dir(Raw) ),\n"
        "    swi_text_string(Raw, Out)."
    )
    orig_ed = (
        "'system:entry-directory'(Dir) :-\n"
        "    ( findall(D, working_dir(D), Ds), last(Ds, Dir)\n"
        "    -> true\n"
        "    ;  current_working_dir(Dir) )."
    )
    assert old_ed in base_pl, "system:entry-directory clause not found in swi_stdlib_shim.pl"

    plants = [
        ("class-a:fs:read-text", "fs:read-text", False),
        ("class-b:str:concat", "str:concat", False),
        ("class-c:system:exit", "system:exit", False),
        ("class-d:system:entry-directory", "system:entry-directory", True),
        ("class-e:str:byte-length", "str:byte-length", False),
    ]
    caught = 0
    for label, fn_name, revert_ed in plants:
        pdir = work / f"plant_{label.replace(':', '_')}"
        pdir.mkdir()
        pl_text = base_pl.replace(hook, f"{hook}\n    F \\== '{fn_name}',", 1)
        if revert_ed:
            pl_text = pl_text.replace(old_ed, orig_ed, 1)
        (pdir / "swi_stdlib_shim.pl").write_text(pl_text)
        (pdir / "swi_stdlib_shim.metta").write_text(base_metta)
        _, _, passed = check_prebound_suite(
            cetta_bin, petta_dir, pdir, shim_metta=pdir / "swi_stdlib_shim.metta",
            title=f"p_{fn_name.replace(':', '_')}", verbose=False,
        )
        if not passed:
            caught += 1
        else:
            print(f"  FAIL planted fault NOT caught: {label}")
    ok = caught == len(plants)
    print(f"[6/7] Planted pre-bound-Out regression controls (classes a-e): {caught}/{len(plants)} caught -> {'PASS' if ok else 'FAIL'}")
    return ok


def ask_known_results(root, petta_dir, work):
    program = work / "known_results_run.metta"
    program.write_text(
        f"!(import! &self {metta_str(str(root / 'lib/petta/swi_stdlib_shim.metta'))})\n"
        f"!(swi:set-entry-dir {metta_str(str(root))})\n"
        '!(import! &self "lib/lean_check.metta")\n'
        f"!(let {metta_str(str(HERE / 'known_results.pl'))} (consult) true)\n"
        "!(import_prolog_function known_results)\n"
        "!(import_prolog_function wrong_answers)\n"
        + (HERE / "known_results.metta").read_text()
    )
    run = run_cmd(["sh", str(petta_dir / "run.sh"), "--silent", str(program)], cwd=root, timeout=60)
    lines = [x for x in run.stdout.splitlines() if x.startswith(("(Examples ", "(Kernel ", "(Free "))]
    if run.returncode or len(lines) != 3:
        raise RuntimeError(f"known_results failed (exit {run.returncode}): {(run.stdout + run.stderr)[-600:]}")
    return lines


def check_known_results_guard(petta_dir, work):
    expected = [
        re.sub(r"^; +", "", x)
        for x in (HERE / "known_results.metta").read_text().splitlines()
        if re.match(r"; +\((Examples|Kernel|Free) ", x)
    ]
    examples, kernel, free = ask_known_results(REPO, petta_dir, work)
    looked = re.fullmatch(r"\(Kernel \(Looked ([1-9]\d*) ([1-9]\d*) \(\)\)\)", kernel)
    live_ok = (examples == expected[0]) and bool(looked) and (free == expected[2])
    if not live_ok:
        print("  FAIL known_results on live tree:", examples, kernel, free)

    plant_ok = 0
    for idx, (what, rel_file, clauses, violates) in enumerate(KERNEL_PLANTS):
        copy = work / f"kr_tree_{idx}"
        shutil.copytree(REPO / "lib", copy / "lib")
        with open(copy / rel_file, "a") as f:
            f.write("\n" + clauses + "\n")
        found = ask_known_results(copy, petta_dir, work)[1]
        good = found.endswith(" ()))") != violates
        if good:
            plant_ok += 1
        else:
            print(f"  FAIL known_results plant {what!r}: {found}")
        shutil.rmtree(copy)

    ok = live_ok and (plant_ok == len(KERNEL_PLANTS))
    print(
        f"[7/7] Kernel known_results guard: live {kernel}, "
        f"{plant_ok}/{len(KERNEL_PLANTS)} planted clauses -> {'PASS' if ok else 'FAIL'}"
    )
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cetta", type=pathlib.Path, default=REPO / "cetta")
    ap.add_argument("--petta-dir", type=pathlib.Path, default=REPO.parent / "PeTTa")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory() as td:
        work = pathlib.Path(td)
        ok1 = check_shim_completeness(args.petta_dir, work)

        f_crlf = work / "fix_crlf.bin"
        f_crlf.write_bytes(b"abc\r\ndef\rghi\njkl\r\n")
        f_empty = work / "fix_empty.bin"
        f_empty.write_bytes(b"")
        f_trail_cr = work / "fix_trail_cr.bin"
        f_trail_cr.write_bytes(b"one\ntwo\r")
        f_blank_end = work / "fix_blank_end.bin"
        f_blank_end.write_bytes(b"one\n\n")
        f_nul = work / "fix_nul.bin"
        f_nul.write_bytes(b'{"a":"x\x00y"}\n{"b":"ok"}\n')
        f_nul_plain = work / "fix_nul_plain.bin"
        f_nul_plain.write_bytes(b"ab\x00cd\nef\n")
        f_many = work / "fix_many_lines.txt"
        f_many.write_text("x\n" * 10001 + "last\n")
        f_bad_utf8 = work / "fix_bad_utf8.bin"
        f_bad_utf8.write_bytes(b'{"ok":1}\n{"bad":"\xff"}\n{"surr":"\xed\xa0\x80"}\n{"over":"\xc0\xaf"}\n')
        f_bom = work / "fix_bom.bin"
        f_bom.write_bytes(b'\xef\xbb\xbf{"ok":1}\n')
        f_rawctrl = work / "fix_rawctrl.bin"
        f_rawctrl.write_bytes(b'{"a":"x\x01y"}\n{"a":"x\x1fy"}\n')
        f_big100k = work / "fix_big100k.bin"
        f_big100k.write_text('{"n":' + ("9" * 100000) + "}\n")

        stdlib_cases = [
            ("int:and", "(integer:and -5 3)", "exact"),
            ("int:or", "(integer:or -5 3)", "exact"),
            ("int:xor", "(integer:xor -5 3)", "exact"),
            ("int:not", "(integer:not 0)", "exact"),
            ("int:not-neg", "(integer:not -1)", "exact"),
            ("int:bl-0", "(integer:bit-length 0)", "exact"),
            ("int:bl-neg", "(integer:bit-length -8)", "exact"),
            ("int:bl-big", "(integer:bit-length 18446744073709551616)", "exact"),
            ("int:bc-neg", "(integer:bit-count -7)", "exact"),
            ("int:shl-0", "(integer:shift-left 0 1000000000000)", "exact"),
            ("int:shl-by-0", "(integer:shift-left 5 0)", "exact"),
            ("int:shl-big", "(integer:shift-left 1 100)", "exact"),
            ("int:shr-by-0", "(integer:shift-right 5 0)", "exact"),
            ("int:shr-pos-huge", "(integer:shift-right 5 1000000000000)", "exact"),
            ("int:shr-neg-huge", "(integer:shift-right -5 1000000000000)", "exact"),
            ("int:shr-neg-1", "(integer:shift-right -5 1)", "exact"),
            ("int:shl-neg-cnt", "(integer:shift-left 1 -1)", "is_error"),
            ("int:float-err", "(integer:xor 1.0 1)", "is_error"),
            ("int:xor-texts", '(integer:xor "1" "1")', "is_error"),
            ("int:powm-pos", "(integer:pow-mod 2 10 1000)", "exact"),
            ("int:powm-neg-mod", "(integer:pow-mod 2 10 -1000)", "exact"),
            ("int:powm-neg-mod-0", "(integer:pow-mod 2 3 -8)", "exact"),
            ("int:powm-neg-exp", "(integer:pow-mod 3 -1 11)", "exact"),
            ("int:powm-neg-exp-neg-mod", "(integer:pow-mod 3 -2 -11)", "exact"),
            ("int:powm-mod-1", "(integer:pow-mod 5 0 1)", "exact"),
            ("int:powm-mod-0", "(integer:pow-mod 2 3 0)", "is_error"),
            ("int:powm-no-inv", "(integer:pow-mod 2 -1 4)", "is_error"),
            ("int:digits-hex", "(integer:digits -255 16)", "exact"),
            ("int:digits-base36", "(integer:digits 35 36)", "exact"),
            ("int:digits-badbase", "(integer:digits 10 37)", "is_error"),
            ("str:blen-utf8", '(str:byte-length "aé")', "exact"),
            ("str:blen-sym", "(str:byte-length hello)", "exact"),
            ("str:blen-300", f'(str:byte-length {metta_str("a" * 300)})', "exact"),
            ("str:concat-empty-2", '(str:concat "ab" "")', "exact"),
            ("str:concat-empty-1", '(str:concat "" "ab")', "exact"),
            ("str:bslice-ok", '(str:byte-slice "abcdef" 1 4)', "exact"),
            ("str:bslice-empty", '(str:byte-slice "abc" 1 1)', "exact"),
            ("str:bslice-oob", '(str:byte-slice "abc" 1 5)', "is_error"),
            ("str:bslice-rev", '(str:byte-slice "abc" 2 1)', "is_error"),
            ("str:bslice-mid-cmp", '(== (str:byte-slice "é" 0 1) "a")', "exact"),
            ("str:bslice-mid-bv", '(str:byte-values (str:byte-slice "é" 0 1))', "list_eq"),
            ("str:bslice-mid-len", '(str:byte-length (str:byte-slice "é" 0 1))', "exact"),
            ("str:bvals-utf8", '(str:byte-values "a\u00e9\u20ac")', "list_eq"),
            ("str:starts-t", '(str:starts-with "hello world" "hello")', "exact"),
            ("str:starts-f", '(str:starts-with "hello world" "world")', "exact"),
            ("str:ends-t", '(str:ends-with "hello world" "world")', "exact"),
            ("str:ends-f", '(str:ends-with "hello world" "hello")', "exact"),
            ("str:find-hit", '(str:find "ébc" "b")', "exact"),
            ("str:find-empty", '(str:find "abc" "")', "exact"),
            ("str:find-miss", '(str:find "abc" "z")', "exact"),
            ("str:find-index-empty", '(str:find-index "" "abc")', "exact"),
            ("str:find-index-empty-empty", '(str:find-index "" "")', "exact"),
            ("str:find-index-miss", '(str:find-index "z" "abc")', "exact"),
            ("str:find-index-ascii", '(str:find-index "bc" "abcbc")', "exact"),
            ("str:find-index-guillemet", '(str:find-index "»" "«aé»x")', "exact"),
            ("str:find-index-two-byte", '(str:find-index "x" "«aé»x")', "exact"),
            ("str:find-index-sub-two-byte", '(str:find-index "é»" "«aé»x")', "exact"),
            ("str:trim", '(str:trim "  \\t hi \\n ")', "exact"),
            ("str:split-ws", '(str:split-whitespace "  a \\t b\\nc  ")', "exact"),
            ("str:cmp-lt", '(str:compare "ab" "abc")', "exact"),
            ("str:cmp-eq", '(str:compare "ab" "ab")', "exact"),
            ("str:cmp-gt", '(str:compare "ac" "ab")', "exact"),
            ("str:cp-count", '(str:codepoint-count "aé😀")', "exact"),
            ("str:cp-vals", '(str:codepoint-values "aé😀")', "list_eq"),
            ("str:cps", '(str:codepoints "aé")', "list_eq"),
            ("str:from-cp-mix", '(str:from-codepoints (97 "é" 128512))', "exact"),
            ("str:from-cp-surr", "(str:from-codepoints (55296))", "is_error"),
            ("str:from-cp-sym-bad", "(str:from-codepoints (a))", "is_error"),
            ("str:from-bytes-ok", "(str:from-bytes (65 66 195 169))", "exact"),
            ("str:from-bytes-bad", "(str:from-bytes (256))", "is_error"),
            ("str:all-in-empty", '(str:is-all-in digit "")', "exact"),
            ("str:all-in-badcls-empty", '(str:is-all-in bogus "")', "is_error"),
            ("str:all-in-1x", '(str:is-all-in digit "1x")', "exact"),
            ("str:all-in-1x1", '(str:is-all-in digit "1x1")', "exact"),
            ("str:all-in-arabic-digit", '(str:is-all-in digit "\u0661")', "exact"),
            ("str:all-in-minus", '(str:is-all-in digit "-1")', "exact"),
            ("str:all-in-plus", '(str:is-all-in digit "+1")', "exact"),
            ("str:all-in-blank", '(str:is-all-in digit " 1")', "exact"),
            ("str:init-in-empty", '(str:is-initial-in digit "")', "exact"),
            ("str:init-in-hit", '(str:is-initial-in digit "7a")', "exact"),
            ("str:sym2str-ok", "(str:symbol->string foo)", "exact"),
            ("str:sym2str-str-err", '(str:symbol->string "foo")', "is_error"),
            ("str:str2sym-ok", '(str:string->symbol "foo")', "exact"),
            ("str:str2sym-sym-err", "(str:string->symbol foo)", "is_error"),
            ("str:str2sym-empty", '(str:string->symbol "")', "is_error"),
            ("str:str2num-int", '(str:string->number "00123456789012345678901234567890")', "exact"),
            ("str:str2num-30digits", '(str:string->number "123456789012345678901234567891")', "exact"),
            ("str:str2num-plus", '(str:string->number "+42")', "exact"),
            ("str:str2num-dot5", '(str:string->number ".5")', "exact"),
            ("str:str2num-5dot", '(str:string->number "5.")', "exact"),
            ("str:str2num-ovf", '(str:string->number "1e1000")', "is_error"),
            ("str:str2num-sym", "(str:string->number 123)", "is_error"),
            ("str:str2num-sym2", "(str:string->number abc)", "is_error"),
            ("str:str2num-bad", '(str:string->number "12a")', "is_error"),
            ("str:num2str-255", "(str:number->string 255)", "exact"),
            ("json:basic", '(json:parse "{\\"a\\":1,\\"a\\":2,\\"b\\":true,\\"c\\":null}")', "exact"),
            ("json:inner-dup", f'(json:parse {metta_str(chr(123) + chr(34) + "x" + chr(34) + ":{" + chr(34) + "a" + chr(34) + ":1," + chr(34) + "a" + chr(34) + ":2}}")})', "exact"),
            ("json:obj-trail-comma", f'(json:parse {metta_str("{" + chr(34) + "a" + chr(34) + ":1,}")})', "is_json_fail"),
            ("json:obj-no-comma", f'(json:parse {metta_str("{" + chr(34) + "a" + chr(34) + ":1 " + chr(34) + "b" + chr(34) + ":2}")})', "is_json_fail"),
            ("json:list-no-comma", '(json:parse "[1 2]")', "is_json_fail"),
            ("json:True", '(json:parse "True")', "is_json_fail"),
            ("json:False", '(json:parse "False")', "is_json_fail"),
            ("json:nbsp", '(json:parse "\u00a01")', "is_json_fail"),
            ("json:form-feed", '(json:parse "\x0c1")', "is_json_fail"),
            ("json:vtab", '(json:parse "\x0b1")', "is_json_fail"),
            ("json:single-quotes", "(json:parse \"'a'\")", "is_json_fail"),
            ("json:bigint", '(json:parse "123456789012345678901234567890")', "exact"),
            ("json:neg-zero", '(json:parse "-0")', "exact"),
            ("json:0e1000", '(json:parse "0e1000")', "exact"),
            ("json:1e-1000", '(json:parse "1e-1000")', "exact"),
            ("json:1e1000-inf", '(== (json:parse "1e1000") (json:parse "1e1000"))', "exact"),
            ("json:lead-zero", '(json:parse "01")', "is_json_fail"),
            ("json:plus", '(json:parse "+1")', "is_json_fail"),
            ("json:dot5", '(json:parse ".5")', "is_json_fail"),
            ("json:lone-high", '(json:parse "\\"\\\\ud800\\"")', "is_json_fail"),
            ("json:lone-low", '(json:parse "\\"\\\\udc00\\"")', "is_json_fail"),
            ("json:pair-ok", '(str:codepoint-values (json:parse "\\"\\\\ud835\\\\udd38\\""))', "list_eq"),
            ("json:nul-esc", '(str:codepoint-values (json:parse "\\"a\\\\u0000b\\""))', "list_eq"),
            ("json:sym-arg", "(json:parse true)", "is_json_fail"),
            ("json:get-all-dup", '(json:get-all (json:parse "{\\"k\\":1,\\"x\\":2,\\"k\\":3}") "k")', "exact"),
            ("json:get-first-idx", '(json:get-first (json:parse "{\\"x\\":9,\\"k\\":1,\\"k\\":3}") "k")', "exact"),
            ("json:get-last-idx", '(json:get-last (json:parse "{\\"x\\":9,\\"k\\":1,\\"k\\":3}") "k")', "exact"),
            ("json:get-all-bad-obj", '(json:get-all (JsonArray ()) "k")', "is_json_fail"),
            ("json:get-all-bad-pair", '(json:get-all (JsonObject ((JsonPair 1 2))) "k")', "is_json_fail"),
            ("json:get-all-sym-key", '(json:get-all (json:parse "{\\"k\\":1}") k)', "is_json_fail"),
            ("json:stringify-rt", '(json:stringify (json:parse "{\\"a\\":[1,true,false,null,\\"x\\\\ny\\"]}"))', "exact"),
            ("json:stringify-inf", '(json:stringify (json:parse "1e1000"))', "is_json_fail"),
            ("fs:empty", f'(fs:read-lines "{f_empty}")', "exact"),
            ("fs:crlf-count", f'(size-atom (fs:read-lines "{f_crlf}"))', "exact"),
            ("fs:crlf-vals", f'(str:codepoint-values (index-atom (fs:read-lines "{f_crlf}") 1))', "list_eq"),
            ("fs:trail-cr", f'(fs:read-lines "{f_trail_cr}")', "exact"),
            ("fs:blank-end", f'(fs:read-lines "{f_blank_end}")', "exact"),
            ("fs:nul-line-count", f'(size-atom (fs:read-lines "{f_nul}"))', "exact"),
            ("fs:nul-json-fail", f'(json:parse (index-atom (fs:read-lines "{f_nul}") 0))', "is_json_fail"),
            ("fs:nul-line2-ok", f'(json:parse (index-atom (fs:read-lines "{f_nul}") 1))', "exact"),
            ("fs:nul-plain-0", f'(str:codepoint-values (index-atom (fs:read-lines "{f_nul_plain}") 0))', "list_eq"),
            ("fs:nul-plain-1", f'(index-atom (fs:read-lines "{f_nul_plain}") 1)', "exact"),
            ("fs:10002-lines", f'(size-atom (fs:read-lines "{f_many}"))', "exact"),
            ("fs:line-10002", f'(index-atom (fs:read-lines "{f_many}") 10001)', "exact"),
            ("fs:bad-utf8-0-ok", f'(json:parse (index-atom (fs:read-lines "{f_bad_utf8}") 0))', "exact"),
            ("fs:bad-utf8-1-fail", f'(json:parse (index-atom (fs:read-lines "{f_bad_utf8}") 1))', "is_json_fail"),
            ("fs:bad-utf8-2-fail", f'(json:parse (index-atom (fs:read-lines "{f_bad_utf8}") 2))', "is_json_fail"),
            ("fs:bad-utf8-3-fail", f'(json:parse (index-atom (fs:read-lines "{f_bad_utf8}") 3))', "is_json_fail"),
            ("fs:dir-err", f'(fs:read-lines "{work}")', "is_error"),
            ("fs:missing-err", f'(fs:read-lines "{work}/does_not_exist_xyz")', "is_error"),
            ("sys:entry-dir-type", "(get-type (system:entry-directory))", "exact"),
        ]
        n2, tot2, ok2_cases, diffs2 = run_diff_suite(args.cetta, args.petta_dir, work, "stdlib", stdlib_cases)
        for d in diffs2:
            print(f"  DIFF {d[0]} [{d[1]}]:\n    CETTA: {d[2]}\n    SWI  : {d[3]}")
        ok2_exit = check_exit_codes(args.cetta, args.petta_dir, work)
        ok2 = ok2_cases and ok2_exit
        print(f"[2/7] Differential stdlib suite ({n2}/{tot2}) + 6 system:exit codes -> {'PASS' if ok2 else 'FAIL'}")

        adv_cases = [
            ("adv:xor-float", "(case (catch (integer:xor 1.0 1.0)) ((0 true) ($_ false)))", "exact"),
            ("adv:xor-1e400", '(let $x (json:parse "1e400") (case (catch (integer:xor $x $x)) ((0 true) ($_ false))))', "exact"),
            ("adv:xor-neg1e400", '(let $x (json:parse "-1e400") (case (catch (integer:xor $x $x)) ((0 true) ($_ false))))', "exact"),
            ("adv:json-1.0", '(let $x (json:parse "1.0") (case (catch (integer:xor $x $x)) ((0 true) ($_ false))))', "exact"),
            ("adv:json-1e3", '(let $x (json:parse "1e3") (case (catch (integer:xor $x $x)) ((0 true) ($_ false))))', "exact"),
            ("adv:json-neg0", '(let $x (json:parse "-0") (case (catch (integer:xor $x $x)) ((0 true) ($_ false))))', "exact"),
            ("adv:json-100k-digits", f'(let (JsonObject ((JsonPair "n" $x))) (json:parse (index-atom (fs:read-lines "{f_big100k}") 0)) (integer:bit-length $x))', "exact"),
            ("adv:json-c-comment", '(json:parse "/* hi */ 1")', "is_json_fail"),
            ("adv:json-cpp-comment", '(json:parse "// hi\\n1")', "is_json_fail"),
            ("adv:json-trailing", '(json:parse "1 2")', "is_json_fail"),
            ("adv:json-trailing-comma", '(json:parse "[1,]")', "is_json_fail"),
            ("adv:json-bad-esc-x", '(json:parse "\\"\\\\x41\\"")', "is_json_fail"),
            ("adv:json-bad-esc-u3", '(json:parse "\\"\\\\u123\\"")', "is_json_fail"),
            ("adv:json-rawctrl-01", f'(json:parse (index-atom (fs:read-lines "{f_rawctrl}") 0))', "is_json_fail"),
            ("adv:json-rawctrl-1f", f'(json:parse (index-atom (fs:read-lines "{f_rawctrl}") 1))', "is_json_fail"),
            ("adv:json-bom", f'(json:parse (index-atom (fs:read-lines "{f_bom}") 0))', "is_json_fail"),
            ("adv:bool-vs-str", '(== (json:parse "true") (json:parse "\\"true\\""))', "exact"),
            ("adv:false-vs-str", '(== (json:parse "false") (json:parse "\\"false\\""))', "exact"),
            ("adv:null-vs-str", '(== (json:parse "null") (json:parse "\\"null\\""))', "exact"),
            ("adv:name-true-type", '(get-type (json:parse "\\"true\\""))', "exact"),
            ("adv:name-true-meta", '(get-metatype (json:parse "\\"true\\""))', "exact"),
            ("adv:name-brackets-type", '(get-type (json:parse "\\"[]\\""))', "exact"),
            ("adv:name-empty-type", '(get-type (json:parse "\\"\\""))', "exact"),
            ("adv:name-empty-eq-unit", '(== (json:parse "\\"\\"") ())', "exact"),
            ("adv:name-nil-type", '(get-type (json:parse "\\"Nil\\""))', "exact"),
            ("adv:name-nil-eq-sym", '(== (json:parse "\\"Nil\\"") Nil)', "exact"),
            ("adv:name-parens-type", '(get-type (json:parse "\\"()\\""))', "exact"),
            ("adv:name-parens-eq-unit", '(== (json:parse "\\"()\\"") ())', "exact"),
            ("adv:name-quote-cp", '(str:codepoint-values (json:parse "\\"a\\\\\\"b\\""))', "list_eq"),
            ("adv:name-space-blen", '(str:byte-length (json:parse "\\"a b\\""))', "exact"),
            ("adv:case-multi-arm", "(collapse (case 1 ((1 first) (1 second) ($x third))))", "exact"),
            ("adv:case-no-arm", "(collapse (case 2 ((1 first))))", "exact"),
            ("adv:case-rep-var-hit", "(collapse (case (Pair 5 5) (((Pair $x $x) $x))))", "exact"),
            ("adv:case-rep-var-miss", "(collapse (case (Pair 5 6) (((Pair $x $x) $x))))", "exact"),
            ("adv:space-mut-match", "(let $sp (new-space) (let* (($_1 (add-atom $sp (P 1))) ($_2 (add-atom $sp (P 2)))) (collapse (match $sp (P $x) (let $_ (add-atom $sp (P (+ $x 10))) $x)))))", "exact"),
            ("adv:space-rem-match", "(let $sp (new-space) (let* (($_1 (add-atom $sp (Q 1))) ($_2 (add-atom $sp (Q 2)))) (collapse (match $sp (Q $x) (let $_ (remove-atom $sp (Q $x)) $x)))))", "exact"),
        ]
        n3, tot3, ok3_cases, diffs3 = run_diff_suite(args.cetta, args.petta_dir, work, "adversarial", adv_cases)
        for d in diffs3:
            print(f"  DIFF {d[0]} [{d[1]}]:\n    CETTA: {d[2]}\n    SWI  : {d[3]}")
        ok3_cyc = check_cyclic_case_known_diff(args.cetta, args.petta_dir, work)
        ok3 = ok3_cases and ok3_cyc
        print(f"[3/7] Adversarial probe suite ({n3}/{tot3}) + cyclic-case known-difference check -> {'PASS' if ok3 else 'FAIL'}")

        ok4 = check_var_witness_replay(args.petta_dir, work)

        n5, tot5, ok5 = check_prebound_suite(args.cetta, args.petta_dir, work)
        print(f"[5/7] Pre-bound-Out differential suite (classes a-e): {n5}/{tot5} -> {'PASS' if ok5 else 'FAIL'}")

        ok6 = check_planted_prebound_faults(args.cetta, args.petta_dir, work)
        ok7 = check_known_results_guard(args.petta_dir, work)

    return 0 if (ok1 and ok2 and ok3 and ok4 and ok5 and ok6 and ok7) else 1


if __name__ == "__main__":
    sys.exit(main())
