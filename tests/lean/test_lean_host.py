#!/usr/bin/env python3
"""Host conformance tests for CeTTa `--lang lean` and `lib_lean`.

Verifies:
  - Named engines and compiled `--lang lean` (and alias `lean4`), checked mode, and
    the explicit x86-64 comparison profile `vericore`
  - Distinct `checker_backend` reporting and identity of observations across the new and legacy routes
  - `--explain`, `--root`, missing `--root` fault (exit 3), corrupted-proof twin
    refusal (exit 1), axiom policy profiles (`standard`, `open`, `sealed`)
  - `lib_lean` sealed opaque handle discipline (`lean:check-file`,
    `lean:environment`, `lean:add`, `lean:axioms`, `lean:theory`, `lean:theorem`,
    `lean:same-declaration`, forged handle refusal, cross-theory refusal,
    backend-mismatch refusal, and GC/reclamation via `lean:live`)
  - Zero Lean runtime dependencies (`ldd` clean).
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
BIN = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / "cetta")
COMPILED = "--compiled" in sys.argv[2:]
ENGINES = "--legacy-only" not in sys.argv[2:]
FAST_BACKEND = "tcalc-rules-compiled-c11" if COMPILED else "tcalc-rules-fast-c11"

META_LINE = '{"meta":{"format":{"version":"3.1.0"},"exporter":{"name":"lean4export","version":"3.1.0"}}}'

# Minimal valid NDJSON v3.1.0 with an axiom, a theorem (Prop), and a twin with wrong proof.
GOOD_PROP_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"hP"}}',
    '{"in":3,"str":{"pre":0,"str":"th"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"const":{"name":1,"us":[]}}',
    '{"ie":2,"const":{"name":2,"us":[]}}',
    '{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}',
    '{"thm":{"name":3,"all":[3],"levelParams":[],"type":1,"value":2}}',
]) + "\n"

GOOD_CLOSED_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"idProp"}}',
    '{"in":3,"str":{"pre":0,"str":"x"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"bvar":0}',
    '{"ie":2,"bvar":1}',
    '{"ie":3,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"default"}}',
    '{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}',
    '{"ie":5,"lam":{"name":3,"type":1,"body":1,"binderInfo":"default"}}',
    '{"ie":6,"lam":{"name":1,"type":0,"body":5,"binderInfo":"default"}}',
    '{"thm":{"name":2,"all":[2],"levelParams":[],"type":4,"value":6}}',
]) + "\n"

BAD_PROOF_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"Q"}}',
    '{"in":3,"str":{"pre":0,"str":"hQ"}}',
    '{"in":4,"str":{"pre":0,"str":"badThm"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"const":{"name":1,"us":[]}}',
    '{"ie":2,"const":{"name":2,"us":[]}}',
    '{"ie":3,"const":{"name":3,"us":[]}}',
    '{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":3,"levelParams":[],"type":2,"isUnsafe":false}}',
    '{"thm":{"name":4,"all":[4],"levelParams":[],"type":1,"value":3}}',
]) + "\n"

ADD_FRAG_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"idProp"}}',
    '{"in":3,"str":{"pre":0,"str":"idProp2"}}',
    '{"in":4,"str":{"pre":0,"str":"x"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"bvar":0}',
    '{"ie":2,"bvar":1}',
    '{"ie":3,"forallE":{"name":4,"type":1,"body":2,"binderInfo":"default"}}',
    '{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}',
    '{"ie":5,"const":{"name":2,"us":[]}}',
    '{"thm":{"name":3,"all":[3],"levelParams":[],"type":4,"value":5}}',
]) + "\n"


def nested_identity(result):
    """The same proof term under P, Q and x : P, claiming either P or Q."""
    names = [{"in": i, "str": {"pre": 0, "str": name}}
             for i, name in enumerate(("P", "Q", "x", "keep"), 1)]
    exprs = [{"ie": 0, "sort": 0}]
    exprs.extend({"ie": i + 1, "bvar": i} for i in range(3))
    # Under x the three indices refer to x, Q, P. Its domain is read
    # outside x, where index 1 already refers to P.
    fields = [(3, 2, {"P": 3, "Q": 2}[result]), (2, 0, 4), (1, 0, 5),
              (3, 2, 1), (2, 0, 7), (1, 0, 8)]
    for i, (name, domain, body) in enumerate(fields, 4):
        kind = "forallE" if i < 7 else "lam"
        exprs.append({"ie": i, kind: {"name": name, "type": domain, "body": body,
                                       "binderInfo": "default"}})
    thm = {"thm": {"name": 4, "all": [4], "levelParams": [], "type": 6, "value": 9}}
    return META_LINE + "\n" + "".join(json.dumps(item) + "\n" for item in [*names, *exprs, thm])


def run_cetta(args, env=None):
    e = os.environ.copy()
    for name in ("CETTA_CHECK", "CETTA_CHECK_REPORT", "CETTA_LEAN_RULES", "CETTA_TCALC_MATCHER"):
        e.pop(name, None)
    if env:
        e.update(env)
    return subprocess.run([str(BIN), *args], cwd=str(ROOT), env=e,
                          capture_output=True, text=True, timeout=60)


def check_ldd():
    p = subprocess.run(["ldd", str(BIN)], capture_output=True, text=True, check=True)
    for forbidden in ("libleanshared", "libtcalc_lean_provider", "libInit"):
        assert forbidden not in p.stdout, f"forbidden Lean library linked into cetta: {forbidden}"


def check_sessions(td, closed, axioms, bad, fragment, invalid, reference):
    """The CLI and both language hosts must observe the same admitted prefix."""
    report = td / "observations"
    queries = td / "handles.metta"
    args = ["--lang", "lean", "--explain"]
    default = run_cetta([*args, str(closed)])
    assert default.returncode == 0 and json.loads(default.stdout)["checker_backend"] == "native"
    for extra in (["--engine", "native", "--check", "kernel.lean=reference"],
                  ["--engine", "derived", "--profile", "c11"],
                  ["--engine", "metta", "--check", "kernel.lean=checked:native+metta"],
                  ["--engine", "metta", "--check", "kernel.lean=fast"]):
        refused = run_cetta([*args, *extra, str(closed)])
        assert refused.returncode == 2 and not refused.stdout, (extra, refused)
    partial = GOOD_CLOSED_NDJSON + '{"ie":'
    corrupt = td / "truncated.ndjson"
    corrupt.write_text(partial)
    for engine, other in [("native", "derived"), ("metta", "native"), ("derived", "metta")]:
        result = run_cetta([*args, "--engine", engine, str(closed)])
        assert not result.returncode, result
        observed = json.loads(result.stdout)
        for key in ("root", "root_type_hash", "root_proof_hash", "axioms", "decl_count"):
            assert reference[key] == observed[key], (engine, key, reference, observed)
        assert observed["input_sha256"] == hashlib.sha256(closed.read_bytes()).hexdigest()
        assert observed["checker_backend"] == engine
        for path, policy in [(td / "return-Q.ndjson", "standard"), (bad, "open")]:
            result = run_cetta([*args, "--engine", engine, "--profile", policy, str(path)])
            assert result.returncode == 1 and json.loads(result.stdout)["verdict"] == "rejected", result
        # Spending one unit per input record reaches the declaration
        # with no work left for its proof, even with a warm type cache.
        budget = len(GOOD_CLOSED_NDJSON.splitlines())
        assert observed["work"] > budget
        # The input indices in the second document collide with the first
        # document on purpose. The checked names survive the new numbering.
        inputs = json.dumps(ADD_FRAG_NDJSON)
        queries.write_text(f"""
!(import! &self lib_lean)
!(let $env (lean:environment "{axioms}" {engine}-open)
   (let $limited (lean:budget $env {budget})
     (let $attempt (lean:load-file $env "{closed}")
       (let $reset (lean:budget $env 1000000)
         (let $bad (lean:load-file $env "{invalid}")
           (let $missing (lean:theorem $env "idProp")
             (let $next (lean:add $env "{closed}" {engine})
               (let $then (lean:check-ndjson $env {inputs})
                 (let $saved (lean:theorem $env "th")
                   (Prefix $attempt $bad $missing $next $then (lean:backend $env)
                           (lean:name $saved) (lean:axioms $saved) (lean:axioms $env "th")
                           (lean:axioms $env "idProp2") (lean:stats $env)))))))))))
!(let $env (lean:theory {engine}-sealed)
   (let $first (lean:load-file $env "{corrupt}")
     (let $wrong (lean:add $env "{fragment}" {other})
       (let $added (lean:add $env "{fragment}")
         (let $d (lean:theorem $env "idProp2")
           (Interrupted $first $wrong $added (lean:name $d)
                        (lean:same-declaration $d (lean:theorem $env "idProp2"))
                        (lean:name (lean:theorem $env "idProp"))))))))
!(lean:check-file "{axioms}" {engine}-sealed)
!(lean:check-file "{closed}" {engine})
""")
        for dialect in ("petta", "he"):
            result = run_cetta(["--lang", dialect, str(queries)])
            out = result.stdout
            assert not result.returncode and not result.stderr, result
            for text in ('(Prefix (Resource "idProp" "work") (Refused "Bad"',
                         '(Refused "idProp" "declaration not found in theory")',
                         f'(Added (Declarations 1) (Backend "{engine}") (Verdicts ((Accepted "idProp"))))',
                         '(Checked (Root "idProp2")', f'"{engine}" "th" ("P" "hP") ("P" "hP") ()',
                         '(LeanStats (Declarations 5)', '(Interrupted (Refused ',
                         'requested backend differs from environment handle backend',
                         '(Verdicts ((Accepted "idProp2")))', '(Refused "P" "axiom policy or statement")',
                         f'(Checked (Root "idProp") (Statement "{reference["root_type_hash"]}")'):
                assert text in out, (dialect, engine, text, out)
        # No process-wide configured pair may change a requested
        # nonmatching engine or give a forged handle any authority.
        pair = f"kernel.lean=checked:{engine}+{other}"
        program = f"""!(import! &self lib_lean)
!(lean:check-file "{closed}" {other})
!(lean:check-file "{closed}" standard)
!(lean:name (Theorem idProp))
"""
        r = run_cetta(["--lang", "petta", "--check", pair, "-e", program],
                      {"CETTA_CHECK_REPORT": str(report)})
        assert r.returncode == 0 and "engine conflicts" in r.stdout and f'(Backend "{engine}")' in r.stdout, r
        assert "expected a live sealed Lean theorem handle" in r.stdout and "kernel.lean" in report.read_text()
    print("PASS named Lean engines, paired observations and incremental sealed histories")


def main():
    check_ldd()
    with tempfile.TemporaryDirectory(prefix="cetta-lean-host-") as td:
        td = Path(td)
        f_closed = td / "closed.ndjson"
        f_ax = td / "ax.ndjson"
        f_bad = td / "bad.ndjson"
        f_frag = td / "frag.ndjson"
        f_closed.write_text(GOOD_CLOSED_NDJSON)
        f_ax.write_text(GOOD_PROP_NDJSON)
        f_bad.write_text(BAD_PROOF_NDJSON)
        f_frag.write_text(ADD_FRAG_NDJSON)

        # 1. --lang lean and alias --lang lean4, including checked mode.
        r_fast = run_cetta(["--lang", "lean", "--explain", str(f_closed)], {"CETTA_LEAN_RULES": ""})
        assert r_fast.returncode == 0, f"fast failed: {r_fast.stdout} {r_fast.stderr}"
        j_fast = json.loads(r_fast.stdout.strip().splitlines()[0])
        assert j_fast["verdict"] == "accepted"
        assert j_fast["root"] == "idProp"
        assert j_fast["checker_backend"] == FAST_BACKEND
        assert j_fast["axioms"] == []
        assert j_fast["root_type_hash"] and j_fast["root_proof_hash"]

        if FAST_BACKEND == "tcalc-rules-compiled-c11":
            command = ["--lang", "lean", "--explain", str(f_closed)]
            embedded = run_cetta(command, {"CETTA_LEAN_RULES": ""})
            assert embedded.returncode == 0, embedded.stderr
            assert json.loads(embedded.stdout)["root_proof_hash"] == j_fast["root_proof_hash"]
            wrong = run_cetta(command, {"CETTA_LEAN_RULES": str(f_bad)})
            assert wrong.returncode == 3 and json.loads(wrong.stdout)["verdict"] == "fault", wrong.stdout

        r_alias = run_cetta(["--lang", "lean4", "--verified-tcalc", "--explain", str(f_closed)])
        assert r_alias.returncode == 0, f"checked alias failed: {r_alias.stdout} {r_alias.stderr}"
        j_alias = json.loads(r_alias.stdout)
        assert j_alias["verdict"] == "accepted"
        assert j_alias["checker_backend"] == "tcalc-rules-checked-x86"
        assert j_alias["root_type_hash"] == j_fast["root_type_hash"]
        assert j_alias["root_proof_hash"] == j_fast["root_proof_hash"]

        # 2. checked/differential & c11 profiles
        r_chk = run_cetta(["--lang", "lean", "--profile", "checked", "--explain", str(f_closed)])
        assert r_chk.returncode == 0, f"checked failed: {r_chk.stdout} {r_chk.stderr}"
        assert json.loads(r_chk.stdout.strip().splitlines()[0])["checker_backend"] == "tcalc-rules-checked-x86"

        for conclusion, code, verdict in [("P", 0, "accepted"), ("Q", 1, "rejected")]:
            nested = td / f"return-{conclusion}.ndjson"
            nested.write_text(nested_identity(conclusion))
            for profile in ([], ["--profile", "c11"], ["--profile", "checked"], ["--profile", "vericore"]):
                result = run_cetta(["--lang", "lean", *profile, "--explain", str(nested)])
                assert result.returncode == code, (conclusion, profile, result.stdout, result.stderr)
                assert json.loads(result.stdout)["verdict"] == verdict, result.stdout

        # 3. Unknown --root MUST fault with exit code 3
        r_miss = run_cetta(["--lang", "lean", "--explain", "--root", "Does.Not.Exist", str(f_closed)])
        assert r_miss.returncode == 3, f"expected rc=3 for missing root, got {r_miss.returncode}: {r_miss.stdout}"
        assert json.loads(r_miss.stdout.strip().splitlines()[0])["verdict"] == "fault"

        # 4. Corrupted proof twin MUST be rejected (exit 1) on BOTH fast and vericore
        for extra in (["--profile", "open"], ["--profile", "vericore-open"]):
            r_bad = run_cetta(["--lang", "lean", *extra, "--explain", str(f_bad)])
            assert r_bad.returncode == 1, f"expected rc=1 for bad proof ({extra}), got {r_bad.returncode}"
            assert json.loads(r_bad.stdout.strip().splitlines()[0])["verdict"] == "rejected"

        # 5. Axiom policy enforcement: standard & sealed refuse user axiom P, open accepts P
        r_std = run_cetta(["--lang", "lean", "--profile", "standard", str(f_ax)])
        assert r_std.returncode == 1, f"standard should reject user axiom P: rc={r_std.returncode}"
        r_open = run_cetta(["--lang", "lean", "--profile", "open", "--explain", str(f_ax)])
        assert r_open.returncode == 0, f"open should accept user axiom P: {r_open.stderr}"
        j_open = json.loads(r_open.stdout.strip().splitlines()[0])
        assert set(j_open["axioms"]) == {"P", "hP"}

        # 6. lib_lean MeTTa module (both fast/native and vericore, sealed handles, incremental add, refusals)
        metta_src = f"""
!(import! &self lib_lean)
!(lean:check-file "{f_closed}" fast)
!(lean:check-file "{f_closed}" vericore)
!(lean:check-file "{f_bad}" open)
!(lean:check-file "{f_bad}" vericore-open)
!(let $env (lean:environment "{f_closed}" fast)
   (lean:add $env "{f_frag}" fast))
!(let $env (lean:environment "{f_closed}" vericore)
   (let $add (lean:add $env "{f_frag}" vericore)
     (let $bad_backend (lean:add $env "{f_frag}" native)
       (let $t1 (lean:theorem $env "idProp")
         (let $t2 (lean:theorem $env "idProp2")
           (let $axs (lean:axioms $env "idProp2")
             (let $other (lean:environment "{f_closed}" native)
               (let $to (lean:theorem $other "idProp")
                 (Results
                   $add
                   $bad_backend
                   (lean:name $t1)
                   (lean:kind $t1)
                   (lean:same-declaration $t1 $t1)
                   (lean:same-declaration $t1 $t2)
                   (lean:same-declaration $t1 $to)
                   (lean:name "forged")
                   $axs
                   (lean:backend $env))))))))))
"""
        f_metta = td / "test_lib_lean.metta"
        f_metta.write_text(metta_src)
        r_m = run_cetta(["--lang", "petta", str(f_metta)])
        assert r_m.returncode == 0, f"lib_lean petta failed: {r_m.stdout}\n{r_m.stderr}"
        out = r_m.stdout
        assert '(Checked (Root "idProp")' in out and f'"{FAST_BACKEND}"' in out, out
        assert '"tcalc-rules-vericore-x86"' in out, out
        assert '(Refused "badThm"' in out, out
        assert '(Added (Declarations 1) (Backend "tcalc-rules-vericore-x86") (Verdicts ((Accepted "idProp2"))))' in out, out
        assert f'(Added (Declarations 1) (Backend "{FAST_BACKEND}") (Verdicts ((Accepted "idProp2"))))' in out, out
        assert 'requested backend differs from environment handle backend' in out, out
        assert 'handles belong to different Lean theories' in out, out
        assert 'expected a live sealed Lean theorem handle' in out, out

        # An incomplete check leaves work and can already have written env_name.
        # A new declaration must never consume the earlier declaration's verdict.
        f_invalid = td / "invalid_declaration.ndjson"
        f_invalid.write_text("\n".join([
            META_LINE,
            '{"in":1,"str":{"pre":0,"str":"Bad"}}',
            '{"ie":0,"sort":0}',
            '{"thm":{"name":1,"all":[1],"levelParams":[],"type":0,"value":0}}',
        ]) + "\n")
        interrupted = j_fast["tcalc_steps"] - 1
        assert interrupted > 0
        f_metta.write_text(f"""
!(import! &self lib_lean)
!(let $env (lean:theory fast)
   (let $b1 (lean:budget $env {interrupted})
     (let $first (lean:load-file $env "{f_closed}")
       (let $b2 (lean:budget $env 100000)
         (let $second (lean:load-file $env "{f_invalid}")
           (Aborted $first $second (lean:theorem $env "idProp")))))))
!(let $env (lean:theory fast)
   (let $first (lean:load-file $env "{f_invalid}")
     (Retried $first (lean:load-file $env "{f_closed}"))))
""")
        r_session = run_cetta(["--lang", "petta", str(f_metta)])
        assert r_session.returncode == 0, f"{r_session.stdout}\n{r_session.stderr}"
        out = r_session.stdout
        assert '(Aborted (Declined "idProp"' in out, out
        if COMPILED:
            assert '(Refused "Bad"' in out, out
        else:
            assert 'theory has an unfinished declaration' in out, out
        assert '(Refused "idProp" "declaration not found in theory")' in out, out
        assert '(Checked (Root "Bad")' not in out, out
        assert '(Retried (Refused "Bad"' in out and '(Checked (Root "idProp")' in out, out

        if COMPILED:
            f_metta.write_text(f"""
!(import! &self lib_lean)
!(let $env (lean:environment "{f_ax}" fast-open)
   (let $limit (lean:budget $env {interrupted})
     (let $attempt (lean:load-file $env "{f_closed}")
       (let $reset (lean:budget $env 100000)
         (let $invalid (lean:load-file $env "{f_invalid}")
           (let $before (lean:theorem $env "idProp")
             (let $retry (lean:load-file $env "{f_closed}")
               (Recovered (Prefix $attempt $invalid (lean:name (lean:theorem $env "th")) $before)
                          $retry (lean:name (lean:theorem $env "idProp"))))))))))
""")
            r_prefix = run_cetta(["--lang", "petta", str(f_metta)])
            out = r_prefix.stdout
            assert r_prefix.returncode == 0, f"{out}\n{r_prefix.stderr}"
            assert '(Prefix (Declined "idProp"' in out and '(Refused "Bad"' in out, out
            assert '"th" (Refused "idProp" "declaration not found in theory")' in out, out

            assert '(Checked (Root "idProp")' in out and '"idProp")' in out, out

        # 7. Also verify lib_lean works in --lang he
        r_he = run_cetta(["--lang", "he", "-e",
                          f'!(import! &self lib_lean) !(lean:check-file "{f_closed}" vericore)'])
        assert r_he.returncode == 0, f"lib_lean he failed: {r_he.stdout}\n{r_he.stderr}"
        assert '(Checked (Root "idProp")' in r_he.stdout and '"tcalc-rules-vericore-x86"' in r_he.stdout, r_he.stdout

        if ENGINES:
            check_sessions(td, f_closed, f_ax, f_bad, f_frag, f_invalid, j_fast)

    print(f"PASS: CeTTa --lang lean ({FAST_BACKEND}, checked, policies, twins) and lib_lean sealed handles")


if __name__ == "__main__":
    main()
