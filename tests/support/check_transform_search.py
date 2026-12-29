#!/usr/bin/env python3
"""Check Transform outputs and count searches separately from final decisions."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_transform_write_faults import parse, spelled

ROOT = Path(__file__).resolve().parents[2]
USES = re.compile(rb"\((transform|saturate|match-commit|transform-commit)\s")
TRACE = re.compile(rb" \(admission ([a-z]+)\).* \(search ([a-z-]+)\)$")


# These fixtures specify the stable policy for memoization, tables or
# list matching. The two profiles intentionally observe different answers.
STABLE_PETTA = {
    "search_machine_memo_interaction_reads",
    "transform_let_cold_memo_tabled",
    "transform_let_inner_and_branches",
    "transform_let_native_reads",
    "transform_let_transaction_keeps_cache",
    "transform_let_unseen_reads",
    "transform_memoized_premises",
}


def invoke(binary, path, lang, trace, **options):
    env = dict(os.environ, CETTA_TRANSFORM_TRACE="1" if trace else "0", **options)
    stable = path.stem in ("transform_imports", "transform_library_by_module") or (
        lang == "petta" and path.stem in STABLE_PETTA)
    flags = [] if stable else ["--profile", "extended"]
    if path.stem in ("transform_read_batch", "import_fails", "import_fails_order"):
        flags.append("--no-results")
    args = ["40"] if path.stem == "decoded_copy_question_writes" else []
    run = subprocess.run([binary, "--lang", lang, *flags, str(path), *args], cwd=path.parent,
                         env=env, capture_output=True, timeout=60)
    if path.parent.name == "import_fails" and path.stem in ("takes_first", "takes_first_step"):
        if run.returncode != 2 or b"evaluation_error zero_divisor" not in run.stderr:
            raise ValueError(f"{path.name} did not raise its deliberate import error")
    else:
        run.check_returncode()
    return run


def check(program, path, lang, reference, totals, carriers):
    run = invoke(program, path, lang, True)
    expected = path.with_suffix(".extended.expected")
    if not expected.exists():
        expected = path.with_suffix(".expected")
    if expected.exists():
        if run.stdout != expected.read_bytes():
            raise ValueError(f"{path.name} differs from {expected.name}")
    elif path.stem == "decoded_copy_question_writes":
        # Two rounds replace the previous state. Compare the whole remaining row.
        forms = parse(re.sub(r"(?m)^;.*$", "", path.read_text()))
        state, = (f[2][1] for f in forms if isinstance(f, list) and f[:2] == ["=", ["state-of", "$n"]])
        if run.stdout != b"true\ntrue\ndone\n(row 1)\n" + spelled(state).replace("$n", "20").encode() + b"\n":
            raise ValueError("the final state does not contain exactly the last replacement")
    elif path.parent.name == "import_fails" and path.stem in ("takes_first", "takes_first_step"):
        if run.stdout:
            raise ValueError(f"{path.name} leaked a result during the rejected load")
    elif path.stem == "mi_mover":
        if run.stdout != b"[()]\n":
            raise ValueError("could not load the HE move module")
    elif path.stem == "petta_by_transform":
        laws = re.findall(rb"^!\(law(?:-in-order)? (\S+)", path.read_bytes(), re.M)
        holds = re.findall(rb"^\(holds (\S+)\)$", run.stdout, re.M)
        if not laws or holds != laws or b"(FAILS " in run.stdout:
            raise ValueError(f"{path.name} failed to demonstrate each authored law")
    elif path.stem == "transform_library_module":
        if run.stdout != b"true\n":
            raise ValueError("the module failed to import its library")
    elif path.stem == "transform_swi_smoke":
        if run.stdout != b"true\ntrue\n(smoke ((done a)))\n(remaining ())\n":
            raise ValueError("unexpected guided take or remaining facts")
    else:
        raise ValueError(f"no expected result for {path.name}")
    if carriers:
        for carrier in ("terms", "host"):
            for mode in ("fast", "checked"):
                other = invoke(program, path, lang, True,
                               CETTA_TRANSFORM_TCALC_CARRIER=carrier,
                               CETTA_CHECK=f"transform.tcalc={mode}")
                if other.stdout != run.stdout:
                    raise ValueError(f"{path.name} disagrees with {carrier} in {mode}")
                if mode == "fast" and b"[transform] compare selection" in other.stderr:
                    raise ValueError(f"{path.name} invoked the comparison carrier in ordinary execution")
    if reference and run.stdout != invoke(reference, path, lang, False).stdout:
        raise ValueError(f"outputs differ on {path.name}")
    for line in run.stderr.splitlines():
        if not line.startswith(b"[transform] ") or b" (knowledge per-firing)" not in line:
            continue
        event = TRACE.search(line)
        if not event:
            raise ValueError(f"missing search route in {path.name}")
        outcome = line.split(maxsplit=2)[1]
        if outcome == b"fired,":
            outcome = b"collection"
        decision, search = (v.decode() for v in event.groups())
        if outcome in (b"collection", b"fired"):
            if decision not in ("host", "tcalc") or search not in ("tcalc", "ports", "visitor", "query"):
                raise ValueError(f"{path.name} omitted its selection or publication: {line!r}")
        totals[outcome.decode(), search, decision] += 1


def retry_after_collision(binary):
    # The first read and take choose the same occurrence. A later solution
    # either uses a different value or needs two copies of the same one.
    source = """!(import! &self (library lib_transform))
!(bind! &a (new-space))
!(add-atom &a (p 1))
!(add-atom &a (p 2))
!(collapse (transform &a (once (, (read (p $x)) (take (p $y)))) (pair $x $y)))
!(collapse (match &a (p $z) $z))
!(bind! &b (new-space))
!(add-atom &b (p 1))
!(add-atom &b (p 2))
!(add-atom &b (p 2))
!(collapse (transform &b (once (, (read (p $x)) (take (p $x)))) (pair $x $x)))
!(collapse (match &b (p $z) $z))
!(bind! &c (new-space))
!(add-atom &c (p 1))
!(add-atom &c (p 2))
!(collapse (transform &c (once (, (read (p 1.0)) (take (p $y)))) $y))
!(collapse (match &c (p $z) $z))
"""
    expected = {
        "petta": ["true", "true", "true", "((pair 1 2))", "(1)",
                  "true", "true", "true", "((pair 2 2))", "(1 2)",
                  "true", "true", "()", "(1 2)"],
        "he": ["[()]", "[()]", "[()]", "[()]", "[((pair 1 2))]", "[(1)]",
               "[()]", "[()]", "[()]", "[()]", "[((pair 2 2))]", "[(1 2)]",
               "[()]", "[()]", "[()]", "[(2)]", "[(1)]"],
    }
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "first_valid.metta"
        path.write_text(source)
        for lang, wanted in expected.items():
            for carrier in ("host", "terms"):
                for receipts in ("0", "1"):
                    for mode in ("fast", "checked"):
                        trial = invoke(binary, path, lang, True,
                                       CETTA_TRANSFORM_TCALC_CARRIER=carrier,
                                       CETTA_TRANSFORM_TCALC_RECEIPTS=receipts,
                                       CETTA_CHECK=f"transform.tcalc={mode}")
                        if trial.stdout.decode().splitlines() != wanted:
                            raise ValueError((lang, carrier, receipts, mode, trial.stdout))
    print("PASS: ordered retry across collisions, repeated values and numeric equality")


def space_in_call(binary):
    # HE-DTT can match a space by querying its members. The original
    # handle must survive. With jobs first, each job asks for its own
    # color. With the let first, the second job depends on the same red
    # answer, which the first insertion has invalidated.
    source = """!(import! &self (library lib_transform))
(= (color $s) (if (== () (collapse (get-atoms $s))) red blue))
!(bind! &jobs (new-space))
!(bind! &out (new-space))
!(add-atom &jobs (job a))
!(add-atom &jobs (job b))
!(collapse (transform &jobs (, (job $j) (let $c (color &out))) (done $j $c) &out))
!(collapse (get-atoms &out))
"""
    expected = b"[()]\n" * 5 + b"[(1 1)]\n[((done a red) (done b blue))]\n"
    shared = b"[()]\n" * 5 + b"[(1)]\n[((done a red))]\n"
    turns = ROOT / "tests/he/transform_let_selection.metta"
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "color.metta"
        path.write_text(source)
        first = Path(work) / "shared.metta"
        first.write_text(source.replace("(job $j) (let $c (color &out))",
                                        "(let $c (color &out)) (job $j)"))
        for file, output in ((path, expected), (first, shared),
                             (turns, turns.with_suffix(".expected").read_bytes())):
            for carrier in ("host", "terms"):
                for mode in ("fast", "checked"):
                    env = dict(os.environ, CETTA_TRANSFORM_TCALC_CARRIER=carrier,
                               CETTA_TRANSFORM_TRACE="1", CETTA_CHECK=f"transform.tcalc={mode}")
                    result = subprocess.run([binary, "--lang", "he", "--profile", "he-dtt", file],
                                            capture_output=True, check=True, env=env)
                    if result.stdout != output:
                        raise AssertionError((file.name, carrier, mode, result.stdout, result.stderr))
                    if mode == "fast" and b"[transform] compare selection" in result.stderr:
                        raise AssertionError(f"{file.name} matched its own selection again")
    print("PASS: HE-DTT preserves the captured space argument and ordered answers")


def captured_cells(binary):
    # A variable supplied by an earlier port is still external when its
    # only use in a service is inside a lambda. A parameter can shadow it.
    source = """!(import! &self (library lib_transform))
!(bind! &s (new-space))
!(bind! &out (new-space))
!(add-atom &s (n 5))
!(collapse (transform &s (, (n $x) (let $r ((|-> ($n) (pair $n $x)) 10))) (got $r)))
!(collapse (transform &s (, (n $x) (let $r ((|-> ($x) (pair $x $x)) 10))) (got $x $r)))
!(collapse (transform &s (, (n $x) (let $r (((|-> ($n) (|-> ($k) (triple $k $n $x))) 10) 7))) (got $r)))
!(collapse (transform &s (, (n $x) (let $_ ((|-> ($n) (add-atom &out (seen $n $x))) 10))) written))
!(collapse (get-atoms &out))
"""
    expected = ["true", "true", "((got (pair 10 5)))", "((got 5 (pair 10 10)))",
                "((got (triple 7 10 5)))", "(written)", "((seen 10 5))"]
    for reference in ("0", "1"):
        for check in ("fast", "checked"):
            env = dict(os.environ, CETTA_TRANSFORM_LET_REFERENCE=reference,
                       CETTA_CHECK=f"transform.tcalc={check}")
            run = subprocess.run([binary, "--lang", "petta", "-e", source], env=env,
                                 capture_output=True, text=True, check=True, timeout=20)
            if run.stdout.splitlines() != expected:
                raise ValueError((reference, check, run.stdout, run.stderr))
    print("PASS: captured service arguments, shadowing, nested closures and raw writes")


def bounded_conditions(binary):
    # The only matching pair is used twice by the same question. A
    # read can share that occurrence. Two takes cannot spend it twice.
    source = """!(import! &self (library lib_transform))
!(bind! &rows (new-space))
!(bind! &out (new-space))
!(add-atom &rows (pair k left left))
!(add-atom &rows (pair k z wrong))
!(add-atom &rows (tag r other))
!(collapse (transform &rows (absent (, (pair $key $x $x) (tag $key $y))) empty))
!(add-atom &rows (tag k right))
!(collapse (transform &rows (unique (, (pair $key $x $x) (tag $key $y))) ($key $x $y)))
!(collapse (transform &rows (unique (, (pair $key $x $x) (pair $key $x $x))) ($key $x)))
!(add-atom &rows (tag k right))
!(collapse (transform &rows (unique (, (pair $key $x $x) (tag $key $y))) ($key $x $y)))
!(collapse (transform &rows (absent (, (pair $key $x $x) (tag $key $y))) empty))
!(collapse (transform &rows (unique (take (, (pair $key $x $x) (tag $key $y)))) ($key $x $y) &out))
!(collapse (get-atoms &out))
!(add-atom &rows (tag q fixed))
!(add-atom &rows (open $u fixed))
!(collapse (transform &rows (unique (, (open $key fixed) (tag $key fixed))) $key))
!(collapse (transform &rows (unique (, (tag $g fixed) (tag $g fixed))) $g))
!(collapse (transform &rows (unique (take (, (tag $g fixed) (tag $g fixed)))) $g &out))
!(collapse (get-atoms &out))
"""
    petta = """true
true
true
true
(empty)
true
((k left right))
((k left))
true
()
()
()
()
true
true
(q)
(q)
()
()
"""
    he = ("[()]\n" * 6 + "[(empty)]\n[()]\n[((k left right))]\n[((k left))]\n"
          + "[()]\n" * 7 + "[(q)]\n[(q)]\n[()]\n[()]\n")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "unique.metta"
        path.write_text(source)
        for lang, expected in (("petta", petta), ("he", he)):
            for mode in ("fast", "checked"):
                for reference in ("0", "1"):
                    env = dict(os.environ, CETTA_NATIVE_QUERY_REFERENCE=reference,
                               CETTA_CHECK=f"transform.tcalc={mode}")
                    result = subprocess.run([binary, "--lang", lang, path], env=env,
                                            cwd=ROOT, capture_output=True, check=True)
                    if result.stdout != expected.encode():
                        raise AssertionError((lang, mode, reference, result.stdout, result.stderr))
    print("PASS: bounded joint queries preserve repeated variables, open rows and take multiplicity")


def completed_tail(binary):
    """First selection cannot suppress a later effect, exception or open call."""
    setup = """!(import! &self (library lib_transform))
!(bind! &src (new-space))
!(bind! &events (new-space))
!(add-atom &src (job 4))
!(add-atom &src (job 9))
"""
    read = "!(collapse (transform &src (once (, (read (job $x)) (let $y (+ $x 1)))) (got $y)))\n"
    show = "!(collapse (get-atoms &events))\n!(collapse (get-atoms &src))\n"
    emit = "(= (emit $x) (let $_ (add-atom &events (t $x)) $x))\n"
    # Expected number of early selections. A numeric first row
    # alone is no evidence about the calls on the rest of the posting.
    trials = [
        (setup + read, b"((got 5))", 1, 0),
        (setup + read.replace("(+ $x 1)", "(* $x $x)"), b"((got 16))", 1, 0),
        (setup + read.replace("(+ $x 1)", "(- $x 8)"), b"((got -4))", 1, 0),
        (setup + read.replace("(let $y (+ $x 1))", "(let true (> $x 5))")
                     .replace("(got $y)", "(got $x)"), b"((got 9))", 1, 0),
        (setup + read + "!(add-atom &src (job 11))\n" + read, b"((got 5))", 2, 0),
        (setup + read + "!(add-atom &src (job 2147483648))\n" + read, b"((got 5))", 1, 0),
        (setup + read + "!(add-atom &src (job bad))\n" + read, b"type_error", 1, 2),
        (setup + read + "!(add-atom &src ($op bad))\n" + read, b"type_error", 1, 2),
        (setup + read + "!(add-atom &src (job $n))\n" + read, b"instantiation_error", 1, 2),
        (setup + read + "!(add-atom &src (job 0))\n" +
            read.replace("(+ $x 1)", "(/ 4 $x)"), b"zero_divisor", 1, 2),
        (setup + emit + read.replace("(+ $x 1)", "(emit $x)"), b"((t 4) (t 9))", 0, 0),
    ]
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "tail.metta"
        for i, (text, wanted, uses, code) in enumerate(trials):
            source.write_text(text + show)
            for dense in ("off", "eager"):
                replies = []
                for ref in ("0", "1"):
                    env = dict(os.environ, CETTA_TRANSFORM_TRACE="1",
                               CETTA_TRANSFORM_LET_REFERENCE=ref, CETTA_SPACE_DENSE=dense,
                               CETTA_CHECK="transform.tcalc=fast")
                    proc = subprocess.run([binary, "--lang", "petta", source], capture_output=True, env=env)
                    errors = [s for s in proc.stderr.splitlines() if not s.startswith(b"[transform]")]
                    replies.append((proc.returncode, proc.stdout, errors))
                    early = proc.stderr.count(b"(fast-path total-tail)")
                    if (proc.returncode != code or wanted not in proc.stdout + b"\n".join(errors) or
                            early != (uses if ref == "0" else 0)):
                        raise ValueError((i, dense, ref, early, replies[-1]))
                if replies[0] != replies[1]:
                    raise ValueError((i, dense, replies))
    print(f"PASS: {len(trials)} first-answer, late fault, domain change and effect controls on two storage layouts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--carriers", action="store_true")
    args = parser.parse_args()
    retry_after_collision(args.binary.resolve())
    space_in_call(args.binary.resolve())
    captured_cells(args.binary.resolve())
    completed_tail(args.binary.resolve())
    bounded_conditions(args.binary.resolve())
    totals = Counter()
    programs = 0
    for lang in ("petta", "he"):
        for path in sorted((ROOT / "tests" / lang).rglob("*.metta")):
            if USES.search(path.read_bytes()):
                check(args.binary.resolve(), path, lang,
                      args.reference.resolve() if args.reference else None, totals, args.carriers)
                programs += 1
    if not any(n for (event, route, _), n in totals.items()
               if event == "fired" and route in ("ports", "tcalc")):
        sys.exit("no successful ordered searches traced")
    if not any(n for (event, _, _), n in totals.items() if event == "collection"):
        sys.exit("no successful read collections traced")
    # A collection is one operation. It can return zero or many answers.
    print(f"{programs} programs, {sum(totals.values())} operations")
    for (outcome, search, decision), count in sorted(totals.items()):
        print(f"{outcome:12} search={search:10} decision={decision:8} {count:6}")


if __name__ == "__main__":
    main()
