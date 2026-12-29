#!/usr/bin/env python3
"""Compare original SWI test modules, including their setup and term expansions.

Run with a CeTTa executable and the tests directory of a trusted swipl-devel
checkout. Each suite executes once per engine in a separate working directory.
The inventory was checked at a353aa21840157eb8366e212f9488fb084e7f5dd.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from case_workers import add_jobs, ordered_cases


CASES = {
    "attvar/test_attvar": 8,
    "attvar/test_call_residue_vars": 18,
    "attvar/test_dif": 24,
    "core/test_acyclic": 52,
    "core/test_answer": 14,
    "core/test_bags": 4,
    "core/test_bips": 49,
    "core/test_body_index": 9,
    "core/test_call": 56,
    "core/test_code_type": 1,
    "core/test_continuation": 52,
    "core/test_copy_term": 11,
    "core/test_coroutining": 12,
    "core/test_dcg": 42,
    "core/test_det_decl": 22,
    "core/test_dict": 88,
    "core/test_exception": 6,
    "core/test_factorize": 9,
    "core/test_format": 19,
    "core/test_gc": 15,
    "core/test_list": 1,
    "core/test_meta_predicate": 10,
    "core/test_misc": 3,
    "core/test_occurs_check": 9,
    "core/test_op": 11,
    "core/test_prolog_flag": 15,
    "core/test_prolog_listen": 6,
    "core/test_qcall": 15,
    "core/test_qq": 2,
    "core/test_read": 28,
    "core/test_read_attvar": 9,
    "core/test_skip_list": 9,
    "core/test_sort": 36,
    "core/test_string": 27,
    "core/test_subsumes": 19,
    "core/test_syntax": 38,
    "core/test_term": 55,
    "core/test_undo": 5,
    "core/test_unify": 12,
    "core/test_varprops": 8,
    "core/test_write": 85,
    "db/test_abolish": 1,
    "db/test_db": 20,
    "db/test_dbref": 7,
    "db/test_module": 7,
    "engines/test_engines": 15,
    "library/test_csv": 8,
    "library/test_settings": 5,
    "library/test_source_info": 10,
    "library/test_thread_pool": 4,
    "tabling/test_answer_subsumption": 2,
    "tabling/test_incr_answer_subsumption": 9,
    "tabling/test_monotonic": 10,
    "tabling/test_monotonic_lazy": 18,
    "tabling/test_reeval": 8,
    "tabling/test_tabled_shortest_path": 1,
    "tabling/test_tabling": 35,
    "tabling/test_transact_incr": 6,
    "tabling/test_transact_mono": 7,
    "tabling/test_transact_mono_lazy": 13,
    "tabling/test_trie": 23,
    "tabling/test_trie_attvars": 24,
    "tabling/test_wfs": 8,
    "thread/test_rwlocks": 5,
    "transaction/test_transaction_tabling": 3,
    "transaction/test_transactions": 23,
}
# The following modules provide an explicit self-checking goal instead
# of a numbered plunit run. Report these goals separately from the cases.
GOALS = {
    "tabling/test_abolish_active_table": "true",
    "tabling/test_reeval_exceptions": "true",
    "transaction/test_transaction_constraints": "current_prolog_flag(threads,true)",
}
ROW = re.compile(r"^% \[(\d+)(?:-(\d+))?/(\d+)\] (.*?) \.+ passed\b", re.M)
DONE = "completed_original_suite"


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def numbered(rows):
    """The denominator counts declarations. Each forall instance is a case."""
    i = child = 0
    for parent, sub, total, _ in rows:
        if int(total) != int(rows[0][2]):
            return False
        if int(parent) == i + 1:
            i += 1
            child = 0
        elif int(parent) != i or not child or not sub:
            return False
        if sub:
            child += 1
            if int(sub) != child:
                return False
    return not rows or i == int(rows[0][2])


def check_numbering():
    def valid(*labels):
        return numbered(ROW.findall("".join(f"% [{n}] test:case ... passed\n" for n in labels)))

    if not valid("1/3", "2-1/3", "2-2/3", "3/3") or any((
        valid("1/2"), valid("1/2", "2/3"), valid("1/1", "1/1"),
        valid("1-2/1"), valid("1-1/1", "1-3/1"), valid("1/1", "1-1/1"),
        valid("1-1/1", "1/1"), valid("1-1/1", "1-1/1"),
    )):
        raise ValueError("Check plunit case and instance numbering")


def run(command, seconds, expected):
    with tempfile.TemporaryDirectory() as work:
        try:
            p = subprocess.run(command, cwd=work, stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds)
        except subprocess.TimeoutExpired:
            return {"error": "timeout", "passed": []}
    out = p.stdout.decode("utf8", "replace")
    rows = ROW.findall(out)
    names = [name for _, _, _, name in rows]
    count = len(rows)
    error = None
    if p.returncode:
        error = f"exit {p.returncode}"
    elif out.splitlines().count(DONE) != 1:
        error = "no unique completion marker"
    elif "ERROR:" in out or "**FAILED" in out:
        error = "diagnostic during loading or execution"
    elif expected is not None and count != expected:
        error = f"expected {expected} cases, found {count}"
    elif expected is None and not count:
        error = "no numbered results"
    elif not numbered(rows) or len(re.findall(r"^% \[\d+[-/]", out, re.M)) != count:
        error = "incomplete or misnumbered results"
    if error:
        return {"error": error, "passed": names, "output": out}
    return {"passed": names, "numbers": [i + ("-" + k if k else "") for i, k, _, _ in rows]}


def compare(name, args):
    source = args.tests / (name + ".pl")
    module = source.stem
    prefix = GOALS.get(name, "true")
    query = f"{prefix},{module}:{module},writeln({DONE}),halt"
    expected = 0 if name in GOALS else CASES.get(name)
    answer = {"source": digest(source)}
    for engine, command in (
        ("swi", [args.swipl, "-q", "-f", "none", "-g", query]),
        ("native", [args.cetta, "--lang", "prolog", "--profile", "swi", "--query", query + "."]),
    ):
        answer[engine] = run([*command, source], args.seconds, expected)
    return name, answer


def main():
    check_numbering()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("tests", type=Path)
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--suite", action="append", help="select e.g. core/test_qcall (repeatable)")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--json", type=Path)
    add_jobs(parser)
    args = parser.parse_args()
    args.cetta = args.cetta.resolve(strict=True)
    args.swipl = Path(shutil.which(args.swipl) or args.swipl).resolve(strict=True)
    args.tests = args.tests.resolve(strict=True)
    names = args.suite or [*CASES, *GOALS]
    if len(set(names)) != len(names):
        parser.error("select each suite once")
    for name in names:
        if not re.fullmatch(r"\w+/test_\w+", name) or not (args.tests / (name + ".pl")).is_file():
            parser.error(f"missing test module {name!r}")
    suites = {}
    data = {"native": digest(args.cetta), "swi": digest(args.swipl), "suites": suites}
    failures = cases = goals = 0
    for name, result in ordered_cases(lambda name: compare(name, args), names, args.jobs):
        suites[name] = result
        ref, native = result["swi"], result["native"]
        different = ref["passed"] != native["passed"] or ref.get("numbers") != native.get("numbers")
        if "error" in ref or "error" in native or different:
            failures += 1
            print("FAIL", name)
            for engine in ("swi", "native"):
                check = result[engine]
                if "error" in check:
                    print(engine, check["error"], check.get("output", "")[-2000:])
            if different:
                print("case inventory differs", ref["passed"], native["passed"])
        elif name in GOALS:
            goals += 1
            print("PASS", name, "self-check")
        else:
            cases += len(ref["passed"])
            print("PASS", name, len(ref["passed"]))
    if args.json:
        args.json.write_text(json.dumps(data, indent=2) + "\n")
    print(f"{len(suites)} original modules, {cases} matching cases, "
          f"{goals} self-checks passed on both engines, {failures} failed modules")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
