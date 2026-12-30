#!/usr/bin/env python3
"""Compare original SWI test modules, including their setup and term expansions.

Run with a CeTTa executable and the tests directory of a trusted swipl-devel
checkout. Each suite executes once per engine in a separate working directory.
The inventory was checked at a353aa21840157eb8366e212f9488fb084e7f5dd.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from case_workers import add_jobs, ordered_cases


CASES = {
    "GC/test_agc_copyterm": 1,
    "GC/test_ch_shift": 2,
    "GC/test_cleanup_shift": 12,
    "GC/test_gc_alt_clause": 1,
    "attvar/test_attvar": 8,
    "attvar/test_call_residue_vars": 18,
    "attvar/test_dif": 24,
    "compile/test_autoload": 1,
    "core/test_acyclic": 52,
    "core/test_answer": 14,
    "core/test_bags": 4,
    "core/test_bips": 49,
    "core/test_body_index": 9,
    "core/test_call": 54,
    "core/test_code_type": 1,
    "core/test_continuation": 52,
    "core/test_copy_term": 11,
    "core/test_coroutining": 12,
    "core/test_dcg": 42,
    "core/test_debug": 2,
    "core/test_det_decl": 22,
    "core/test_dict": 88,
    "core/test_env": 1,
    "core/test_exception": 6,
    "core/test_expand": 8,
    "core/test_factorize": 9,
    "core/test_fastrw": 3,
    "core/test_format": 19,
    "core/test_gc": 15,
    "core/test_inflimit": 2,
    "core/test_io": 11,
    "core/test_lco": 1,
    "core/test_limit": 8,
    "core/test_list": 1,
    "core/test_locale": 98,
    "core/test_meta_predicate": 10,
    "core/test_misc": 3,
    "core/test_moved_ubody": 12,
    "core/test_occurs_check": 9,
    "core/test_op": 11,
    "core/test_prolog_flag": 15,
    "core/test_prolog_listen": 6,
    "core/test_qcall": 15,
    "core/test_qq": 2,
    "core/test_random": 15,
    "core/test_read": 28,
    "core/test_read_attvar": 9,
    "core/test_resource_error": 7,
    "core/test_scan_options": 12,
    "core/test_signals": 1,
    "core/test_skip_list": 9,
    "core/test_sort": 36,
    "core/test_string": 27,
    "core/test_subsumes": 19,
    "core/test_syntax": 38,
    "core/test_term": 55,
    "core/test_text": 93,
    "core/test_time": 1,
    "core/test_undo": 5,
    "core/test_unicode": 9,
    "core/test_unify": 12,
    "core/test_varprops": 8,
    "core/test_write": 85,
    "db/test_abolish": 1,
    "db/test_cgc": 1,
    "db/test_db": 18,
    "db/test_dbref": 7,
    "db/test_jit": 20,
    "db/test_module": 7,
    "debug/test_interrupt": 1,
    "engines/test_engines": 15,
    "files/test_file_names": 6,
    "files/test_files": 16,
    "files/test_glob": 33,
    "files/test_pipe": 4,
    "library/test_aggregate": 17,
    "library/test_ansi_term": 5,
    "library/test_apply": 12,
    "library/test_arithfunc": 8,
    "library/test_assoc": 16,
    "library/test_csv": 8,
    "library/test_date": 12,
    "library/test_dcg_high_order": 32,
    "library/test_error": 18,
    "library/test_evaluable_property": 7,
    "library/test_hash_table": 8,
    "library/test_intercept": 6,
    "library/test_lazy_lists": 2,
    "library/test_lists": 1,
    "library/test_main": 48,
    "library/test_option": 4,
    "library/test_ordsets": 8,
    "library/test_pio": 23,
    "library/test_prolog_clause": 7,
    "library/test_prolog_colour": 1,
    "library/test_rbtrees": 145,
    "library/test_record": 18,
    "library/test_settings": 5,
    "library/test_solution_sequences": 7,
    "library/test_source_info": 10,
    "library/test_strings": 56,
    "library/test_thread": 10,
    "library/test_thread_pool": 4,
    "library/test_tmp_module": 2,
    "library/test_ugraphs": 6,
    "library/test_unit": 3,
    "library/test_utf8": 94,
    "library/test_varnumbers": 1,
    "library/test_versions": 8,
    "library/test_when": 4,
    "library/test_yall": 42,
    "rational/test_ieee754": 45,
    "rational/test_rational": 15,
    "rational/test_real": 5,
    "tabling/test_answer_subsumption": 2,
    "tabling/test_incr_answer_subsumption": 9,
    "tabling/test_monotonic": 10,
    "tabling/test_monotonic_lazy": 18,
    "tabling/test_reeval": 8,
    "tabling/test_shared_units": 1,
    "tabling/test_tabled_shortest_path": 1,
    "tabling/test_tabling": 35,
    "tabling/test_transact_incr": 6,
    "tabling/test_transact_mono": 7,
    "tabling/test_transact_mono_lazy": 13,
    "tabling/test_trie": 23,
    "tabling/test_trie_attvars": 24,
    "tabling/test_wfs": 8,
    "thread/test_dynamic": 1,
    "thread/test_libthread": 5,
    "thread/test_rwlocks": 5,
    "thread/test_threads": 24,
    "thread_wait/test_functor_cache": 1,
    "thread_wait/test_thread_signals": 17,
    "thread_wait/test_thread_wait": 10,
    "transaction/test_transaction_deadlock": 1,
    "transaction/test_transaction_tabling": 3,
    "transaction/test_transactions": 23,
    "unprotected/test_reload": 21,
}
# The following modules provide an explicit self-checking goal instead
# of a numbered plunit run. Report these goals separately from the cases.
GOALS = {
    "GC/test_cgc_1": "current_prolog_flag(threads,true)",
    "GC/test_clause_gc": "true",
    "GC/test_gc_1": "true",
    "debug/test_gtrace": "true",
    "debug/test_strace": "true",
    "library/test_url": "true",
    "tabling/test_abolish_active_table": "true",
    "tabling/test_reeval_exceptions": "true",
    "tabling/test_shared1": "current_prolog_flag(threads,true)",
    "tabling/test_shared_reeval": "current_prolog_flag(threads,true)",
    "thread/test_agc_callback": "current_prolog_flag(threads,true)",
    "thread/test_agc_deadlock": "current_prolog_flag(threads,true)",
    "thread/test_clean_local": "current_prolog_flag(threads,true)",
    "thread/test_gc_thread_startup": "current_prolog_flag(threads,true),current_prolog_flag(gc_thread,true)",
    "thread/test_shared_dynamic": "current_prolog_flag(threads,true)",
    "thread/test_signal": "current_prolog_flag(threads,true)",
    "thread/test_thread_property": "current_prolog_flag(threads,true)",
    "transaction/test_transaction_constraints": "current_prolog_flag(threads,true)",
}
ROW = re.compile(r"^% \[(\d+)(?:-(\d+))?/(\d+)\] (.*?) \.+ passed\b", re.M)
# The snapshot extension has its own test file on the main-fixed
# branch. Its results are in addition to the upstream distribution.
FIXED_CASES = {"transaction/test_db_snapshot": 97}
# These units contain declarations that are inactive in the default
# occurs_check mode. Run just those units in an independent process.
OCCURS_ERRORS = {
    "core/test_bips": ("bips_occurs_check_error", 7),
    "core/test_occurs_check": ("occurs_check_error", 5),
}
# Two tests in a unit of each file check SWI-Prolog's largest arity of a
# predicate. Here only memory limits it, so the others are selected by name.
SELECTED = {
    "core/test_call": "call1,apply,callN:[error,if_then_else,disj,conj,qn8,an8,qe8,ae8],"
                      "cross_module_call,at2,snip,no_autoload,setup_call_cleanup,catch",
    "db/test_db": "assert:[right_cyclic_head,cyclic_head,cyclic_body,cut_cond],"
                  "retract,retractall,dynamic,protect,res_compiler",
}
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


def run(command, seconds, expected, env=None):
    with tempfile.TemporaryDirectory() as work:
        try:
            p = subprocess.run(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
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


def suite_runs(name):
    stem = name.rsplit("/", 1)[-1]
    # This file declares test_varnumners and exports test_varnumbers/0.
    module = "test_varnumners" if name == "library/test_varnumbers" else stem
    prefix = GOALS.get(name, "true")
    # Some self-checking goals print progress dots without a final
    # newline. Start the completion marker on a line of its own.
    expected = 0 if name in GOALS else CASES.get(name, FIXED_CASES.get(name))
    entry = f"run_tests([{SELECTED[name]}])" if name in SELECTED else stem
    yield "default", f"{prefix},{module}:{entry},nl,writeln({DONE}),halt", expected
    if name in OCCURS_ERRORS:
        unit, count = OCCURS_ERRORS[name]
        yield ("occurs_check=error",
               f"set_prolog_flag(occurs_check,error),{module}:run_tests({unit}),"
               f"nl,writeln({DONE}),halt", count)


def commands(args, source, query):
    yield "swi", [args.swipl, "-q", "-f", "none", "-g", query, source]
    yield "native", [args.cetta, "--lang", "prolog", "--profile", "swi",
                     "--query", query + ".", source]


def compare(name, args):
    root = args.fixed_tests if name in FIXED_CASES and args.fixed_tests else args.tests
    source = root / (name + ".pl")
    answer = {"source": digest(source)}
    # Six wakeup cases are conditional in this module. Require both
    # engines to execute the full set, including the timing checks.
    env = None
    if name == "thread_wait/test_thread_wait":
        env = dict(os.environ, SWIPL_TEST_FAIL_ON_UNLIKELY="y")
    for mode, query, expected in suite_runs(name):
        for engine, command in commands(args, source, query):
            check = run(command, args.seconds, expected, env)
            if mode == "default":
                answer[engine] = check
                continue
            result = answer[engine]
            if "error" in check:
                result["error"] = (result.get("error", "") + f" {mode} " + check["error"]).strip()
                result["output"] = result.get("output", "") + check.get("output", "")
            result["passed"].extend(check["passed"])
            result.setdefault("numbers", []).extend(f"{mode}/{n}" for n in check.get("numbers", []))
    return name, answer


def main():
    check_numbering()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("tests", type=Path)
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--fixed-tests", type=Path, help="additional main-fixed tests directory")
    parser.add_argument("--suite", action="append", help="select e.g. core/test_qcall (repeatable)")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--json", type=Path)
    add_jobs(parser)
    args = parser.parse_args()
    args.cetta = args.cetta.resolve(strict=True)
    args.swipl = Path(shutil.which(args.swipl) or args.swipl).resolve(strict=True)
    args.tests = args.tests.resolve(strict=True)
    if args.fixed_tests:
        args.fixed_tests = args.fixed_tests.resolve(strict=True)
    extra = [name for name in FIXED_CASES if args.fixed_tests or (args.tests / (name + ".pl")).is_file()]
    names = args.suite or [*CASES, *GOALS, *extra]
    if len(set(names)) != len(names):
        parser.error("select each suite once")
    for name in names:
        root = args.fixed_tests if name in FIXED_CASES and args.fixed_tests else args.tests
        if not re.fullmatch(r"\w+/test_\w+", name) or not (root / (name + ".pl")).is_file():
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
