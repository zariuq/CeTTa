#!/usr/bin/env python3
"""Run SWI-Prolog's own test driver, unmodified, on both engines and compare which tests pass.

The driver (tests/test.pl of a trusted swipl-devel checkout) runs the scripts of its directories one after
the other in a single process, so that a script can meet what the ones before it have left. The result of a
test is the number of its passes, because an instance of forall/2 has no name of its own. A test may pass on
SWI-Prolog only if it is listed below with the reason, and then it has to be the only one of that kind: a
listed test that passes on both engines is reported, too.

Some of the tests for tabling come from XSB and load modules of that system. The directory xsb_modules has
the few predicates of those that the tests call.
"""
import argparse
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULT = re.compile(r"^% \[\d+(?:-\d+)?/\d+\] (\S+?) \.*\s*(passed|\*\*FAILED|failed|blocked|skipped)", re.M)
SCRIPT = re.compile(r"Script (\S+) failed")

ONLY_SWI = {
    "gc_leak:early_reset": "It counts the bytes of a kind of choice that is not there.",
    "d_break:call": "It sets a break at an instruction of the virtual machine.",
    "d_break:t_break": "It sets a break at an instruction of the virtual machine.",
    "thread_exit:clean_exit": "It loads library(http/thread_httpd), which is a package.",
    "saved_state:true": "It writes a program that contains the runtime itself.",
    "saved_state:argv": "It writes a program that contains the runtime itself.",
    "xsb_attv_tests:fd1": "The constraints of an answer replace those of the question, as the manual says. The test"
                          " has their intersection, which SWI-Prolog gives only for tables that need each other.",
    "xsb_test_nonmt:test_lazy": "A table changes a relation that it reads. It is computed again at the next question"
                                " and is no error.",
    "xsb_test_tables:pps": "A clause prints when it is tried. Both engines stop at a certain proof of a question"
                           " without variables, and here the proof comes before that clause.",
    "xsb_test_tables:test_3vwfs_1": "The best of several candidates is chosen, and some of them are undefined. A"
                                    " candidate is the best only if no better one holds.",
    "xsb_test_tables:test_negcycle": "It expects errors for questions with cyclic terms and for the negation of large"
                                     " ones. Both are answered.",
}
SCRIPTS = {
    "attvar/sendmoney.pl": "It uses the old library(clp/bounds).",
    "core/test_gc.pl": "Its test early_reset is listed.",
    "debug/test_d_break.pl": "Its tests are listed.",
    "eclipse/test_eclipse.pl": "It uses the modules for programs of ECLiPSe.",
    "thread/queue_resource.pl": "A message is too large for the memory limit of a thread. Here one of that size still"
                                " fits, and one of the double size does not.",
    "xsb/attv_tests/xsb_test_attv.pl": "Its test fd1 is listed.",
    "xsb/table_tests/xsb_test_tables.pl": "Three of its tests are listed.",
}


def driver(command, tests, folder, seconds, only):
    start = Path(folder, "start.pl")
    start.write_text(":- multifile user:file_search_path/2.\n"
                     f"user:file_search_path(library, {str(HERE / 'xsb_modules')!r}).\n"
                     f":- consult({str(tests / 'test.pl')!r}).\n")
    chosen = ["--", "--no-core", "--subdirs", *only] if only else []
    run = subprocess.run([*command, str(start), *chosen], cwd=folder, stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds)
    out = run.stdout.decode("utf8", "replace")
    passed = Counter(name for name, result in RESULT.findall(out) if result == "passed")
    return passed, {path.rsplit("/tests/", 1)[-1] for path in SCRIPT.findall(out)}, out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("tests", type=Path, help="the tests directory of swipl-devel")
    parser.add_argument("--swipl", default="swipl")
    parser.add_argument("--only", action="append", default=[], help="a directory of tests, e.g. xsb/table_tests")
    parser.add_argument("--seconds", type=float, default=1800)
    parser.add_argument("--save", type=Path, help="write both outputs into this directory")
    args = parser.parse_args()
    tests = args.tests.resolve(strict=True)
    commands = {"swi": [shutil.which(args.swipl) or args.swipl, "-f", "none"],
                "here": [str(args.cetta.resolve(strict=True)), "--lang", "prolog", "--profile", "swi"]}
    results = {}
    for engine, command in commands.items():
        with tempfile.TemporaryDirectory() as folder:
            results[engine] = driver(command, tests, folder, args.seconds, args.only)
        if args.save:
            Path(args.save, f"driver_{engine}.txt").write_text(results[engine][2])
    (theirs, their_scripts, _), (ours, our_scripts, _) = results["swi"], results["here"]
    failures = 0
    for name in sorted(theirs):
        if ours[name] < theirs[name] and name not in ONLY_SWI:
            failures += 1
            print(f"FAIL {name}: {theirs[name]} passes on SWI-Prolog, {ours[name]} here")
    for name in ONLY_SWI:
        if theirs[name] and ours[name] >= theirs[name]:
            failures += 1
            print(f"FAIL {name} passes on both engines. Take it from the list.")
    for script in sorted(our_scripts - their_scripts):
        reason = SCRIPTS.get(script)
        failures += reason is None
        print(f"{'FAIL' if reason is None else 'left out'} {script}{f': {reason}' if reason else ''}")
    more = sum((ours - theirs).values())
    print(f"{sum(theirs.values())} passes on SWI-Prolog, {sum(ours.values())} here, {more} of them only here;"
          f" {failures} without a reason")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
