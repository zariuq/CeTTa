"""Check the staged suite's gate lists, aggregate expansion, order and stops."""

from argparse import Namespace
import contextlib
import io
import json
import subprocess
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock
from unittest.mock import patch

import cetta_suite_readiness as runner


ROOT = Path(__file__).resolve().parents[1]

MAKEFILE = """\
SUITE_CORRECTNESS_GATES := test-a test-b test-inner test-agg test-ordered test-serial
SUITE_CORRECTNESS_GATES += test-cfg test-same test-dry test-kept check-z test-undeclared
SUITE_ASYMPTOTIC_GATES := test-grow
SUITE_EXAMPLES_GATES :=
SUITE_COMPREHENSIVE_GATES := test-fail
BUILD_CANON := core
ENABLE_GMP := 1
.PHONY: test-all test-asymptotic test-examples test-comprehensive
test-all: ; @echo the suite runs the stages
test-a: ; @echo a
test-b: test-inner ; @echo b
test-inner: ; @echo inner
test-agg: test-sub1 test-sub2
test-sub1: ; @echo sub1
test-sub2: ; @echo sub2
test-ordered: test-x .WAIT test-y
test-x: ; @echo x
test-y: ; @echo y
.NOTPARALLEL: test-serial
test-serial: test-p1 test-p2
test-p1: ; @echo p1
test-p2: ; @echo p2
test-cfg: ; @$(MAKE) -s ENABLE_GMP=0 test-a
test-same: ; @$(MAKE) -s test-a
test-dry: ; @$(MAKE) -s -n ENABLE_GMP=0 test-a
test-kept: ; @$(MAKE) -s BUILD=core ENABLE_GMP='$(ENABLE_GMP)' test-a
check-z: ; @echo z
test-undeclared: ; @echo undeclared
test-grow: ; @echo grow
test-fail: ; @exit 1
.PHONY: test-a test-b test-inner test-agg test-sub1 test-sub2 test-ordered test-x test-y
.PHONY: test-serial test-p1 test-p2 test-cfg test-same test-dry test-kept test-grow test-fail check-z
"""


class SuiteReadinessTests(unittest.TestCase):
    def setUp(self):
        (ROOT / "runtime").mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=ROOT / "runtime", prefix="suite-runner-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        (self.root / "Makefile").write_text(MAKEFILE)
        self.state = self.root / "runtime/main-readiness/suite"

    def run_suite(self, **overrides):
        values = dict(jobs=1, stage=None, target=[], failed=False, dry_run=False)
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            status = runner.run_suite(Namespace(**(values | overrides)), self.root)
        return status, output.getvalue()

    def recorded(self):
        return [line.split("\t")[1:4] for line in
                (self.state / "results.tsv").read_text().splitlines()]

    def test_stages_and_expansion(self):
        database = runner.make_database(self.root)
        stages = runner.stage_gates(database)
        self.assertEqual(stages["correctness"], ["test-a", "test-b", "test-inner", "test-agg",
                                                 "test-ordered", "test-serial", "test-cfg",
                                                 "test-same", "test-dry", "test-kept", "check-z",
                                                 "test-undeclared"])
        self.assertEqual(stages["asymptotic"], ["test-grow"])
        self.assertEqual(stages["examples"], [])
        self.assertEqual(stages["comprehensive"], ["test-fail"])
        # only the aggregate without a recipe, order or serialization expands
        self.assertEqual(runner.expand_aggregates(stages["correctness"], database),
                         ["test-a", "test-b", "test-inner", "test-sub1", "test-sub2",
                          "test-ordered", "test-serial", "test-cfg", "test-same", "test-dry",
                          "test-kept", "check-z", "test-undeclared"])

    def test_configurations(self):
        database = runner.make_database(self.root)
        stats = lambda: database
        # a make that sets another configuration builds it; a make that keeps
        # this one, passes its values on, or only prints its commands does not
        self.assertIsNone(runner.stats_runs(database, stats, "test-cfg"))
        for gate in ("test-same", "test-dry", "test-kept", "test-a"):
            self.assertEqual(runner.stats_runs(database, stats, gate), [], gate)

    def test_mixed_prime_aggregate(self):
        with (self.root / "Makefile").open("a") as out:
            out.write("""
prime-build/%: ; @$(MAKE) -s ENABLE_LANG_PRIME=1 $*
test-mixed: prime-build/test-reader test-digest
test-with-file: prime-build/test-reader test-digest lib/table
""")
        database = runner.make_database(self.root)
        self.assertEqual(
            runner.expand_aggregates(["test-mixed", "test-with-file"], database),
            ["prime-build/test-reader", "test-digest", "test-with-file"])

    def test_prime_gates_of_a_build_without_prime(self):
        import cetta_suite_scope as scope
        with (self.root / "Makefile").open("a") as out:
            out.write("""
ENABLE_LANG_PRIME = 0
SUITE_CORRECTNESS_GATES += prime-build/test-prime-one prime-build/test-prime-two
prime-build/%: ; @$(MAKE) -s ENABLE_LANG_PRIME=1 $*
test-prime-one: test-prime-inner ; @test '$(ENABLE_LANG_PRIME)' = 1
test-prime-inner: tests/prime/inner.metta ; @echo inner
tests/prime/inner.metta: ;
test-prime-two: ; @exit 1
.PHONY: test-prime-one test-prime-two test-prime-inner
""")
        database = runner.make_database(self.root)
        stages = runner.stage_gates(database)
        named = ["prime-build/test-prime-one", "prime-build/test-prime-two"]
        self.assertEqual(stages["correctness"][-2:], named)
        # such a gate builds another configuration
        for gate in named:
            self.assertIsNone(runner.stats_runs(database, lambda: database, gate), gate)
        # a changed file selects it by the rules of the gate it runs
        with patch.object(scope, "AREAS", ((("tests/prime/*",), ("test-prime-inner",)),)):
            plan, reason = scope.affected(["tests/prime/inner.expected"], stages, database, {})
        self.assertIsNone(reason)
        self.assertEqual(plan["correctness"], named[:1])
        # it runs with Prime, and its log is one file
        status, output = self.run_suite(stage="correctness", target=named)
        self.assertEqual(status, 1, output)
        self.assertEqual(self.recorded(), [
            [named[0], "correctness", "pass"], [named[1], "correctness", "fail"]])
        self.assertTrue((self.state / "logs/prime-build-test-prime-two.log").is_file())

    def test_stage_targets_gather_nothing(self):
        (self.root / "Makefile").write_text(MAKEFILE + "test-all: test-a\n")
        with self.assertRaises(SystemExit) as stop:
            runner.stage_gates(runner.make_database(self.root))
        self.assertIn("SUITE_*_GATES", str(stop.exception))

    def test_gate_environment(self):
        with mock.patch.dict(os.environ, {"MAKEFLAGS": "ks -j8 --jobserver-auth=fifo:/x -- BUILD=core",
                                          "MAKELEVEL": "1"}):
            environment = runner.gate_environment("asymptotic")
        self.assertEqual(environment["CETTA_SUITE_STAGE"], "asymptotic")
        self.assertEqual(environment["CETTA_TEST_ISOLATED"], "1")
        self.assertEqual(environment["MAKEFLAGS"], "ks -- BUILD=core")
        self.assertNotIn("MAKELEVEL", environment)

    def test_fixture_workers_share_their_gate_slots(self):
        (self.state / "logs").mkdir(parents=True)
        with patch.object(runner.subprocess, "Popen") as start:
            for name, slots in (("test-tcalc", 1), ("test-tcalc-scripts", 2),
                                ("test-program-sizes", 3), ("test-numbers", 1)):
                runner.launch_make(self.root, self.state, "correctness", runner.Job(name, slots))
                self.assertEqual(start.call_args.kwargs["env"]["CETTA_SUITE_FIXTURE_JOBS"], str(slots))

    def test_order_record_and_stop(self):
        self.state.mkdir(parents=True)
        (self.state / "results.tsv").write_text(
            "t\ttest-sub2\tcorrectness\tfail\t1.0\n"
            "t\ttest-a\tcorrectness\tpass\t7.0\n"
            "t\ttest-b\tcorrectness\tpass\t3.0\n")
        status, output = self.run_suite()
        self.assertEqual(status, 1)
        self.assertIn("SUITE FAIL at the comprehensive stage", output)
        ran = [(gate, stage, result) for gate, stage, result in self.recorded()[3:]]
        # the configuration-building gate first; then last failures, then the
        # longest; the nested gate runs inside its parent
        self.assertEqual(ran, [
            ("test-grow", "asymptotic", "pass"),
            ("test-cfg", "correctness", "pass"),
            ("test-sub2", "correctness", "pass"),
            ("test-a", "correctness", "pass"),
            ("test-b", "correctness", "pass"),
            ("test-sub1", "correctness", "pass"),
            ("test-ordered", "correctness", "pass"),
            ("test-serial", "correctness", "pass"),
            ("test-same", "correctness", "pass"),
            ("test-dry", "correctness", "pass"),
            ("test-kept", "correctness", "pass"),
            ("check-z", "correctness", "pass"),
            ("test-undeclared", "correctness", "pass"),
            ("test-fail", "comprehensive", "fail"),
        ])
        # a rerun of the failures runs only them
        status, _ = self.run_suite(failed=True)
        self.assertEqual(status, 1)
        self.assertEqual(self.recorded()[-1], ["test-fail", "comprehensive", "fail"])
        self.assertEqual(len(self.recorded()), 3 + 14 + 1)

    def test_performance_isolation_and_failure_modes(self):
        makefile = self.root / "Makefile"
        makefile.write_text(makefile.read_text() + """
SUITE_ASYMPTOTIC_GATES += test-ordinary-performance
SUITE_EXAMPLES_GATES += test-example
test-example: ; @echo example
test-ordinary-performance: ; @exit 1
test-profiles: ; @echo done
""")
        status, _ = self.run_suite(jobs=4, profiles=True)
        self.assertEqual(status, 1)
        self.assertEqual(self.recorded(), [
            ["test-ordinary-performance", "asymptotic", "fail"],
            ["test-grow", "asymptotic", "pass"]])
        status, output = self.run_suite(jobs=4, profiles=True, keep_going=True)
        self.assertEqual(status, 1)
        self.assertIn("asymptotic, comprehensive", output)
        self.assertEqual(self.recorded()[-1], ["test-profiles", "profiles", "pass"])
        summary = json.loads((self.state / "last-run.json").read_text())
        self.assertEqual([r["stage"] for r in summary["stages"]],
                         ["asymptotic", "correctness", "examples", "comprehensive", "profiles"])
        self.assertEqual(summary["stages"][0]["slots"], 1)
        self.assertEqual(summary["stages"][1]["slots"], 4)
        self.assertTrue(summary["complete"])
        self.assertEqual(len(runner.previous_peaks(self.state / "peaks.tsv")),
                         len({r[0] for r in self.recorded()}))

    def test_failed_prebuild_is_reported(self):
        with (self.root / "Makefile").open("a") as out:
            out.write("test-grow: bad-file\nbad-file: ; @exit 1\n")
        status, output = self.run_suite()
        self.assertEqual(status, 1)
        self.assertIn("prebuild", output)
        self.assertNotIn("STAGE correctness", output)
        self.assertTrue((self.state / "logs/asymptotic-files.log").is_file())
        self.assertEqual(self.recorded(), [["test-grow", "asymptotic", "blocked"]])
        (self.root / "bad-file").touch()
        self.assertEqual(self.run_suite(failed=True)[0], 0)
        self.assertEqual(self.recorded()[-1], ["test-grow", "asymptotic", "pass"])

    def test_retry_nested_target_from_an_iteration(self):
        self.state.mkdir(parents=True, exist_ok=True)
        (self.state / "results.tsv").write_text(
            "t\ttest-p1\tcorrectness\tfail\t1.0\n"
            "t\ttest-profiles\tprofiles\tfail\t1.0\n")
        with (self.root / "Makefile").open("a") as out:
            out.write("test-profiles: ; @echo done\n")
        status, _ = self.run_suite(failed=True)
        self.assertEqual(status, 0)
        self.assertEqual(self.recorded()[2:], [
            ["test-p1", "correctness", "pass"],
            ["test-profiles", "profiles", "pass"]])

    def test_no_two_consumers_repeat_the_main_corpus(self):
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_CORRECTNESS_GATES += test test-main-corpus
.PHONY: test test-main-corpus test-main-corpus-default
.NOTPARALLEL: test
test: $(if $(CETTA_SUITE_STAGE),test-main-corpus,test-main-corpus-default)
test-main-corpus: test-main-corpus-default
	@echo extra >> seen
test-main-corpus-default:
	@echo default >> seen
""")
        self.assertEqual(self.run_suite(stage="correctness", jobs=3)[0], 0)
        self.assertEqual((self.root / "seen").read_text().split(), ["default", "extra"])

    def test_configuration_builds_share_requested_jobs(self):
        (self.state / "logs").mkdir(parents=True)
        groups = {(name, "0"): [(((), (), ()), ["shared.o", name + ".o"])]
                  for name in ("left", "right")}
        with patch.object(os, "cpu_count", return_value=16), patch.object(subprocess, "run") as make:
            make.return_value.returncode = 0
            self.assertEqual(runner.build_configurations(self.root, self.state, "test", groups, 4), [])
        self.assertEqual({call.args[0][-1]: call.args[0][3] for call in make.call_args_list},
                         {"shared.o": "-j4", "left.o": "-j2", "right.o": "-j2"})

    def test_memory_and_build_admission(self):
        from cetta_suite_schedule import choose, job_for, Job
        a = job_for("cfg1", 8, {"cfg1"}, {})
        b = job_for("cfg2", 8, {"cfg2"}, {})
        self.assertEqual(a.slots, 4)
        self.assertIsNone(choose([b], [(a, 1)], 8, 99999))
        sweep = "test-admission-fixture-law-corpus"
        measured = {"cfg1": 1400, sweep: 15778}
        warm = job_for("cfg1", 8, {"cfg1"}, measured)
        corpus = job_for(sweep, 8, set(), measured)
        self.assertLess(warm.slots + corpus.slots, 8)
        self.assertGreater(corpus.memory, measured[sweep])
        self.assertIs(choose([corpus], [(warm, 1400)], 8, 20000), corpus)
        self.assertIsNone(choose([corpus], [(warm, 3500)], 8, 20000))
        small = Job("small", 1, 200)
        large = Job("large", 3, 3000)
        self.assertIs(choose([large, small], [(small, 200)], 3, 4096), small)
        self.assertIs(choose([large, small], [(small, 2000)], 8, 4096), small)
        self.assertIsNone(choose([small], [(large, 100)], 4, 3100))
        self.assertIs(choose([large], [], 4, 2048), large)
        learned = job_for("small", 4, set(), {"small": 1200})
        self.assertGreaterEqual(learned.memory, 1200)
        tptp = job_for("test-tptp-compact-import-v1", 4, set(), {})
        stale = job_for("test-tptp-compact-stale-artifact-v1", 4, set(), {})
        self.assertIsNone(choose([stale], [(tptp, 1)], 4, 4096))

    def test_changed_scope_includes_previous_failures_and_nested_owners(self):
        import cetta_suite_scope as scope
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_CORRECTNESS_GATES += test-he-example test-something
test-he-example: test-ready-call-protocol ; @echo he
test-ready-call-protocol: ; @echo ready
test-something: tests/he/case.metta ; @echo also
""")
        db = runner.make_database(self.root)
        stages = runner.stage_gates(db)
        plan, reason = scope.affected(["tests/he/case.expected"], stages, db,
                                      {"test-fail": ("fail", 2.0)})
        self.assertIsNone(reason)
        self.assertEqual(plan["asymptotic"], ["test-grow"])
        self.assertEqual(set(plan["correctness"]), {"test-he-example",
                                                   "test-ready-call-protocol", "test-something"})
        self.assertEqual(plan["comprehensive"], ["test-fail"])
        for paths in (["src/main.c"], ["tests/he/case.expected", "unknown"], []):
            result, reason = scope.affected(paths, stages, db, {})
            self.assertTrue(reason)
            self.assertEqual(result, stages)

    def test_git_selection_preserves_removed_and_untracked_paths(self):
        from cetta_suite_scope import changed_paths

        def git(*args):
            subprocess.run(["git", *args], cwd=self.root, capture_output=True, check=True)

        git("init", "-q")
        git("add", "Makefile")
        git("-c", "user.name=Test", "-c", "user.email=test@invalid", "commit", "-qm", "base")
        git("mv", "Makefile", "other name")
        (self.root / "new file").write_text("new")
        _, paths = changed_paths(self.root, "HEAD")
        self.assertEqual(paths, ["Makefile", "new file", "other name"])
        with self.assertRaises(SystemExit):
            changed_paths(self.root, "missing")
        with contextlib.redirect_stderr(io.StringIO()):
            status, _ = self.run_suite(stage="correctness", changed_from="HEAD")
        self.assertEqual(status, 2)

    def test_prime_fixture_runner_checks_status_output_and_missing_results(self):
        import run_prime_fixtures as fixtures
        source = self.root / "one.metta"
        source.write_text("test")
        program = str(source)
        self.assertIn("missing", fixtures.check(program, ["true"], "5"))
        source.with_suffix(".expected").write_bytes(b"one\ntwo\n")
        self.assertIsNone(fixtures.check(program, ["sh", "-c", "echo one; echo two >&2"], "5"))
        self.assertIn("FAIL", fixtures.check(program, ["sh", "-c", "echo one; echo one"], "5"))
        self.assertIn("exit 7", fixtures.check(program, ["sh", "-c", "echo one; echo two; exit 7"], "5"))

    def test_large_prime_examples_measure_relative_cost_and_require_both_outputs(self):
        import runpy
        import sys
        with mock.patch.object(sys, "path", [str(ROOT / "tests/support"), *sys.path]):
            check = runpy.run_path(str(ROOT / "tests/support/check_prime_performance.py"))
        verdict = check["verdict"]
        base = dict(exit=0, matches=True, instructions=10000, seconds=120)
        candidate = dict(base, seconds=125)
        self.assertEqual(verdict(base, candidate)[0], "pass")
        self.assertEqual(verdict(base, dict(candidate, instructions=10100))[0], "fail")
        for change in (dict(exit=124), dict(matches=False), dict(instructions=None)):
            self.assertNotEqual(verdict(base, dict(candidate, **change))[0], "pass")
            self.assertNotEqual(verdict(dict(base, **change), candidate)[0], "pass")

    def test_performance_stage_is_separate_and_before_correctness(self):
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_PERFORMANCE_GATES += test-prime-large-examples
test-prime-large-examples: ; @true
""")
        status, _ = self.run_suite(keep_going=True)
        self.assertEqual(status, 1)
        self.assertEqual(self.recorded()[:2], [
            ["test-grow", "asymptotic", "pass"],
            ["test-prime-large-examples", "performance", "pass"]])
        self.assertEqual(self.recorded()[2][1], "correctness")
        status, output = self.run_suite(stage="comprehensive", dry_run=True)
        self.assertEqual(status, 0)
        self.assertNotIn("test-prime-large-examples", output)

    def test_change_plan_keeps_growth_and_reports_fallback(self):
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_CORRECTNESS_GATES += test-he-example
test-he-example: ; @echo he
test-profiles: ; @echo profiles
""")
        with mock.patch("cetta_suite_scope.changed_paths",
                        return_value=("base", ["tests/he/one.metta"])):
            status, output = self.run_suite(changed_from="base")
        self.assertEqual(status, 0)
        self.assertIn("ITERATION PASS: asymptotic, correctness, 2 gates", output)
        self.assertEqual([r[0] for r in self.recorded()], ["test-grow", "test-he-example"])
        with mock.patch("cetta_suite_scope.changed_paths",
                        return_value=("base", ["src/main.c"])):
            status, output = self.run_suite(changed_from="base", keep_going=True)
        self.assertEqual(status, 1)
        self.assertIn("FULL suite", output)
        self.assertIn(["test-fail", "comprehensive", "fail"], self.recorded())
        self.assertEqual(self.recorded()[-1], ["test-profiles", "profiles", "pass"])

    def test_empty_retry_claims_no_stage_pass(self):
        status, output = self.run_suite(failed=True)
        self.assertEqual(status, 0)
        self.assertNotIn("SUITE PASS", output)
        self.assertIn("no failed or blocked gates", output)

    def test_parallel_sweeps_still_visit_every_occurrence_in_order(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "corpus", ROOT / "tests/support/petta_corpus_jobs.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        files = ["a.metta", "rational_terms.metta", "a.metta", "b.metta"]
        called = []

        def observe(name):
            called.append(name)
            return name

        with mock.patch.dict(os.environ, CETTA_SUITE_FIXTURE_JOBS="2"):
            self.assertEqual(list(module.comparisons(files, observe)), files)
        self.assertCountEqual(files, called)
        from cetta_suite_schedule import choose, job_for
        a = job_for("test-open-query-bodies-corpus", 8, set(), {})
        b = job_for("test-petta-dispatch-memo-corpus", 8, set(), {})
        self.assertIsNone(choose([a], [(b, 0)], 8, None))

    def test_baseline_key_ignores_only_scheduler_settings(self):
        import runpy
        check = runpy.run_path(str(ROOT / "tests/support/check_ordinary_performance.py"))
        with mock.patch.dict(os.environ, MAKEFLAGS=(
                "s -- BUILD=core ENABLE_HTTP=1 SUITE_JOBS=8 SUITE_KEEP_GOING=1 "
                "SUITE_BASE=HEAD^ SUITE_MEMORY_MIB=8192 SUITE_STAGE=correctness "
                "ORDINARY_PERFORMANCE_BASELINE_REV=old")):
            self.assertEqual(check["caller_make_overrides"](), ["BUILD=core", "ENABLE_HTTP=1"])

    def test_build_key_across_make_recursion(self):
        import runpy
        check = runpy.run_path(str(ROOT / "tests/support/check_ordinary_performance.py"))
        same = check["same_settings"]
        key = "sha\nBUILD=core\nSQLITE_LIBS=-L/path -lsqlite3\n"
        self.assertTrue(same(key, "sha\nSQLITE_LIBS=-L/path -lsqlite3\nBUILD=core\n"))
        self.assertFalse(same(key, key.replace("core", "python")))
        self.assertFalse(same(key, key.replace("sha", "other")))
        self.assertFalse(same(key, key + "EXTRA=1\n"))
        self.assertFalse(same("s\nA=0\nA=1\n", "s\nA=1\nA=0\n"))
        self.assertFalse(same("s\nA=$(B)\nB=1\n", "s\nB=1\nA=$(B)\n"))

    def test_working_library_and_binary_never_replace_a_committed_baseline(self):
        import runpy
        check = runpy.run_path(str(ROOT / "tests/support/check_ordinary_performance.py"))

        def git(*args):
            subprocess.run(["git", *args], cwd=self.root, capture_output=True, check=True)

        git("init", "-q")
        lib = self.root / "lib"
        lib.mkdir()
        (lib / "x.metta").write_text("original")
        (self.root / ".gitignore").write_text("/runtime/\n")
        git("add", "Makefile", "lib", ".gitignore")
        git("-c", "user.name=Test", "-c", "user.email=test@invalid", "commit", "-qm", "base")
        work = self.root / "runtime"
        work.mkdir(exist_ok=True)
        candidate = work / "binary"
        candidate.write_text("original")
        clean = check["stage_candidate"](self.root, candidate, work)
        self.assertEqual((clean.parent / "lib/x.metta").read_text(), "original")
        candidate.write_text("new")
        (self.root / "Makefile").write_text("dirty")
        changed = check["stage_candidate"](self.root, candidate, work)
        self.assertFalse((changed.parent / ".ordinary-candidate-staged").exists())
        (lib / "x.metta").write_text("new")
        git("add", "lib")
        changed = check["stage_candidate"](self.root, candidate, work)
        self.assertEqual((changed.parent / "lib/x.metta").read_text(), "new")
        (lib / "x.metta").unlink()
        (lib / "y.metta").write_text("untracked")
        changed = check["stage_candidate"](self.root, candidate, work)
        self.assertFalse((changed.parent / "lib/x.metta").exists())
        self.assertEqual((changed.parent / "lib/y.metta").read_text(), "untracked")
        self.assertEqual(check["build_baseline"](self.root, "HEAD", work), clean)
        self.assertEqual(clean.read_text(), "original")

    def test_engine_changes_have_cross_dialect_checks(self):
        import cetta_suite_scope as scope
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_CORRECTNESS_GATES += test-he-example test-prime-normal-fixtures test-petta-semantics
test-he-example test-prime-normal-fixtures test-petta-semantics: ; @true
""")
        db = runner.make_database(self.root)
        for filename in ("eval.c", "petta_search_machine.c", "open_equation_machine.c",
                         "prepared_pure_machine.c", "space.c"):
            plan, reason = scope.affected(["src/" + filename], runner.stage_gates(db), db, {})
            self.assertIsNone(reason)
            self.assertEqual(plan["asymptotic"], ["test-grow"])
            self.assertTrue({"test-he-example", "test-prime-normal-fixtures",
                             "test-petta-semantics"}.issubset(plan["correctness"]))

    def test_scoped_concurrency_keeps_all_checks_and_isolates_deadlines(self):
        import cetta_suite_scope as scope
        plan = dict(asymptotic=["test-grow"], correctness=["test"], examples=[],
                    comprehensive=[*scope.INDEPENDENT_CHECKS, "test-prime-large-examples",
                                   "test-json-gslt-library"])
        original = sum(plan.values(), [])
        scope.overlap_independent_checks(plan)
        self.assertCountEqual(original, sum(plan.values(), []))
        self.assertEqual(plan["asymptotic"], ["test-grow"])
        self.assertEqual(plan["comprehensive"],
                         ["test-prime-large-examples", "test-json-gslt-library"])

    def test_scoped_failure_must_match_the_clean_base_and_be_unaffected(self):
        from cetta_suite_scope import changed_plan, record_baseline
        with (self.root / "Makefile").open("a") as out:
            out.write("""
SUITE_CORRECTNESS_GATES += test-he-example test-prime-scope-migration test-library-catalog
test-he-example test-prime-scope-migration test-library-catalog: ; @true
SUITE_COMPREHENSIVE_GATES += test-prime-large-examples
test-prime-large-examples: ; @false
""")
        db = runner.make_database(self.root)
        stages = runner.stage_gates(db)
        gate = "test-prime-large-examples"
        previous = {gate: ("fail", 60)}
        (self.state / "logs").mkdir(parents=True, exist_ok=True)
        log = self.state / "logs" / (gate + ".log")
        log.write_text("FAIL: example one\n")

        def plan(path, base="base"):
            with mock.patch("cetta_suite_scope.changed_paths", return_value=(base, [path])), \
                    contextlib.redirect_stdout(io.StringIO()):
                return changed_plan(self.root, base, stages, db, previous)

        case = "tests/he/local.metta"
        self.assertIn(gate, plan(case)[0]["comprehensive"])
        summary = dict(complete=True, stages=[dict(failed=[gate])])
        with mock.patch("cetta_suite_scope.clean_revision", return_value="base"):
            record_baseline(self.root, self.state, "base", db, summary)
        selected, details = plan(case)
        self.assertNotIn(gate, selected["comprehensive"])
        self.assertEqual(details["baseline_failures_outside_scope"], [gate])
        self.assertIn(gate, plan(case, "other")[0]["comprehensive"])
        self.assertIn(gate, plan("examples/prime/large.metta")[0]["comprehensive"])
        for path in ("lib/stdlib.metta", "lib/prime/act.metta", "lib/example.metta"):
            chosen = plan(path)[0]["correctness"]
            self.assertIn("test-prime-scope-migration", chosen)
            self.assertIn("test-library-catalog", chosen)
        for path in ("Makefile", "tests/support/check_list_numeric_sequences.py"):
            self.assertTrue(plan(path)[1]["fallback"])
        log.write_text("FAIL: example two\n")
        self.assertIn(gate, plan(case)[0]["comprehensive"])
        log.write_text("FAIL: example one\n")
        (self.root / "src").mkdir()
        (self.root / "src/stdlib_blob.h").write_text("different")
        self.assertIn(gate, plan(case)[0]["comprehensive"])

    def test_make_failure_never_looks_like_an_empty_suite(self):
        (self.root / "Makefile").write_text("$(error bad database)\n")
        with self.assertRaisesRegex(SystemExit, "bad database"):
            self.run_suite()

    def test_target_names_an_aggregate(self):
        status, output = self.run_suite(dry_run=True, stage="correctness", target=["test-agg"])
        self.assertEqual(status, 0)
        self.assertIn("  test-sub1\n  test-sub2\n", output)
        self.assertNotIn("test-a\n", output)

    def test_share_preparation_only_for_a_single_complete_aggregate(self):
        graph = {".SUITE": {"correctness": ["test-all-pages", "test-other"]},
                 "test-all-pages": ["test-a", "test-b"], "test-other": ["test-b"],
                 "test-a": ["check-engine"], "test-b": ["check-engine"]}
        gates = ["test-a", "test-b", "test-other"]
        selected = ["test-all-pages"]
        self.assertEqual(runner.select_gates(gates, selected, graph, set())[0], selected)
        self.assertEqual(runner.select_gates(gates, selected, graph, set(), retry=True)[0], gates[:2])
        both, _ = runner.select_gates(gates, selected + ["test-other"], graph, set())
        self.assertEqual(runner.stage_roots(both, graph), ["test-a", "test-other"])

    def test_target_inside_a_gate(self):
        # a target that a gate runs runs as a gate of its own, in that stage
        status, output = self.run_suite(target=["test-x"])
        self.assertEqual(status, 0)
        self.assertEqual(self.recorded(), [["test-x", "correctness", "pass"]])
        self.assertIn("SUITE PASS: correctness, 1 gate,", output)

    def test_target_matching_nothing(self):
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors):
            status, output = self.run_suite(stage="correctness", target=["test-a", "test-grow"])
        self.assertEqual(status, 2)
        self.assertIn("no gate of the correctness stage is, contains or runs test-grow",
                      errors.getvalue())
        self.assertFalse((self.state / "results.tsv").exists())


class RepositorySuiteTests(unittest.TestCase):
    def test_direct_regressions_and_growth_do_not_reach_showcases(self):
        database = runner.make_database(ROOT)
        prerequisites, recipes, _, _ = database
        stages = runner.stage_gates(database)
        planned = {name: runner.expand_aggregates(gates, database)
                   for name, gates in stages.items()}
        self.assertFalse("test-atp-lanes" in runner.closure(prerequisites, "test"),
                         "the full ATP suite must stay out of make test")
        self.assertEqual(planned["correctness"].count("test-atp-lanes"), 1,
                         "full qualification must run the ATP suite exactly once")
        self.assertTrue({
            "test-gslt-petta-direct-v1",
            "test-gslt-empty-relations-v1",
            "test-gslt-relational-premises-v1",
            "test-gslt-proof-value-boundary-v1",
            "test-gslt-invocation",
        }.issubset(planned["correctness"]))
        self.assertTrue({
            "test-megalodon-scaling",
            "test-mm0-cogslt-textual-parser-scaling-v1",
            "test-petta-open-key-lookup-growth",
        }.issubset(planned["asymptotic"]))
        # Check named test and benchmark entry points, not just the default
        # plan. Recipes may also invoke a showcase directly, with no edge.
        pending = [name for name in prerequisites if name.startswith(
            ("test-", "bench-", "benchmark-"))] + ["test", "bench"]
        reached = set()
        while pending:
            name = pending.pop()
            if name not in reached:
                reached.add(name)
                pending.extend(prerequisites.get(name, ()))
        self.assertFalse({name for name in reached if name.startswith("showcase-")})
        self.assertTrue({"showcase-petta-self-interpretation", "showcase-gslt-petta-replay",
                         "showcase-mm0-parser", "showcase-megalodon-reader",
                         "showcase-metamath-proof"}.issubset(recipes))
        pipeline_text = "\n".join(recipes.get(name, "") for name in reached)
        self.assertNotIn("showcase/petta/", pipeline_text)
        self.assertNotIn("lib/petta/petta_machine.metta", pipeline_text)
        for harness in (ROOT / "tests/support").glob("*.py"):
            self.assertNotIn("(library petta_machine)", harness.read_text(), harness.name)


CONFIGURED = """\
TAG ?= base
BUILD_OBJ_TAG = $(TAG)
BIN = bin-$(TAG)
GOALS = test-use
bin-%:
\t@echo $@ > $@
test-use: $(BIN)
\t@cat $(BIN)
test-other: test-use
test-forced:
\t@$(MAKE) -B -s TAG=forced test-use
test-shell:
\t@for goal in test-use; do $(MAKE) -s TAG=shell "$$goal"; done
.PHONY: test-use test-other test-forced test-shell test-made
SUITE_CORRECTNESS_GATES += test-made test-forced test-shell test-other
test-made:
\t@$(MAKE) -s TAG=alt $(GOALS) > /dev/null
"""


class ConfigurationPlanTests(unittest.TestCase):
    def setUp(self):
        (ROOT / "runtime").mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=ROOT / "runtime", prefix="suite-plan-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        (self.root / "Makefile").write_text(CONFIGURED)
        self.state = self.root / "runtime/main-readiness/suite"

    def test_make_words(self):
        self.assertEqual(runner.make_words(" -s TAG=alt test-use", "gate"),
                         (["TAG=alt"], ["test-use"]))
        self.assertEqual(runner.make_words(" -s --no-print-directory $@-body", "gate"),
                         ([], ["gate-body"]))
        # output redirection ends the make's words
        self.assertEqual(runner.make_words(" -s goal > log 2>&1", "gate"), ([], ["goal"]))
        # the shell's quotes are not part of the words make receives
        self.assertEqual(runner.make_words(' -s SOURCE="ext/a b" \'goal\'', "gate"),
                         (["SOURCE=ext/a b"], ["goal"]))
        self.assertIsNone(runner.make_words(' -s SOURCE="open goal', "gate"))
        # a dry run makes nothing, whatever its other flags
        self.assertEqual(runner.make_words(" --no-print-directory -B -n goal", "gate"), "dry")
        self.assertEqual(runner.make_words(" -Bn goal", "gate"), "dry")
        # flags that change what a make makes, or where, are not followed
        for flags in ("-B", "-C dir", "-f other.mk", "-e", "-t", "-sB"):
            self.assertIsNone(runner.make_words(f" {flags} goal", "gate"), flags)

    def test_expansion_leaves_escaped_references_to_the_child(self):
        parent = ((), ("test-made",), ())
        words = runner.expand_words(self.root, parent, ["BIN=out-$$(TAG)", "$(GOALS)"], {})
        self.assertEqual(words, ["BIN=out-$(TAG)", "test-use"])
        # a word that both expands here and escapes for the child is not guessed
        self.assertIsNone(runner.expand_words(self.root, parent, ["$(TAG)-$$(TAG)"], {}))

    def test_configuration_gates_run_beside_the_others_after_one_build(self):
        database = runner.make_database(self.root)
        movable, groups = runner.plan_configurations(
            self.root, database, ["test-made", "test-forced", "test-shell"], 2)
        # -B rebuilds whatever is made first; a goal named by the shell is unknown
        self.assertEqual(movable, ["test-made"])
        self.assertEqual(list(groups), [("alt", "")])
        [(configuration, needed)] = groups[("alt", "")]
        self.assertEqual(configuration[1], ("test-use",))
        self.assertIn("TAG=alt", configuration[0])
        self.assertEqual(needed, ["bin-alt"])
        status, output = self.run_suite(stage="correctness",
                                        target=["test-made", "test-forced", "test-other"])
        self.assertEqual(status, 0, output)
        self.assertIn("3 gates, 1 building other configurations", output)
        self.assertIn("BUILT alt (1 files)", output)
        self.assertEqual((self.root / "bin-alt").read_text(), "bin-alt\n")
        self.assertNotIn("WARN", output)

    def test_plan_is_kept_while_its_inputs_are_unchanged(self):
        self.state.mkdir(parents=True)
        database = runner.make_database(self.root)
        first = runner.plan_configurations(self.root, database, ["test-made"], 1, self.state)
        with patch.object(runner, "plan_configurations_afresh",
                          side_effect=AssertionError("planned again")):
            self.assertEqual(
                runner.plan_configurations(self.root, database, ["test-made"], 1, self.state),
                first)
        (self.root / "Makefile").write_text(CONFIGURED.replace("TAG=alt", "TAG=other"))
        database = runner.make_database(self.root)
        movable, groups = runner.plan_configurations(self.root, database, ["test-made"], 1,
                                                     self.state)
        self.assertEqual(list(groups), [("other", "")])

    def test_rebuilds_reported_are_prepared_products(self):
        self.state.mkdir(parents=True)
        stamp = self.state / "prepared.stamp"
        stamp.write_text("")
        os.utime(stamp, (1, 1))
        for name in ("src/a.alt.o", "runtime/cetta-alt", "runtime/objects/b.alt.o",
                     "runtime/gate-work/c.alt.o", "src/d.other.o"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text("")
        self.assertEqual(runner.rebuilt_since(self.root, stamp, {("alt", ""): []}),
                         ["./runtime/cetta-alt", "./runtime/objects/b.alt.o", "./src/a.alt.o"])

    def run_suite(self, **overrides):
        values = dict(jobs=2, stage=None, target=[], failed=False, dry_run=False)
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            status = runner.run_suite(Namespace(**(values | overrides)), self.root)
        return status, output.getvalue()


if __name__ == "__main__":
    unittest.main()
