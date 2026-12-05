#!/usr/bin/env python3

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
MODULE_PATH = ROOT / "scripts" / "petta_chainer_compat.py"
SPEC = importlib.util.spec_from_file_location("petta_chainer_compat", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
compat = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = compat
SPEC.loader.exec_module(compat)

from compare_answers import MARKER, is_collapse  # noqa: E402

MANIFEST = ROOT / "tests" / "petta" / "chainer_compat" / "manifest.json"
(ROOT / "runtime").mkdir(exist_ok=True)


def framed_stdout(effects, answers):
    """What a framed run prints: its effects, then each query's answers
    after the marker query's own answer, then the last marker's."""
    lines = list(effects)
    for query in answers:
        lines += [MARKER, *query]
    lines.append(MARKER)
    return "\n".join(lines) + "\n"


def reference_run(effects, answers, kinds):
    return dict(returncode=0, stderr="", observations=compat.observation(
        framed_stdout(effects, answers), compat.normalize_oracle_stdout,
        (ROOT,), kinds))


def candidate_run(effects, answers, kinds, returncode=0, stderr="", stdout=None):
    run = dict(returncode=returncode, timed_out=False, stderr=stderr)
    observed = compat.observation(
        framed_stdout(effects, answers) if stdout is None else stdout,
        compat.normalize_cetta_stdout, (ROOT,), kinds)
    if observed is not None:
        run["observations"] = observed
    return run


class ManifestTests(unittest.TestCase):
    def test_manifest_pins_agree_with_every_golden(self) -> None:
        manifest = compat.load_manifest(MANIFEST)
        self.assertEqual(
            [example["name"] for example in manifest["examples"]],
            ["deductionrevision", "flyingraven", "raveninduction"],
        )
        self.assertEqual(manifest["cetta"]["profile"], "extended")
        self.assertIn("Not specialized ", manifest["forbidden_stdout"])
        self.assertIn("❌", manifest["forbidden_stdout"])
        prelude = compat.manifest_file(
            MANIFEST, manifest["cetta"]["prelude"], "prelude")
        equations = [line for line in prelude.read_text().splitlines()
                     if line and not line.startswith(";")]
        self.assertEqual(equations, ["(= (the $type $value) $value)",
                                     "(= (brand $type $value) $value)"])
        for example in manifest["examples"]:
            golden = compat.load_golden(MANIFEST, example)
            recorded = golden["recorded_with"]
            self.assertEqual(recorded["petta_revision"],
                             manifest["reference"]["petta_revision"])
            self.assertEqual(recorded["chainer_revision"],
                             manifest["chainer"]["revision"])
            self.assertIn(
                "version " + manifest["reference"]["swipl_version"] + " ",
                recorded["swipl_version"])
            self.assertEqual((golden["returncode"], golden["stderr"]), (0, ""))
            self.assertNotIn("/home/", json.dumps(golden))
            kinds = [is_collapse(query) for query in golden["queries"]]
            expected = compat.expected_run(golden, (ROOT,), kinds)
            self.assertEqual(len(expected["observations"]["queries"]),
                             len(golden["queries"]))
            self.assertTrue(any(expected["observations"]["queries"]))

    def test_malformed_manifests_are_rejected(self) -> None:
        valid = json.loads(MANIFEST.read_text())
        mutations = {
            "schema": lambda data: data.update(schema="cetta.petta-chainer-compat.v1"),
            "revision": lambda data: data["chainer"].update(revision="b0e24f9b"),
            "subtree": lambda data: data["chainer"].update(subtree="../outside"),
            "prelude": lambda data: data["cetta"].pop("prelude"),
            "path": lambda data: data["examples"][0].update(path="/absolute.metta"),
            "golden": lambda data: data["examples"][0].update(golden="../golden.json"),
            "digest": lambda data: data["examples"][0].update(source_sha256="00"),
            "order": lambda data: data["examples"].reverse(),
            "forbidden": lambda data: data.update(forbidden_stdout=[]),
        }
        with tempfile.TemporaryDirectory(dir=ROOT / "runtime") as temporary:
            path = Path(temporary) / "manifest.json"
            path.write_text(json.dumps(valid))
            compat.load_manifest(path)
            for name, mutate in mutations.items():
                data = json.loads(json.dumps(valid))
                mutate(data)
                path.write_text(json.dumps(data))
                with self.subTest(name), self.assertRaises(compat.CompatFailure):
                    compat.load_manifest(path)


class AgreementTests(unittest.TestCase):
    KINDS = [False, False]
    QUERIES = ["!(a)", "!(b)"]
    EFFECTS = ["is (f $_1), should (f $_2). ✅ ", "is (g), should (g). ✅ "]
    ANSWERS = [["(p $_3 $_3)", "(q 1)", "(q 1)"], ["true"]]

    def problems(self, run):
        expected = reference_run(self.EFFECTS, self.ANSWERS, self.KINDS)
        return compat.disagreements(self.KINDS, [False, False], self.QUERIES,
                                    expected, run)

    def test_answers_agree_as_bags_up_to_renaming(self) -> None:
        renamed = ["is (f $V0), should (f $V9). ✅ ", "is (g), should (g). ✅ "]
        permuted = [["(q 1)", "(p $V4 $V4)", "(q 1)"], ["true"]]
        self.assertEqual(self.problems(candidate_run(renamed, permuted, self.KINDS)), [])

    def test_every_other_difference_disagrees(self) -> None:
        stopped = framed_stdout(self.EFFECTS, self.ANSWERS).rsplit(MARKER, 1)[0]
        runs = {
            "lost copy": candidate_run(self.EFFECTS, [["(p $V0 $V0)", "(q 1)"], ["true"]], self.KINDS),
            "extra copy": candidate_run(
                self.EFFECTS, [["(p $V0 $V0)", "(q 1)", "(q 1)", "(q 1)"], ["true"]], self.KINDS),
            "lost sharing": candidate_run(
                self.EFFECTS, [["(p $V0 $V1)", "(q 1)", "(q 1)"], ["true"]], self.KINDS),
            "moved answer": candidate_run(
                self.EFFECTS, [["(p $V0 $V0)", "(q 1)"], ["(q 1)", "true"]], self.KINDS),
            "effects reordered": candidate_run(self.EFFECTS[::-1], self.ANSWERS, self.KINDS),
            "nonzero exit": candidate_run(self.EFFECTS, self.ANSWERS, self.KINDS, returncode=1),
            "standard error": candidate_run(self.EFFECTS, self.ANSWERS, self.KINDS, stderr="warning\n"),
            "unfinished": candidate_run(self.EFFECTS, self.ANSWERS, self.KINDS, stdout=stopped),
        }
        for name, run in runs.items():
            with self.subTest(name):
                self.assertTrue(self.problems(run))

    def test_a_collapse_is_a_bag_with_one_renaming(self) -> None:
        kinds = [True]
        expected = reference_run([], [["((a $_1) (b $_2) (c $_1))"]], kinds)
        same = candidate_run([], [["((c $V5) (b $V6) (a $V5))"]], kinds)
        unshared = candidate_run([], [["((c $V5) (b $V6) (a $V7))"]], kinds)
        self.assertEqual(compat.disagreements(kinds, [False], ["!(collapse (x))"],
                                              expected, same), [])
        self.assertTrue(compat.disagreements(kinds, [False], ["!(collapse (x))"],
                                             expected, unshared))

    def test_forbidden_lines_are_found_after_colour_is_removed(self) -> None:
        forbidden = ["Not specialized ", "❌"]
        stdout = "true\n\x1b[31mis (), should (a). ❌\x1b[0m\nNot specialized f/2\n"
        self.assertEqual(compat.forbidden_lines(stdout, forbidden),
                         ["is (), should (a). ❌", "Not specialized f/2"])
        self.assertEqual(compat.forbidden_lines("is (a), should (a). ✅ \n", forbidden), [])


class MaterializationTests(unittest.TestCase):
    def git(self, repository: Path, *arguments: str) -> None:
        subprocess.run(["git", "-C", str(repository), "-c", "user.name=test",
                        "-c", "user.email=test@invalid", "-c", "commit.gpgsign=false",
                        *arguments], check=True, capture_output=True)

    def test_a_pinned_revision_is_archived_not_checked_out(self) -> None:
        with tempfile.TemporaryDirectory(dir=ROOT / "runtime") as temporary:
            repository = Path(temporary) / "repository"
            (repository / "kept" / "examples").mkdir(parents=True)
            (repository / "other").mkdir()
            self.git(repository, "init", "-q")
            example = repository / "kept" / "examples" / "e.metta"
            example.write_text("pinned\n")
            (repository / "other" / "o.metta").write_text("elsewhere\n")
            self.git(repository, "add", ".")
            self.git(repository, "commit", "-q", "-m", "pinned")
            pinned = subprocess.run(["git", "-C", str(repository), "rev-parse", "HEAD"],
                                    check=True, capture_output=True, text=True).stdout.strip()
            example.write_text("later\n")
            self.git(repository, "commit", "-q", "-am", "later")
            example.write_text("uncommitted\n")

            root = compat.archive_tree(repository, pinned, Path(temporary) / "build", "kept")
            self.assertEqual((root / "examples" / "e.metta").read_text(), "pinned\n")
            self.assertFalse((Path(temporary) / "build" / "other").exists())
            with self.assertRaises(compat.CompatFailure):
                compat.archive_tree(repository, "0" * 40, Path(temporary) / "absent")
            with self.assertRaises(compat.CompatFailure):
                compat.archive_tree(repository, pinned, Path(temporary) / "unsafe", "../kept")

    def test_the_framed_copy_sits_beside_its_pinned_source(self) -> None:
        source = "(= (f) 1)\n!(f)\n!(collapse (f))\n"
        with tempfile.TemporaryDirectory(dir=ROOT / "runtime") as temporary:
            root = Path(temporary)
            (root / "examples").mkdir()
            (root / "examples" / "e.metta").write_text(source)
            example = dict(name="e", path="examples/e.metta",
                           source_sha256=hashlib.sha256(source.encode()).hexdigest())
            copy, kinds, queries, _ = compat.prepare_example(root, example)
            self.assertEqual(copy, root / "examples" / ".framed-e.metta")
            self.assertEqual(copy.read_text().count(MARKER), 3)
            self.assertEqual((kinds, queries), ([False, True], ["!(f)", "!(collapse (f))"]))
            example["source_sha256"] = "0" * 64
            with self.assertRaises(compat.CompatFailure):
                compat.prepare_example(root, example)

    def test_cetta_runs_the_prelude_before_the_example(self) -> None:
        self.assertEqual(
            compat.cetta_command(Path("cetta"), "extended", Path("prelude.metta"),
                                 Path("example.metta")),
            ["cetta", "--lang", "petta", "--profile", "extended",
             "prelude.metta", "example.metta"])


if __name__ == "__main__":
    unittest.main()
