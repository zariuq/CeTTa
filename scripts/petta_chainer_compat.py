#!/usr/bin/env python3
"""PeTTaChainer compatibility gate.

The pinned PeTTaChainer revision is taken from its repository with
`git archive`, never a checkout, and every example of the manifest runs on
CeTTa.  Each run must agree with the reference PeTTa revision's run of the
same example, recorded in the example's golden file, as
tests/support/compare_answers.py compares two runs of a PeTTa program: the
effects in order, and each query's answers as a bag, up to the renaming of
variables.  A disagreement, a forbidden output line, a nonzero exit or any
standard error fails the gate.

  petta_chainer_compat.py run --cetta CETTA --chainer-repo REPO [--out DIR]
  petta_chainer_compat.py record --chainer-repo REPO --petta-repo REPO
                                 [--out DIR]

record takes the reference revision with `git archive` too, runs it with the
swipl on PATH, which must be the version the manifest names, and writes
each example's golden file.
"""

import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import time


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests" / "support"))
from compare_answers import (  # noqa: E402
    answers_equal, compare_completed_runs, framed, observe_framed,
    representation_queries, top_level_forms,
)
sys.path.insert(0, str(ROOT / "scripts"))
from petta_corpus_manifest import (  # noqa: E402
    ANSI_RE, normalize_cetta_stdout, normalize_oracle_stderr,
    normalize_oracle_stdout, normalize_stream, run_bounded_process,
    semantic_stdout,
)


SCHEMA = "cetta.petta-chainer-compat.v2"
GOLDEN_SCHEMA = "cetta.petta-chainer-compat.golden.v1"
FRAMED_PREFIX = ".framed-"
HEX_COMMIT = re.compile(r"[0-9a-f]{40}")
HEX_SHA256 = re.compile(r"[0-9a-f]{64}")
VERSION = re.compile(r"[0-9]+(?:\.[0-9]+)*")


class CompatFailure(RuntimeError):
    pass


def fail(message: str) -> None:
    raise CompatFailure(message)


def sha256_bytes(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def checked_relative_path(value, field: str) -> PurePosixPath:
    if not isinstance(value, str):
        fail(f"{field} is not a path: {value!r}")
    path = PurePosixPath(value)
    if path.is_absolute() or not path.parts or ".." in path.parts:
        fail(f"{field} is not a safe relative path: {value!r}")
    return path


def require_string(source: dict, field: str, context: str) -> str:
    value = source.get(field)
    if not isinstance(value, str) or not value:
        fail(f"{context} {field} is not a nonempty string")
    return value


def load_manifest(path: Path) -> dict:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        fail(f"cannot read compatibility manifest {path}: {error}")
    if not isinstance(data, dict) or data.get("schema") != SCHEMA:
        fail(f"unsupported compatibility manifest schema in {path}")
    for section in ("chainer", "reference", "cetta"):
        if not isinstance(data.get(section), dict):
            fail(f"manifest {section} section is absent")
    chainer = data["chainer"]
    if not HEX_COMMIT.fullmatch(require_string(chainer, "revision", "chainer")):
        fail("manifest chainer revision is not a full Git commit")
    checked_relative_path(chainer.get("subtree"), "chainer subtree")
    reference = data["reference"]
    if not HEX_COMMIT.fullmatch(
            require_string(reference, "petta_revision", "reference")):
        fail("manifest reference petta_revision is not a full Git commit")
    if not VERSION.fullmatch(
            require_string(reference, "swipl_version", "reference")):
        fail("manifest reference swipl_version is not a version number")
    cetta = data["cetta"]
    require_string(cetta, "profile", "cetta")
    checked_relative_path(cetta.get("prelude"), "cetta prelude")
    forbidden = data.get("forbidden_stdout")
    if not isinstance(forbidden, list) or not forbidden or not all(
            isinstance(value, str) and value for value in forbidden):
        fail("manifest forbidden_stdout must be a nonempty string list")
    examples = data.get("examples")
    if not isinstance(examples, list) or not examples:
        fail("manifest examples must be a nonempty list")
    names = []
    for example in examples:
        if not isinstance(example, dict):
            fail("manifest example is not an object")
        name = require_string(example, "name", "example")
        names.append(name)
        checked_relative_path(example.get("path"), f"{name} path")
        checked_relative_path(example.get("golden"), f"{name} golden")
        if not HEX_SHA256.fullmatch(example.get("source_sha256", "")):
            fail(f"{name} source_sha256 is not a SHA-256 digest")
        timeout = example.get("timeout_seconds")
        if not isinstance(timeout, int) or timeout <= 0:
            fail(f"{name} timeout_seconds is not a positive integer")
    if names != sorted(names) or len(set(names)) != len(names):
        fail("manifest example names must be unique and sorted")
    return data


def manifest_file(manifest_path: Path, relative: str, field: str) -> Path:
    return manifest_path.parent.joinpath(
        *checked_relative_path(relative, field).parts)


# ---------------------------------------------------------------- sources


def run_git(repository: Path, *arguments: str) -> bytes:
    completed = subprocess.run(
        ["git", "-C", str(repository), *arguments],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if completed.returncode != 0:
        fail(f"git {' '.join(arguments)} failed in {repository}:\n"
             f"{completed.stderr.decode(errors='replace')}")
    return completed.stdout


def fresh_directory(path: Path) -> Path:
    """An empty build directory; a previous one at the path is removed."""
    if path.is_symlink() or (path.exists() and not path.is_dir()):
        fail(f"build directory is not a directory: {path}")
    if path.exists():
        shutil.rmtree(path)
    path.mkdir(parents=True)
    return path


def archive_tree(repository: Path, revision: str, destination: Path,
                 subtree: str = None) -> Path:
    """Extract REVISION (or its SUBTREE) with git archive into DESTINATION,
    a fresh build directory, and return the extracted root."""
    if not repository.is_dir():
        fail(f"repository does not exist: {repository}")
    arguments = ["archive", "--format=tar", revision]
    if subtree is not None:
        arguments.append(str(checked_relative_path(subtree, "subtree")))
    run_git(repository, "cat-file", "-e", f"{revision}^{{commit}}")
    payload = run_git(repository, *arguments)
    fresh_directory(destination)
    with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
        archive.extractall(destination, filter="data")
    root = destination
    if subtree is not None:
        root = destination.joinpath(*PurePosixPath(subtree).parts)
    if not root.is_dir() or not any(root.iterdir()):
        fail(f"{revision} has no files under {subtree or '.'}")
    return root


# ------------------------------------------------------------------- runs


def prepare_example(root: Path, example: dict):
    """Check the materialized example against its pinned digest and write
    its framed copy beside it, where its relative imports resolve."""
    source = root.joinpath(
        *checked_relative_path(example["path"], "example path").parts)
    if not source.is_file():
        fail(f"{example['name']}: {example['path']} is absent")
    payload = source.read_bytes()
    digest = sha256_bytes(payload)
    if digest != example["source_sha256"]:
        fail(f"{example['name']}: source digest {digest}, manifest pins "
             f"{example['source_sha256']}")
    text = payload.decode("utf-8")
    framed_text, kinds = framed(text)
    copy = source.with_name(FRAMED_PREFIX + source.name)
    copy.write_text(framed_text, encoding="utf-8")
    queries = ["!" + form for _, form, query in top_level_forms(text) if query]
    return copy, kinds, queries, representation_queries(text)


def cetta_command(cetta: Path, profile: str, prelude: Path, source: Path):
    return [str(cetta), "--lang", "petta", "--profile", profile,
            str(prelude), str(source)]


def reference_command(petta: Path, source: Path):
    return ["bash", str(petta / "run.sh"), str(source), "--silent"]


def execute(command, cwd: Path, timeout: int) -> dict:
    code, stdout, stderr, timed_out, limited = run_bounded_process(
        command, cwd, dict(os.environ), None, timeout)
    return dict(returncode=code, stdout=stdout, stderr=stderr,
                timed_out=timed_out or limited)


def observation(stdout: str, normalize, roots, kinds):
    """The run's effects and each query's answers, as compare_answers
    decodes a framed run, or None for a run that did not frame."""
    cleaned = semantic_stdout(normalize(stdout, roots[0], tuple(roots[1:])))
    try:
        return observe_framed(cleaned, kinds)
    except ValueError:
        return None


def forbidden_lines(stdout: str, forbidden):
    return [line for line in ANSI_RE.sub("", stdout).splitlines()
            if any(marker in line for marker in forbidden)]


def shorten(text: str, limit: int = 240) -> str:
    text = " ".join(text.split())
    return text if len(text) <= limit else text[:limit - 3] + "..."


def disagreements(kinds, representations, queries, expected, actual):
    """compare_answers' verdict on two runs, with each observation that
    differs named."""
    agreement, reason = compare_completed_runs(kinds, expected, actual,
                                               representations)
    if agreement:
        return []
    problems = [reason]
    before, after = expected.get("observations"), actual.get("observations")
    if before is None or after is None:
        return problems
    if before["effects"] != after["effects"]:
        for index in range(max(len(before["effects"]), len(after["effects"]))):
            want = before["effects"][index:index + 1]
            got = after["effects"][index:index + 1]
            if want != got:
                problems.append(f"effect {index + 1}: expected "
                                f"{shorten(' '.join(want)) or 'nothing'}; "
                                f"got {shorten(' '.join(got)) or 'nothing'}")
                break
    for index, collapse in enumerate(kinds):
        want, got = before["queries"][index], after["queries"][index]
        if not answers_equal(want, got, collapse, representations[index]):
            problems.append(
                f"query {index + 1} {shorten(queries[index], 60)}: expected "
                f"{len(want)} answers {shorten(' | '.join(want))}; got "
                f"{len(got)} {shorten(' | '.join(got))}")
    return problems


def swipl_version() -> str:
    """The version of the swipl the reference's run.sh finds on PATH."""
    swipl = shutil.which("swipl")
    if not swipl:
        fail("swipl is not on PATH")
    return execute([swipl, "--version"], Path.cwd(), 60)["stdout"].strip()


def record(arguments, manifest_path: Path, manifest: dict) -> int:
    required = manifest["reference"]["swipl_version"]
    version = swipl_version()
    numbers = re.search(r"version ([0-9.]+)", version)
    if not numbers or numbers.group(1) != required:
        fail(f"the reference needs SWI-Prolog {required}; "
             f"`swipl --version` says: {version!r}")
    output = arguments.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    chainer = manifest["chainer"]
    root = archive_tree(arguments.chainer_repo.resolve(), chainer["revision"],
                        output / "chainer", chainer["subtree"])
    petta_revision = manifest["reference"]["petta_revision"]
    petta = archive_tree(arguments.petta_repo.resolve(), petta_revision,
                         output / "petta")
    roots = (root, petta, output)
    for example in manifest["examples"]:
        name = example["name"]
        copy, kinds, queries, _ = prepare_example(root, example)
        started = time.monotonic()
        result = execute(reference_command(petta, copy), copy.parent,
                         example["timeout_seconds"])
        seconds = time.monotonic() - started
        (output / f"{name}.stdout").write_text(result["stdout"])
        (output / f"{name}.stderr").write_text(result["stderr"])
        if result["returncode"] != 0 or result["timed_out"]:
            fail(f"reference {name} exited {result['returncode']}"
                 f"{' after its timeout' if result['timed_out'] else ''}:\n"
                 f"{result['stderr'][-2000:]}")
        bad = forbidden_lines(result["stdout"], manifest["forbidden_stdout"])
        if bad:
            fail(f"reference {name} printed forbidden lines: {bad[:3]}")
        observed = observation(result["stdout"], normalize_oracle_stdout,
                               roots, kinds)
        if observed is None:
            fail(f"reference {name}'s run does not frame its "
                 f"{len(kinds)} queries")
        stdout = normalize_stream(result["stdout"], root, roots[1:])
        golden = {
            "schema": GOLDEN_SCHEMA,
            "example": name,
            "source_sha256": example["source_sha256"],
            "recorded_with": {
                "petta_revision": petta_revision,
                "chainer_revision": chainer["revision"],
                "swipl_version": version,
                "date": datetime.date.today().isoformat(),
                "command": ["bash", "PETTA/run.sh",
                            str(PurePosixPath("CHAINER", example["path"])
                                .with_name(copy.name)),
                            "--silent"],
                "working_directory": str(
                    PurePosixPath("CHAINER", example["path"]).parent),
                "note": (
                    "PETTA is `git archive` of petta_revision and CHAINER the "
                    "chainer subtree of `git archive` of chainer_revision; "
                    "the framed copy has a marker query before each query and "
                    "at the end, as tests/support/compare_answers.py frames a "
                    "program.  Reproduce with: python3 "
                    "scripts/petta_chainer_compat.py record --chainer-repo "
                    "PETTACHAINER --petta-repo PETTA_REPOSITORY"),
            },
            "queries": queries,
            "returncode": result["returncode"],
            "stdout": stdout.split("\n"),
            "stderr": normalize_oracle_stderr(result["stderr"], root,
                                              roots[1:]),
        }
        path = manifest_file(manifest_path, example["golden"], "golden")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(golden, indent=2, ensure_ascii=False) +
                        "\n", encoding="utf-8")
        answers = sum(map(len, observed["queries"]))
        print(f"RECORDED: {name}: {len(kinds)} queries, {answers} answers, "
              f"{len(observed['effects'])} effects, {seconds:.1f} s")
    return 0


def load_golden(manifest_path: Path, example: dict) -> dict:
    path = manifest_file(manifest_path, example["golden"], "golden")
    try:
        golden = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        fail(f"cannot read golden {path}: {error}")
    if golden.get("schema") != GOLDEN_SCHEMA or \
            golden.get("example") != example["name"]:
        fail(f"{path} is not the golden of {example['name']}")
    if golden.get("source_sha256") != example["source_sha256"]:
        fail(f"{path} was recorded for another source of {example['name']}")
    return golden


def expected_run(golden: dict, roots, kinds) -> dict:
    """The recorded reference run, as compare_answers takes a run."""
    expected = dict(returncode=golden["returncode"], stderr=golden["stderr"])
    observed = observation("\n".join(golden["stdout"]),
                           normalize_oracle_stdout, roots, kinds)
    if observed is None:
        fail(f"the golden of {golden['example']} does not frame its "
             f"{len(kinds)} queries")
    expected["observations"] = observed
    return expected


def run(arguments, manifest_path: Path, manifest: dict) -> int:
    cetta = arguments.cetta.resolve()
    if not cetta.is_file():
        fail(f"CeTTa binary does not exist: {cetta}")
    output = arguments.out.resolve()
    output.mkdir(parents=True, exist_ok=True)
    chainer = manifest["chainer"]
    root = archive_tree(arguments.chainer_repo.resolve(), chainer["revision"],
                        output / "chainer", chainer["subtree"])
    roots = (root, output)
    prelude = manifest_file(manifest_path, manifest["cetta"]["prelude"],
                            "cetta prelude")
    if not prelude.is_file():
        fail(f"CeTTa prelude is absent: {prelude}")
    results = []
    for example in manifest["examples"]:
        name = example["name"]
        golden = load_golden(manifest_path, example)
        copy, kinds, queries, representations = prepare_example(root, example)
        if golden.get("queries") != queries:
            fail(f"the golden of {name} was recorded for other queries")
        expected = expected_run(golden, roots, kinds)
        started = time.monotonic()
        result = execute(cetta_command(cetta, manifest["cetta"]["profile"],
                                       prelude, copy),
                         copy.parent, example["timeout_seconds"])
        seconds = time.monotonic() - started
        (output / f"{name}.stdout").write_text(result["stdout"])
        (output / f"{name}.stderr").write_text(result["stderr"])
        actual = dict(returncode=result["returncode"],
                      timed_out=result["timed_out"],
                      stderr=normalize_stream(result["stderr"], root,
                                              roots[1:]))
        observed = observation(result["stdout"], normalize_cetta_stdout,
                               roots, kinds)
        if observed is not None:
            actual["observations"] = observed
        problems = [f"forbidden line: {shorten(line)}" for line in
                    forbidden_lines(result["stdout"],
                                    manifest["forbidden_stdout"])]
        if result["timed_out"]:
            problems.append(f"no exit within {example['timeout_seconds']} s")
        elif result["returncode"] != 0:
            problems.append(f"exit status {result['returncode']}")
        if actual["stderr"]:
            problems.append("standard error: " + shorten(actual["stderr"]))
        problems += disagreements(kinds, representations, queries,
                                  expected, actual)
        answers = sum(map(len, expected["observations"]["queries"]))
        print(f"{'FAIL' if problems else 'PASS'}: {name}: {len(kinds)} "
              f"queries, {answers} reference answers, {seconds:.1f} s")
        for problem in problems:
            print(f"  {problem}")
        results.append({"name": name, "agreement": not problems,
                        "seconds": round(seconds, 3), "problems": problems})
    summary = {
        "schema": SCHEMA,
        "chainer_revision": chainer["revision"],
        "petta_revision": manifest["reference"]["petta_revision"],
        "profile": manifest["cetta"]["profile"],
        "cetta_sha256": sha256_bytes(cetta.read_bytes()),
        "results": results,
    }
    (output / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n",
        encoding="utf-8")
    passed = sum(result["agreement"] for result in results)
    verdict = "PASS" if passed == len(results) else "FAIL"
    print(f"{verdict}: PeTTaChainer compatibility "
          f"({passed}/{len(results)} examples)")
    return 0 if verdict == "PASS" else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "--manifest", type=Path,
        default=ROOT / "tests/petta/chainer_compat/manifest.json")
    commands = parser.add_subparsers(dest="command", required=True)
    run_parser = commands.add_parser("run", help="compare CeTTa's runs")
    run_parser.add_argument("--cetta", type=Path, required=True)
    run_parser.add_argument("--chainer-repo", type=Path, required=True)
    run_parser.add_argument("--out", type=Path,
                            default=Path("runtime/petta-chainer-compat"))
    record_parser = commands.add_parser(
        "record", help="record the reference runs as golden files")
    record_parser.add_argument("--chainer-repo", type=Path, required=True)
    record_parser.add_argument("--petta-repo", type=Path, required=True)
    record_parser.add_argument(
        "--out", type=Path,
        default=Path("runtime/petta-chainer-compat-reference"))
    arguments = parser.parse_args()
    manifest_path = arguments.manifest.resolve()
    manifest = load_manifest(manifest_path)
    if arguments.command == "record":
        return record(arguments, manifest_path, manifest)
    return run(arguments, manifest_path, manifest)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CompatFailure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)
