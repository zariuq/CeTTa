"""Conservative, explicit ownership for the iteration suite.

The iteration plan combines per-area and cross-dialect checks. Changes
to the build, runner or unowned inputs need a complete run. A focused
result never certifies the release suite.
"""
from __future__ import annotations

import fnmatch
import hashlib
import json
import os
import re
import subprocess


def changed_paths(root, revision):
    """Include both sides of renames, staged, unstaged and untracked files."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.PIPE)

    try:
        base = git("rev-parse", "--verify", "--end-of-options",
                   revision + "^{commit}").decode().strip()
        tracked = git("diff", "--no-ext-diff", "--no-renames", "--name-only",
                      "-z", base, "--")
        new = git("ls-files", "-z", "--others", "--exclude-standard")
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL: cannot identify changes since {revision}: {error}") from error
    return base, sorted({os.fsdecode(p) for p in (tracked + new).split(b"\0") if p})


# Include the callers which cross dialect or stage boundaries, even when
# they are normally prerequisites of a larger gate. Additions under a
# wildcard automatically join their area.
HE = ("test-he-*", "test-ai-he-*", "test-list-numeric-sequences",
      "test-ready-call-protocol", "test-sequence-call-contract",
      "test-native-conditional-context", "test-shared-return-producer",
      "test-typed-*", "test-main-corpus")
# Shared evaluation reaches all three dialects. Exercise the normal
# conformance programs, the HE contracts, the PeTTa semantic suite, direct
# and prepared routes and the source-specific checks for each machine.
EVALUATION = HE + (
    "test", "test-ai-native-returns", "test-oem-native-returns",
    "test-petta-semantics", "test-petta-typed-*", "test-prime-normal-fixtures",
    "test-prime-need-*", "test-prime-scope-library-spellings", "test-prepared-*",
    "test-open-query-bodies", "test-petta-dispatch-memo", "test-admission-fixture-law",
    "test-open-equation-*", "test-eval-gc-adversarial", "test-symbol-holder-census",
)
AREAS = (
    (("src/eval.c",), EVALUATION),
    (("src/petta_search_machine.c", "src/open_equation_machine.c"),
     EVALUATION + ("test-petta-search-machine", "test-petta-oem-*",
                   "test-search-controller", "test-controller-diversity")),
    (("src/prepared_pure_machine.c",),
     EVALUATION + ("test-petta-prepared-*", "test-petta-*prepared", "test-petta-oem-*")),
    (("src/space.c",), EVALUATION + (
        "test-space-*", "test-*-space-*", "test-native-query*", "test-pattern-*",
        "test-indexed-space-api", "test-persistent-space-api", "test-prime-fast-fixtures")),
    (("lib/*.metta", "lib/prime/*", "src/stdlib_blob.h"),
     ("test", "test-main-corpus", "test-lib-*", "test-library-*", "test-*-library*",
      "test-stdlib-*", "test-petta-semantics", "test-he-contract-suite",
      "test-prime-scope*", "test-prime-normal-fixtures", "test-prime-fast-fixtures")),
    (("lib/prime/*", "lib/stdlib.metta", "src/stdlib_blob.h"),
     ("test-prime-examples", "test-prime-large-examples")),
    (("src/eval_he_*.inc", "src/eval_he_boundary.h"),
     HE + ("test", "test-symbol-holder-census")),
    (("tests/he/*", "tests/he_*", "tests/test_he_*"), HE),
    (("tests/test_range_repeat_atom_syntax.*",),
     ("test-main-corpus", "test-list-numeric-sequences", "test-sequence-call-contract")),
    (("tests/petta/*",), ("test-petta-*", "test-admission-fixture-law-corpus",
                          "test-open-query-bodies-corpus", "test")),
    (("tests/prime/conformance/*", "tests/prime/practical/*"),
     ("test-prime-fast-fixtures", "test-prime-normal-fixtures")),
    (("examples/prime/*.metta", "examples/prime/*.expected"),
     ("test-prime-examples", "test-prime-large-examples", "test-prime-fast-fixtures")),
)


def affected(paths, stages, database, previous):
    """Select an area, its directly named consumers and old failures.

    The return value also says why the choice was made. Unknown paths,
    missing owners and a clean comparison all widen it to the full suite.
    """
    from cetta_suite_readiness import PRIME_BUILD, closure, is_gate
    prerequisites, recipes, phony, _ = database

    def rules(gate):
        """The gate and, when it runs in the build with Prime, the checks
        it runs there, which this build's rules name too."""
        plain = gate.removeprefix(PRIME_BUILD)
        return {gate} if plain == gate else {plain} | {
            child for child in closure(prerequisites, plain) if is_gate(child, phony)}
    if not paths:
        return stages, "no changed paths"
    owners = {}
    for stage, roots in stages.items():
        # Nested checks can run on their own just as with SUITE_TARGETS.
        for gate in roots:
            owners.setdefault(gate, stage)
    for stage, roots in stages.items():
        for gate in roots:
            for child in closure(prerequisites, gate):
                if is_gate(child, phony) and child.startswith(("test-", "check-")):
                    owners.setdefault(child, stage)
    selected = set(stages["asymptotic"])
    selected.update(gate for gate in owners
                    if previous.get(gate, ("",))[0] in ("fail", "blocked"))
    for path in paths:
        patterns = [p for matches, gates in AREAS if any(
                    fnmatch.fnmatchcase(path, glob) for glob in matches) for p in gates]
        area = {gate for gate in owners if any(
            fnmatch.fnmatchcase(name, p) for name in rules(gate) for p in patterns)}
        if not area:
            return stages, f"no bounded ownership for {path}"
        selected.update(area)
        # In addition to area owners, keep rules mentioning the file
        # explicitly. An expected-output change also affects its program.
        files = {path}
        if path.endswith(".expected"):
            files.add(path[:-len(".expected")] + ".metta")
        for gate in owners:
            if any(name in prerequisites.get(rule, ()) or name in recipes.get(rule, "")
                   for rule in rules(gate) for name in files):
                selected.add(gate)
    result = {}
    for stage, roots in stages.items():
        chosen = [g for g in roots if g in selected]
        chosen += sorted(g for g in selected if owners.get(g) == stage and g not in roots)
        result[stage] = chosen
    return result, None


# These use the ordinary configuration and have private mutation products
# or a read-only scan of the translation units. In an iteration they can
# start as soon as the shared correctness prebuild finishes.
INDEPENDENT_CHECKS = {
    "test-symbol-holder-census", "test-prime-native-proof-search-mutations",
    "test-open-equation-read-ahead-mutants",
}


def overlap_independent_checks(plan):
    if not plan["correctness"]:
        return
    separate = []
    for gate in plan["comprehensive"]:
        if gate in INDEPENDENT_CHECKS:
            plan["correctness"].append(gate)
        else:
            separate.append(gate)
    plan["comprehensive"] = separate


def clean_revision(root):
    """Only a clean qualification can identify failures on a comparison base."""
    try:
        if subprocess.check_output(["git", "status", "--porcelain"], cwd=root,
                                   stderr=subprocess.DEVNULL):
            return None
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root,
                                       stderr=subprocess.DEVNULL, text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def baseline_path(state, revision, database):
    # The expanded engine prerequisite carries the build configuration.
    inputs = database[0].get("test-ordinary-performance", [])
    config = hashlib.sha256(json.dumps(inputs).encode()).hexdigest()[:16]
    return state / f"base-{revision}-{config}.json"


def record_baseline(root, state, revision, database, summary):
    """Keep the original diagnostic for comparison. Never cache a test pass."""
    from cetta_suite_readiness import gate_log
    if not revision or not summary["complete"] or clean_revision(root) != revision:
        return
    failures = {}
    for stage in summary["stages"]:
        for gate in stage["failed"]:
            log = gate_log(state, gate)
            if log.is_file() and any(line.startswith(b"FAIL:") for line in log.read_bytes().splitlines()):
                failures[gate] = digest(log)
    path = baseline_path(state, revision, database)
    data = dict(failures=failures, stdlib=digest(root / "src/stdlib_blob.h"))
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, sort_keys=True) + "\n")
    tmp.replace(path)


def changed_plan(root, revision, stages, database, previous):
    from cetta_suite_readiness import PRIME_BUILD, gate_log
    base, paths = changed_paths(root, revision)
    state = root / "runtime/main-readiness/suite"
    saved = baseline_path(state, base, database)
    reference = json.loads(saved.read_text()) if saved.is_file() else {}
    # The generated payload is gitignored. Its authored input lib/stdlib.metta
    # already selects these gates on a checkout without a prior qualification.
    blob = "src/stdlib_blob.h"
    if reference and reference["stdlib"] != digest(root / blob) and blob not in paths:
        paths.append(blob)
    # A prior failure can only be outside the scope if its complete log
    # still matches the failure recorded on this base. Changed diagnostics,
    # interrupted builds and failures with no baseline are retried.
    known = {g for g, failure in reference.get("failures", {}).items()
             if previous.get(g, ("",))[0] == "fail" and
             digest(gate_log(state, g)) == failure}
    retry = {g: value for g, value in previous.items() if g not in known}
    plan, reason = affected(paths, stages, database, retry)
    profiles = (any(p.startswith(("src/", "lib/")) for p in paths)
                or retry.get("test-profiles", ("",))[0] == "fail")
    # Prime dispatch also lives in the shared evaluator. Inspect the changed
    # lines and their enclosing function names as well as dedicated paths.
    if not reason and "src/eval.c" in paths:
        diff = subprocess.check_output(["git", "diff", "--no-ext-diff", "-U0",
                                        base, "--", "src/eval.c"], cwd=root)
        if re.search(rb"prime", diff, re.I):
            for stage in stages:
                for gate in stages[stage]:
                    if gate not in plan[stage] and gate.removeprefix(PRIME_BUILD) in (
                            "test-prime-fast-fixtures", "test-prime-examples",
                            "test-prime-large-examples"):
                        plan[stage].append(gate)
    outside = [] if reason else sorted(known.difference(*plan.values(),
                                                        ["test-profiles"] if profiles else []))
    print(f"CHANGES {base}: {len(paths)} file{'s' if len(paths) != 1 else ''}", flush=True)
    for path in paths:
        print(f"  {path!r}")
    if reason:
        print(f"FULL suite: {reason}", flush=True)
    else:
        overlap_independent_checks(plan)
        for gate in outside:
            print(f"BASELINE FAIL outside this change: {gate}", flush=True)
        print("ITERATION: all performance gates, affected checks and new failures",
              flush=True)
    return plan, dict(base=base, paths=paths, fallback=reason,
                      baseline_failures_outside_scope=outside, check_profiles=profiles)
