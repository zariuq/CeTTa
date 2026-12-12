"""Conservative, explicit ownership for the iteration suite.

The iteration plan combines per-area and cross-dialect checks. Changes
to the build, runner or unowned inputs need a complete run. A focused
result never certifies the release suite.
"""
from __future__ import annotations

import fnmatch
import os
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
    (("lib/*.metta",), ("test", "test-main-corpus", "test-lib-*", "test-*-library*",
                        "test-petta-semantics", "test-he-contract-suite",
                        "test-prime-fast-fixtures")),
    (("src/eval_he_*.inc", "src/eval_he_boundary.h"),
     HE + ("test", "test-symbol-holder-census")),
    (("tests/support/check_ordinary_performance.py",),
     ("test-ordinary-performance-rule", "test-ordinary-performance")),
    (("tests/support/check_list_numeric_sequences.py",),
     ("test-list-numeric-sequences",)),
    (("tests/support/check_sequence_call_contract.py",),
     ("test-sequence-call-contract",)),
    (("tests/support/check_ready_call_protocol.py",),
     ("test-ready-call-protocol",)),
    (("tests/support/test_he_*.py",), HE),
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
    from cetta_suite_readiness import closure, is_gate
    prerequisites, recipes, phony, _ = database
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
        area = {gate for gate in owners if any(fnmatch.fnmatchcase(gate, p) for p in patterns)}
        if not area:
            return stages, f"no bounded ownership for {path}"
        selected.update(area)
        # In addition to area owners, keep rules mentioning the file
        # explicitly. An expected-output change also affects its program.
        files = {path}
        if path.endswith(".expected"):
            files.add(path[:-len(".expected")] + ".metta")
        for gate in owners:
            if any(name in prerequisites.get(gate, ()) or name in recipes.get(gate, "")
                   for name in files):
                selected.add(gate)
    result = {}
    for stage, roots in stages.items():
        chosen = [g for g in roots if g in selected]
        chosen += sorted(g for g in selected if owners.get(g) == stage and g not in roots)
        result[stage] = chosen
    return result, None


def changed_plan(root, revision, stages, database, previous):
    base, paths = changed_paths(root, revision)
    plan, reason = affected(paths, stages, database, previous)
    print(f"CHANGES {base}: {len(paths)} file{'s' if len(paths) != 1 else ''}", flush=True)
    for path in paths:
        print(f"  {path!r}")
    if reason:
        print(f"FULL suite: {reason}", flush=True)
    else:
        print("ITERATION: all performance gates, affected checks and previous failures",
              flush=True)
    return plan, dict(base=base, paths=paths, fallback=reason,
                      check_profiles=(any(p.startswith(("src/", "lib/")) for p in paths)
                                      or previous.get("test-profiles", ("",))[0] == "fail"))
