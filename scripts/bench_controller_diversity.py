#!/usr/bin/env python3
"""Qualify small search-control discriminators over one benchmark catalog."""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MANIFEST = ROOT / "benchmarks" / "controller_diversity" / "manifest.tsv"

sys.path.insert(0, str(ROOT / "scripts"))
from petta_machine_stats import (  # noqa: E402
    aggregate_controller_stats,
    aggregate_invocations,
    extract_machine_and_controller_stats,
)
from check_search_controller import metta_list_occurrences  # noqa: E402


REQUIRED_COLUMNS = (
    "id",
    "availability",
    "language",
    "source",
    "observation",
    "niche",
    "contrast",
    "profile",
    "transition_limit",
    "prime",
)
AVAILABILITY = frozenset(("runnable", "asset", "planned"))
PROFILES = frozenset(("-", "extended"))
OBSERVATIONS = frozenset(
    ("ordered-stream", "bounded-prefix", "complete-bag", "first-answer",
     "first-proof", "first-program", "graded-bag")
)
RUNNABLE_IDS = frozenset(
    ("fair-starvation", "order-sensitivity", "prime-shared-frontier",
     "absorbing-once", "once-recursive-first", "finite-prefix-recursive",
     "reverse-prefix-completion", "flat-complete-bag",
     "compression-induction")
)
# What Prime must answer for a row, run with no control named: one source
# witness, a prefix of members of the declared length, the complete bag, or
# the exact answer.  `-` runs no Prime column for the row.
PRIME_CONTRACTS = frozenset(
    ("-", "first-witness", "bounded-prefix", "complete-bag", "exact")
)
CONTINUATION_COMPONENTS = (
    "authority", "terms", "bindings", "control_state",
    "obligations", "readout",
)


def load_manifest(path: Path = DEFAULT_MANIFEST) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle, delimiter="\t")
        if tuple(reader.fieldnames or ()) != REQUIRED_COLUMNS:
            raise ValueError(
                f"unexpected columns: {reader.fieldnames!r}; "
                f"expected {REQUIRED_COLUMNS!r}"
            )
        rows = list(reader)
    if not rows:
        raise ValueError("controller-diversity manifest is empty")
    return rows


def validate_manifest(
    rows: list[dict[str, str]], root: Path = ROOT
) -> None:
    identifiers: set[str] = set()
    runnable: set[str] = set()
    for row in rows:
        identifier = row["id"]
        if not identifier or identifier in identifiers:
            raise ValueError(f"duplicate or empty id: {identifier!r}")
        identifiers.add(identifier)
        if row["availability"] not in AVAILABILITY:
            raise ValueError(
                f"{identifier}: invalid availability {row['availability']!r}"
            )
        if row["observation"] not in OBSERVATIONS:
            raise ValueError(
                f"{identifier}: invalid observation {row['observation']!r}"
            )
        if row["profile"] not in PROFILES:
            raise ValueError(
                f"{identifier}: invalid profile {row['profile']!r}"
            )
        if row["profile"] == "extended" and row["language"] != "petta":
            raise ValueError(
                f"{identifier}: extended profile requires PeTTa"
            )
        try:
            limit = int(row["transition_limit"])
        except ValueError as error:
            raise ValueError(f"{identifier}: non-integral limit") from error
        if limit < 0:
            raise ValueError(f"{identifier}: negative transition limit")
        if row["availability"] != "planned":
            source = root / row["source"]
            if not source.is_file():
                raise ValueError(
                    f"{identifier}: missing repository asset {row['source']!r}"
                )
        if row["prime"] not in PRIME_CONTRACTS:
            raise ValueError(
                f"{identifier}: invalid Prime contract {row['prime']!r}"
            )
        if row["prime"] != "-" and row["availability"] != "runnable":
            raise ValueError(
                f"{identifier}: a Prime contract needs a runnable row"
            )
        if row["availability"] == "runnable":
            runnable.add(identifier)
            if limit == 0:
                raise ValueError(f"{identifier}: runnable row has no limit")
    if runnable != RUNNABLE_IDS:
        raise ValueError(
            f"runnable ids {sorted(runnable)!r} differ from qualified set "
            f"{sorted(RUNNABLE_IDS)!r}"
        )


def _expected(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def _run(
    binary: Path,
    row: dict[str, str],
    controller: str,
    timeout_seconds: float,
    *,
    act_directory: Path | None = None,
    transition_limit: int | None = None,
) -> dict[str, Any]:
    environment = os.environ.copy()
    if controller == "ordinary":
        environment.pop("CETTA_SEARCH_CONTROLLER", None)
    else:
        environment["CETTA_SEARCH_CONTROLLER"] = controller
    environment["CETTA_PETTA_MACHINE_STATS"] = "1"
    environment["CETTA_PETTA_MACHINE_TRANSITION_LIMIT"] = str(
        transition_limit
        if transition_limit is not None else row["transition_limit"]
    )
    if act_directory is None:
        environment.pop("CETTA_SEARCH_ACT_DIR", None)
    else:
        environment["CETTA_SEARCH_ACT_DIR"] = str(act_directory)
    started = time.monotonic_ns()
    command = [str(binary), "--lang", row["language"]]
    if row["profile"] != "-":
        command.extend(("--profile", row["profile"]))
    command.append(str(ROOT / row["source"]))
    process = subprocess.run(
        command,
        cwd=ROOT,
        env=environment,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout_seconds,
        check=False,
    )
    elapsed = time.monotonic_ns() - started
    incomplete = (process.returncode == 1 and not process.stdout and
        "error: observation incomplete: fuel-exhausted\n" in process.stderr and
        row["observation"] in {"first-answer", "bounded-prefix"})
    if process.returncode != 0 and not incomplete:
        raise RuntimeError(
            f"{row['id']} {controller}: exit {process.returncode}\n"
            f"stdout:\n{process.stdout}\nstderr:\n{process.stderr}"
        )
    machine, controller_receipts, ordinary_stderr = (
        extract_machine_and_controller_stats(process.stderr)
    )
    if incomplete:
        ordinary_stderr = ordinary_stderr.replace(
            "error: observation incomplete: fuel-exhausted\n", "")
    if ordinary_stderr:
        raise RuntimeError(
            f"{row['id']} {controller}: unexpected stderr\n{ordinary_stderr}"
        )
    aggregate = aggregate_invocations(machine)
    aggregate.update(
        {
            f"controller_{key}": value
            for key, value in aggregate_controller_stats(
                controller_receipts
            ).items()
        }
    )
    result = {
        "stdout": process.stdout,
        "completion": "fuel-exhausted" if incomplete else "complete",
        "elapsed_ns": elapsed,
        "aggregate": aggregate,
        "controller_receipts": controller_receipts,
    }
    return result


def _run_prime(
    binary: Path, row: dict[str, str], timeout_seconds: float
) -> dict[str, Any]:
    """The row's program under Prime, with no control named."""
    environment = os.environ.copy()
    environment.pop("CETTA_SEARCH_CONTROLLER", None)
    environment.pop("CETTA_SEARCH_ACT_DIR", None)
    started = time.monotonic_ns()
    try:
        process = subprocess.run(
            [str(binary), "--lang", "prime", str(ROOT / row["source"])],
            cwd=ROOT, env=environment, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=timeout_seconds, check=False,
        )
    except subprocess.TimeoutExpired:
        return {"stdout": "", "completion": "timeout",
                "elapsed_ns": time.monotonic_ns() - started, "aggregate": {}}
    if process.returncode != 0:
        raise RuntimeError(
            f"{row['id']} prime: exit {process.returncode}\n"
            f"stdout:\n{process.stdout}\nstderr:\n{process.stderr}"
        )
    return {"stdout": process.stdout, "completion": "complete",
            "elapsed_ns": time.monotonic_ns() - started, "aggregate": {}}


def _prime_results(stdout: str) -> list[list[str]]:
    """The printed result lists of a Prime run, one per query."""
    return [metta_list_occurrences(line) for line in stdout.splitlines()
            if line.startswith("[")]


def _tuple_items(term: str) -> list[str]:
    """The items of one printed tuple, `(a b c)`."""
    if len(term) < 2 or term[0] != "(" or term[-1] != ")":
        raise ValueError(f"not a printed tuple: {term!r}")
    items, depth, start = [], 0, None
    for index, character in enumerate(term[1:-1], start=1):
        if character == "(":
            if depth == 0 and start is None:
                start = index
            depth += 1
        elif character == ")":
            depth -= 1
            if depth == 0 and start is not None:
                items.append(term[start:index + 1])
                start = None
        elif character == " " and depth == 0:
            if start is not None:
                items.append(term[start:index])
                start = None
        elif start is None:
            start = index
    if start is not None:
        items.append(term[start:len(term) - 1])
    return items


_PEANO_ANSWER = re.compile(r"\(answer (\(S )*Z\)*\)")


def _peano_answer(term: str) -> bool:
    """`(answer n)` for a numeral n written with S and Z."""
    if not _PEANO_ANSWER.fullmatch(term):
        return False
    return term.count("(S ") + 1 == term.count(")")


def _lawful_witness(identifier: str, term: str) -> bool:
    if identifier == "absorbing-once":
        return term in _expected(
            "benchmarks/controller_diversity/deep_once.witnesses"
        ).splitlines()
    if identifier == "once-recursive-first":
        return _peano_answer(term)
    if identifier == "compression-induction":
        return term == _expected(
            "benchmarks/controller_diversity/compression_guidance.expected"
        ).strip()
    raise RuntimeError(f"no Prime witnesses for row {identifier!r}")


_PRIME_PREFIX_LENGTH = {"fair-starvation": 13, "finite-prefix-recursive": 2}


def _qualify_prime(row: dict[str, str], prime: dict[str, Any]) -> None:
    """Prime's answer meets the row's observation contract."""
    identifier = row["id"]
    contract = row["prime"]
    if prime["completion"] != "complete":
        raise RuntimeError(f"{identifier} prime: no answer within the timeout")
    results = _prime_results(prime["stdout"])
    if contract == "first-witness":
        if len(results) != 1 or len(results[0]) != 1 or not _lawful_witness(
                identifier, results[0][0]):
            raise RuntimeError(
                f"{identifier} prime: first answer is not one source witness"
            )
    elif contract == "bounded-prefix":
        if len(results) != 1 or len(results[0]) != 1:
            raise RuntimeError(f"{identifier} prime: not one prefix")
        items = _tuple_items(results[0][0])
        if (len(items) != _PRIME_PREFIX_LENGTH[identifier] or
                len(set(items)) != len(items) or
                not all(_peano_answer(item) for item in items)):
            raise RuntimeError(
                f"{identifier} prime: prefix is not distinct members"
            )
    elif contract == "complete-bag":
        expected = _expected(
            "benchmarks/controller_diversity/flat_complete_bag.expected"
        )
        if len(results) != 1 or Counter(results[0]) != Counter(
                expected.splitlines()):
            raise RuntimeError(f"{identifier} prime: bag changed")
    elif contract == "exact":
        expected = _expected(
            "benchmarks/controller_diversity/"
            "reverse_prefix_requires_completion.expected"
        )
        if results != [expected.splitlines()]:
            raise RuntimeError(f"{identifier} prime: answer changed")
    else:
        raise RuntimeError(f"{identifier}: no Prime contract {contract!r}")


def _work_signature(aggregate: dict[str, Any]) -> dict[str, Any]:
    """Remove clocks while retaining every semantic and physical-work count."""
    return {
        key: value
        for key, value in aggregate.items()
        if "elapsed_ns" not in key and not key.startswith("ttfa_ns_")
    }


def _qualify_ordinary_erasure(
    row: dict[str, str],
    ordinary: dict[str, Any],
    inline: dict[str, Any],
) -> None:
    identifier = row["id"]
    if (ordinary["stdout"] != inline["stdout"] or
            ordinary.get("completion") != inline.get("completion")):
        raise RuntimeError(
            f"{identifier}: explicit inline selection changed the stream"
        )
    ordinary_work = _work_signature(ordinary["aggregate"])
    inline_work = _work_signature(inline["aggregate"])
    if ordinary_work != inline_work:
        differing = sorted(
            key for key in ordinary_work.keys() | inline_work.keys()
            if ordinary_work.get(key) != inline_work.get(key)
        )
        raise RuntimeError(
            f"{identifier}: unused controller changed physical work: "
            + ", ".join(differing)
        )


def _qualify(
    row: dict[str, str], ordinary: dict[str, Any],
    inline: dict[str, Any], fifo: dict[str, Any]
) -> None:
    _qualify_ordinary_erasure(row, ordinary, inline)
    identifier = row["id"]
    if identifier == "fair-starvation":
        if inline["stdout"] or inline["completion"] != "fuel-exhausted":
            raise RuntimeError("fair-starvation: DFS unexpectedly emitted")
        expected = _expected(
            "tests/petta/search_controller_fifo_starvation.fifo.expected"
        )
        expected = "(" + " ".join(expected.splitlines()) + ")\n"
        if fifo["stdout"] != expected or fifo["completion"] != "complete":
            raise RuntimeError("fair-starvation: FIFO prefix changed")
        if fifo["aggregate"]["controller_active_fifo"] < 1:
            raise RuntimeError("fair-starvation: FIFO was not admitted")
    elif identifier == "order-sensitivity":
        inline_expected = _expected(
            "tests/petta/search_controller_fifo_order.expected"
        )
        fifo_expected = _expected(
            "tests/petta/search_controller_fifo_order.fifo.expected"
        )
        if inline["stdout"] != inline_expected or fifo["stdout"] != fifo_expected:
            raise RuntimeError("order-sensitivity: pinned stream changed")
        if inline["stdout"] == fifo["stdout"]:
            raise RuntimeError("order-sensitivity: streams no longer differ")
        if Counter(inline["stdout"].splitlines()) != Counter(
            fifo["stdout"].splitlines()
        ):
            raise RuntimeError("order-sensitivity: occurrence bags differ")
    elif identifier == "prime-shared-frontier":
        inline_expected = _expected(
            "tests/prime/search_controller_frontier.expected"
        )
        fifo_expected = _expected(
            "tests/prime/search_controller_frontier.fifo.expected"
        )
        if (inline["stdout"] != inline_expected or
                fifo["stdout"] != fifo_expected):
            raise RuntimeError("prime-shared-frontier: exact stream changed")
        if fifo["aggregate"]["controller_active_fifo"] < 1:
            raise RuntimeError("prime-shared-frontier: FIFO was not admitted")
    elif identifier == "absorbing-once":
        expected = _expected(
            "benchmarks/controller_diversity/deep_once.expected"
        )
        if inline["stdout"] != expected:
            raise RuntimeError(
                "absorbing-once: authored-order first answer changed"
            )
        lawful_witnesses = {
            line
            for line in _expected(
                "benchmarks/controller_diversity/deep_once.witnesses"
            ).splitlines()
            if line
        }
        fifo_witnesses = fifo["stdout"].splitlines()
        if len(fifo_witnesses) != 1 or fifo_witnesses[0] not in (
            lawful_witnesses
        ):
            raise RuntimeError(
                "absorbing-once: controlled first answer was not a "
                "source witness"
            )
        if fifo["aggregate"]["controller_expansions"] < 1:
            raise RuntimeError(
                "absorbing-once: first-witness frontier was not exercised"
            )
        if fifo["aggregate"]["controller_answers"] != 1:
            raise RuntimeError(
                "absorbing-once: first-witness scope leaked a sibling"
            )
    elif identifier == "once-recursive-first":
        expected = _expected(
            "benchmarks/controller_diversity/once_recursive_first.expected"
        )
        if inline["stdout"] or inline["completion"] != "fuel-exhausted":
            raise RuntimeError(
                "once-recursive-first: bounded inline descent unexpectedly "
                "found a witness"
            )
        if fifo["stdout"] != expected:
            raise RuntimeError(
                "once-recursive-first: controlled first witness changed"
            )
        if fifo["aggregate"]["controller_active_fifo"] < 1 or fifo[
            "aggregate"
        ]["controller_expansions"] < 1:
            raise RuntimeError(
                "once-recursive-first: controlled frontier was not active"
            )
        if fifo["aggregate"]["controller_answers"] != 1:
            raise RuntimeError(
                "once-recursive-first: first-witness contraction failed"
            )
    elif identifier == "finite-prefix-recursive":
        expected = _expected(
            "benchmarks/controller_diversity/"
            "finite_prefix_recursive.expected"
        )
        inline_expected = _expected(
            "benchmarks/controller_diversity/finite_prefix_recursive.inline.expected"
        )
        if (inline["stdout"] != inline_expected or
                inline["completion"] != "fuel-exhausted"):
            raise RuntimeError(
                "finite-prefix-recursive: bounded inline result changed"
            )
        if fifo["stdout"] != expected:
            raise RuntimeError(
                "finite-prefix-recursive: exact controlled prefix changed"
            )
        if fifo["aggregate"]["controller_active_fifo"] < 1 or fifo[
            "aggregate"
        ]["controller_expansions"] < 1:
            raise RuntimeError(
                "finite-prefix-recursive: controlled frontier was not active"
            )
        if fifo["aggregate"]["controller_answers"] != 2:
            raise RuntimeError(
                "finite-prefix-recursive: source did not stop at the "
                "declared prefix"
            )
    elif identifier == "reverse-prefix-completion":
        expected = _expected(
            "benchmarks/controller_diversity/"
            "reverse_prefix_requires_completion.expected"
        )
        if inline["stdout"] != expected or fifo["stdout"] != expected:
            raise RuntimeError(
                "reverse-prefix-completion: selected result changed"
            )
        # A directive runs in the machine too and adds an answer of its own.
        if inline["aggregate"]["answers"] < 3 or fifo[
            "aggregate"
        ]["controller_answers"] != 3:
            raise RuntimeError(
                "reverse-prefix-completion: source was contracted before "
                "the order transformation completed"
            )
    elif identifier == "flat-complete-bag":
        expected = _expected(
            "benchmarks/controller_diversity/flat_complete_bag.expected"
        )
        expected_bag = Counter(expected.splitlines())
        if Counter(inline["stdout"].splitlines()) != expected_bag:
            raise RuntimeError("flat-complete-bag: inline bag changed")
        if Counter(fifo["stdout"].splitlines()) != expected_bag:
            raise RuntimeError("flat-complete-bag: FIFO bag changed")
        if fifo["aggregate"]["controller_active_fifo"] < 1:
            raise RuntimeError("flat-complete-bag: FIFO was not admitted")
        if fifo["aggregate"]["controller_expansions"] < 1:
            raise RuntimeError("flat-complete-bag: no frontier work measured")
    else:
        raise RuntimeError(f"no qualifier for runnable row {identifier!r}")


def _qualify_compression(
    baseline: dict[str, Any],
    training: dict[str, Any],
    advised: dict[str, Any],
) -> None:
    golden = _expected(
        "benchmarks/controller_diversity/compression_guidance.expected"
    )
    if baseline["stdout"] or baseline["completion"] != "fuel-exhausted":
        raise RuntimeError(
            "compression-induction: fresh bounded ratio unexpectedly found "
            "the oldest successful branch"
        )
    if training["stdout"] != golden or training["completion"] != "complete":
        raise RuntimeError(
            "compression-induction: generous training did not find the "
            "successful branch exactly once"
        )
    if advised["stdout"] != golden or advised["completion"] != "complete":
        raise RuntimeError(
            "compression-induction: learned bounded run missed the "
            "successful branch"
        )
    receipts = advised["controller_receipts"]
    if len(receipts) != 1:
        raise RuntimeError(
            "compression-induction: advised run has no unique receipt"
        )
    receipt = receipts[0]
    if receipt.get("advisor") != "incremental-compression" or int(
        receipt.get("compression_ranking_applied", 0)
    ) == 0:
        raise RuntimeError(
            "compression-induction: auto did not apply receipted guidance"
        )
    if int(receipt.get("compression_model_store_failures", 0)) != 0:
        raise RuntimeError(
            "compression-induction: learned model failed persistence"
        )
    if int(receipt.get("act_profile_store_failures", 0)) != 0:
        raise RuntimeError(
            "compression-induction: controller profile failed persistence"
        )


def _result(
    identifier: str,
    controller: str,
    samples: list[dict[str, Any]],
) -> dict[str, Any]:
    aggregates = [sample["aggregate"] for sample in samples]
    def median(key: str) -> int:
        return int(statistics.median(
            aggregate.get(key, 0) for aggregate in aggregates
        ))

    result = {
        "id": identifier,
        "controller": controller,
        "completion": sorted({sample.get("completion", "unobserved") for sample in samples}),
        "runs": len(samples),
        "elapsed_ns": int(statistics.median(
            sample["elapsed_ns"] for sample in samples
        )),
        "transitions": median("transitions"),
        "answers": median("answers"),
        "expansions": median("controller_expansions"),
        "expansion_attempts": median(
            "owned_continuation_expansion_attempts"
        ),
        "expansion_unsupported": median(
            "owned_continuation_expansion_unsupported"
        ),
        "successors": median("controller_successors"),
        "max_frontier": median("controller_max_frontier"),
        "atom_bytes_captured": median(
            "owned_continuation_atom_bytes_captured"
        ),
        "vector_bytes_captured": median(
            "owned_continuation_vector_bytes_captured"
        ),
        "heap_collections": median("heap_collections"),
        "heap_collection_elapsed_ns": median(
            "heap_collection_elapsed_ns"
        ),
        "heap_bytes_reclaimed": median("heap_bytes_reclaimed"),
        "binding_entries_discarded": median(
            "binding_entries_discarded"
        ),
        "max_heap_live_bytes": median("max_heap_live_bytes"),
        "max_binding_entries": median("max_binding_entries"),
        "capture_elapsed_ns": median(
            "controller_capture_elapsed_ns"
        ),
        "restore_elapsed_ns": median(
            "controller_restore_elapsed_ns"
        ),
        "expansion_elapsed_ns": median(
            "controller_expansion_elapsed_ns"
        ),
        "reclamation_attempts": median(
            "controller_reclamation_attempts"
        ),
        "reclamation_applied": median(
            "controller_reclamation_applied"
        ),
        "reclamation_deferred": median(
            "controller_reclamation_deferred"
        ),
        "reclamation_failures": median(
            "controller_reclamation_failures"
        ),
        "reclamation_elapsed_ns": median(
            "controller_reclamation_elapsed_ns"
        ),
        "reclamation_shared_bytes_reclaimed": median(
            "controller_reclamation_shared_bytes_reclaimed"
        ),
        "reclamation_shared_bytes_before": median(
            "controller_reclamation_shared_bytes_before"
        ),
        "reclamation_shared_bytes_after": median(
            "controller_reclamation_shared_bytes_after"
        ),
        "frontier_shared_bytes": median(
            "controller_max_frontier_shared_bytes"
        ),
        "frontier_exclusive_bytes": median(
            "controller_max_frontier_exclusive_bytes"
        ),
        "frontier_control_bytes": median(
            "controller_max_frontier_control_bytes"
        ),
        "compression_advisor": median(
            "controller_advisor_incremental_compression"
        ),
        "compression_ranking_applied": median(
            "controller_compression_ranking_applied"
        ),
        "compression_model_observations": median(
            "controller_compression_model_observations"
        ),
        "compression_model_updates": median(
            "controller_compression_model_updates"
        ),
        "act_profile_store_failures": median(
            "controller_act_profile_store_failures"
        ),
        "compression_model_store_failures": median(
            "controller_compression_model_store_failures"
        ),
        "compression_ranking_elapsed_ns": median(
            "controller_compression_ranking_elapsed_ns"
        ),
        "compression_model_bytes": median(
            "controller_compression_model_bytes"
        ),
        "compression_lineage_bytes": median(
            "controller_max_compression_lineage_bytes"
        ),
        "compression_working_bytes": median(
            "controller_max_compression_working_bytes"
        ),
    }
    for component in CONTINUATION_COMPONENTS:
        result[f"{component}_shared_bytes"] = median(
            f"controller_max_frontier_{component}_shared_bytes"
        )
        result[f"{component}_exclusive_bytes"] = median(
            f"controller_max_frontier_{component}_exclusive_bytes"
        )
    return result


def run_current(
    binary: Path,
    rows: list[dict[str, str]],
    runs: int,
    timeout_seconds: float,
) -> list[dict[str, Any]]:
    # Prime is opt-in (ENABLE_LANG_PRIME=1): its workloads run in a binary built with it.
    prime = subprocess.run([str(binary), "--lang", "prime", "-e", "!(+ 1 2)"], capture_output=True)
    prime_built = b"Prime is not built into this binary" not in prime.stderr
    results: list[dict[str, Any]] = []
    for row in rows:
        if row["availability"] != "runnable":
            continue
        if row["language"] == "prime" and not prime_built:
            continue
        if row["id"] == "compression-induction":
            baseline_samples: list[dict[str, Any]] = []
            advised_samples: list[dict[str, Any]] = []
            runtime_directory = ROOT / "runtime"
            runtime_directory.mkdir(exist_ok=True)
            for _ in range(runs):
                with tempfile.TemporaryDirectory(
                    prefix="compression-fresh-", dir=runtime_directory
                ) as fresh_name, tempfile.TemporaryDirectory(
                    prefix="compression-learned-", dir=runtime_directory
                ) as learned_name:
                    fresh_directory = Path(fresh_name)
                    learned_directory = Path(learned_name)
                    baseline = _run(
                        binary, row, "ratio:16", timeout_seconds,
                        act_directory=fresh_directory,
                    )
                    training = _run(
                        binary, row, "ratio:16", timeout_seconds,
                        act_directory=learned_directory,
                        transition_limit=256,
                    )
                    advised = _run(
                        binary, row, "auto", timeout_seconds,
                        act_directory=learned_directory,
                    )
                    _qualify_compression(baseline, training, advised)
                    baseline_samples.append(baseline)
                    advised_samples.append(advised)
            results.append(_result(
                row["id"], "ratio:16-fresh", baseline_samples
            ))
            results.append(_result(
                row["id"], "auto:compression", advised_samples
            ))
            continue
        samples: dict[str, list[dict[str, Any]]] = {
            "ordinary": [],
            "inline-depth-first": [],
            "fifo": [],
        }
        for run_index in range(runs):
            controllers = ("ordinary", "inline-depth-first", "fifo")
            offset = run_index % len(controllers)
            order = controllers[offset:] + controllers[:offset]
            for controller in order:
                samples[controller].append(
                    _run(binary, row, controller, timeout_seconds)
                )
        _qualify(
            row,
            samples["ordinary"][0],
            samples["inline-depth-first"][0],
            samples["fifo"][0],
        )
        for controller, controller_samples in samples.items():
            results.append(_result(
                row["id"], controller, controller_samples
            ))
    for row in rows:
        if row["availability"] != "runnable" or row["prime"] == "-" or not prime_built:
            continue
        prime_samples = [_run_prime(binary, row, timeout_seconds)
                         for _ in range(runs)]
        _qualify_prime(row, prime_samples[0])
        results.append(_result(row["id"], "prime", prime_samples))
    return results


def print_results(results: list[dict[str, Any]]) -> None:
    component_columns = tuple(
        column
        for component in CONTINUATION_COMPONENTS
        for column in (
            f"{component}_shared_bytes",
            f"{component}_exclusive_bytes",
        )
    )
    columns = (
        "id", "controller", "completion", "runs", "elapsed_ns", "transitions", "answers",
        "expansions", "expansion_attempts", "expansion_unsupported",
        "successors", "max_frontier", "atom_bytes_captured",
        "vector_bytes_captured", "heap_collections",
        "heap_collection_elapsed_ns", "heap_bytes_reclaimed",
        "binding_entries_discarded", "max_heap_live_bytes",
        "max_binding_entries", "capture_elapsed_ns",
        "restore_elapsed_ns", "expansion_elapsed_ns",
        "reclamation_attempts", "reclamation_applied",
        "reclamation_deferred",
        "reclamation_failures", "reclamation_elapsed_ns",
        "reclamation_shared_bytes_reclaimed",
        "reclamation_shared_bytes_before",
        "reclamation_shared_bytes_after",
        "frontier_shared_bytes", "frontier_exclusive_bytes",
        "frontier_control_bytes",
    ) + component_columns + (
        "compression_advisor",
        "compression_ranking_applied", "compression_model_observations",
        "compression_model_updates", "act_profile_store_failures",
        "compression_model_store_failures",
        "compression_ranking_elapsed_ns", "compression_model_bytes",
        "compression_lineage_bytes", "compression_working_bytes",
    )
    print("\t".join(columns))
    for result in results:
        print("\t".join(str(result[column]) for column in columns))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--run-current", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=30.0)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    rows = load_manifest(args.manifest)
    validate_manifest(rows)
    if not args.run_current:
        print("\t".join(REQUIRED_COLUMNS))
        for row in rows:
            print("\t".join(row[column] for column in REQUIRED_COLUMNS))
        return 0
    if args.cetta is None:
        parser.error("--run-current requires --cetta")
    results = run_current(
        args.cetta.resolve(), rows, args.runs, args.timeout
    )
    print_results(results)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
