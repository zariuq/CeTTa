"""Schedule independent suite gates, accounting for nested work and memory.

Estimates only affect when a gate starts. A gate larger than the planning
budget runs alone. The enclosing job's resource limits always apply.
"""
from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import time

MIB = 1024 * 1024


def cpu_jobs():
    """Leave a hardware thread per pair available for other work."""
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()
    return max(1, (cpus or 1) // 2)


def memory_budget(requested=None):
    """Allow for other users and for headroom below a cgroup ceiling."""
    limits = [requested] if requested else []
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                limits.append(int(line.split()[1]) * 3 // (4 * 1024))
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                root = Path("/sys/fs/cgroup")
                scope = root / line[3:].lstrip("/")
                while scope != root and root in scope.parents:
                    path = scope / "memory.max"
                    if path.exists():
                        value = path.read_text().strip()
                        if value.isdigit():
                            limits.append(int(value) * 9 // (10 * MIB))
                    scope = scope.parent
    except (OSError, ValueError):
        pass
    return max(1, min(limits)) if limits else None


def tree_rss(pid):
    """Approximate resident MiB for this make and its living descendants.

    Read only our process tree. Include children started by worker threads.
    Summed RSS can count shared pages more than once. wait4 also records the
    largest individual child, including short programs between samples.
    """
    seen, pending, pages = set(), [str(pid)], 0
    while pending:
        child = pending.pop()
        if child in seen:
            continue
        seen.add(child)
        root = Path("/proc") / child
        try:
            pages += int((root / "statm").read_text().split()[1])
            for tid in (root / "task").iterdir():
                try:
                    pending.extend((tid / "children").read_text().split())
                except OSError:
                    pass  # thread exited
        except (OSError, ValueError, IndexError):
            pass  # child exited or no procfs
    return (pages * os.sysconf("SC_PAGE_SIZE") + MIB - 1) // MIB


# Scheduling hints for a checkout with no previous measurements. These
# are estimates in MiB, never test limits. A cache-hit census can be tiny
# and the next header change can force a complete Clang AST walk.
MEMORY_HINTS = {
    "test-symbol-holder-census": 13000,
    "test-prime-large-examples": 6144,
    "test-prime-examples": 2048,
    "test-prime-fast-fixtures": 2048,
    "test-open-query-bodies-corpus": 15360,
    "test-admission-fixture-law-corpus": 16384,
    "test-petta-dispatch-memo-corpus": 15360,
    "test-petta-search-machine": 2048,
    "test-lib-math-binary64-roundtrip": 6656,
    "test-bindings-lookup-index": 1024,
    "test-he-lazy-selection": 1792,
    "test-he-type-judgments": 768,
    "test-main-corpus": 1024,
    "test": 1024,
}

# Front-load long checks even on the first run in a new checkout.
LONG_GATES = (
    "test-symbol-holder-census", "test-prime-fast-fixtures",
    "test-prime-large-examples", "test-open-query-bodies-corpus",
    "test-admission-fixture-law-corpus", "test-petta-dispatch-memo-corpus",
    "test-bindings-lookup-index-mutations", "test-petta-search-machine",
    "test-he-lazy-selection", "test-bindings-lookup-index",
    "test-megalodon-core", "test-json-gslt", "test-petta-semantics",
    "test-prime-first-answer-fair", "test", "test-main-corpus",
)
CORPUS_WORKERS = {"test-petta-dispatch-memo-corpus", "test-admission-fixture-law-corpus",
                  "test-open-query-bodies-corpus"}


@dataclass(frozen=True)
class Job:
    name: str
    slots: int = 1
    memory: int = 0
    build: bool = False
    locks: frozenset[str] = frozenset()


def job_for(name, jobs, builds, peaks):
    """Price sub-makes against the same CPU pool as individual checks."""
    slots, locks = 1, set()
    if name in builds:
        # Configurations share generated inputs. Parallelize the compilation
        # of each one, never their writers against one another.
        # A first build typically has hundreds of independent source
        # files. Incremental builds leave room for a sweep and other work.
        slots = (jobs + 2) // 3 if peaks.get(name) else max(1, jobs // 2)
        locks.add("configuration")
    elif name in CORPUS_WORKERS:
        # Each of the three routes visits the same high-water fixture.
        # Give each more workers internally, but never overlap the sweeps.
        locks.add("petta-corpus")
        slots = min(jobs, max(2, (jobs + 2) // 3))
    elif name in {"test-he-lazy-selection", "test-prepared-pure-native",
                  "test-program-sizes"}:
        slots = min(jobs, 3)
    elif name in {"test-prime-fast-fixtures", "test-symbol-holder-census",
                  "test-data-beside-functions", "test-transform-values"}:
        slots = min(jobs, 2)
    elif name in {"test-prime-examples", "test-profiles"}:
        slots = min(jobs, 4)
    elif name == "test-prime-large-examples":
        # Each worker compares one candidate to its own baseline.
        slots = jobs
    if (name.startswith(("test-tptp-", "check-tptp-", "prepare-tptp-")) or
            name == "test-grammar-native-only"):
        # These checks can rewrite or copy the same compact manifest.
        locks.add("compact-morphism")
    estimate = MEMORY_HINTS.get(name, 640 * slots if name in builds else 256)
    measured = peaks.get(name, 0)
    # The long-lived PeTTa workers span many samples, with a conservative
    # floor even on a cache hit. Give short processes more sampling margin.
    reserve = (measured * 11 + 9) // 10 if name in CORPUS_WORKERS else (measured * 5 + 3) // 4
    return Job(name, slots, max(estimate, reserve),
               name in builds, frozenset(locks))


def ordered_jobs(names, builds, jobs, last, peaks):
    def priority(gate):
        result, seconds = last.get(gate, ("", 0.0))
        if gate in ("test-he-lazy-selection", "test-he-type-judgments"):
            # A change in the evaluator can turn a link into a full compile.
            seconds = max(seconds, 60)
        if not seconds and gate in LONG_GATES:
            seconds = len(LONG_GATES) - LONG_GATES.index(gate)
        return (gate != "test-ordinary-performance", gate != "test-prime-large-examples",
                gate not in builds, result not in ("fail", "blocked"), -seconds)
    return [job_for(name, jobs, builds, peaks) for name in sorted(names, key=priority)]


def choose(pending, active, slots, memory):
    """Backfill available slots, respecting mutually exclusive writers."""
    if not active:
        return pending[0] if pending else None
    occupied = set()
    for job, rss in active:
        slots -= job.slots
        if memory is not None:
            memory -= max(job.memory, rss)
        occupied.update(job.locks)
    for job in pending:
        if job.slots <= slots and (memory is None or job.memory <= memory) and not (
                job.locks & occupied):
            return job
    return None


@dataclass
class Process:
    job: Job
    proc: subprocess.Popen
    started: float
    peak: int = 0
    rss: int = 0

    def poll(self):
        if not hasattr(os, "wait4"):
            return self.proc.poll()
        pid, status, usage = os.wait4(self.proc.pid, os.WNOHANG)
        if not pid:
            return None
        self.proc.returncode = os.waitstatus_to_exitcode(status)
        self.peak = max(self.peak, (usage.ru_maxrss + 1023) // 1024)
        return self.proc.returncode


def schedule(jobs, slots, memory, launch, finish):
    """Launch as capacity frees up. Return the sampled simultaneous peak."""
    pending, running = list(jobs), []
    peak, next_sample = 0, 0.0
    try:
        while pending or running:
            while pending:
                job = choose(pending, [(p.job, p.rss) for p in running], slots, memory)
                if job is None:
                    break
                pending.remove(job)
                started = time.monotonic()
                running.append(Process(job, launch(job), started))
            now = time.monotonic()
            if now >= next_sample:
                for p in running:
                    p.rss = tree_rss(p.proc.pid)
                    p.peak = max(p.peak, p.rss)
                peak = max(peak, sum(p.rss for p in running))
                next_sample = now + .2
            completed = False
            for p in running.copy():
                status = p.poll()
                if status is None:
                    continue
                running.remove(p)
                peak = max(peak, p.peak)
                finish(p.job, status, time.monotonic() - p.started, p.peak)
                completed = True
            if running and not completed:
                time.sleep(.025)
    finally:
        for p in running:
            p.proc.terminate()
        for p in running:
            p.proc.wait()
    return peak
