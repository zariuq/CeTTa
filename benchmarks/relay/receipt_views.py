#!/usr/bin/env python3
"""Compare retaining a checked question with checking it again for each reader.

The readers inspect the reported assumption set of a single open-policy
judgment. No reader gets to change the replay policy of the others.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "lean"))
from perf_ladder import NDJSONBuilder

NAMES = ("left", "right", "local", "remote", "guess")
RULES = """!(import! &self relay_lean_evidence)
!(import! &self relay_evidence)

; Compare the reported dependencies with a reader's chosen set.
; This does not turn a conditional answer into an unconditional theorem.
(= (read-under $view $answer)
    (case $answer
      (((Evidence $doc $proof $base $policy
          (Checked (Root $name) $type $value $count (Axioms $facts) $backend))
        (if (ev:subset $facts $view) Usable MissingPremise))
       ($other Inconclusive))))"""


def question():
    b = NDJSONBuilder()
    P, x, h = b.sort(0), b.bvar(1), b.bvar(0)
    ty = b.pi("p", P, b.pi("h", h, x))
    for name in NAMES:
        b._emit({"axiom": {"name": b.name(name), "levelParams": [],
                           "type": ty, "isUnsafe": False}})
    first = b.apps(b.const("left"), x, h)
    second = b.apps(b.const("right"), x, first)
    b.add_thm("chain", ty, b.lam("p", P, b.lam("h", h, second)))
    return b.encode()


def audience(n):
    views, want = [], []
    for i in range(n):
        names = {name for j, name in enumerate(NAMES) if i & (1 << j)}
        views.append("(" + " ".join(f'"{name}"' for name in sorted(names)) + ")")
        want.append("Usable" if {"left", "right"} <= names else "MissingPremise")
    return "(quote (" + " ".join(views) + "))", "[(" + " ".join(want) + ")]"


def program(views, share):
    replay = "(lean:replay &source &proof open)"
    if share:
        return RULES + f"\n!(let $r {replay} (map-atom {views} $v (read-under $v $r)))"
    return RULES + f"\n!(map-atom {views} $v (read-under $v {replay}))"

def compare(binary, doc, mmb, count, repeats):
    views, want = audience(count)
    observed = {"separate": [], "shared": []}
    for i in range(repeats):
        for mode in list(observed)[::1 if i % 2 == 0 else -1]:
            cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--",
                   "/usr/bin/time", "-f", "peak=%M", binary, "--lang", "relay",
                   "--relay-input", "source", doc, "--relay-input", "proof", mmb,
                   "-e", program(views, mode == "shared")]
            p = subprocess.run(cmd, check=True, capture_output=True, timeout=90, text=True)
            if p.stdout.splitlines() != ["[()]", "[()]", want]:
                raise AssertionError((mode, want, p.stdout, p.stderr))
            stats = p.stderr.splitlines()
            cost = next(int(s.split(",")[0]) for s in stats if ",instructions:u," in s)
            peak = next(int(s[5:]) for s in stats if s.startswith("peak="))
            observed[mode].append((cost, peak))
    for mode, samples in observed.items():
        print(count, mode, *(median(data) for data in zip(*samples)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=5)
    opts = parser.parse_args()
    if opts.repeat < 1:
        parser.error("positive repeat count required")
    binary = opts.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work:
        doc, proof = Path(work)/"chain.ndjson", Path(work)/"chain.mmb"
        doc.write_bytes(question())
        subprocess.run([binary, "--lang", "lean", "--profile", "open", "--emit-mmb", proof, doc],
                       check=True, timeout=60, stdout=subprocess.DEVNULL)
        print("binary", sha256(binary.read_bytes()).hexdigest())
        print("readers mode instructions peak_KiB")
        for size in (1, 4, 32):
            compare(binary, doc, proof, size, opts.repeat)


if __name__ == "__main__":
    main()
