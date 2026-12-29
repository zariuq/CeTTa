#!/usr/bin/env python3
"""Exercise the existing pinned proof workloads as Relay programs.

The command line has its own check of the same documents. This gate
tests the import, document permissions, transfer and verdict boundary.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_proof_documents as suite

MODULES = {"lean": "lib_lean", "hol": "holkernel", "mm0": "mm0kernel", "mg": "megalodon"}


def invocation(kernel, raw):
    def grant(name, path):
        return ["--relay-input", name, str(path)]

    if kernel == "lean":
        return grant("doc", raw[-1]), "(lean:check-file &doc open)"
    if kernel == "hol":
        return grant("doc", raw[-1]), "(hol:replay (hol:kernel open) &doc)"
    if kernel == "mm0":
        return grant("bits", raw[0])+grant("spec", raw[1]), "(mm0:check-mmb &bits &spec)"
    args = grant("doc", raw[-1])
    refs, options = [], []
    commands = iter(raw[:-1])
    for flag in commands:
        if flag == "-I":
            name = "sig" + str(len(refs))
            args.extend(grant(name, next(commands)))
            refs.append("&"+name)
        elif flag in ("-mizar", "-hf", "-hoas"):
            options.append(f"(theory {flag[1:]})")
        else:
            raise ValueError(f"unknown document option: {flag}")
    return args, f"(mg:check-document ({' '.join(refs)}) &doc ({' '.join(options)}))"


def observed(kernel, text, counts):
    if kernel == "lean":
        return next((v for tag, v in (("Checked", "accept"), ("Refused", "refuse"),
                                      ("Declined", "decline"))
                     if text.startswith(f"({tag} ")), "error"), 0
    if kernel == "mm0":
        if re.fullmatch(r"\(mm0:verified \d+ \d+ \d+\)", text):
            return "accept", 0
        held = re.fullmatch(r'\(mm0:check-mmb \(NativeHandle "relay-document" (\d+)\) '
                            r'\(NativeHandle "relay-document" (\d+)\)\)', text)
        if held and held[1] != held[2]:
            return "pending", 0
        if text.startswith('(mm0:error "MALFORMED"'):
            return "malformed", 0
        if text.startswith('(mm0:refused "REFUSED"'):
            return "refuse", 0
        return "error", 0
    if kernel == "hol":
        if re.fullmatch(r"\(hol:accepted \d+ 0\)", text):
            return "accept", 0
        if text.startswith('(hol:error "MALFORMED"'):
            return "malformed", 0
        if text.startswith('(hol:refused "REFUSED"'):
            return "refuse", 0
        return "error", 0

    header, _, tail = text.partition(" (summary ")
    if not header.startswith("(Megalodon.document (Sealed megalodon-theory) (Sealed megalodon-authority) "):
        return "error", 0
    if header.endswith(" verified"):
        verdict = "accept"
    elif header.endswith(" not-verified"):
        verdict = "conditional"
    elif " (failed " in header and "ledger is incomplete" not in header:
        verdict = "refuse"
    else:
        return "error", 0
    labels = "theorems checked verified admitted aby dependent unfinished out-of-budget document-axioms"
    match = re.match(" ".join(r"\(" + label + r" (\d+)\)" for label in labels.split()), tail)
    if not match or tuple(map(int, match.groups())) != counts[:9]:
        return "mismatch", 0
    return verdict, int(match[2])


def megalodon_counts(args, cases):
    """The theorems of each document as the command line counts them. Its reports are pinned."""
    counts, reports = {}, []
    for name, tail, _, _ in cases:
        p = subprocess.run([args.binary, "--lang", "mg", *tail], capture_output=True, timeout=args.timeout)
        observation = suite.mg_observation(p, args.examples)
        if observation is None:
            raise RuntimeError((name, p.returncode, p.stderr[:240]))
        _, counts[name], report = observation
        reports.append((name, report))
    if suite.digest(reports) != suite.MG_REPORTS:
        raise ValueError("Megalodon's reports on the command line changed")
    return counts


def check_suspended_load(args, work, env):
    """An unanswered document leaves its theory reusable and its grants intact."""
    bits, spec = suite.test_mmb.case_spec_input_output()
    original, accepted = suite.test_mmb.thm_file()
    assert bits == original
    grants = []
    for key, data in [("bits", bits), ("spec", spec.encode()), ("ok", accepted.encode())]:
        path = work / key
        path.write_bytes(data)
        grants.extend(["--relay-input", key, str(path)])
    program = """!(import-as! &self mm0kernel mm0)
!(let $t (mm0:theory)
  (let $open (mm0:load-mmb $t &bits &spec)
    (let $before (mm0:stats $t)
      (let $got (mm0:load-mmb $t &bits &ok)
        ($open $before $got (mm0:stats $t))))))"""
    p = subprocess.run([args.binary, "--lang", "relay", *grants, "-e", program],
                       env=env, text=True, capture_output=True, timeout=args.timeout)
    expected = (r'\[\(\(mm0:load-mmb \(Sealed mm0\) \(NativeHandle "relay-document" (\d+)\) '
                r'\(NativeHandle "relay-document" (\d+)\)\) \(Mm0Stats 0 0 0 \d+\) '
                r'\(mm0:loaded (\d+ \d+ \d+)\) \(Mm0Stats \3 \d+\)\)\]')
    lines = p.stdout.splitlines()
    result = re.fullmatch(expected, lines[-1]) if len(lines) == 2 and lines[0] == "[()]" else None
    if p.returncode or p.stderr or not result or result[1] == result[2] or result[3] == "0 0 0":
        raise AssertionError((p.returncode, p.stdout[:300], p.stderr[:240]))


def run(args, work, kernel):
    source = {"hol": lambda: suite.hol_cases(work, args.gen_streams),
              "mm0": lambda: suite.mm0_cases(work), "mg": lambda: suite.mg_cases(args.examples),
              "lean": lambda: suite.lean_cases(args.arena)}[kernel]
    cases = list(source())
    if suite.digest((name, digest) for name, _, _, digest in cases) != suite.INPUTS[kernel]:
        raise ValueError(f"{kernel}: input fingerprint mismatch")
    counted = megalodon_counts(args, cases) if kernel == "mg" else {}
    env = dict(os.environ, PATH="")
    for key in ("CETTA_CHECK", "CETTA_CHECK_REPORT"):
        env.pop(key, None)
    if kernel == "mm0":
        check_suspended_load(args, work, env)
    counts, theorems = Counter(), 0
    for name, tail, positive, _ in cases:
        grants, call = invocation(kernel, tail)
        code = f"!(import-as! &self {MODULES[kernel]} {kernel}) !{call}"
        cmd = [args.binary, "--lang", "relay", *grants, "-e", code]
        p = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=args.timeout)
        if p.returncode or p.stderr:
            raise RuntimeError((name, p.returncode, p.stderr[:240]))
        lines = p.stdout.splitlines()
        if len(lines) != 2 or lines[0] != "[()]" or not lines[1].startswith("[") or not lines[1].endswith("]"):
            raise AssertionError((name, p.stdout[:300]))
        verdict, proofs = observed(kernel, lines[1][1:-1], counted.get(name))
        wanted = suite.expected_outcomes(kernel, name, positive)
        if kernel == "mm0" and any(n == name and s == "MALFORMED" for n, _, s, _ in suite.test_mmb.CASES):
            wanted = ("malformed",)
        if kernel == "hol" and name.endswith("-truncated"):
            wanted = ("malformed",)
        if verdict not in wanted:
            raise AssertionError((name, wanted, verdict, lines[1][:420]))
        counts[verdict] += 1
        theorems += proofs
    if len(cases) != suite.SIZES[kernel][0] or kernel == "mg" and theorems != suite.MG_THEOREMS:
        raise AssertionError((kernel, counts, theorems))
    label = "MATCHED EXPECTATIONS" if counts["pending"] else "PASS"
    print(label, kernel, len(cases), dict(counts), "mg_checked", theorems, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=suite.ROOT/"cetta")
    parser.add_argument("--arena", type=Path)
    parser.add_argument("--examples", type=Path)
    parser.add_argument("--gen-streams", type=Path, default=suite.ROOT/"runtime/hol-light/gen_streams")
    parser.add_argument("--kernel", choices=tuple(MODULES), action="append")
    parser.add_argument("--timeout", type=float)
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    kernels = args.kernel or MODULES
    if ("lean" in kernels and not args.arena) or ("mg" in kernels and not args.examples):
        parser.error("supply --arena for Lean and --examples for Megalodon")
    with tempfile.TemporaryDirectory() as work:
        for kernel in kernels:
            run(args, Path(work), kernel)


if __name__ == "__main__":
    main()
