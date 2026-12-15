#!/usr/bin/env python3
"""Exercise the higher-order Lean program, proof replay and optional MMB export.

Build leanEvidence in the MeTTapedia Lean package. --mmb additionally
uses arenaMM0, mm0-rs and stock mm0-c. --mmb-tcalc adds Transform replay.
"""

import argparse
from copy import deepcopy
from collections import Counter
import json
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from lean_gslt import join_statements, prepare_library, require
from check_authored import arena_members
from check_lean_mmb import check_cetta


def run(cmd, *, cwd=ROOT, stdin=None, expect=0, contains=None, env=None):
    p = subprocess.run(cmd, input=stdin, cwd=cwd, env=env, capture_output=True)
    require(p.returncode == expect and (contains is None or contains in p.stdout + p.stderr),
            (cmd[0], p.returncode, p.stdout[-240:], p.stderr[-300:]))
    return p.stdout


def pack(rows):
    return b"".join((json.dumps(x, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
                    for x in rows)


def export(package, folder):
    """Elaborate with the pinned compiler and read the actual exported terms."""
    tools = Path(run(["lean", "--print-prefix"], cwd=package).decode().strip()) / "bin"
    src = ROOT / "tests/lean"
    run([tools / "lean", "-o", folder / "Evidence.olean", "Evidence.lean"], cwd=src)
    basic, _, extended = (src / "Evidence.lean").read_text().partition("namespace Installed")

    def library(file, namespace, text):
        names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem ")]
        data = run([tools / "leanexport", "Evidence", "--", *(namespace + n for n in names)],
                   cwd=package, env=dict(os.environ, LEAN_PATH=str(folder)))
        path = folder / file
        path.write_bytes(data)
        run([tools / "leanchecker", "--from-export", path], cwd=package)
        return path, names

    library_path, names = library("library.ndjson", "Evidence.", basic)
    mixed, _ = library("installed.ndjson", "Evidence.Installed.", extended)
    return library_path, names, mixed


def before_eof(cmd, lines, ends):
    """Each declaration must be checked before supplying the following bytes."""
    with subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        try:
            start = 0
            for count, end in enumerate(ends, 1):
                p.stdin.write(b"".join(lines[start:end]))
                p.stdin.flush()
                require(select.select([p.stdout], [], [], 20)[0], "no check until EOF")
                line = p.stdout.readline()
                require(line == f"CHECKED {count} at line {end}\n".encode(), line)
                require(p.poll() is None, "early completion")
                start = end
            out, err = p.communicate(timeout=20)
            require(p.returncode == 0 and out == f"VERIFIED {len(ends)} declarations\n".encode(),
                    (p.returncode, out, err[-300:]))
        finally:
            if p.poll() is None:
                p.kill()


def proposed(binary, source):
    out = run([binary, "--lang", "petta", "--no-results", "-e",
               '!(import! &self "lib/lean_export.metta") !(lean:propose 9000)'],
              stdin=source.read_bytes())
    lines = out.splitlines()
    require(json.loads(lines[-1]) == ["end", len(lines) - 1, len(source.read_bytes().splitlines())],
            lines[-1])
    return [json.loads(line) for line in lines[:-1]]


def check_stream(replay, binary, source, app):
    records = source.read_bytes().splitlines(keepends=True)
    ends = [i for i, line in enumerate(records, 1) if {"thm", "def", "inductive", "axiom"}.intersection(json.loads(line))]
    require(ends[-1] == len(records) and len(ends) == len(app), ends)
    live = [replay, "--live", binary, "9000", "-"]
    before_eof(live, records, ends)
    data = b"".join(records)
    run(live, stdin=data.rstrip(b"\r\n"), contains=b"VERIFIED")
    dry = [replay, "--check", source]
    run(dry, stdin=pack(app), contains=b"VERIFIED")
    run(dry, stdin=pack(app[:-1]), expect=2, contains=b"missing evidence")
    run(dry, stdin=pack(app + app[-1:]), expect=2, contains=b"unexpected proof")
    run(live, stdin=data + b'{"bad":0}\n', expect=1, contains=b"REJECT")
    run([replay, "--live", binary, "1", "-"], stdin=data, expect=2, contains=b"work allowance")


def controls(replay, binary, source, app, folder):
    def altered(change):
        bad = deepcopy(app)
        change(bad)
        run([replay, "--check", source], stdin=pack(bad), expect=2, contains=b"DECLINE")

    altered(lambda rows: rows[0][0].append("other"))
    altered(lambda rows: rows[0][3][2].__setitem__(1, 1))  # capture
    altered(lambda rows: rows[0][3][-1].__setitem__(2, len(rows[0][3]) - 1))  # cycle
    altered(lambda rows: rows[0][3].append(rows[0][3][-1]))  # unreachable node
    altered(lambda rows: rows[0][2][0].__setitem__(2, ["succ", ["zero"]]))
    altered(lambda rows: rows[0][3][-1].__setitem__(0, "Pi"))
    altered(lambda rows: rows[1][3][1].__setitem__(1, 2))  # future constant
    altered(lambda rows: rows[0][3][-1].__setitem__(slice(1, 3), rows[0][3][-1][1:][::-1]))
    live = [replay, "--live", binary, "9000", "-"]
    data = source.read_bytes()
    run(live, stdin=data.replace(b'"h"', b'"\x80"', 1), expect=1, contains=b"UTF-8")
    run(live, stdin=data.replace(b'"body":1', b'"body":2', 1), expect=2, contains=b"no typing")
    run(live, stdin=data.replace(b'"h"', '"新"'.encode(), 1), contains=b"VERIFIED")
    run(live, stdin=data.replace(b'"name":1,"us":[]', b'"name":4,"us":[]', 1),
        expect=2, contains=b"no typing")
    # Zeta reduction could discard a bad annotation. Never check this
    # export through the two-obligation path, even with a matching graph.
    raw = [json.loads(line) for line in data.splitlines()]
    pos = next(i for i, x in enumerate(raw) if "thm" in x)
    raw[pos]["thm"]["value"] = 100
    raw.insert(pos, {"ie": 100, "letE": {"name": 3, "type": 0, "value": 6,
                                         "body": 6, "nondep": True}})
    edited = folder / "annotation.ndjson"
    edited.write_bytes(pack(raw))
    run([replay, "--check", edited], stdin=pack(app), expect=2, contains=b"let annotations")


def proof_shapes(replay, source, evidence, names):
    cases = {parts[-1]: (n, form, value) for parts, n, form, value in evidence}
    require(len(evidence) == len(names) and set(cases) == set(names), list(cases))
    require(cases["dependent"][0] == 1, "expected a universe parameter")
    for name, tag in (("irrelevant", "ProofIrrel"), ("etaLeft", "Eta"), ("etaRight", "Eta"),
                      ("betaLeft", "Beta"), ("betaRight", "Beta"), ("betaHead", "Beta"),
                      ("use", "CitedConstant")):
        require(any(s[0] == tag for s in cases[name][2]), (name, tag))
    graph = cases["twice"][2]
    uses = Counter(i for tag, *parents in graph if tag == "App" for i in parents)
    require(any(n > 1 and graph[i][0] == "Var" for i, n in uses.items()), "lost shared argument")
    tags = {step[0] for _, _, form, value in evidence for step in form + value}
    require(tags == {"Var", "SortEq", "CitedConstant", "App", "Lam", "Pi", "Beta", "Eta",
                     "Trans", "Symm", "Conv", "ProofIrrel"}, tags)
    for tag in ("Eta", "Beta", "ProofIrrel"):
        changed = deepcopy(evidence)
        victim = next(step for record in changed for step in record[3] if step[0] == tag)
        victim[:] = ["Var", 0]
        run([replay, "--check", source], stdin=pack(changed), expect=2, contains=b"DECLINE")


def installed_controls(replay, source, app, folder):
    rows = {parts[-1]: i for i, (parts, *_) in enumerate(app)}

    def alter(name, change):
        bad = deepcopy(app)
        change(bad[rows[name]])
        run([replay, "--check", source], stdin=pack(bad), expect=2, contains=b"DECLINE")

    def step(row, tag):
        return next(s for s in row[3] if s[0] == tag)

    # A delta or iota step only selects a licensed equation. Changing
    # either index, its instantiation or its operands must fail replay.
    for name in ("delta", "iota", "k", "unitEta"):
        alter(name, lambda r: step(r, "DefEq").__setitem__(1, rows[name]))
        alter(name, lambda r: step(r, "DefEq").__setitem__(3, []))
    alter("iota", lambda r: step(r, "DefEq").__setitem__(2, 0))
    alter("iota", lambda r: step(r, "ConstEq").__setitem__(3, [["zero"]]))
    alter("k", lambda r: step(r, "ProofIrrel").__setitem__(slice(None), ["Var", 0]))
    alter("Bit", lambda r: r[3].append(["Var", 0]))
    require(len(app[rows["annotated"]][4]) == 2, "lost a let annotation")
    alter("annotated", lambda r: r[4].pop())
    alter("annotated", lambda r: r[4][0].__setitem__(0, ["Var", 1]))

    def corrupt(src):
        path = folder / "wrong.ndjson"
        path.write_bytes(pack(src))
        run([replay, "--check", path], stdin=pack(app), expect=1, contains=b"REJECT")

    src = [json.loads(line) for line in source.read_bytes().splitlines()]
    recs = [x["inductive"]["recs"][0] for x in src if "inductive" in x]
    recs[1]["k"] = False
    corrupt(src)
    recs[1]["k"] = True
    recs[0]["rules"][1]["rhs"] = recs[0]["rules"][0]["rhs"]
    corrupt(src)


def verify_receipt(binary, package, source, proof, spec, claims, transform):
    run([package / ".lake/build/bin/arenaMM0", "--replay-claims", proof, source],
        cwd=package, contains=b"VERIFIED")
    run(["mm0-c", proof], stdin=spec.read_bytes())
    if transform:
        run([transform, proof, spec], contains=b"ok")
    for mode in ("reference", "fast", "checked"):
        check_cetta(binary, mode, proof, spec, ROOT, True, claims=claims)


def check_tutorials(args, binary, package, example, folder, transform):
    """Check independent histories. A decline establishes neither polarity."""
    package_bin = package / ".lake/build/bin"
    with_proof = args.mmb or transform
    if with_proof:
        base, library = prepare_library(package, folder)
    totals, failures = Counter(), []
    for path, data in arena_members(args.tutorials, example, tutorials=True,
                                    leanchecker=args.leanchecker):
        tag = path.parts[0]
        with tempfile.TemporaryDirectory(dir=folder) as temp:
            dest = Path(temp)
            source, proof = dest / "input.ndjson", dest / "proof.mmb"
            source.write_bytes(data)
            cmd = [package_bin / "leanEvidence", "--open", "--live", binary, str(args.work), source]
            if with_proof:
                cmd.extend([base, proof, dest / "statements.mm0", dest / "applications.ndjson"])
            start = time.perf_counter()
            result = subprocess.run(cmd, capture_output=True, cwd=ROOT)
            elapsed = time.perf_counter() - start
            status = {0: "verified", 1: "rejected", 2: "declined"}.get(result.returncode, "failed")
            reason = result.stderr.decode(errors="replace").strip()
            totals[tag, status] += 1
            if (status == "failed" or (tag == "bad" and status == "verified")
                    or (tag == "good" and status == "rejected")
                    or (status == "declined" and not reason.startswith("DECLINE:"))
                    or (status == "rejected" and not reason.startswith("REJECT:"))):
                failures.append((path, status, reason))
            size, nodes = 0, 0
            if status == "verified":
                require(b"VERIFIED " in result.stdout, (path, result.stdout[-300:]))
                if with_proof:
                    spec = join_statements(dest, library)
                    claims = sum(line.startswith("theorem ") for line in spec.read_text().splitlines())
                    verify_receipt(binary, package, source, proof, spec, claims, transform)
                    size = proof.stat().st_size
                    with (dest / "applications.ndjson").open("rb") as stream:
                        for parts, levels, form, value, *rest in map(json.loads, stream):
                            nodes += (0 if form[:1] == ["axiom"] else len(form)) + len(value)
                            if rest:
                                nodes += sum(map(len, rest[0]))
            else:
                require(not proof.exists(), (path, "proof emitted without a verdict"))
            print(path, status, f"{elapsed:.6f}", size, nodes, reason, sep="\t", flush=True)
    print(totals, flush=True)
    for tag, count in (("good", 94), ("bad", 47)):
        require(sum(n for (k, _), n in totals.items() if k == tag) == count, totals)
    require(not failures, failures)
    require(totals["good", "verified"] >= 78, totals)


def receipt(binary, repo, package, source, proposals, folder, transform):
    dest = folder / source.stem
    run([sys.executable, ROOT / "tools/lean_gslt.py", binary, repo, source, "--evaluate",
         "--work", "9000", "--mmb", dest], contains=b"MM0 verified")
    proof, spec = dest / "proof.mmb", dest / "joined.mm0"
    require((dest / "applications.ndjson").read_bytes() == pack(proposals),
            "asking for MM0 changed the evidence")
    claims = sum(bool(r[2]) + bool(r[3]) + (len(r[4]) if len(r) == 5 else 0) for r in proposals)
    verify_receipt(binary, package, source, proof, spec, claims, transform)
    print(source.stem, len(proposals), "declarations,", proof.stat().st_size, "MMB bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("mettapedia", type=Path)
    parser.add_argument("--mmb", action="store_true")
    parser.add_argument("--mmb-tcalc", type=Path)
    parser.add_argument("--tutorials", type=Path, help="check the 141 Arena tutorials under the open policy")
    parser.add_argument("--leanchecker", type=Path, help="cross-check archive labels with this Lean kernel")
    parser.add_argument("--work", type=int, default=155000, help="work per tutorial judgment")
    args = parser.parse_args()
    if args.work < 0:
        parser.error("work allowance must be nonnegative")
    binary, repo = args.binary.resolve(strict=True), args.mettapedia.resolve(strict=True)
    transform = args.mmb_tcalc.resolve(strict=True) if args.mmb_tcalc else None
    package = repo / "lean/mettapedia"
    replay = package / ".lake/build/bin/leanEvidence"
    example = repo / "metta/mm0/lean/arena/013_thmProof.ndjson"
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        library, names, mixed = export(package, folder)
        for source in (example, library, mixed):
            evidence = proposed(binary, source)
            check_stream(replay, binary, source, evidence)
            if source == example:
                controls(replay, binary, source, evidence, folder)
            elif source == mixed:
                installed_controls(replay, source, evidence, folder)
            else:
                proof_shapes(replay, source, evidence, names)
            if args.mmb or transform:
                receipt(binary, repo, package, source, evidence, folder, transform)
        if args.tutorials:
            check_tutorials(args, binary, package, example, folder, transform)
    print("Live declaration checks, scope, sharing, conversion and negative controls passed.")


if __name__ == "__main__":
    main()
