#!/usr/bin/env python3
"""Exercise the higher-order Lean program, proof replay and optional MMB export.

Build leanEvidence in the MeTTapedia Lean package. --mmb additionally
uses arenaMM0, mm0-rs and stock mm0-c. --mmb-tcalc adds Transform replay.
"""

import argparse
from copy import deepcopy
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import select
import signal
import statistics
import subprocess
import sys
import struct
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from lean_evidence import claim_count, prepare_library, require
from check_lean_mmb import check_cetta


def inventory(proof, spec):
    """The sorts, terms and theorems of a proof file. Theorems that the specification
    does not state are local lemmas. Everything else it has to state."""
    text = spec.read_text()
    sorts, terms, public = (len(re.findall(rf"^\s*(?:{kind}) ", text, re.M)) for kind in
                            ("(?:(?:strict|pure|provable|free) )*sort", "term|def", "axiom|theorem"))
    _, _, *counts = struct.unpack_from("<4sBBxxII", proof.read_bytes())
    require(counts[:2] == [sorts, terms] and counts[2] >= public, (counts, sorts, terms, public))
    return tuple(counts)


def arena_members(archive, example, *, tutorials, leanchecker=None):
    with archive.open("rb") as f:
        print("Arena archive", hashlib.file_digest(f, "sha256").hexdigest(), flush=True)
    seen = set()
    with tarfile.open(archive, "r:*") as corpus:
        for member in corpus:
            path = Path(member.name)
            if (not member.isfile() or path.suffix != ".ndjson" or len(path.parts) < 2
                    or path.parts[0] not in ("good", "bad")):
                continue
            if tutorials and path.parts[1] != "tutorial":
                continue
            require(path not in seen, path)
            seen.add(path)
            data = corpus.extractfile(member).read()
            if leanchecker:
                stock = subprocess.run([leanchecker, "--from-export", "/dev/stdin"],
                                       input=data, capture_output=True)
                reply = stock.stdout + stock.stderr
                if path.parts[0] == "good":
                    require(stock.returncode == 0 and b"accepts the solution" in reply, path)
                else:
                    require(stock.returncode == 1 and (b"rejects the solution" in reply or
                            b"Duplicate declaration:" in reply), path)
            if path.name == example.name:
                require(data == example.read_bytes(), "tutorial 013 differs from reference")
            yield path, data
    require(Path("good/tutorial", example.name) in seen, "wrong or incomplete tutorial archive")


def run(cmd, *, cwd=ROOT, stdin=None, expect=0, contains=None, env=None):
    p = subprocess.run(cmd, input=stdin, cwd=cwd, env=env, capture_output=True)
    require(p.returncode == expect and (contains is None or contains in p.stdout + p.stderr),
            (cmd[0], p.returncode, p.stdout[-240:], p.stderr[-300:]))
    return p.stdout


def pack(rows):
    return b"".join((json.dumps(x, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
                    for x in rows)


def toolchain(package):
    return Path(run(["lean", "--print-prefix"], cwd=package).decode().strip()) / "bin"


def selected(package, folder, module, names, file, *, accepted=True):
    """Export declarations of a compiled module, and ask the reference checker about them."""
    tools, path = toolchain(package), folder / file
    path.write_bytes(run([tools / "leanexport", module, "--", *names],
                         cwd=package, env=dict(os.environ, LEAN_PATH=str(folder))))
    run([tools / "leanchecker", "--from-export", path], cwd=package, expect=0 if accepted else 1)
    return path


def export(package, folder):
    """Elaborate with the pinned compiler and read the actual exported terms."""
    tools, src = toolchain(package), ROOT / "tests/lean"
    run([tools / "lean", "-o", folder / "Evidence.olean", "Evidence.lean"], cwd=src)
    basic, _, extended = (src / "Evidence.lean").read_text().partition("namespace Installed")

    extended, _, projections = extended.partition("namespace Projected")
    projections, _, numerals = projections.partition("namespace Numerals")
    numerals, _, division = numerals.partition("namespace Division")
    division, _, nested = division.partition("namespace Nested")

    def library(file, namespace, text):
        names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem ")]
        return selected(package, folder, "Evidence", [namespace + n for n in names], file), names

    library_path, names = library("library.ndjson", "Evidence.", basic)
    mixed, _ = library("installed.ndjson", "Evidence.Installed.", extended)
    projected, _ = library("projected.ndjson", "Evidence.Projected.", projections)
    levels = selected(package, folder, "Evidence", ["Evidence.imaxParam"], "imax.ndjson")
    literal, _ = library("numerals.ndjson", "Evidence.Numerals.", numerals)
    quotients, _ = library("division.ndjson", "Evidence.Division.", division)
    roses, _ = library("nested.ndjson", "Evidence.Nested.", nested)
    return library_path, names, mixed, projected, levels, literal, quotients, roses


# A recursion on a proof that a theorem gives, and what it does and does not compute to.
CLOSED_PROOFS = """import Lean
open Lean Elab Command
namespace Closed
inductive Num | zero | succ (n : Num)
/-- `n` can be counted down to zero. -/
inductive Ready : Num → Prop
  | mk (n : Num) (below : ∀ m, n = .succ m → Ready m) : Ready n
theorem ready : ∀ n, Ready n :=
  Num.rec (.mk _ fun _ h => nomatch h) fun _ ih => .mk _ fun _ h => Num.succ.inj h ▸ ih
noncomputable def count (n : Num) : Num :=
  Ready.rec (motive := fun _ _ => Num)
    (fun n _ ih => Num.rec (motive := fun k => n = k → Num) (fun _ => .zero)
      (fun m _ h => .succ (ih m h)) n rfl) (ready n)
def two : Num := .succ (.succ .zero)
def three : Num := .succ two
set_option debug.skipKernelTC true in
run_elab do
  for (name, right) in [(`Closed.same, ``three), (`Closed.other, ``two)] do
    let left := mkApp (mkConst ``count) (mkConst ``three)
    let type := mkApp3 (mkConst ``Eq [.one]) (mkConst ``Num) left (mkConst right)
    let value := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Num) (mkConst right)
    Lean.addDecl (.thmDecl { name, levelParams := [], type, value })
end Closed
"""


def closed_proofs(binary, replay, package, folder):
    """A theorem has no equation, yet a recursion on it goes on: count three is three."""
    (folder / "Closed.lean").write_text(CLOSED_PROOFS)
    run([toolchain(package) / "lean", "-o", "Closed.olean", "Closed.lean"], cwd=folder)
    live = [*replay, "--open", "--live", binary, "155000"]
    same = selected(package, folder, "Closed", ["Closed.same"], "same.ndjson")
    run([*live, same], contains=b"VERIFIED")
    other = selected(package, folder, "Closed", ["Closed.other"], "other.ndjson", accepted=False)
    run([*live, other], expect=2, contains=b"no typing")


def declarations(lines):
    """A quotient yields one evidence packet on completion of its four records."""
    for i, row in enumerate(map(json.loads, lines), 1):
        if ({"thm", "def", "opaque", "inductive", "axiom"}.intersection(row)
                or row.get("quot", {}).get("kind") == "ind"):
            yield i, row


def declaration_ends(lines):
    return [i for i, _ in declarations(lines)]


def before_eof(cmd, lines, ends, *, graphs=None):
    """Each declaration must be checked before supplying the following bytes."""
    with subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        try:
            start = 0
            for count, end in enumerate(ends, 1):
                block = memoryview(b"".join(lines[start:end]))
                while block:
                    sent = p.stdin.write(block)
                    require(sent, f"short write before declaration {count}")
                    block = block[sent:]
                p.stdin.flush()
                require(select.select([p.stdout], [], [], 20)[0],
                        f"timed out waiting for declaration {count} at line {end} with input open")
                line = p.stdout.readline()
                require(line == f"CHECKED {count} at line {end}\n".encode(), line)
                require(p.poll() is None, "early completion")
                if graphs is not None:
                    proof, spec, record = cmd[-3:]
                    require(record.read_bytes() == pack(graphs[:count]), "graph delayed or changed")
                    require(not proof.exists() and not spec.exists(), "proof published before EOF")
                start = end
            out, err = p.communicate(timeout=20)
            finish = f"VERIFIED {len(ends)} declarations\n"
            if graphs is not None:
                finish = f"Emitted and replayed {proof.stat().st_size} MMB bytes\n" + finish
            require(p.returncode == 0 and out == finish.encode(),
                    (p.returncode, out, err[-300:]))
        finally:
            if p.poll() is None:
                p.kill()


def laws(binary):
    """Correctness and growth without Lean. The MeTTa file replays its own evidence."""
    run([binary, "--lang", "petta", "--run-contract", ROOT / "tests/lean/evidence_laws.metta"])


def level_laws(binary):
    """Levels compare as their values do, at every assignment of small numbers to U and V."""
    points = [(a, b) for a in range(6) for b in range(6)]

    def succ(x):
        return f'(lean:succ {x[0]})', [i + 1 for i in x[1]]

    def join(x, y, op='max'):
        values = [max(i, j) if op == 'max' or j else 0 for i, j in zip(x[1], y[1])]
        return f'(lean:{op} {x[0]} {y[0]})', values

    zero = '(lean:zero)', [0 for _ in points]
    u, v = ('(lean:param U)', [a for a, _ in points]), ('(lean:param V)', [b for _, b in points])
    one = succ(zero)
    levels = [zero, one, succ(one), u, v, succ(u), succ(v), join(u, v), join(u, v, 'imax'),
              join(v, u, 'imax'), join(join(one, u), u, 'imax'), join(succ(one), u, 'imax'),
              join(succ(u), join(u, v, 'imax'), 'imax'), succ(join(v, u, 'imax'))]
    lines, expected = ['!(import! &self "lib/proof/Levels.metta")',
                       '!(import! &self "lib/proof/Environment.metta")'], ['true', 'true']
    for x, xs in levels:
        for y, ys in levels:
            lines.extend((f'!(level:at-most {x} {y})', f'!(level:same {x} {y})'))
            expected.extend((str(all(a <= b for a, b in zip(xs, ys))).lower(), str(xs == ys).lower()))
    # A parameter has one value, and only a declared one has any.
    for query, answer in (('(proof:lookup (proof:environment (U V) (2 3)) V)', '3'),
                          ('(collapse (proof:lookup (proof:environment (U V) (2 3)) W))', '()'),
                          ('(collapse (proof:environment (U U) (1 2)))', '()'),
                          ('(collapse (proof:environment (U V) (1)))', '()')):
        lines.append('!' + query)
        expected.append(answer)
    answers = run([binary, '--lang', 'petta', '-e', '\n'.join(lines)]).decode().splitlines()
    for line, want, got in zip(lines, expected, answers, strict=True):
        require(got == want, (line, want, got))
    print(f'{len(levels) ** 2} pairs of levels compared at {len(points)} assignments.')


def proposals(binary, data, work=9000):
    out = run([binary, "--lang", "petta", "--no-results", "-e",
               f'!(import! &self "lib/lean_packets.metta") !(lean:propose {work})'],
              stdin=data)
    lines = list(map(json.loads, out.splitlines()))
    require(lines, "no evidence or trailer")
    return lines[:-1], lines[-1]


def proposed(binary, source):
    data = source.read_bytes()
    graphs, end = proposals(binary, data)
    require(end == ["end", len(graphs), len(data.splitlines())], end)
    return graphs


def literal_controls(binary, source, reader, repo):
    """Inspect producer choices. Only the reader can establish an acceptance."""
    import literal_operations as literals

    def propose(data, *, complete=True):
        graphs, end = proposals(binary, data)
        n = len(data.splitlines())
        if complete:
            require(end == ["end", len(graphs), n]
                    and len(graphs) == len(declaration_ends(data.splitlines())), end)
            cmd = [*reader, "--open", "--live", binary, "9000", "-"]
            run(cmd, stdin=data, contains=f"VERIFIED {len(graphs)} declarations".encode())
        else:
            require(end == ["decline", len(graphs), n, "value"], end)
        return graphs

    data = source.read_bytes()
    graphs = propose(data)
    arithmetic = {"sum": ["add", "123456789", "987654321"],
                  "truncated": ["sub", "1000000", "1000001"],
                  "ordered": ["ble", "1000000", "1000001"],
                  "equal": ["beq", "123456789", "123456789"],
                  "product": ["mul", "654321", "1000"], "power": ["pow", "2", "80"]}
    actual = {name[-1]: [step[1:4] for step in value if step[0] == "NatOp"]
              for name, _, _, value, *_ in graphs if name[:2] == ["Evidence", "Numerals"]}
    require(all(step in actual[name] for name, step in arithmetic.items()), actual)
    driver = [sys.executable, ROOT / "tools/lean_evidence.py", binary, repo, "-", "--work", "9000"]
    run(driver, stdin=data, contains=f"VERIFIED {len(graphs)} declarations".encode())
    for tag, operand in (("NatOp", 3), ("NatLit", 1)):
        altered = deepcopy(graphs)
        step = next(s for _, _, _, value, *_ in altered for s in value if s[0] == tag)
        step[operand] = str(int(step[operand]) + 1)
        run([*reader, "--open", "--check", source], stdin=pack(altered),
            expect=2, contains=b"DECLINE")

    # The spelling and function type are right, but this operation
    # returns its first argument. Only the defining equation applies.
    for data in (literals.first_projection(1), literals.unrelated_literal(),
                 literals.first_projection(10, "Nat.div", (10, 3))):
        evidence = propose(data)
        require(b'"NatOp"' not in pack(evidence), "arithmetic licensed by name")
    propose(literals.first_projection(2), complete=False)
    propose(literals.first_projection(3, "Nat.div", (10, 3)), complete=False)
    for text in ("", "é€😀"):
        evidence = propose(literals.string_case(text, list(map(ord, text))))
        steps = evidence[-1][3]
        require(["StrExpand", text] in steps, ("missing expansion", text))
        require(["StrLit", text] in steps, ("missing literal", text))
    propose(literals.string_case("é€😀", [233, 8364, 128511]), complete=False)
    # Charge before materialising a huge power. The two constant cases
    # still compute when a call may allocate no digits.
    prog = '''!(import! &self "lib/lean_arithmetic.metta")
!(let $charge (|-> ($n) (<= $n 128))
    (Answers (proof:power 0 0 $charge) (proof:power 1 1099511627776 $charge)
             (proof:power 3 12 $charge)
             (collapse (proof:power 2 1099511627776 $charge))))'''
    run([binary, "--lang", "petta", "-e", prog], contains=b"(Answers 1 1 531441 ())")
    print("Literal and operation proposals checked with independent replay.")


def family_controls(binary, source, reader):
    """Division and logarithm compute in one step that cites the laws proved for them."""
    data = source.read_bytes()
    graphs, end = proposals(binary, data, work=155000)
    require(end == ["end", len(graphs), len(data.splitlines())], end)
    name, _, _, proof, *_ = graphs[-1]
    require(name == ["Evidence", "Division", "values"], name)
    cited = {(step[1], *step[2:-1]): proof[step[-1]][:2] for step in proof if step[0] == "NatOp"}
    for operation in (("div", "100000000000000000000", "7"), ("div", "10", "0"), ("div", "10", "3"),
                      ("log2", "8")):
        require(cited.get(operation) == ["Family", operation[0]], (operation, list(cited)))
    check = [*reader, "--open", "--check", source]
    run(check, stdin=pack(graphs), contains=f"VERIFIED {len(graphs)} declarations".encode())
    # Both branches of the recursion have the same type. The laws that a
    # role must state are fixed, so no other proof can take its place.
    families = {step[1]: step[-1] for step in proof if step[0] == "Family"}
    for family, role, other in (("div", "top", "step"), ("div", "leP", "ltP"), ("log2", "base", "top")):
        roles = families[family]
        roles[role], roles[other] = roles[other], roles[role]
        run(check, stdin=pack(graphs), expect=2, contains=b"DECLINE")
        roles[role], roles[other] = roles[other], roles[role]
    step = next(step for step in proof if step[0] == "NatOp" and step[1] == "log2")
    family = step[-1]
    step[-1] = next(i for i, s in enumerate(proof) if s[:2] == ["Family", "div"])
    run(check, stdin=pack(graphs), expect=2, contains=b"DECLINE")
    step[-1] = family
    run(check, stdin=pack(graphs), contains=b"VERIFIED")
    print("Division and logarithm checked through the laws of their families.")


def quotient_prefix(binary, source):
    from check_kernel import equality_cases

    # These inputs end immediately after the type record. Only a
    # genuine reflexivity family can reach the pending package.
    for kind, prefix, whole, ready in equality_cases():
        prior, end = proposals(binary, prefix)
        require(end == ["end", len(prior), len(prefix.splitlines())], (kind, end))
        after, stop = proposals(binary, whole)
        why = "incomplete-quotient" if ready else "quotient-requires-equality"
        require(after == prior and stop == ["decline", len(prior), len(whole.splitlines()), why],
                (kind, stop))

    lines = source.read_bytes().splitlines(keepends=True)
    places = [i for i, line in enumerate(lines) if "quot" in json.loads(line)]
    require(len(places) == 4, places)
    packets = []
    for i in places:
        packets, end = proposals(binary, b"".join(lines[:i+1]))
        if i != places[-1]:
            require(end == ["decline", len(packets), i+1, "incomplete-quotient"], end)
            require(all(p[0] != ["Quot"] for p in packets), "partial quotient installed")
        else:
            require(end == ["end", len(packets), i+1], end)
            require(packets[-1] == [["Quot"], 1, [], []], "wrong quotient packet")
    i = places[0]
    duplicate = b"".join(lines[:i+1] + lines[i:i+1])
    prior, end = proposals(binary, duplicate)
    require(prior == packets[:-1] and end == ["decline", len(prior), i+2, "quotient-record"], end)
    for i in places:
        rows = list(map(json.loads, lines[:places[-1]+1]))
        # Pick an earlier, well-scoped type. A forward reference
        # would fail in the parser before reaching the signature test.
        original = rows[i]["quot"]["type"]
        family = rows[places[0]]["quot"]["type"]
        domain = next(r["forallE"]["type"] for r in rows if r.get("ie") == family)
        rows[i]["quot"]["type"] = domain if i == places[0] else family
        require(original != rows[i]["quot"]["type"], "quotient example lacks distinct types")
        prior, end = proposals(binary, pack(rows))
        require(prior == packets[:-1] and end == ["decline", len(prior), len(rows), "quotient-signature"],
                ("quotient signature", i, end))


def check_stream(replay, binary, source, app):
    records = source.read_bytes().splitlines(keepends=True)
    ends = declaration_ends(records)
    require(ends[-1] == len(records) and len(ends) == len(app), ends)
    live = [*replay, "--live", binary, "9000", "-"]
    before_eof(live, records, ends)
    data = b"".join(records)
    run(live, stdin=data.rstrip(b"\r\n"), contains=b"VERIFIED")
    dry = [*replay, "--check", source]
    run(dry, stdin=pack(app), contains=b"VERIFIED")
    run(dry, stdin=pack(app[:-1]), expect=2, contains=b"missing evidence")
    run(dry, stdin=pack(app + app[-1:]), expect=2, contains=b"unexpected proof")
    # A caller may raise or lower the source tree budget during replay.
    # This leaves work accounting and every receipt bound in force.
    sized = [*replay, "--source-nodes", "2097152"]
    run([*sized, "--check", source], stdin=pack(app), contains=b"VERIFIED")
    run([*sized, "--live", binary, "9000", "-"], stdin=data, contains=b"VERIFIED")
    run([*replay, "--source-nodes", "1", "--check", source],
        stdin=pack(app), expect=2, contains=b"exceeds limit")
    for args in ([], ["0", "--check", source], ["x", "--check", source],
                 ["5", "base", source, "receipt"],
                 ["5", "--live", binary, "9000", "-", "base", "out", "claim", "record"]):
        run([*replay, "--source-nodes", *args], expect=2, contains=b"source node budget")
    run(live, stdin=data + b'{"bad":0}\n', expect=1, contains=b"REJECT")
    run([*replay, "--live", binary, "1", "-"], stdin=data, expect=2, contains=b"work allowance")


def controls(replay, binary, source, app, folder):
    def altered(change):
        bad = deepcopy(app)
        change(bad)
        run([*replay, "--check", source], stdin=pack(bad), expect=2, contains=b"DECLINE")

    # The first theorem is proved by two abstractions, and the second cites
    # it. Choose a step by its kind. The root is the last one.
    def step(graph, tag):
        return next(s for s in graph if s[0] == tag)

    altered(lambda rows: rows[0][0].append("other"))
    altered(lambda rows: step(rows[0][3], "Var").__setitem__(1, 1))  # the other variable
    altered(lambda rows: rows[0][3][-1].__setitem__(2, len(rows[0][3]) - 1))  # cycle
    altered(lambda rows: rows[0][3].append(rows[0][3][-1]))  # unreachable node
    altered(lambda rows: step(rows[0][2], "SortEq").__setitem__(2, ["succ", ["zero"]]))
    altered(lambda rows: rows[0][3][-1].__setitem__(0, "Pi"))
    altered(lambda rows: step(rows[1][3], "CitedConstant").__setitem__(1, 2))  # future constant
    altered(lambda rows: rows[0][3][-1].__setitem__(slice(1, 3), rows[0][3][-1][1:][::-1]))
    live = [*replay, "--live", binary, "9000", "-"]
    data = source.read_bytes()
    run(live, stdin=data.replace(b'"h"', b'"\x80"', 1), expect=2, contains=b"UTF-8")
    run(live, stdin=data.replace(b'"body":1', b'"body":2', 1), expect=2, contains=b"no typing")
    run(live, stdin=data.replace(b'"h"', '"新"'.encode(), 1), contains=b"VERIFIED")
    run(live, stdin=data.replace(b'"name":1,"us":[]', b'"name":4,"us":[]', 1),
        expect=2, contains=b"no typing")
    # A source node may never be used. Keep accepting subsequent records
    # even when the pipe cannot buffer the gap to the first declaration.
    nodes = [{"ie": 100, "natVal": "0"}, {"ie": 101, "strVal": "λ"},
             {"ie": 102, "proj": {"typeName": 1, "idx": 0, "struct": 0}}]
    lines = data.splitlines(keepends=True)
    pos = next(i for i, line in enumerate(lines) if "thm" in json.loads(line))
    lines.insert(pos - 1, pack(nodes))
    lines[pos] = lines[pos].rstrip() + b' ' * 131072 + b'\n'
    stream = b"".join(lines)
    run(live, stdin=stream, contains=b"VERIFIED 2 declarations")
    # Without the types that they belong to, none of these has a type.
    for node in nodes:
        used = stream.replace(b'"value":6', f'"value":{node["ie"]}'.encode(), 1)
        run(live, stdin=used, expect=2,
            contains=b"requires admitted Nat" if "natVal" in node else b"no typing")
    # Zeta reduction could discard a bad annotation. Never check this
    # export through the two-obligation path, even with a matching graph.
    raw = [json.loads(line) for line in data.splitlines()]
    pos = next(i for i, x in enumerate(raw) if "thm" in x)
    raw[pos]["thm"]["value"] = 100
    raw.insert(pos, {"ie": 100, "letE": {"name": 3, "type": 0, "value": 6,
                                         "body": 6, "nondep": True}})
    edited = folder / "annotation.ndjson"
    edited.write_bytes(pack(raw))
    run([*replay, "--check", edited], stdin=pack(app), expect=2, contains=b"annotations of")


def numeral_controls(package, replay, binary, source, app, folder):
    """The literal and the written chain of successors have independent source indices."""
    data = source.read_bytes()
    marker = b'"natVal":"3"'
    require(data.count(marker) == 1, "expected a raw numeral from leanexport")
    live = [*replay, "--live", binary, "9000", "-"]
    run(live, stdin=data.replace(marker, b'"natVal":"003"'), contains=b"VERIFIED")
    run(live, stdin=data.replace(marker, b'"natVal":"-3"'), expect=1, contains=b"invalid natVal")
    run(live, stdin=data.replace(marker, b'"natVal":"' + b"9" * 2048 + b'"'),
        expect=2, contains=b"no typing")
    edited = folder / ("changed-" + source.name)
    edited.write_bytes(data.replace(marker, b'"natVal":"2"'))
    checker = toolchain(package) / "leanchecker"
    run([checker, "--from-export", edited], expect=1, contains=b"rejects the solution")
    run([*replay, "--check", edited], stdin=pack(app), expect=2, contains=b"DECLINE")
    run(live, stdin=edited.read_bytes(), expect=2, contains=b"DECLINE")


def nested_identity(source, depth):
    """Add independent Prop parameters in front of pImpliesP."""
    rows = []
    for line in source.read_bytes().splitlines():
        row = json.loads(line)
        if "thm" in row:
            theorem = row["thm"]
            break
        rows.append(row)
    next_id = max(r["ie"] for r in rows if "ie" in r) + 1
    for _ in range(depth - 2):
        for field, tag in (("type", "forallE"), ("value", "lam")):
            rows.append({"ie": next_id, tag: {"binderInfo": "default", "body": theorem[field],
                                                "name": 2, "type": 0}})
            theorem[field] = next_id
            next_id += 1
    return pack([*rows, {"thm": theorem}])


def binder_controls(binary, replay, package, source, folder, transform):
    """The MMB header constrains binary output independently of proof search."""
    checker = toolchain(package) / "leanchecker"
    dest = folder / "deep"
    dest.mkdir()
    base, _ = prepare_library(package, dest)
    cmd = [*replay, "--live", binary]
    for depth in (55, 56):
        path = dest / f"{depth}.ndjson"
        path.write_bytes(nested_identity(source, depth))
        run([checker, "--from-export", path], contains=b"accepts the solution")
        run([*cmd, "9000", path], contains=b"VERIFIED 1 declarations")
        proof, spec, record = dest / "proof.mmb", dest / "statements.mm0", dest / "graph.ndjson"
        if depth == 55:
            run([*cmd, "9000", path, base, proof, spec, record], contains=b"VERIFIED 1")
            verify_receipt(binary, package, path, proof, spec, 2, transform)
        else:
            # A zero search allowance would mask a late capacity check.
            outputs = [dest / ("too-deep-" + p.name) for p in (proof, spec, record)]
            run([*cmd, "0", path, base, *outputs], expect=2, contains=b"limit 55 exceeded: 56 needed")
            require(not any(p.exists() for p in outputs[:2]) and not outputs[2].read_bytes(),
                    "published an unrepresentable statement")


def proof_shapes(replay, source, evidence, names):
    cases = {parts[-1]: (n, form, value) for parts, n, form, value in evidence}
    require(len(evidence) == len(names) and set(cases) == set(names), list(cases))
    require(cases["dependent"][0] == 1, "expected a universe parameter")
    # Forming P (A → B) for A : Type and B : Sort u must retain the
    # actual equality of levels, including the branch where u is zero.
    param, one = ["param", 0], ["succ", ["zero"]]
    conversion = ["SortEq", ["imax", one, param], param]
    require(conversion in cases["imaxParam"][1], "missing imax 1 u = u")
    nested = ["imax", param, ["imax", param, one]]
    require(["SortEq", nested, ["max", one, param]] in cases["imaxPositive"][1],
            "missing positive codomain conversion")
    changed = deepcopy(evidence)
    formation = next(row[2] for row in changed if row[0][-1] == "imaxParam")
    # At u = 1 the stronger equality would say 2 = 1.
    formation[formation.index(conversion)] = ["SortEq", ["imax", ["succ", one], param], param]
    run([*replay, "--check", source], stdin=pack(changed), expect=2, contains=b"DECLINE")
    # A step that an earlier packet has proved may be cited there.
    for name, tag in (("irrelevant", "ProofIrrel"), ("etaLeft", "Eta"), ("etaRight", "Eta"),
                      ("betaLeft", "Betas"), ("betaRight", "Betas"), ("betaHead", "Betas"),
                      ("use", "CitedConstant")):
        require(any(s[0] in (tag, "Earlier") for s in cases[name][2]), (name, tag))
    graph = cases["twice"][2]
    uses = Counter(i for tag, *parents in graph if tag == "App" for i in parents)
    require(any(n > 1 and graph[i][0] == "Var" for i, n in uses.items()), "lost shared argument")
    # These files need no other rule, and nothing proves them without these three.
    tags = {step[0] for _, _, form, value in evidence for step in form + value}
    require(tags <= {"Var", "Weak", "SortEq", "CitedConstant", "App", "Lam", "Pi", "Betas", "Eta",
                     "Trans", "Symm", "Conv", "ProofIrrel", "Earlier"}, tags)
    for tag in ("Eta", "Betas", "ProofIrrel"):
        changed = deepcopy(evidence)
        victim = next(step for record in changed for step in record[3] if step[0] == tag)
        victim[:] = ["Var", 0]
        run([*replay, "--check", source], stdin=pack(changed), expect=2, contains=b"DECLINE")


def universe_controls(binary, replay, package, source, folder, export_mmb, transform):
    """Distinguish semantic level equality from a particular kernel's conversion test."""
    rows = list(map(json.loads, source.read_bytes().splitlines()))
    one, = (r["il"] for r in rows if r.get("succ") == 0)
    param, = (r["il"] for r in rows if "param" in r)
    fresh = max(r.get("il", 0) for r in rows) + 1
    pos, = (i for i, r in enumerate(rows) if r.get("sort") == one)
    checker = toolchain(package) / "leanchecker"

    def change(name, level):
        # Replace just the universe of A. Both binders cite this same sort.
        path = folder / (name + ".ndjson")
        path.write_bytes(pack(rows[:pos] + [{"il": fresh, **level}, {**rows[pos], "sort": fresh}]
                              + rows[pos + 1:]))
        return path

    bad = change("imax-two", {"succ": one})
    run([checker, "--from-export", bad], cwd=package, expect=1, contains=b"application type mismatch")
    run([*replay, "--live", binary, "9000", bad], expect=2, contains=b"DECLINE:")

    # imax (max 1 u) u = u for every assignment. Lean 4.36 rejects
    # this conversion. Keep its verdict separate from semantic replay.
    join = change("imax-max", {"max": [one, param]})
    stock = subprocess.run([checker, "--from-export", join], cwd=package, capture_output=True)
    reply = stock.stdout + stock.stderr
    require((stock.returncode == 0 and b"accepts the solution" in reply)
            or (stock.returncode == 1 and b"application type mismatch" in reply
                and b"imax" in reply), reply[-600:])
    print("imax (max 1 u) u = u, leanchecker", "accepted" if not stock.returncode else "refused")
    run([*replay, "--live", binary, "9000", join], contains=b"VERIFIED")

    if export_mmb:
        receipt(binary, replay, package, join, proposed(binary, join), folder, transform)


def installed_controls(replay, source, app, folder):
    rows = {parts[-1]: i for i, (parts, *_) in enumerate(app)}

    def alter(name, change):
        bad = deepcopy(app)
        change(bad[rows[name]])
        run([*replay, "--check", source], stdin=pack(bad), expect=2, contains=b"DECLINE")

    def step(row, tag):
        return next(s for s in row[3] if s[0] == tag)

    # A delta or iota step only selects a licensed equation. Changing
    # either index, its instantiation or its operands must fail replay.
    for name in ("delta", "iota", "k"):
        alter(name, lambda r: step(r, "DefEq").__setitem__(1, rows[name]))
        alter(name, lambda r: step(r, "DefEq").__setitem__(3, []))
    alter("unitEta", lambda r: step(r, "StructEta").__setitem__(1, step(r, "StructEta")[2]))
    alter("iota", lambda r: step(r, "DefEq").__setitem__(2, 0))
    alter("iota", lambda r: step(r, "ConstEq").__setitem__(3, [["zero"]]))
    alter("k", lambda r: step(r, "ProofIrrel").__setitem__(slice(None), ["Var", 0]))
    alter("Bit", lambda r: r[3].append(["Var", 0]))
    alter("Quot", lambda r: r[3].append(["Var", 0]))
    alter("liftAt", lambda r: step(r, "DefEq").__setitem__(2, 1))
    alter("liftAt", lambda r: step(r, "DefEq").__setitem__(3, []))
    alter("indAt", lambda r: step(r, "ProofIrrel").__setitem__(slice(None), ["Var", 0]))
    require(not app[rows["choice"]][2] and app[rows["choice"]][3],
            "an opaque value still needs a typing derivation")
    alter("choice", lambda r: r[3].clear())
    # With the values in place, its two lets ask for the same typing.
    require(len(app[rows["annotated"]][4]) == 1, "lost a let annotation")
    alter("annotated", lambda r: r[4].pop())
    alter("annotated", lambda r: r[4][0].__setitem__(0, ["Var", 1]))

    def corrupt(src):
        path = folder / "wrong.ndjson"
        path.write_bytes(pack(src))
        run([*replay, "--check", path], stdin=pack(app), expect=1, contains=b"REJECT")

    src = [json.loads(line) for line in source.read_bytes().splitlines()]
    recs = [x["inductive"]["recs"][0] for x in src if "inductive" in x]
    recs[1]["k"] = False
    corrupt(src)
    recs[1]["k"] = True
    recs[0]["rules"][1]["rhs"] = recs[0]["rules"][0]["rhs"]
    corrupt(src)


def telescope_controls(binary, package, replay, folder, emit, transform):
    """Use the same kernel exports and mutations as the native checker."""
    from inductive_telescope_controls import exports, cases

    tools = toolchain(package)
    live = [*replay, "--live", binary, "9000", "-"]
    checked = set()
    for root, rows in exports(package, folder / "telescopes", tools):
        if root == "signal":  # opaque declarations have no receipt in this theory
            continue
        for label, data, reason in cases(root, rows):
            source = folder / (root + ".ndjson")
            source.write_bytes(data)
            expected = int(reason != "complete")
            run([tools / "leanchecker", "--from-export", source], cwd=package, expect=expected,
                contains=b"rejects the solution" if expected else b"accepts the solution")
            if expected:
                code, message = {
                    "field-sort": (2, b"field sort"),
                    "type-telescope": (2, b"inductive type"),
                    "recursor-rules": (1, b"exported recursor"),
                    "value-check": (2, b"no typing evidence"),
                }[reason]
                run(live, stdin=data, expect=code, contains=message)
            else:
                graphs = proposed(binary, source)
                count = len(declaration_ends(data.splitlines()))
                run(live, stdin=data, contains=f"VERIFIED {count} declarations".encode())
                if emit:
                    receipt(binary, replay, package, source, graphs, folder, transform)
                checked.add(root)
    require({"readSelected", "readLabel", "readBranch", "readFamily"} <= checked, checked)


def let_controls(binary, replay, folder):
    """Erasing an unused let preserves the body even if the binding is ill-typed."""
    from perf_ladder import NDJSONBuilder

    def example(under_binder, valid):
        b = NDJSONBuilder()
        u = b.sort(b.lsucc(0))
        if under_binder:
            a = b.bvar(0)
            body = b.let_e("x", u if valid else a, a, b.bvar(1))
            b.add_def("letUnder", b.pi("A", u, u), b.lam("A", u, body))
        else:
            p = b.sort(0)
            b.add_def("unused", u, b.let_e("x", u, p if valid else u, p))
        return b.encode()

    for under_binder in (False, True):
        good, bad = (example(under_binder, valid) for valid in (True, False))
        source = folder / "unused-let.ndjson"
        cmd = [*replay, "--check", source]
        source.write_bytes(good)
        graphs, end = proposals(binary, good)
        require(end == ["end", 1, len(good.splitlines())] and len(graphs) == 1
                and len(graphs[0]) == 5 and len(graphs[0][4]) == 1, (graphs, end))
        run(cmd, stdin=pack(graphs), contains=b"VERIFIED 1 declarations")
        missing = pack([graphs[0][:4]])
        run(cmd, stdin=missing, expect=2, contains=b"annotations of")

        # An omitted proof and the proof for the unmodified export
        # must both fail, even though the reduced terms still agree.
        source.write_bytes(bad)
        packets, end = proposals(binary, bad)
        require(not packets and end == ["decline", 0, len(bad.splitlines()), "annotation"],
                (packets, end))
        run(cmd, stdin=missing, expect=2, contains=b"annotations of")
        run(cmd, stdin=pack(graphs), expect=2, contains=b"annotation")


def projection_controls(replay, source, app):
    """The receiver and prior fields fix both the result and its dependencies."""
    command = [*replay, "--check", source]

    def change(tag, modify, *, name=None, index=None):
        bad = deepcopy(app)
        node = next(step for parts, _, form, value in bad
                    if name is None or parts[-1] == name
                    for step in form + value
                    if step[0] == tag and (index is None or step[1] == index))
        modify(node)
        run(command, stdin=pack(bad), expect=2, contains=b"DECLINE")

    def exchange(s):
        s[1], s[2] = s[2], s[1]

    change("ProjEq", lambda s: s.__setitem__(1, 2))  # past the last field
    change("ProjEq", lambda s: s.__setitem__(1, 0), index=1)
    change("ProjEq", lambda s: s.__setitem__(3, 10**6))  # forward receiver
    change("ProjEq", lambda s: s.__setitem__(slice(2, 4), [s[3], s[2]]))
    change("ProjEq", lambda s: s.append(s[-1]))
    change("ProjEq", lambda s: s.pop(-2), name="dependent", index=1)  # missing Prop guard
    change("ProjBeta", exchange)
    # Pair.mk has two parameters followed by two actual fields. Each
    # needs a typing at the domain instantiated by the previous values.
    change("ProjBeta", lambda s: s.pop(), name="reduceField")
    change("ProjBeta", lambda s: s.append(s[-1]), name="reduceField")
    change("ProjBeta", lambda s: s.__setitem__(slice(3, 5), [s[4], s[3]]), name="reduceField")
    change("ProjBeta", lambda s: s.__setitem__(-1, s[-2]), name="reduceField")
    applied = next(proof for name, _, _, proof in app if name[-1] == "applyField")
    require({"App", "ProjBeta", "Betas"} <= {step[0] for step in applied},
            "expected application of a projected function")
    change("ProjBeta", exchange, name="applyField")
    change("StructEta", exchange)
    # A proof must never change the statement on its own.
    bad = deepcopy(app)
    bad[-1].append([[["Var", 0]]])
    run(command, stdin=pack(bad), expect=2, contains=b"annotations of")


def count_lets(rows):
    """The lets in each expression, counted as often as they occur in it."""
    lets = {}
    for row in rows:
        if "ie" in row:
            node = next((x for x in row.values() if isinstance(x, dict)), {})
            lets[row["ie"]] = ("letE" in row) + sum(
                lets[node[k]] for k in ("fn", "arg", "type", "value", "body", "struct") if k in node)
    return lets


def check_claims(data, graphs, count):
    """Count obligations from source declaration kinds and the lets in them."""
    expected = nodes = 0
    lets = count_lets(map(json.loads, data.splitlines()))
    for (_, row), graph in zip(declarations(data.splitlines()), graphs, strict=True):
        _, _, form, value, *rest = graph
        if "inductive" in row or "quot" in row:
            require(not (form or value or rest), "proof attached to block admission")
            continue
        require(bool(value), "no proof of the main claim")
        if "thm" in row:
            require(bool(form), "missing theorem formation")
            expected += 1
            nodes += len(form)
        elif "axiom" in row:
            require(form[:1] == ["axiom"], "expected an axiom level")
        else:
            require(not form, "unexpected formation proof")
        expected += 1
        nodes += len(value)
        if rest:
            # Every let is stated, but lets that ask for the same typing share a proof.
            record = next(x for x in row.values() if isinstance(x, dict))
            stated = sum(lets[record[k]] for k in ("type", "value") if k in record)
            require(0 < len(rest[0]) <= stated, ("more proofs than lets", len(rest[0]), stated))
            expected += stated
            nodes += sum(map(len, rest[0]))
    require(count == expected, ("wrong number of public claims", count, expected))
    return nodes


def verify_receipt(binary, package, source, proof, spec, claims, transform):
    checker = package / ".lake/build/bin/arenaMM0"
    run([checker, "--natops", "--replay-claims", proof, source], cwd=package, contains=b"VERIFIED")
    run(["mm0-c", proof], stdin=spec.read_bytes())
    if transform:
        run([transform, proof, spec], contains=b"ok")
    check_cetta(binary, proof, spec, ROOT, True, claims=0, inventory=inventory(proof, spec))


def check_export(cmd, timeout):
    """The live reader has a child that must stop with it on a timeout."""
    if timeout is None:
        return subprocess.run(cmd, capture_output=True, cwd=ROOT)
    with subprocess.Popen(cmd, cwd=ROOT, start_new_session=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        try:
            stdout, stderr = p.communicate(timeout=timeout)
            return subprocess.CompletedProcess(cmd, p.returncode, stdout, stderr)
        except BaseException:
            # A descendant may still own an open pipe after its parent exits.
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            p.communicate()
            raise


def check_corpus(args, binary, replay, package, example, folder, transform):
    """A decline or timeout establishes neither polarity."""
    tutorials = args.tutorials is not None
    archive = args.tutorials or args.beyond_tutorials
    with_proof = args.mmb or transform
    base = prepare_library(package, folder)[0] if with_proof else None
    totals, failures = Counter(), []
    published = Counter()
    verified = set()
    for path, data in arena_members(archive, example, tutorials=tutorials,
                                    leanchecker=args.leanchecker):
        if not tutorials and path.parts[1] == "tutorial":
            continue
        tag = path.parts[0]
        if path.name.endswith("_quotLiftReduction.ndjson"):
            from quotient_controls import renamed_lifts
            reference, end = proposals(binary, data)
            for name, renamed in renamed_lifts(data):
                graphs, stop = proposals(binary, renamed)
                require(reference and graphs and graphs[-1][0] == [name] and end == stop and
                        graphs[:-1] == reference[:-1] and graphs[-1][1:] == reference[-1][1:],
                        "quotient computation depends on the theorem name")
                run([*replay, "--live", binary, "9000", "-"],
                    stdin=renamed, contains=b"VERIFIED 3 declarations")
        with tempfile.TemporaryDirectory(dir=folder) as temp:
            dest = Path(temp)
            source, proof = dest / "input.ndjson", dest / "proof.mmb"
            source.write_bytes(data)
            cmd = [*replay, "--open", "--live", binary, str(args.work), source]
            if with_proof:
                cmd.extend([base, proof, dest / "statements.mm0", dest / "graph.ndjson"])
            start = time.perf_counter()
            try:
                result = check_export(cmd, args.timeout)
            except subprocess.TimeoutExpired:
                totals[tag, "timeout"] += 1
                print(path, "timeout", f"{time.perf_counter() - start:.6f}", 0, 0,
                      "time limit", sep="\t", flush=True)
                continue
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
                verified.add(path.as_posix())
                if with_proof:
                    claims = claim_count(dest)
                    with (dest / "graph.ndjson").open("rb") as stream:
                        nodes = check_claims(data, map(json.loads, stream), claims)
                    published["public claims"] += claims
                    published["histories with claims" if claims else "admission only"] += 1
                    verify_receipt(binary, package, source, proof, dest / "statements.mm0", claims, transform)
                    size = proof.stat().st_size
                    if not claims:
                        reason = "admission only"
            else:
                require(not proof.exists(), (path, "proof emitted without a verdict"))
                # Newly supported cases must never conceal a regression elsewhere.
                if tutorials and tag == "good" and status == "declined":
                    failures.append((path, status, reason))
            print(path, status, f"{elapsed:.6f}", size, nodes, reason, sep="\t", flush=True)
    print(totals, flush=True)
    expected = {"good": 94, "bad": 47} if tutorials else {"good": 46, "bad": 51}
    for tag, count in expected.items():
        require(sum(n for (k, _), n in totals.items() if k == tag) == count, totals)
    require(not failures, failures)
    if with_proof:
        print("MM0 statements", dict(published))
    if tutorials:
        require(totals["good", "verified"] == expected["good"], totals)
        require(not any(totals[tag, "timeout"] for tag in expected), totals)
    else:
        required = {"good/corner-cases/proof-param-ok.ndjson",
                    "good/other/level-index-out-of-order.ndjson",
                    "good/other/sparse-name-index.ndjson",
                    "good/perf/identical-nesting.ndjson"}
        require(required <= verified, required - verified)


def receipt(binary, replay, package, source, graphs, folder, transform):
    """Ask for MM0 output as well, and check it against the statements alone."""
    dest = folder / source.stem
    dest.mkdir()
    base, _ = prepare_library(package, dest)
    proof, spec, record = dest / "proof.mmb", dest / "statements.mm0", dest / "graph.ndjson"
    run([*replay, "--live", binary, "9000", source, base, proof, spec, record],
        contains=f"VERIFIED {len(graphs)} declarations".encode())
    require(record.read_bytes() == pack(graphs), "asking for MM0 changed the evidence")
    claims = claim_count(dest)
    check_claims(source.read_bytes(), graphs, claims)
    verify_receipt(binary, package, source, proof, spec, claims, transform)
    print(source.stem, len(graphs), "declarations,", claims, "public claims,",
          proof.stat().st_size, "MMB bytes")


def projection_prefix(binary, replay, package, source, app, folder, transform):
    # Before seeing a field access, the producer may already have emitted a
    # claim citing the structure. Its public facts must be replayable alone.
    prefix = folder / "prefix.ndjson"
    lines = source.read_bytes().splitlines(keepends=True)
    admissions = folder / "admission.ndjson"
    block = next(i for i, line in enumerate(lines, 1) if "inductive" in json.loads(line))
    admissions.write_bytes(b"".join(lines[:block]))
    receipt(binary, replay, package, admissions, app[:1], folder, transform)
    end = next(i for i, line in enumerate(lines, 1) if "thm" in json.loads(line))
    require(all("proj" not in json.loads(line) for line in lines[:end]), "unexpected projection")
    prefix.write_bytes(b"".join(lines[:end]))
    count = next(i for i, row in enumerate(app, 1) if row[0][-1] == "samePair")
    receipt(binary, replay, package, prefix, app[:count], folder, transform)
    proof = folder / prefix.stem / "proof.mmb"
    run([package / ".lake/build/bin/arenaMM0", "--natops", "--replay-claims", proof, source],
        cwd=package, expect=1, contains=b"REJECT")

    # The writer must expose the checked graph for each completed declaration
    # without publishing a complete proof of an unfinished input.
    dest = folder / "live"
    dest.mkdir()
    live = [*replay, "--live", binary, "9000", "-", prepare_library(package, dest)[0]]
    packet = [dest / "proof.mmb", dest / "statements.mm0", dest / "graph.ndjson"]
    before_eof([*live, *packet], lines, declaration_ends(lines), graphs=app)
    require(packet[0].read_bytes() == (folder / source.stem / "proof.mmb").read_bytes(),
            "chunk boundaries changed the proof")
    failed = [p.with_name("bad-" + p.name) for p in packet]
    run([*live, *failed], stdin=prefix.read_bytes() + b'{"bad":0}\n', expect=1, contains=b"REJECT")
    require(failed[2].read_bytes() == pack(app[:count]), "lost checked prefix")
    require(not failed[0].exists() and not failed[1].exists(), "partial proof published")


def child_cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (usage.ru_utime + usage.ru_stime)


def benchmark(repeats, binary, replay, package, source, folder, checker):
    """Time the same export in fresh processes. Verify all measured output."""
    if not checker:
        checker = toolchain(package) / "leanchecker"
    live = [*replay, "--live", binary, "9000", source]
    tests = {
        "leanchecker": ([checker, "--from-export", source], None),
        "CeTTa + graph replay": (live, None),
    }
    with_mmb = "CeTTa + graph replay + MMB"
    receipt_dir = folder / source.stem
    if receipt_dir.exists():
        expected = (receipt_dir / "proof.mmb").read_bytes()
        statements = (receipt_dir / "statements.mm0").read_bytes()
        tests[with_mmb] = ([*live, receipt_dir / "base.mmb"], None)
        tests["mm0-c alone"] = (["mm0-c", receipt_dir / "proof.mmb"], statements)
    samples = {name: [] for name in tests}
    cpu = {name: [] for name in tests}
    order = list(tests)
    for i in range(repeats + 1):
        with tempfile.TemporaryDirectory(dir=folder) as temp:
            path = Path(temp)
            for name in order:
                cmd, data = tests[name]
                emit = name == with_mmb
                if emit:
                    cmd = [*cmd, path / "proof.mmb", path / "statements.mm0", path / "graph.ndjson"]
                start_cpu = child_cpu_ms()
                before = time.perf_counter_ns()
                stdout = run(cmd, stdin=data)
                elapsed = (time.perf_counter_ns() - before) / 1e6
                used_cpu = child_cpu_ms() - start_cpu
                if cmd[0] == replay[0]:
                    require(b"VERIFIED 2 declarations" in stdout, (name, stdout[-300:]))
                if emit:
                    require((path / "proof.mmb").read_bytes() == expected, "proof changed")
                    require((path / "graph.ndjson").read_bytes() ==
                            (receipt_dir / "graph.ndjson").read_bytes(), "graph changed")
                if i:
                    samples[name].append(elapsed)
                    cpu[name].append(used_cpu)
            order = order[1:] + order[:1]
    print(f"{source.stem}, {repeats} runs per route after warmup, ms including process launch")
    for name, times in samples.items():
        p90 = sorted(times)[(9 * repeats - 1) // 10]
        print(f"{name} wall median {statistics.median(times):.3f}, p90 {p90:.3f}, "
              f"child CPU median {statistics.median(cpu[name]):.3f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("mettapedia", type=Path)
    parser.add_argument("--mmb", action="store_true")
    parser.add_argument("--mmb-tcalc", type=Path)
    parser.add_argument("--bench", type=int, default=0,
                        help="additional fresh-process timings on the pinned tutorial 013")
    archive = parser.add_mutually_exclusive_group()
    archive.add_argument("--tutorials", type=Path, help="check the 141 open-policy Arena tutorials")
    archive.add_argument("--beyond-tutorials", type=Path,
                         help="measure the other 97 exports in the small Arena archive")
    parser.add_argument("--timeout", type=float, help="seconds per live archive run, including emission")
    parser.add_argument("--leanchecker", type=Path, help="Lean kernel for archive checks and timings")
    parser.add_argument("--work", type=int, default=155000, help="work per archive judgment")
    args = parser.parse_args()
    if args.timeout is not None and (not math.isfinite(args.timeout) or args.timeout <= 0):
        parser.error("timeout must be positive and finite")
    if args.bench < 0:
        parser.error("benchmark repetitions must be nonnegative")
    if args.work < 0:
        parser.error("work allowance must be nonnegative")
    if args.leanchecker:
        args.leanchecker = args.leanchecker.resolve(strict=True)
    binary, repo = args.binary.resolve(strict=True), args.mettapedia.resolve(strict=True)
    transform = args.mmb_tcalc.resolve(strict=True) if args.mmb_tcalc else None
    package = repo / "lean/mettapedia"
    replay = [package / ".lake/build/bin/leanEvidence"]
    example = repo / "metta/mm0/lean/arena/013_thmProof.ndjson"
    laws(binary)
    level_laws(binary)
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        library, names, mixed, projected, levels, numerals, quotients, roses = export(package, folder)
        let_controls(binary, replay, folder)
        quotient_prefix(binary, mixed)
        literal_controls(binary, numerals, replay, repo)
        family_controls(binary, quotients, replay)
        run([*replay, "--open", "--live", binary, "9000", roses], contains=b"VERIFIED")
        closed_proofs(binary, replay, package, folder)
        universe_controls(binary, replay, package, levels, folder, args.mmb or transform, transform)
        for source in (example, library, mixed, projected):
            evidence = proposed(binary, source)
            check_stream(replay, binary, source, evidence)
            if source == example:
                controls(replay, binary, source, evidence, folder)
            elif source == projected:
                projection_controls(replay, source, evidence)
            elif source == mixed:
                installed_controls(replay, source, evidence, folder)
            else:
                proof_shapes(replay, source, evidence, names)
            if source in (mixed, projected):
                numeral_controls(package, replay, binary, source, evidence, folder)
            if args.mmb or transform:
                receipt(binary, replay, package, source, evidence, folder, transform)
                if source == projected:
                    projection_prefix(binary, replay, package, source, evidence, folder, transform)
        telescope_controls(binary, package, replay, folder, args.mmb or transform, transform)
        if args.mmb or transform:
            binder_controls(binary, replay, package, example, folder, transform)
        if args.bench:
            benchmark(args.bench, binary, replay, package, example, folder, args.leanchecker)
        if args.tutorials or args.beyond_tutorials:
            check_corpus(args, binary, replay, package, example, folder, transform)
    print("Live declaration checks, scope, sharing, conversion and negative controls passed.")


if __name__ == "__main__":
    main()
