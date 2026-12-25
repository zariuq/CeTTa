#!/usr/bin/env python3
"""Exercise the authored Lean presentations in CeTTa, including live stdin.

The optional tutorial corpus is a tar archive with good/tutorial and
bad/tutorial NDJSON members. Each observation uses a new empty history.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import statistics
import re
import shutil
import struct
import sys
import subprocess
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]


sys.path.insert(0, str(ROOT / "tools"))
from lean_gslt import (Reader as AuthoredReader, presentation_key, quote, replay, require,
                       result, statements, transport)


class Reader(AuthoredReader):
    def __init__(self, binary, modules, work, example):
        super().__init__(binary, modules, work)
        self.example = example
        p = subprocess.run(self.command(path=example, logic=self.logic), cwd=ROOT, capture_output=True)
        self.initial = result(p.returncode, p.stdout, p.stderr)

    def read(self, data, *, timeout=None, **kwargs):
        p = subprocess.run(self.command(**kwargs), input=data, capture_output=True, cwd=ROOT,
                           timeout=timeout)
        return result(p.returncode, p.stdout, p.stderr)

    def pipe(self, chunks, *, eof, **kwargs):
        # Waiting for the child's exit *before* closing stdin distinguishes a
        # prefix refusal from an implementation that first reads the whole file.
        with subprocess.Popen(self.command(**kwargs), cwd=ROOT, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as p:
            try:
                for chunk in chunks:
                    p.stdin.write(chunk)
                if eof:
                    p.stdin.close()
                code = p.wait(timeout=15)
                return result(code, p.stdout.read(), p.stderr.read())
            finally:
                if p.poll() is None:
                    p.kill()

    def omit(self, src, label):
        lines = src.read_bytes().splitlines(keepends=True)
        kept = [line for line in lines if not line.startswith(label.encode())]
        require(len(lines) == len(kept) + 1, label)
        edited = self.work / ("mutated-" + src.name)
        edited.write_bytes(b"".join(kept))
        return edited


def proof_stream(reader, source):
    path = reader.work / "derivations.metta"
    args = dict(logic=reader.logic, output=path)
    written = reader.read(source, **args)
    require(written == reader.initial, written)
    data = path.read_bytes()
    require(reader.read(source, **args).reason == "open-output" and path.read_bytes() == data,
            "refused to overwrite existing output")
    require(b"(p." in data and b"(h." in data, "lost binder spellings")
    require(replay(reader, path, reader.work / "applications.ndjson") == 2, written)
    changed = reader.work / "forged.metta"
    replacement = data.replace(b") 5 (fresh ", b") 6 (fresh ", 1)
    require(replacement != data, "expected a lambda rule")
    changed.write_bytes(replacement)
    try:
        replay(reader, changed, reader.work / "forged.ndjson")
    except AssertionError as error:
        require("judgment-proof invalid" in str(error), error)
    else:
        raise AssertionError("changed inference admitted")
    prefix = b"".join(source.splitlines(keepends=True)[:12])
    partial = reader.work / "prefix.metta"
    with subprocess.Popen(reader.command(logic=reader.logic, output=partial), cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        try:
            p.stdin.write(prefix)
            deadline = time.monotonic() + 15
            while not (partial.exists() and partial.read_bytes().endswith(b"\n")):
                require(p.poll() is None and time.monotonic() < deadline, "output waited for EOF")
                time.sleep(0.01)
            require(partial.read_bytes() == data.splitlines(keepends=True)[0], "prefix changed")
            p.stdin.write(b'{"ie":7,"app":{"fn":999,"arg":2}}\n')
            code = p.wait(timeout=15)
            obs = result(code, p.stdout.read(), p.stderr.read())
            require(obs.status == "rejected" and obs.declarations == 1, obs)
            require(partial.read_bytes() == data.splitlines(keepends=True)[0], "published bad tail")
        finally:
            if p.poll() is None:
                p.kill()


def controls(reader):
    source = reader.example.read_bytes()
    lines = source.splitlines(keepends=True)
    require(len(lines) == 26 and b'"thm"' in lines[11], reader.example)
    base = reader.read(source, logic=reader.logic)
    require(base == reader.initial and base.status == "accepted" and base.declarations == 2
            and base.judgments == 4 and base.hits > 0, base)
    proof_stream(reader, source)
    plain = reader.read(source)
    require(plain.status == "accepted" and plain.declarations == 2 and plain.judgments == 0, plain)
    first = b"".join(lines[:12])
    prefix = reader.read(first, logic=reader.logic)
    require(prefix.status == "accepted" and prefix.declarations == 1 and prefix.judgments == 2, prefix)
    for payload in [source, source.replace(b'"p"', '"π"'.encode())]:
        expected = reader.read(payload, logic=reader.logic)
        require(expected.status == "accepted" and expected.judgments == 4, expected)
        for width in (1, 23, len(first)):
            observation = reader.pipe((payload[i:i + width] for i in range(0, len(payload), width)),
                                      eof=True, logic=reader.logic)
            require(observation == expected, (width, observation, expected))
    early = reader.pipe([first, b'{"ie":7,"app":{"fn":999,"arg":2}}\n'], eof=False)
    require((early.status, early.declarations, early.line) == ("rejected", 1, 13), early)
    for payload in [first + lines[11], first + b'{"thm":',
                    first + b'{"in":4,"str":{"pre":0,"str":"pImpliesP"}}\n'
                    + lines[11].replace(b'[1]', b'[4]').replace(b'"name":1', b'"name":4'),
                    first.replace(b'"value":6', b'"value":6,"value":6'),
                    first.replace(b'"value":6', b'"value":1')]:
        bad = reader.read(payload)
        require(bad.status == "rejected" and bad.declarations <= 1, bad)
    capture = reader.read(first.replace(b'"body":1,"name":3', b'"body":2,"name":3'))
    require(capture.status == "refused" and capture.declarations == 0, capture)
    for options in [dict(fuel=0), dict(work=10), dict(work=1000)]:
        out = reader.read(source, **options)
        require(out.status == "declined" and out.declarations == 0, out)
    for label, accepted, proved in [("Lam", 0, 1), ("CitedConstant", 1, 3)]:
        edited = reader.omit(reader.logic, "(infer " + label + " ")
        bad = reader.read(source, logic=edited)
        require((bad.status, bad.declarations, bad.judgments) == ("declined", accepted, proved), bad)
    edited = reader.omit(reader.kernel, '(rewrite "DECL-THM" ')
    missing = reader.read(first, kernel=edited)
    require(missing.status == "declined" and missing.declarations == 0, missing)
    axiom = b"".join(lines[:4]) + b'{"axiom":{"name":1,"type":0,"isUnsafe":false,"levelParams":[]}}\n'
    require(reader.read(axiom, policy="open").status == "accepted", "axiom introduction")
    # Keys can be introduced out of numerical order. A hole still has no meaning.
    sparse = (lines[0] + b'{"in":2000000000,"str":{"pre":0,"str":"A"}}\n'
              b'{"il":2,"succ":0}\n{"il":1,"succ":2}\n{"ie":17,"sort":1}\n'
              b'{"axiom":{"name":2000000000,"type":17,"isUnsafe":false,"levelParams":[]}}\n')
    require(reader.read(sparse, policy="open").status == "accepted", "sparse keys")
    for bad in [sparse.replace(b'"succ":0', b'"succ":1'), sparse.replace(b'"il":1', b'"il":2'),
                sparse.replace(b'"type":17', b'"type":16')]:
        require(reader.read(bad, policy="open").status == "rejected", "unknown or duplicate key")
    require(reader.read(axiom).status == "refused", "axiom policy")
    extra = reader.read(sparse, policy="open")
    require(extra.assumptions == '(Assuming ("A"))', extra)
    require(reader.read(sparse, policy="standard").reason == "extra-axiom", "standard policy")
    require(reader.read(axiom, logic=reader.logic, policy="open").status == "declined", "logic scope")
    require(reader.read(source, logic=reader.logic) == base, "fresh history")
    print("Authored kernel, hypothetical judgments, streaming and refusal controls passed.", flush=True)


def axiom_controls(reader):
    from check_kernel import forged_axioms
    data = ROOT / 'tests/lean/metta_kernel/data'
    for filename in ('propext', 'choice', 'axioms'):
        valid = reader.check_file(data / (filename + '.ndjson'), policy='standard')
        require(valid.status == 'accepted' and not valid.assumptions, valid)
    for name, body in forged_axioms():
        standard = reader.read(body, policy='standard', work=20_000_000)
        opened = reader.read(body, policy='open', work=20_000_000)
        require(standard.status == 'refused' and not standard.declarations, (name, standard))
        if name == 'axiom other':
            require(opened.status == 'accepted' and opened.assumptions == '(Assuming ("other"))', opened)
        else:
            require(opened.status == 'refused' and opened.reason == 'axiom-statement'
                    and not opened.declarations, (name, opened))
    print('Standard signatures and explicit assumptions checked.', flush=True)


def name_controls(reader):
    """Whatever a declaration or a level parameter is called, it is found by this name and by no other. The
    library says so in both languages, with this presentation and with the checker in C."""
    import inductive_blocks as b
    from check_kernel import PRINTED, anonymous_cases, assumptions, level_lists, name_cases, spelled
    cases = [*name_cases([(('b',), ()), (('a',), ('a\0b',)), ((5,), (2**64 + 5,)), ((2**63 - 1,), (2**63,))]),
             *anonymous_cases(), *((label, data, verdict == 'accepted') for label, data, verdict, _, _ in level_lists()),
             ('axioms', assumptions(PRINTED), True)]
    paths = [reader.work / f'name-{i}.ndjson' for i in range(len(cases))]
    for path, (_, data, _) in zip(paths, cases):
        path.write_bytes(data)
    questions = '\n'.join(f'(Both {i} (lean:check-authored {quote(path)} $kernel "" open 160 20000000)'
                          f' and (lean:check-file {quote(path)} open))' for i, path in enumerate(paths))
    program = reader.work / 'names.metta'
    program.write_text(f'!(import! &self fs)\n!(import! &self lib_lean)\n'
                       f'!(let $kernel (fs:read-text {quote(reader.kernel)}) (Answers {questions}))\n')

    def printed(part, dialect):
        """A part of a name in the list of the assumptions."""
        if isinstance(part, int):
            return str(part)
        text = part.replace('\\', r'\\').replace('"', r'\"')
        if dialect == 'he':
            text = text.replace('\n', r'\n').replace('\t', r'\t')
            text = re.sub(r'[\0-\x1f\x7f]', lambda c: rf'\x{ord(c[0]):02x}', text)
        return f'"{text}"'

    for dialect in 'petta', 'he':
        p = subprocess.run([reader.binary, '--lang', dialect, program], cwd=ROOT, capture_output=True)
        out = p.stdout.decode()
        answers = re.findall(r'\(Both (\d+) \(LeanGSLT (\w+) .*?\) and \((\w+) ', out, re.S)
        require(p.returncode == 0 and [int(n) for n, *_ in answers] == list(range(len(cases))), (dialect, p.stderr[-300:]))
        for (label, _, good), (_, *answer) in zip(cases, answers):
            require(answer == ['accepted', 'Checked'] if good else
                    answer[0] in ('refused', 'rejected') and answer[1] in ('Refused', 'Declined'), (dialect, label, answer))
        names = ' '.join('(' + ' '.join(printed(part, dialect) for part in name) + ')' for name in PRINTED)
        require(f' complete (Assuming {names})) and ' in out, (dialect, 'names of the assumptions'))

    names = [(), ('a\0b',), (2**64 + 5,), ('user',)]
    doc = spelled(**{f'x{i}': name for i, name in enumerate(names)})
    value = b.fun(b.PROP, body=lambda p: b.fun(p, body=lambda h: h))
    for i in range(len(names)):
        doc.theorem(f'x{i}', b.every(b.PROP, body=lambda p: b.arrow(p, p)), value)
        value = b.const(f'x{i}')
    stream, steps = reader.work / 'names.derivations', reader.work / 'names.applications'
    require(reader.read(doc.encode(), logic=reader.logic, output=stream).status == 'accepted', 'names in derivations')
    require(replay(reader, stream, steps) == len(names), 'theorems of the derivations')
    require([tuple(json.loads(line)[0]) for line in steps.read_text().splitlines()] == names, 'names after a replay')
    print('Names of every kind checked,', len(cases), 'documents, with both checkers and in both languages.', flush=True)


def generic_pair_controls(reader):
    """Unfold a binary tower once per level and keep the two operands typed."""
    import inductive_blocks as b
    from check_kernel import declared_records
    for data in (False, True):
        doc = b.Library().need('Bool', 'Eq')
        doc.family('Point', b.TYPE, [('mk', [b.BOOL] if data else [])])
        ty = b.const('Point')
        for i in range(4):
            name = 'Pair' + str(i)
            doc.family(name, b.TYPE, [('mk', [ty, ty])])
            ty = b.const(name)
        eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
        doc.theorem('equal', b.every(ty, ty, body=lambda x, y: b.call(eq, ty, x, y)),
                    b.fun(ty, ty, body=lambda x, _: b.call(refl, ty, x)))
        export = declared_records(doc)
        answer = reader.read(export, fuel=160, work=160_000_000)
        require(answer.status == ('refused' if data else 'accepted') and
                answer.line == len(export.splitlines()), answer)
        if not data:
            missing = reader.omit(reader.kernel, '(rewrite "GENERIC-PAIR" ')
            without = reader.read(export, kernel=missing, fuel=160, work=20_000_000)
            require(without.status == 'declined' and without.declarations + 1 == answer.declarations,
                    ('missing comparison rule', without))
    print('Repeated projections, data field and missing comparison rule checked.', flush=True)


def cache_controls(reader):
    """Mutate each dependency independently. Never read or edit the live cache."""
    project = reader.work / 'inputs'
    modules = project / 'module'
    modules.mkdir(parents=True)
    (project / 'examples').mkdir()
    kernel = ['KernelPrim.module', 'LeanKernel.module', '../examples/CheckedCalls.module',
              '../examples/LeanLiteralClaims.module', '../examples/LeanEditions.module',
              '../examples/LeanBytes.module']
    for name in kernel + ['LeanLogic.module']:
        shutil.copyfile(reader.modules / name, modules / name)
    key = presentation_key(reader.binary, modules, 'kernel')
    logical = presentation_key(reader.binary, modules, 'logic')
    require(key and logical and key != logical, 'missing presentation identity')
    for name in kernel + ['LeanLogic.module']:
        dep = modules / name
        raw = dep.read_bytes()
        dep.write_bytes(raw + b'\n-- source revision\n')
        require((presentation_key(reader.binary, modules, 'kernel') != key) == (name in kernel), name)
        require((presentation_key(reader.binary, modules, 'logic') != logical) == (name not in kernel), name)
        dep.write_bytes(raw)
    require(presentation_key(reader.example, modules, 'kernel') != key, 'binary identity')
    entry = modules / '../examples/LeanBytes.module'
    entry.write_bytes(b'import "other.module" as other\n' + entry.read_bytes())
    require(presentation_key(reader.binary, modules, 'kernel') is None, 'unknown import graph')
    print('Separate presentation and transitive source identities checked.', flush=True)


def inventory(proof, spec):
    """The sorts, terms and theorems of a proof file. Theorems that the specification
    does not state are local lemmas. Everything else it has to state."""
    text = spec.read_text()
    sorts, terms, public = (len(re.findall(rf"^\s*(?:{kind}) ", text, re.M)) for kind in
                            ("(?:(?:strict|pure|provable|free) )*sort", "term|def", "axiom|theorem"))
    _, _, *counts = struct.unpack_from("<4sBBxxII", proof.read_bytes())
    require(counts[:2] == [sorts, terms] and counts[2] >= public, (counts, sorts, terms, public))
    return tuple(counts)


def proof_transfer(reader, package, tcalc, examples):
    """Run the producer from the supplied applications, then tamper at each boundary."""
    from check_lean_mmb import check_cetta, change_last_rule

    def transfer(case, source, applications, expected):
        path = reader.work / (case + ".mmb")
        p = transport(package, base, source, applications, path)
        require(p.returncode == expected, (case, p.stdout[-300:], p.stderr[-300:]))
        if expected:
            require(not path.exists() and b"DECLINE:" in p.stderr, (case, p.stderr[-300:]))
        return path

    def verify(path, spec, ok):
        checked = subprocess.run(["mm0-c", path], input=spec.read_bytes(), capture_output=True)
        require(checked.returncode == (0 if ok else 255), checked.stderr[-300:])
        verified = subprocess.run([tcalc, path, spec], capture_output=True)
        require(verified.returncode == (0 if ok else 1), verified.stdout[-300:])
        check_cetta(reader.binary, path, spec, reader.binary.parent, ok, claims=0,
                    inventory=inventory(path, spec) if ok else None)

    base, spec = statements(package, reader.example, reader.work)
    steps = reader.work / "applications.ndjson"
    out = transfer("proof", reader.example, steps, 0)
    verify(out, spec, True)
    damaged = reader.work / "wrong-rule.mmb"
    damaged.write_bytes(change_last_rule(out.read_bytes())[0])
    verify(damaged, spec, False)
    alternate = reader.work / "wrong-claim.mm0"
    binder = "(lam x0 (univ base) (lam x1 x0 x1))"
    require(binder in spec.read_text(), "no binder to change")
    alternate.write_text(spec.read_text().replace(binder, binder.replace("x0 x1", "x0 x0"), 2))
    verify(out, alternate, False)
    print("Stock, formal, Transform and CeTTa MM0 replays passed.", out.stat().st_size,
          hashlib.sha256(out.read_bytes()).hexdigest(), flush=True)

    def mutation(case, edit):
        records = [json.loads(line) for line in steps.read_text().splitlines()]
        edit(records)
        data = reader.work / (case + ".ndjson")
        data.write_text("".join(json.dumps(r) + "\n" for r in records))
        transfer(case, reader.example, data, 2)

    mutation("changed-rule", lambda r: r[0][3][-1].__setitem__(0, "Pi"))
    mutation("capture", lambda r: r[0][3][2].__setitem__(1, 1))
    mutation("missing-citation", lambda r: r[1][3][1].__setitem__(1, 2))
    mutation("extra-node", lambda r: r[0][3].append(r[0][3][-1]))
    mutation("cycle", lambda r: r[0][3][-1].__setitem__(2, len(r[0][3])-1))
    mutation("swapped-parents", lambda r: r[0][2].__setitem__(-1, ["Conv", 4, 5]))
    mutation("invalid-level", lambda r: r[0][2][0].__setitem__(2, ["succ", ["zero"]]))
    mutation("truncated", lambda r: r.pop())
    print("Changed rules, capture, citations, sharing, scope and level controls passed.", flush=True)
    if examples:
        paths = sorted(examples.glob("pos*/*.ndjson"))
        require(len(paths) == 4, "expected the four Arena citation fixtures")
        for path in paths:
            stream = reader.work / (path.stem + ".metta")
            result = reader.read(path.read_bytes(), logic=reader.logic, output=stream,
                                 fuel=64, work=1600000)
            require(result.status == "accepted" and result.judgments == 6, result)
            app = reader.work / (path.stem + ".ndjson")
            require(replay(reader, stream, app) == 3, path)
            binary = transfer(path.stem, path, app, 0)
            verify(binary, statements(package, path, reader.work)[1], True)
            print("Checked", path.stem, binary.stat().st_size, "bytes", flush=True)


def benchmark(reader, runs):
    """Time one answer after both compiled texts are in hand. Alternate order."""
    calls = []
    for i in range(runs + 1):
        pair = ['(sample $k "")', '(sample $k $l)']
        calls.extend(pair[::-1] if i % 2 else pair)
    program = f'''!(import! &self fs)
!(import! &self system)
!(import! &self lib_lean)
(= (sample $k $l)
   (let* (($start (system:monotonic-ns))
          ($answer (lean:check-authored {quote(reader.example)} $k $l sealed 160 160000000))
          ($end (system:monotonic-ns)))
     (measured (- $end $start) $answer)))
!(let* (($k (fs:read-text {quote(reader.kernel)}))
        ($l (fs:read-text {quote(reader.logic)})))
    (samples {" ".join(calls)}))
'''
    p = subprocess.run([reader.binary, "--lang", "petta", "-e", program], cwd=ROOT, capture_output=True)
    require(p.returncode == 0, p.stderr[-300:])
    pairs = re.findall(rb"\(measured (\d+) \(LeanGSLT accepted 2 26 ([04]) \d+ \d+ \d+ complete\)\)", p.stdout)
    require(len(pairs) == len(calls), p.stdout[-300:])
    for count, label in [(b"0", "kernel"), (b"4", "kernel + four judgments")]:
        samples = [int(duration) / 1e6 for duration, n in pairs if n == count][1:]
        require(len(samples) == runs, label)
        print(f"013 in-process {label}, median {statistics.median(samples):.3f} ms, "
              f"{runs} measurements after warm-up, includes Transform program read")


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


def check_corpus(reader, archive, args):
    outcomes = Counter()
    times = []
    failed = []
    for path, data in arena_members(archive, reader.example, tutorials=args.tutorials,
                                    leanchecker=args.leanchecker):
        start = time.perf_counter()
        try:
            out = reader.read(data, fuel=args.fuel, work=args.work, policy="open",
                              timeout=args.timeout)
        except subprocess.TimeoutExpired:
            outcomes[path.parts[0], "timeout"] += 1
            failed.append((str(path), "timeout"))
            print(path, "timeout", flush=True)
            continue
        elapsed = time.perf_counter() - start
        times.append(elapsed)
        tag = path.parts[0]
        outcomes[tag, out.status] += 1
        if (out.status not in (("accepted",) if tag == "good" else ("refused", "rejected"))
                or (tag == "good" and out.line != len(data.splitlines()))):
            failed.append((str(path), out))
        print(path, out.status, out.reason, out.declarations, out.line,
              out.calls, out.hits, out.work, f"{elapsed:.6f}", flush=True)
    print(outcomes, flush=True)
    if times:
        print("Finished wall seconds per process, median", statistics.median(times), "max", max(times))
    if args.tutorials:
        require(outcomes.total() == 141 and outcomes["good", "accepted"] == 94, outcomes)
    require(not failed, failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("mettapedia", type=Path)
    suites = parser.add_mutually_exclusive_group()
    suites.add_argument("--tutorials", type=Path, help="check the 141 tutorial members")
    suites.add_argument("--suite", type=Path, help="check every NDJSON export in the archive")
    parser.add_argument("--timeout", type=float, help="optional per-process deadline in seconds")
    parser.add_argument("--leanchecker", type=Path, help="verify the archive labels with Lean's --from-export")
    parser.add_argument("--mmb-tcalc", type=Path, help="also check the MM0 proof using this Transform verifier")
    parser.add_argument("--arena-controls", type=Path, help="additional citation fixtures from check_arena_013.py")
    parser.add_argument("--nested", action="store_true", help="export and check nested inductive recursors")
    parser.add_argument("--telescopes", action="store_true", help="compare inductive telescopes and recursors with Lean")
    parser.add_argument("--literals", action="store_true",
                        help="check the literal families, altered definitions and scalar values")
    parser.add_argument("--quotients", action="store_true",
                        help="check authored quotient admission, partial exports, and forged records")
    parser.add_argument("--bench", type=int, help="in-process measurements per mode on tutorial 013")
    parser.add_argument("--fuel", type=int, default=160)
    parser.add_argument("--work", type=int, default=160000000)
    args = parser.parse_args()
    metta = args.mettapedia.resolve(strict=True) / "metta"
    with tempfile.TemporaryDirectory() as work:
        reader = Reader(args.binary.resolve(strict=True), metta / "gslt/module",
                        Path(work), metta / "mm0/lean/arena/013_thmProof.ndjson")
        controls(reader)
        axiom_controls(reader)
        name_controls(reader)
        generic_pair_controls(reader)
        cache_controls(reader)
        if args.telescopes:
            from inductive_telescope_controls import check_telescopes
            check_telescopes(reader, metta.parent / "lean/mettapedia", args)
        if args.nested:
            from nested_inductives import check_nested
            check_nested(reader, metta.parent / "lean/mettapedia", args)
        if args.literals:
            from literal_operations import check_literals
            check_literals(reader, metta.parent / "lean/mettapedia")
        if args.quotients:
            from quotient_controls import check_quotients
            check_quotients(reader, metta.parent / "lean/mettapedia", args)
        if args.bench:
            benchmark(reader, args.bench)
        if args.mmb_tcalc:
            proof_transfer(reader, metta.parent / "lean/mettapedia", args.mmb_tcalc.resolve(strict=True),
                           args.arena_controls.resolve(strict=True) if args.arena_controls else None)
        if args.tutorials or args.suite:
            check_corpus(reader, args.tutorials or args.suite, args)


if __name__ == "__main__":
    main()
