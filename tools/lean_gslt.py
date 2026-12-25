#!/usr/bin/env python3
"""Check Lean exports in CeTTa.

The default uses the authored GSLTs. With --evaluate the higher-order
MeTTa program streams its evidence to the Lean reader, one packet of proof
steps for each declaration, also for projections, literals and let
annotations. With --mmb the reader writes a receipt as well, a proof file
for MM0 checkers. Build leanEvidence in the Lean package for evaluation or
--mmb. Only the evaluation path transfers proofs for mixed declaration
kinds. For --mmb also supply mm0-rs and mm0-c on PATH.
"""
import argparse
import contextlib
from dataclasses import dataclass
from functools import cached_property
import hashlib
import json
import re
from pathlib import Path
import select
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def quote(path):
    return json.dumps(str(path), ensure_ascii=False)


@dataclass(frozen=True)
class Result:
    status: str
    declarations: int
    line: int
    judgments: int
    calls: int
    hits: int
    work: int
    reason: str
    assumptions: str | None = None

    @property
    def records_match(self) -> bool | None:
        """Whether every supplied record matched the installed declaration."""
        if self.status != "accepted":
            return None
        return self.reason == "complete"


def result(code, stdout, stderr):
    lines = stdout.decode().splitlines()
    answers = [s for s in lines if s.startswith("(LeanGSLT ") and s.endswith(")")]
    require(code == 0 and len(answers) == 1, (code, lines[-4:], stderr[-300:]))
    values = answers[0][1:-1].split(maxsplit=9)
    require(len(values) == 9 or (len(values) == 10 and values[9].startswith('(Assuming ')), answers)
    return Result(values[1], *map(int, values[2:8]), *values[8:])


def presentation_key(binary, modules, kind):
    """Fingerprint the source, compiler and its runtime libraries, never a proof history."""
    h = hashlib.sha256()

    def add(label, path):
        h.update(label.encode() + b'\0')
        h.update(hashlib.sha256(path.read_bytes()).digest())

    h.update(kind.encode() + b'\0')
    add('compiler', binary)
    add('driver', Path(__file__))
    for folder in (ROOT / 'lib', ROOT / 'langdef' / 'parsers'):
        for p in sorted(folder.rglob('*')):
            if p.is_file():
                add(str(p.relative_to(ROOT)), p)
    # Only cache the closed set of imports used by these presentations.
    # An edited or unfamiliar import graph still compiles from source.
    sources = (['LeanLogic.module'] if kind == 'logic' else
               ['../examples/LeanBytes.module', '../examples/LeanEditions.module',
                '../examples/LeanLiteralClaims.module', '../examples/CheckedCalls.module',
                'LeanKernel.module', 'KernelPrim.module'])
    for name in sources:
        p = modules / name
        add(name, p)
        imports = re.findall(r'\bimport\b\s*(".*?"|\S+)', p.read_text())
        if imports != [json.dumps(source) for source in KERNEL_IMPORTS.get(name, ())]:
            return None
    return h.hexdigest()


KERNEL_IMPORTS = {
    '../examples/LeanBytes.module': ('LeanEditions.module',),
    '../examples/LeanEditions.module': ('LeanLiteralClaims.module',),
    '../examples/LeanLiteralClaims.module': ('CheckedCalls.module',),
    '../examples/CheckedCalls.module': ('../module/LeanKernel.module',),
    'LeanKernel.module': ('KernelPrim.module',),
}


class Reader:
    def __init__(self, binary, modules, work, *, cache=None):
        self.binary = binary
        self.work = work
        self.modules = modules
        self.cache = cache
        self.kernel = self._prepare('kernel', 'CheckedCalls.tcalc')

    @cached_property
    def logic(self):
        return self._prepare('logic', 'LeanLogic.tcalc')

    def _prepare(self, kind, name):
        path = self.work / name
        key = presentation_key(self.binary, self.modules, kind) if self.cache else None
        entry = self.cache / key if key else None
        if entry:
            try:
                header, _, data = entry.read_bytes().partition(b'\n')
                if data and header == hashlib.sha256(key.encode() + data).hexdigest().encode():
                    path.write_bytes(data)
                    print(name, hashlib.sha256(data).hexdigest(), flush=True)
                    return path
            except OSError:
                pass
        driver = self.work / f'prepare-{kind}.metta'
        driver.write_text(f'''!(import! &self {quote(ROOT / "lib/lean_gslt.metta")})
!(case (lean:prepare-{kind} {quote(self.modules)})
    (((Compiled $_rules $_frames $program)
      (let $_ (fs:write {quote(path)} $program) Prepared))
     ($err $err)))
''')
        p = subprocess.run([self.binary, "--lang", "petta", driver], cwd=ROOT, capture_output=True)
        require(p.returncode == 0 and p.stdout.splitlines()[-1:] == [b"Prepared"],
                (p.stdout + p.stderr).decode()[-400:])
        data = path.read_bytes()
        require(data.startswith(b'(step one)'), f'invalid {name}')
        if entry and key == presentation_key(self.binary, self.modules, kind):
            # A read-only installation can always use the local preparation.
            with contextlib.suppress(OSError):
                entry.parent.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryDirectory(dir=entry.parent) as tmp:
                    staged = Path(tmp) / name
                    staged.write_bytes(hashlib.sha256(key.encode() + data).hexdigest().encode() + b'\n' + data)
                    staged.replace(entry)
        print(name, hashlib.sha256(data).hexdigest(), flush=True)
        return path

    def command(self, path="-", *, kernel=None, logic=None, policy="sealed",
                fuel=32, work=300000, output=None):
        definitions = f'(fs:read-text {quote(logic)})' if logic else '""'
        op = "write-derivations" if output else "check-authored"
        dest = " " + quote(output) if output else ""
        call = f'''!(import! &self fs)
!(import! &self lib_lean)
!(lean:{op} {quote(path)} (fs:read-text {quote(kernel or self.kernel)})
  {definitions} {policy} {fuel} {work}{dest})'''
        return [self.binary, "--lang", "petta", "-e", call]

    def check_file(self, path, *, timeout=None, policy="sealed", fuel=160, work=160000000,
                   derive=False):
        """One process per input. Only the compiled presentation is shared."""
        cmd = self.command(path.resolve(strict=True), policy=policy, fuel=fuel, work=work,
                           logic=self.logic if derive else None)
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=timeout)
        return result(proc.returncode, proc.stdout, proc.stderr)


def proof_steps(proof, rules):
    """Project a replayed graph to equality steps, keeping shared addresses."""
    require(proof[0] == "derivation" and proof[1][0] == "terms", "missing shared term table")
    terms = proof[1]
    nodes = proof[1:]  # one-based, entry zero holds the term table
    index = {}
    steps = []
    sites = {}

    def level(ref):
        term = terms[int(ref)]
        require(term[:2] == ("app", '"@tuple"'), term)
        head = json.loads(terms[int(term[2])])
        if head == "lean:param":
            return ["param", int(terms[int(term[3])])]
        require(head in ("lean:zero", "lean:succ", "lean:max", "lean:imax"), head)
        return [head[5:], *map(level, term[3:])]

    # Transform may order hypotheses by fresh identity. Reconstruct the
    # lexical telescope by following the binding premises from the root.
    scopes = {len(nodes)-1: ()}
    for ordinal in range(len(nodes)-1, 0, -1):
        node = nodes[ordinal]
        scope = scopes[ordinal]
        bound = {h[1] for h in node[1][3][1:] if h[0] == "binding"}
        require(set(scope) == bound, "different active binders")
        if node[0] == "assumption":
            continue
        for parent in map(int, node[4][1:]):
            require(0 < parent < ordinal, "forward proof reference")
            under = {h[1] for h in nodes[parent][1][3][1:] if h[0] == "binding"}
            extension = under - bound
            require(bound <= under and len(extension) <= 1, "invalid premise scope")
            wanted = tuple(extension) + scope
            require(scopes.setdefault(parent, wanted) == wanted, "inconsistent shared scope")

    for ordinal in range(1, len(nodes)):
        node = nodes[ordinal]
        if node[0] == "assumption":
            continue
        require(node[0] == "inference", node[0])
        site = node[2]
        code = site[1] if isinstance(site, tuple) and site[0] == "instance" else site
        rule = rules[int(code)]
        sites[ordinal] = rule
        parents = list(map(int, node[4][1:]))
        require(all(0 < p < ordinal for p in parents), parents)
        if rule == "CitedLevel":
            continue
        if rule == "Var":
            [hyp] = parents
            assumption = nodes[hyp]
            require(assumption[0] == "assumption", assumption[0])
            require(assumption[1][2][1] == node[1][2][1], "lookup mismatch")
            args = [scopes[ordinal].index(assumption[1][2][1])]
        elif rule == "SortEq":
            [premise] = parents
            require(sites[premise] == "CitedLevel", premise)
            args = list(map(level, nodes[premise][1][2][1:]))
        elif rule == "CitedConstant":
            require(not parents and node[5][0] == "reads", node)
            [source] = node[5][1:]
            args = [int(source)]
        else:
            args = [index[p] for p in parents]
        index[ordinal] = len(steps)
        steps.append([rule, *args])
    require(len(nodes)-1 in index, "root must be an equality")
    return steps


def name_parts(name):
    parts = []
    while name != ('"lean:anonymous"',):
        tag, name, part = name
        if tag == '"lean:num"':
            parts.append(int(part))
        else:
            require(tag == '"lean:str"' and part[0] == ("Free", '"Text"'), tag)
            parts.append(json.loads(part[1], strict=False))  # characters stand for themselves
    return parts[::-1]


def replay(reader, stream, destination):
    # Reuse the ordinary Transform parser and checker. The target Lean reader
    # supplies the environment and statements from the separate NDJSON input.
    sys.path.insert(0, str(ROOT / "tests/tcalc"))
    from guest_derivations import display, execute, forms

    theory = reader.logic.read_text()
    rules = [item[1] for item in forms(theory) if item[0] == "infer"]
    count = 0
    with stream.open() as inp, destination.open("x") as out:
        for line in inp:
            [record] = forms(line)
            if record[0] == "complete":
                require(int(record[1]) == count and not inp.read(), "bad end of proof stream")
                return count
            count += 1
            require(record[0] == "theorem" and int(record[1]) == count, "out-of-order theorem")
            require(record[5][0] == "facts" and all(f[0] == "put" for f in record[5][1:]), record[5])
            prefix = theory + "\n" + "\n".join(map(display, record[5][1:]))
            pair = []
            for claim in record[6:8]:
                require(claim[0] == "read-judgment" and claim[2][0] == "conclusion", "unbound root")
                [checked] = execute(reader.binary, prefix, display(claim), 500000)
                require(checked.startswith("(judgment-proof checked "), checked[:150])
                pair.append(proof_steps(claim[1], rules))
            require(len(pair) == 2, "missing proof")
            if int(record[4]) == 0:
                require(len(record) == 9 and record[8][0] == "put", "missing constant")
                theory += "\n" + display(record[8]) + "\n"
            else:
                require(len(record) == 8, "unexpected constant")
            print(json.dumps([name_parts(record[3]), int(record[4]), *pair]), file=out, flush=True)
    raise AssertionError("incomplete proof stream")


def prepare_library(package, work):
    """Join the theory of the receipts from its layers and compile it, independently
    of the submitted proof."""
    lib = subprocess.run(["mm0-rs", "join", "natops.mm0"], cwd=package.parents[1] / "metta/mm0/lean",
                         capture_output=True, text=True, check=True).stdout
    (work / "base.mm1").write_text(lib)
    base = work / "base.mmb"
    subprocess.run(["mm0-rs", "compile", "-W", "base.mm1", base], cwd=work, check=True)
    subprocess.run(["mm0-c", base], input=lib, text=True, cwd=work, check=True)
    return base, lib


def statements(package, source, work):
    """Fix the public claims from the export before consuming any proof."""
    base, lib = prepare_library(package, work)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/arena_statements.lean", "--natops",
                    source, work / "statements.mm0"], cwd=package, check=True)
    text = (work / "statements.mm0").read_text()
    include = 'import "natops.mm0";'
    require(text.count(include) == 1, "unexpected statement format")
    spec = work / "joined.mm0"
    spec.write_text(text.replace(include, lib))
    return base, spec


def transport(package, base, source, applications, output):
    exe = package / ".lake/build/bin/leanEvidence"
    with applications.open("rb") as derivations:
        return subprocess.run([exe, base, source, output], stdin=derivations, cwd=package,
                              capture_output=True)


def certificate(reader, package, source, count):
    """Perform proof transfer, formal replay and stock verification."""
    base, spec = statements(package, source, reader.work)
    steps = reader.work / "applications.ndjson"
    require(replay(reader, reader.work / "derivations.metta", steps) == count,
            "incomplete declaration history")
    binary = reader.work / "proof.mmb"
    command = transport(package, base, source, steps, binary)
    require(command.returncode == 0, (command.stdout + command.stderr).decode()[-600:])
    with spec.open("rb") as reference:
        subprocess.run(["mm0-c", binary], stdin=reference, cwd=reader.work, check=True)
    return binary, spec


def claim_count(work):
    """Count just the public declarations appended to the fixed MM0 library."""
    with (work / "statements.mm0").open(encoding="utf-8") as statements:
        return sum(line.startswith("theorem ") for line in statements)


def evaluate(binary, package, source, budget, policy, directory, work):
    """Check each packet as CeTTa evaluates the declaration."""
    producer = package / ".lake/build/bin/leanEvidence"
    require(producer.is_file(), "build leanEvidence in the Lean package")
    path = "-" if source == "-" else Path(source).resolve(strict=True)
    command = [producer, *(["--open"] if policy == "open" else []), "--live", binary, str(budget), path]
    if directory:
        base, library = prepare_library(package, work)
        proof, spec = work / "proof.mmb", work / "statements.mm0"
        steps = work / "applications.ndjson"
        command.extend((base, proof, spec, steps))
    code = subprocess.run(command, cwd=ROOT).returncode
    if code or not directory:
        return code if code in (0, 1, 2) else 3
    require(spec.read_text().startswith(library), "the statements are not those of this theory")
    with spec.open("rb") as reference:
        subprocess.run(["mm0-c", proof], stdin=reference, cwd=work, check=True)
    directory.mkdir()
    for item in (proof, spec, steps):
        shutil.copyfile(item, directory / item.name)
    with proof.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    count = claim_count(work)
    if count:
        print("MM0 verified", count, "public claims,", proof.stat().st_size, "bytes", digest)
    else:
        print("MM0 library verified, 0 public claims. Admission checked separately.", digest)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="CeTTa executable")
    parser.add_argument("mettapedia", type=Path, help="MeTTapedia checkout")
    parser.add_argument("source", help="lean4export NDJSON file or - for stdin")
    parser.add_argument("more", nargs="*", type=Path,
                        help="additional exports, each checked from an empty environment")
    parser.add_argument("--no-cache", action="store_true", help="compile directly from source")
    parser.add_argument("--policy", choices=("sealed", "standard", "open"), default="sealed",
                        help="standard allows the three canonical axioms, open also reports extra assumptions")
    parser.add_argument("--fuel", type=int, help="search depth in the authored checker (default 160)")
    parser.add_argument("--work", type=int, default=160000000, help="work per declaration, or per judgment with --evaluate")
    mode = parser.add_mutually_exclusive_group()
    parser.add_argument("--evaluate", action="store_true",
                        help="stream checked proofs from the higher-order MeTTa evaluator")
    mode.add_argument("--derive", action="store_true", help="also derive both judgments per theorem")
    mode.add_argument("--mmb", type=Path, help="new directory for checked MM0 output (theorems only without --evaluate)")
    args = parser.parse_args()
    if args.more and (args.source == "-" or Path("-") in args.more or args.mmb or args.evaluate):
        parser.error("multiple exports require ordinary files and authored checking")
    if args.policy == "standard" and (args.evaluate or args.mmb):
        parser.error("standard policy is available for authored checking only")
    repository = args.mettapedia.resolve(strict=True)
    if args.evaluate and args.derive:
        parser.error("--evaluate produces its own evidence")
    if args.evaluate and args.fuel is not None:
        parser.error("--evaluate uses --work for its computation budget")
    if args.fuel is None:
        args.fuel = 160
    if args.work < 0 or args.fuel < 0:
        parser.error("work and fuel must be nonnegative")
    if args.mmb and args.mmb.exists():
        parser.error("output directory already exists")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.evaluate:
            return evaluate(args.binary.resolve(strict=True), repository / "lean/mettapedia",
                            args.source, args.work, args.policy, args.mmb, work)
        reader = Reader(args.binary.resolve(strict=True), repository / "metta/gslt/module", work,
                        cache=None if args.no_cache else ROOT / "runtime/lean/gslt-cache")
        if args.more:
            code = 0
            for path in [Path(args.source), *args.more]:
                observed = reader.check_file(path, fuel=args.fuel, work=args.work,
                                             policy=args.policy, derive=args.derive)
                print(path, observed, flush=True)
                code = max(code, exit_code(observed))
            return code
        logical = args.derive or args.mmb is not None
        cmd = reader.command("-" if args.mmb else args.source, fuel=args.fuel, work=args.work, policy=args.policy,
                             logic=reader.logic if logical else None,
                             output=work / "derivations.metta" if args.mmb else None)
        if args.mmb:
            # Feed CeTTa the original byte stream once and preserve those same
            # bytes for the independent statement reader. A bad prefix may
            # stop the reader while the input is still open.
            source = work / "export.ndjson"
            with contextlib.ExitStack() as stack:
                data = sys.stdin.buffer if args.source == "-" else stack.enter_context(open(args.source, "rb"))
                pipe = stack.enter_context(subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                          stderr=subprocess.PIPE, cwd=ROOT))
                with source.open("xb") as saved:
                    try:
                        while pipe.poll() is None:
                            if not select.select([data], [], [], 0.1)[0]:
                                continue
                            block = data.read1(65536)
                            if not block:
                                break
                            pipe.stdin.write(block)
                            pipe.stdin.flush()
                            saved.write(block)
                    except BrokenPipeError:
                        pass
                out, err = pipe.communicate()
                observed = result(pipe.returncode, out, err)
        else:
            p = subprocess.run(cmd, capture_output=True, cwd=Path.cwd())
            observed = result(p.returncode, p.stdout, p.stderr)
        print(observed, flush=True)
        if observed.status != "accepted":
            return exit_code(observed)
        if args.mmb:
            proof, spec = certificate(reader, repository / "lean/mettapedia", source, observed.declarations)
            args.mmb.mkdir()
            for item in (proof, spec, work / "applications.ndjson", work / "derivations.metta"):
                shutil.copyfile(item, args.mmb / item.name)
            print("MM0 verified", proof.stat().st_size, "bytes", hashlib.sha256(proof.read_bytes()).hexdigest())
    return 0


def exit_code(observed):
    return {"accepted": 0, "refused": 1, "rejected": 1, "declined": 2}.get(observed.status, 3)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, AssertionError, RuntimeError, subprocess.CalledProcessError) as err:
        print(f"execution failed: {err}", file=sys.stderr)
        raise SystemExit(3)
