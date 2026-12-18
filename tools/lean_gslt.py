#!/usr/bin/env python3
"""Check Lean exports in CeTTa.

The default uses the authored GSLTs. With --evaluate the higher-order
MeTTa program streams LeanLogic evidence to the Lean reader. Build
leanEvidence in the Lean package for evaluation or --mmb. Only the
evaluation path transfers proofs for mixed declaration kinds. Use --proj
for projection syntax. Projection replay checks let annotations, but
projection receipts cannot yet include them. For --mmb also supply
mm0-rs and mm0-c on PATH.
"""
import argparse
import contextlib
from dataclasses import dataclass
import hashlib
import json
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
    values = answers[0][1:-1].split()
    require(len(values) == 9, answers)
    return Result(values[1], *map(int, values[2:8]), values[8])


class Reader:
    def __init__(self, binary, modules, work):
        self.binary = binary
        self.work = work
        self.kernel = work / "CheckedCalls.tcalc"
        self.logic = work / "LeanLogic.tcalc"
        driver = work / "prepare.metta"
        driver.write_text(f'''!(import! &self {quote(ROOT / "lib/lean_gslt.metta")})
!(case (lean:prepare {quote(modules)})
    (((LeanPresentations $k $l)
      (let* (($a (fs:write {quote(self.kernel)} $k)) ($b (fs:write {quote(self.logic)} $l)))
        Prepared))
     ($err $err)))
''')
        p = subprocess.run([binary, "--lang", "petta", driver], cwd=ROOT, capture_output=True)
        require(p.returncode == 0 and p.stdout.splitlines()[-1:] == [b"Prepared"],
                (p.stdout + p.stderr).decode()[-400:])
        for path in (self.kernel, self.logic):
            print(path.name, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)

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
        require(term[:2] == ("app", '","'), term)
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
            parts.append(json.loads(part[1]))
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


def prepare_library(package, work, *, projections=False):
    """Fix the library independently of the submitted proof."""
    theory = package.parents[1] / "metta/mm0/lean"
    lib = (theory / "core.mm0").read_text()
    parent = "core"
    for name in (("alpha", "proj") if projections else ("alpha",)):
        (work / f"{parent}.mm0").write_text(lib)
        layer = (theory / f"{name}.mm0").read_text()
        include = f'import "{parent}.mm0";'
        require(layer.count(include) == 1, f"unexpected import in {name}.mm0")
        lib = layer.replace(include, lib)
        parent = name
    (work / "base.mm1").write_text(layer)
    base = work / "base.mmb"
    subprocess.run(["mm0-rs", "compile", "-W", "base.mm1", base], cwd=work, check=True)
    subprocess.run(["mm0-c", base], input=lib, text=True, cwd=work, check=True)
    return base, lib


def join_statements(work, lib, *, projections=False):
    spec = work / "joined.mm0"
    text = (work / "statements.mm0").read_text()
    include = 'import "proj.mm0";' if projections else 'import "alpha.mm0";'
    require(text.count(include) == 1, "unexpected statement format")
    spec.write_text(text.replace(include, lib))
    return spec


def statements(package, source, work):
    """Fix the public claims from the export before consuming any proof."""
    base, lib = prepare_library(package, work)
    subprocess.run(["lake", "env", "lean", "--run", "scripts/arena_statements.lean",
                    source, work / "statements.mm0"], cwd=package, check=True)
    return base, join_statements(work, lib)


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


def evaluate(binary, package, source, budget, policy, directory, work, *, projections=False, compact=False):
    """Check each evidence pair as CeTTa evaluates the declaration."""
    producer = package / ".lake/build/bin/leanEvidence"
    require(producer.is_file(), "build leanEvidence in the Lean package")
    path = "-" if source == "-" else Path(source).resolve(strict=True)
    vocabulary = ["--compact"] if compact else ["--proj"] if projections else []
    command = [producer, *vocabulary,
               *(["--open"] if policy == "open" else []), "--live", binary, str(budget), path]
    if directory:
        base, library = prepare_library(package, work, projections=projections)
        proof = work / "proof.mmb"
        steps = work / "applications.ndjson"
        command.extend((base, proof, work / "statements.mm0", steps))
    code = subprocess.run(command, cwd=ROOT).returncode
    if code or not directory:
        return code if code in (0, 1, 2) else 3
    spec = join_statements(work, library, projections=projections)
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
    parser.add_argument("--policy", choices=("sealed", "open"), default="sealed",
                        help="open admits new axioms")
    parser.add_argument("--fuel", type=int, help="search depth in the authored checker (default 160)")
    parser.add_argument("--work", type=int, default=160000000, help="work per declaration, or per judgment with --evaluate")
    mode = parser.add_mutually_exclusive_group()
    parser.add_argument("--evaluate", action="store_true",
                        help="stream checked proofs from the higher-order MeTTa evaluator")
    vocabulary = parser.add_mutually_exclusive_group()
    vocabulary.add_argument("--proj", action="store_true",
                            help="check structure projections with --evaluate (let proofs require verdict-only mode)")
    vocabulary.add_argument("--compact", action="store_true",
                            help="check compact literals, arithmetic and projections with --evaluate")
    mode.add_argument("--derive", action="store_true", help="also derive both judgments per theorem")
    mode.add_argument("--mmb", type=Path, help="new directory for checked MM0 output (theorems only without --evaluate)")
    args = parser.parse_args()
    repository = args.mettapedia.resolve(strict=True)
    if (args.proj or args.compact) and not args.evaluate:
        parser.error("--proj and --compact require --evaluate")
    if args.compact and args.mmb:
        parser.error("the compact evaluator currently supports verdicts only")
    if args.evaluate and args.derive:
        parser.error("--evaluate produces its own evidence")
    if args.evaluate and args.fuel is not None:
        parser.error("--evaluate uses --work for its computation budget")
    if args.fuel is None:
        args.fuel = 160
    if args.work < 0:
        parser.error("work allowance must be nonnegative")
    if args.mmb and args.mmb.exists():
        parser.error("output directory already exists")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.evaluate:
            return evaluate(args.binary.resolve(strict=True), repository / "lean/mettapedia",
                            args.source, args.work, args.policy, args.mmb, work,
                            projections=args.proj, compact=args.compact)
        reader = Reader(args.binary.resolve(strict=True), repository / "metta/gslt/module", work)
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
            return {"refused": 1, "rejected": 1, "declined": 2}.get(observed.status, 3)
        if args.mmb:
            proof, spec = certificate(reader, repository / "lean/mettapedia", source, observed.declarations)
            args.mmb.mkdir()
            for item in (proof, spec, work / "applications.ndjson", work / "derivations.metta"):
                shutil.copyfile(item, args.mmb / item.name)
            print("MM0 verified", proof.stat().st_size, "bytes", hashlib.sha256(proof.read_bytes()).hexdigest())
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, AssertionError, RuntimeError, subprocess.CalledProcessError) as err:
        print(f"execution failed: {err}", file=sys.stderr)
        raise SystemExit(3)
