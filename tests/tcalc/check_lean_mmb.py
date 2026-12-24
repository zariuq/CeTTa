#!/usr/bin/env python3
"""Replay the Lean GSLT proof producer's direct MMB with independent checks.

Build arenaMM0 and Mettapedia.Languages.MM0.LeanLogic.ArenaReplay
in the MeTTapedia Lean package. Put stock mm0-c and mm0-rs on PATH.
mm0-rs compiles the library and separate controls. The direct
producer writes proof bytes itself. Use --interpreted to run that producer
through Lean's interpreter.
"""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import statistics
import struct
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run(cmd, cwd, stdin=None, expect=0, contains=None):
    p = subprocess.run(cmd, cwd=cwd, input=stdin, text=True, capture_output=True)
    text = p.stdout + p.stderr
    if p.returncode != expect or (contains and contains not in text):
        raise RuntimeError(f"{cmd} returned {p.returncode}, expected {expect} and {contains!r}\n"
                           f"{text[:800]}")
    return p.stdout


def audit(package, allowed):
    """Fail if a theorem is missing or its transitive assumptions changed."""
    roots = {
        "Formats.MMB.Encode": ("command_read", "checkedProof_read", "checkedUnify_read",
                               "theorem_read"),
        "Formats.MMB.ProofEncoding": ("encode_read", "Builder.finish_read", "reference_allocated",
                                      "checkAssertion_restrict", "readExport_sort", "readExport_derives_with_sorts",
                                      "readExport_derives"),
        "LeanLogic.ArenaReplay": ("names_nodup", "statement_at", "licensed", "replay_at",
                                  "replay_at_with_sorts", "reconstruction_formation", "history_wf",
                                  "licensed_type", "replay_at_with_formation"),
    }
    names = [f"Mettapedia.Languages.MM0.{ns}.{name}" for ns, group in roots.items()
             for name in group]
    commands = ["import Mettapedia.Languages.MM0.LeanLogic.ArenaReplay",
                *(f"#print axioms {name}" for name in names)]
    text = run(["lake", "env", "lean", "--stdin"], package, "\n".join(commands) + "\n")
    for name in names:
        header = f"'{name}' depends on axioms: ["
        if f"'{name}' does not depend on any axioms" in text:
            continue
        _, found, rest = text.partition(header)
        items, end, _ = rest.partition("]")
        if not found or not end:
            raise RuntimeError(f"missing Lean axiom audit for {name}")
        used = {ax.strip() for ax in items.split(",") if ax.strip()}
        if used - allowed:
            raise RuntimeError(f"{name} relies on {sorted(used - allowed)}")
    print(f"Checked transitive assumptions of {len(names)} MMB and Arena theorems.")


def instruction(data, pos):
    tag = data[pos] & 63
    width = (0, 1, 2, 4)[data[pos] >> 6]
    end = pos + 1 + width
    if end > len(data):
        raise ValueError("truncated instruction")
    return tag, int.from_bytes(data[pos + 1 : end], "little"), end


def change_last_rule(data):
    """Select a different in-range axiom by flipping one operand bit."""
    pos, = struct.unpack_from("<I", data, 24)
    last = None
    while True:
        kind, length, start = instruction(data, pos)
        if not kind:
            break
        end = pos + length
        if not start <= end < len(data):
            raise ValueError("invalid MMB statement extent")
        if kind == 6:
            last = None
            while start < end:
                offset = start
                op, rule, start = instruction(data, start)
                if op in (0x14, 0x15):
                    last = (offset, rule)
                if op == 0:
                    break
            if start != end or data[end - 1] != 0:
                raise ValueError("invalid theorem terminator")
        pos = end
    if last is None or last[1] != 81 or data[last[0]] >> 6 != 1:
        raise ValueError("expected the final equality transfer from the pinned theory")
    altered = bytearray(data)
    altered[last[0] + 1] ^= 1
    return bytes(altered), last[0] + 1


def check_cetta(binary, mode, proof, spec, work, expected, declarations=2, *, claims=None,
                inventory=(10, 45, 82)):
    quote = lambda p: json.dumps(str(p), ensure_ascii=False)
    program = ('!(import! &self mm0kernel)\n'
               f'!(mm0:check-mmb {quote(proof)} {quote(spec)})')
    args = [binary, "--check", f"kernel.mm0={mode}", "-e", program]
    out = run(args, work)
    lines = out.strip().splitlines()
    if len(lines) != 2 or lines[0] != "true":
        raise RuntimeError(f"unexpected CeTTa result: {out[:400]}")
    if expected:
        if claims is None:
            claims = 2 * declarations
        sorts, terms, axioms = inventory
        if lines[1] != f"(mm0:verified {sorts} {terms} {axioms + claims})":
            raise RuntimeError(f"CeTTa {mode}: {lines[1]}")
    elif not lines[1].startswith('(mm0:refused "REFUSED"'):
        raise RuntimeError(f"CeTTa {mode} did not reject the changed proof: {lines[1]}")


def time_readers(repeats, work, binary, proof, spec, stock, tcalc):
    """Time one check per fresh process with identical proof and specification bytes."""
    raw = spec.read_text()
    readers = {
        "mm0-c": lambda: run([stock, proof], work, raw),
        "mmb_tcalc": lambda: run([tcalc, proof, spec], work, contains="82 axioms, 4 theorems ("),
    }
    for mode in ("reference", "fast", "checked"):
        readers[f"cetta-{mode}"] = lambda m=mode: check_cetta(binary, m, proof, spec,
                                                           binary.parent, True)
    names = list(readers)
    samples = {name: [] for name in readers}
    for i in range(repeats):
        start = i % len(names)
        for name in names[start:] + names[:start]:
            before = time.perf_counter_ns()
            readers[name]()
            samples[name].append((time.perf_counter_ns() - before) / 1e6)
    for name, times in samples.items():
        p90 = sorted(times)[(9 * len(times) - 1) // 10]
        print(f"{name} with launch: median {statistics.median(times):.3f} ms, p90 {p90:.3f} ms")
    (work / "reader-ms.json").write_text(json.dumps(samples, indent=2) + "\n")


def check_formation(producer, package, base, source, work, binary, rs, stock):
    """Prop : Type is true. A Lean theorem whose declared type is Type is invalid."""
    records = [json.loads(source.read_text().splitlines()[0]),
               {"in": 1, "str": {"pre": 0, "str": "sortAsTheorem"}},
               {"il": 1, "succ": 0}, {"ie": 0, "sort": 0}, {"ie": 1, "sort": 1},
               {"thm": {"all": [1], "levelParams": [], "name": 1, "type": 1, "value": 0}}]
    export = work / "sort.ndjson"
    export.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in records))
    (work / "sort.mm1").write_text("""import "alpha.mm0";
pub theorem sortAsTheorem (E: world):
  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $ =
  '(! sortEq $ E $ $ zero $ $ empty $ $ base $ $ base $ (! levelZero $ zero $));
""")
    proof = work / "sort.mmb"
    run([rs, "compile", "-W", "sort.mm1", proof], work)
    # Establish the validity of the supplied value proof in isolation.
    library = (work / "alpha.mm0").read_text().replace('import "core.mm0";',
                                                      (work / "core.mm0").read_text())
    value_only = library + """
theorem sortAsTheorem (E: world):
  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $;
"""
    run([stock, proof], work, value_only)
    claims = work / "sort.mm0"
    run(["lake", "env", "lean", "--run", "scripts/arena_statements.lean", export, claims],
        package, contains="wrote 2 public MM0 statements")
    fixed = work / "sort_joined.mm0"
    fixed.write_text(claims.read_text().replace('import "alpha.mm0";', library))
    if "sortAsTheorem__prop" not in fixed.read_text():
        raise ValueError("the independent generator omitted formation")
    run([stock, proof], work, fixed.read_text(), expect=255)
    for mode in ("reference", "fast", "checked"):
        check_cetta(binary, mode, proof, fixed, binary.parent, False)
    # Omission and substitution are different errors. Also submit the
    # right number of valid proofs with the wrong first proposition.
    wrong = work / "wrong-formation.mmb"
    body = (work / "sort.mm1").read_text().split("\n", 1)[1]
    (work / "wrong-formation.mm1").write_text(
        'import "alpha.mm0";\n' + body.replace("sortAsTheorem ", "sortAsTheorem__prop ") + body)
    run([rs, "compile", "-W", "wrong-formation.mm1", wrong], work)
    value = value_only.removeprefix(library)
    run([stock, wrong], work, library + value.replace("sortAsTheorem ", "sortAsTheorem__prop ") + value)
    run([stock, wrong], work, fixed.read_text(), expect=255)
    for mode in ("reference", "fast", "checked"):
        check_cetta(binary, mode, wrong, fixed, binary.parent, False)
    for option in ("--replay-claims", "--check-license"):
        run([*producer, option, proof, export], package, expect=1,
            contains="theorem count mismatch (binary=1, expected=2")
        run([*producer, option, wrong, export], package, expect=1,
            contains="disagrees with exported Prop-formation statement")
    run([*producer, "--verify-mmb", base, export, work / "non-theorem"], package,
        expect=2, contains="formation not established")
    toolchain = Path(run(["lean", "--print-prefix"], package).strip())
    run([toolchain / "bin/leanchecker", "--from-export", export], package,
        expect=1, contains="is not a proposition")
    print("Missing and substituted formation proofs both refused against the source.")


def check_prior_citation(controls, producer, package, base, source, work, stock, rs):
    """The same third statement can have two valid proofs with different dependencies."""
    name = "013_thmProof"
    ref = controls / (name + ".mmb")
    run([*producer, "--replay-claims", ref, source], package, contains="VERIFIED: 4 public MM0")
    blocks = (controls / (name + ".mm0")).read_text().split("\n\n")
    formation, statement = blocks[1:3]
    if not formation.startswith("theorem pImpliesP__prop "):
        raise ValueError("expected formation before the value proof")
    if not statement.startswith("theorem pImpliesP "):
        raise ValueError("unexpected first claim")
    statement = statement.replace("theorem pImpliesP ", "theorem copyP ")
    # A perfectly legal MM0 citation of the first theorem.
    original = (controls / (name + ".mm1")).read_text()
    # Keep the independent formation proof. Only the new value proof cites
    # a previous public theorem, so a failed replay isolates the citation.
    start = original.index("pub theorem pImpliesP__prop ")
    end = original.index("pub theorem pImpliesP ", start)
    copied = original[start:end].replace("pImpliesP__prop", "copyP__prop", 1)
    text = original + "\n" + copied + "\npub " + statement.rstrip().removesuffix(";")
    text += " =\n  '(! pImpliesP $ E $ $ x0 $ $ x1 $);\n"
    (work / "cross.mm1").write_text(text)
    cross = work / "cross.mmb"
    run([rs, "compile", "-W", "cross.mm1", cross], work)
    extra = work / "copy.ndjson"
    extra.write_text(source.read_text().rstrip() +
                     '\n{"in":10,"str":{"pre":0,"str":"copyP"}}\n' +
                     '{"thm":{"all":[10],"levelParams":[],"name":10,"type":4,"value":6}}\n')
    direct = work / "independent"
    run([*producer, "--verify-mmb", base, extra, direct], package, contains="verified 3 declarations")
    fixed = (direct / "out_joined.mm0").read_text()
    run([stock, cross], work, fixed)
    run([*producer, "--check-license", cross, extra], package, contains="LICENSE OK")
    run([*producer, "--replay-claims", cross, extra], package, expect=1,
        contains="failed fixed-library MMB replay")
    run([*producer, "--replay-claims", direct / "out.mmb", extra], package,
        contains="VERIFIED: 6 public MM0")
    print("Both proofs accepted by stock mm0-c. Only the independent proof passed isolated replay.")


def check_variations(controls, producer, package, base, source, work, binary, stock, tcalc):
    """Reuse the independently generated MM1 gate inputs and public specifications."""
    cases = ("pos1_useAgain", "pos2_same_constant_cited_twice",
             "pos3_nested_domain_cited_under_ho_binders", "pos4_three_decl_chain")
    for case in cases:
        path = controls / case
        input_file = path / (case + ".ndjson")
        spec = path / (case + "_joined.mm0")
        target = work / case
        run([*producer, "--verify-mmb", base, input_file, target], package,
            contains="ACCEPT: stock mm0-c and licenses")
        proof = target / "out.mmb"
        run([stock, proof], work, spec.read_text())
        run([tcalc, proof, spec], work, contains="kernel steps")
        for mode in ("reference", "fast", "checked"):
            check_cetta(binary, mode, proof, spec, binary.parent, True, case_count(input_file))
        print(f"{case}: checked against the independently generated public statements")

    failures = [
        (1, "REJECT:", base, "reject_malformed.ndjson"),
        (2, "DECLINE:", base, "neg_4b_dropped_pImpliesP.ndjson"),
        (3, "PRODUCER-ERROR:", controls / "bad_base.mmb", None),
        *((2, "DECLINE:", base, f"decline_unsupported_{tag}.ndjson")
          for tag in ("proj", "opaque_decl", "unsafe_def", "natVal", "version")),
    ]
    for i, (code, outcome, library, filename) in enumerate(failures):
        target = work / f"failure-{i}"
        run([*producer, "--verify-mmb", library, controls / filename if filename else source, target],
            package, expect=code, contains=outcome)
        if target.exists():
            raise ValueError(f"{filename}: partial proof or specification left behind")
    print("Malformed input, missing dependency, invalid library and unsupported features separated.")


def case_count(path):
    return sum("thm" in json.loads(line) for line in path.read_text().splitlines() if line.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("mettapedia", type=Path, help="repository containing lean and metta")
    parser.add_argument("mmb_tcalc", type=Path)
    parser.add_argument("work", type=Path, help="new directory for generated files")
    parser.add_argument("--interpreted", action="store_true")
    parser.add_argument("--arena-controls", type=Path,
                        help="work directory from check_arena_013.py for additional controls")
    parser.add_argument("--bench", type=int, default=0, help="warm producer iterations and fresh-process checks per reader")
    args = parser.parse_args()
    if args.bench < 0:
        parser.error("--bench must be nonnegative")
    binary = args.cetta.resolve(strict=True)
    tcalc = args.mmb_tcalc.resolve(strict=True)
    theory = args.mettapedia.resolve(strict=True) / "metta/mm0/lean"
    upstream = load(theory / "check_arena_013.py")
    gslt = load(theory / "check_gslt_2a.py")
    pins = gslt.PINNED_SHA256
    source = upstream.INPUT_NDJSON
    package = upstream.LEAN
    producer = (["lake", "env", "lean", "--run", "scripts/arena_mm0.lean"] if args.interpreted
                else [(package / ".lake/build/bin/arenaMM0").resolve(strict=True)])
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    stock = Path(shutil.which("mm0-c") or "mm0-c").resolve(strict=True)
    rs = Path(shutil.which("mm0-rs") or "mm0-rs").resolve(strict=True)
    roots = [source, binary, stock, rs, tcalc, package / "scripts/arena_mm0.lean",
             package / "scripts/arena_statements.lean"]
    if not args.interpreted:
        roots.append(producer[0])
    fixed = {path: sha for sha, path in pins.values()}
    fixed[source] = upstream.EXPECTED_SHA256
    before = {p: digest(p) for p in roots + list(fixed)}
    for path, sha in fixed.items():
        if before[path] != sha:
            raise ValueError(f"{path.name} differs from the independent pinned input")

    audit(package, gslt.ALLOWED_AXIOMS)
    # Generate the public statements before invoking the proof producer.
    core = (theory / "core.mm0").read_text()
    alpha = (theory / "alpha.mm0").read_text()
    (work / "core.mm0").write_text(core)
    (work / "base.mm1").write_text(alpha)
    (work / "alpha.mm0").write_text(alpha)
    base = work / "base.mmb"
    run([rs, "compile", "-W", "base.mm1", base], work)
    run([stock, base], work, alpha.replace('import "core.mm0";', core))
    claims = work / "statements.mm0"
    run(["lake", "env", "lean", "--run", "scripts/arena_statements.lean", source, claims],
        package, contains="ACCEPT: wrote 4 public MM0 statements")
    spec = work / "joined.mm0"
    spec.write_text(upstream.join_spec(claims.read_text(), core, alpha))
    before.update({spec: digest(spec), base: digest(base)})

    proof = work / "direct.mmb"
    opts = ["--bench-mmb", base, source, proof, str(args.bench)] if args.bench else [
        "--prove-mmb", base, source, proof]
    timings = run([*producer, *opts], package, contains="EMITTED:")
    print(timings, end="")
    before[proof] = digest(proof)
    verified = work / "verified"
    run([*producer, "--verify-mmb", base, source, verified], package,
        contains="ACCEPT: stock mm0-c and licenses verified 2 declarations")
    if digest(verified / "out.mmb") != before[proof]:
        raise ValueError("the independently verified and timed outputs differ")
    low = work / "no-fuel"
    run([*producer, "--verify-mmb", "--fuel", "2", base, source, low],
        package, expect=2, contains="search fuel exhausted")
    if low.exists():
        raise ValueError("exhausted search published partial evidence")
    (work / "producer.log").write_text(timings)
    changed, offset = change_last_rule(proof.read_bytes())
    wrong = work / "wrong-rule.mmb"
    wrong.write_bytes(changed)
    # The license checker and reference machine alone allow num to become
    # non-strict. The fixed theory forbids that change even with no num dummy.
    flags = bytearray(proof.read_bytes())
    if flags[41] != 2:
        raise ValueError("the pinned library must declare num strict")
    flags[41] = 0
    relaxed = work / "relaxed-num.mmb"
    relaxed.write_bytes(flags)
    run([*producer, "--check-license", relaxed, source], package, contains="LICENSE OK")
    run([*producer, "--replay-claims", relaxed, source], package, expect=1,
        contains="failed fixed-library MMB replay")
    run([stock, relaxed], work, spec.read_text(), expect=255, contains="sort modifiers do not match")
    for mode in ("reference", "fast", "checked"):
        check_cetta(binary, mode, relaxed, spec, binary.parent, False)
    print("Relaxed sort flags refused by fixed-library replay, stock mm0-c and all CeTTa modes.")
    bad_spec = work / "wrong-binder.mm0"
    binder = "(lam x0 (univ base) (lam x1 x0 x1))"
    if spec.read_text().count(binder) < 2:
        raise ValueError("missing binder mutation site")
    bad_spec.write_text(spec.read_text().replace(binder, binder.replace("x0 x1", "x0 x0"), 2))

    # File verification with a fixed statement and license verification
    # against the export are separate obligations.
    run([*producer, "--check-license", proof, source], package, contains="LICENSE OK")
    run([*producer, "--replay-claims", proof, source], package, contains="VERIFIED: 4 public MM0")
    run([*producer, "--replay-claims", wrong, source], package, expect=1,
        contains="failed fixed-library MMB replay")
    for artifact, statement, reason in [
            (proof, spec, None), (wrong, spec, "type mismatch"), (proof, bad_spec, "expression mismatch")]:
        ok = reason is None
        run([stock, artifact], work, statement.read_text(), 0 if ok else 255, reason)
        run([tcalc, artifact, statement], work, expect=0 if ok else 1,
            contains="82 axioms, 4 theorems (" if ok else "FAIL")
        run([*producer, "--spec", artifact, statement, source], package, expect=0 if ok else 1,
            contains="FORMALIZED SPEC OK" if ok else "REJECT:")
        for mode in ("reference", "fast", "checked"):
            check_cetta(binary, mode, artifact, statement, binary.parent, ok)
        print(f"{artifact.name} + {statement.name}: {'verified' if ok else 'refused'}")

    check_formation(producer, package, base, source, work, binary, rs, stock)
    if args.arena_controls:
        controls = args.arena_controls.resolve(strict=True)
        check_prior_citation(controls, producer, package, base, source, work, stock, rs)
        check_variations(controls, producer, package,
                         base, source, work, binary, stock, tcalc)

    if args.bench:
        time_readers(args.bench, work, binary, proof, spec, stock, tcalc)
    if any(digest(path) != sha for path, sha in before.items()):
        raise RuntimeError("an input or proof changed during verification")
    record = {"sha256": {p.name: sha for p, sha in before.items()}, "flipped_byte": offset,
              "bytes": proof.stat().st_size, "interpreted": args.interpreted}
    (work / "verified.json").write_text(json.dumps(record, indent=2) + "\n")
    print("Direct MMB production, independent replay and mutation controls passed.")


if __name__ == "__main__":
    main()
