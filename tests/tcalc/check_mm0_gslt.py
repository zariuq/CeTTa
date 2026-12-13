#!/usr/bin/env python3
"""Read stock MM0B statements, replay the authored kernel and return a rebuilt MM0B."""

import argparse
from dataclasses import dataclass
import importlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys

from guest_derivations import ComputationError, compile_source, computed, display, forms, premise_inputs


HERE = Path(__file__).parent.resolve()
sys.path.insert(0, str(HERE.parent / "mm0"))
wire = importlib.import_module("mmb_asm")


PROOF = {
    0x10: "term",
    0x11: "term-save",
    0x12: "ref",
    0x13: "dummy",
    0x14: "thm",
    0x15: "thm-save",
    0x16: "hyp",
    0x17: "conv",
    0x18: "refl",
    0x19: "symm",
    0x1A: "cong",
    0x1B: "unfold",
    0x1C: "conv-cut",
    0x1E: "conv-save",
    0x1F: "save",
    0x20: "sorry",
}
UNIFY = {0x30: "term", 0x31: "term-save", 0x32: "ref", 0x33: "dummy", 0x36: "hyp"}


def form(name, *args):
    return "(" + " ".join((json.dumps(name), *args)) + ")"


def binary(n, zero, successor):
    value = zero
    for bit in bin(n)[2:] if n else ():
        value = successor(bit, value)
    return value


def nat(n):
    return binary(n, form("nat.z"), lambda b, v: form("nat.b" + b, v))


def numeric(expr):
    if expr == ('"nat.z"',):
        return 0
    return 2 * numeric(expr[1]) + {'"nat.b0"': 0, '"nat.b1"': 1}[expr[0]]


def flag(value):
    return form("bool.t" if value else "bool.f")


def ty(word):
    deps = binary(word & ((1 << 56) - 1), form("ds.z"), lambda b, v: form("ds.bit", form("b" + b), v))
    return form("mt", flag(word >> 63), nat((word >> 56) & 127), deps)


def sequence(kind, items):
    xs = form(kind + ".nil")
    for item in reversed(items):
        xs = form(kind + ".cons", item, xs)
    return xs


def instruction(data, pos):
    tag = data[pos] & 63
    width = (0, 1, 2, 4)[data[pos] >> 6]
    end = pos + 1 + width
    if end > len(data):
        raise ValueError("truncated instruction")
    return tag, int.from_bytes(data[pos + 1 : end], "little"), end


def instructions(data, pos, proof):
    code = PROOF if proof else UNIFY
    tag = "pc" if proof else "uc"
    items, words = [], []
    while True:
        op, operand, pos = instruction(data, pos)
        words.append((op, operand))
        if not op:
            break
        name = code[op]
        args = [nat(operand)] if name in ("term", "term-save", "ref", "dummy", "thm", "thm-save") else []
        if operand and not args:
            raise ValueError("nonzero unused argument")
        items.append(form(tag + "." + name, *args))
    return sequence(tag + "s", items), pos, words


def checked_commands(witness):
    """The first premise of StepProofs has the exact program that ran."""
    commands, *_ = next(premise_inputs(witness, "StateRes", "mmb.step-proofs.go"))
    opcodes = {json.dumps("pc." + name): op for op, name in PROOF.items()}
    result = []
    while commands[0] == '"pcs.cons"':
        _, (tag, *args), commands = commands
        result.append((opcodes[tag], numeric(args[0]) if args else 0))
    assert commands == ('"pcs.nil"',)
    return [*result, (0, 0)]


class Rejected(Exception):
    def __init__(self, value):
        self.reason = json.loads(value[1][0])
        super().__init__(self.reason)


@dataclass
class Machine:
    binary: Path
    program: str
    budget: int
    calls: int = 0
    cmds: int = 0

    def call(self, sort, expr, tag=None):
        result, witness = computed(self.binary, self.program, sort, expr, self.budget)
        self.calls += 1
        if tag is not None:
            [value] = forms(result)
            if value[0] != json.dumps(tag):
                if value[0] in ('"sres.err"', '"tres.err"', '"bres.err"'):
                    raise Rejected(value)
                raise ValueError(f"expected {tag}, got {result[:70]}")
            if tag == "tres.ok-holes" and value[2] != ('"hrs.nil"',):
                raise ValueError("strict replay returned holes")
            if len(value) > 1:
                return display(value[1]), witness
        return result, witness

    def consume(self, data, trace=False):
        self.calls = self.cmds = 0
        magic, version, ns, zero, nt, nk, ts, ks, pos, pad, _ = struct.unpack_from("<IBBHIIIIIIQ", data)
        if (magic, version, zero, pad) != (0x42304D4D, 1, 0, 0):
            raise ValueError("expected an MM0B v1 header")
        state, _ = self.call("Thy", form("thy.empty"))
        result = wire.Mmb()
        strict = form("pol.strict")
        while True:
            op, length, body = instruction(data, pos)
            if not op:
                break
            end = pos + length
            if end < body or end >= len(data):
                raise ValueError("invalid statement extent")
            if trace:
                print(
                    f"statement {pos} opcode {op} signature {len(state)} bytes "
                    f"after {self.calls} checked calls and {self.cmds} returned commands",
                    flush=True,
                )
            local = op in (wire.S_LOCAL_DEF, wire.S_LOCAL_THM)
            if op == wire.S_SORT:
                bits = data[40 + len(result.sorts)]
                mods = form("sm", *(flag(bits & mask) for mask in (1, 2, 4, 8)))
                task = form("mmb.stmt-sort", state, nat(ns), nat(body - pos), nat(length), mods)
                state, _ = self.call("ThyRes", task, "tres.ok")
                result.sort(bits)
                pos = end
                continue
            term = op in (wire.S_TERM, wire.S_LOCAL_DEF)
            if term:
                arity, ret, _, offset = struct.unpack_from("<HBBI", data, ts + 8 * len(result.terms))
                argument_types = list(struct.unpack_from(f"<{arity + 1}Q", data, offset))
                ret_word = argument_types.pop()
                offset += 8 * (arity + 1)
                ret_sort = nat(ret & 127)
                self.call("BoolRes", form("mmb.term-precheck", state, nat(nt), ret_sort), "bres.ok")
            else:
                if op not in (wire.S_THM, wire.S_LOCAL_THM, wire.S_AXIOM):
                    raise ValueError("unknown statement")
                arity, _, offset = struct.unpack_from("<HHI", data, ks + 8 * len(result.thms))
                argument_types = list(struct.unpack_from(f"<{arity}Q", data, offset))
                offset += 8 * arity
                self.call("BoolRes", form("mmb.thm-precheck", state, nat(nk)), "bres.ok")
            args = sequence("mts", list(map(ty, argument_types)))
            if term and not ret & 128:
                task = form(
                    "mmb.stmt-term-prim",
                    state,
                    nat(body),
                    nat(end),
                    flag(local),
                    ret_sort,
                    args,
                    ty(ret_word),
                )
                state, _ = self.call("ThyRes", task, "tres.ok")
                result.term(argument_types, ret_word)
                pos = end
                continue
            if term:
                init = form("mmb.def-begin", state, strict, ret_sort, args, ty(ret_word))
            else:
                init = form("mmb.thm-begin", state, strict, args, nat(1 << 24))
            start, _ = self.call("StateRes", init, "sres.ok")
            program, finish, words = instructions(data, body, True)
            unify, _, checks = instructions(data, offset, False)
            task = form("mmb.step-proofs", form("sres.ok", start), program)
            final, proof = self.call("StateRes", task, "sres.ok")
            readback = checked_commands(proof)
            if readback != words:
                raise ValueError("proof readback changed commands or heap references")
            self.cmds += len(readback) - 1
            if term:
                task = form(
                    "mmb.def-finish",
                    final,
                    nat(finish),
                    nat(end),
                    flag(local),
                    ret_sort,
                    args,
                    ty(ret_word),
                    unify,
                )
                state, _ = self.call("ThyRes", task, "tres.ok")
                result.define(argument_types, ret_word, checks, readback, local=local)
            else:
                axiom = op == wire.S_AXIOM
                task = form(
                    "mmb.thm-finish",
                    final,
                    nat(finish),
                    nat(end),
                    flag(not axiom),
                    flag(axiom),
                    flag(local),
                    args,
                    unify,
                )
                state, _ = self.call("ThyRes", task, "tres.ok-holes")
                if axiom:
                    result.axiom(argument_types, checks, readback)
                else:
                    result.theorem(argument_types, checks, readback, local=local)
            pos = end
        self.call("BoolRes", form("mmb.finish-file", state, nat(ns), nat(nt), nat(nk)), "bres.ok")
        return result.build()


def scope_examples(machine, stock, upstream, work, trace):
    examples = upstream / "tests/mmb"
    expected = examples / "pass/max_bound_vars.mmb"
    spec = expected.with_suffix(".mm0").read_bytes()
    subprocess.run([stock, expected], input=spec, check=True)
    returned = work / "max_bound_vars-returned.mmb"
    returned.write_bytes(machine.consume(expected.read_bytes(), trace))
    subprocess.run([stock, returned], input=spec, check=True)
    print(expected.name, machine.calls, "replayed calls,", machine.cmds, "returned commands", flush=True)

    checks = [
        ("theorem_bound_argument", "err.dv", b"disjoint variable violation"),
        ("theorem_bound_argument_high", "err.dv", b"disjoint variable violation"),
        ("theorem_bound_binder", "err.dv", b"disjoint variable violation"),
        ("gi_dummy_reserved_bit", "err.dummy-limit", b"too many bound variables"),
    ]
    for label, reason, message in checks:
        original = examples / "fail" / (label + ".mmb")
        spec = original.with_suffix(".mm0").read_bytes()
        bad = subprocess.run([stock, original], input=spec, capture_output=True)
        assert bad.returncode == 255 and message in bad.stdout + bad.stderr, label
        try:
            machine.consume(original.read_bytes(), trace)
        except Rejected as exc:
            assert exc.reason == reason, (label, exc.reason)
            print(original.name, exc.reason, flush=True)
        else:
            raise ValueError(f"{label} accepted")


def machine_controls(machine, stock, upstream, work):
    """Check all classified proof-machine controls, separate from byte and spec parsing."""
    from test_mmb import CASES, run

    directory = work / "controls"
    directory.mkdir(exist_ok=True)
    no_parser = work / "mm0-c-no-parser"
    subprocess.run(["cc", "-O2", "-DNO_PARSER", upstream / "mm0-c/main.c", "-o", no_parser], check=True)
    stack_limits = {"many-hypotheses": "hypothesis stack overflow", "deep-statement": "unify stack overflow"}
    checked = refused = 0
    different = set()
    for label, build, expected, _ in CASES:
        if label.startswith("spec-") or expected not in ("OK", "REFUSED"):
            continue
        data, spec = build()
        oracle = no_parser if spec is None else stock
        code, message = run([oracle], data, spec, directory, label)
        if code not in (0, 255) and not (code == 3 and label == "sorry" and "stmt uses sorry" in message):
            raise ValueError(f"{label}: stock exit {code}")
        if (code == 0) != (expected == "OK"):
            if label not in stack_limits or stack_limits[label] not in message:
                raise ValueError(f"{label}: unexpected stock verdict {message[:110]}")
            different.add(label)
        try:
            rebuilt = machine.consume(data)
        except Rejected as result:
            if expected != "REFUSED":
                raise ValueError(f"{label}: unexpected refusal {result}") from result
            print(label, "refused", result.reason, flush=True)
            refused += 1
        else:
            if expected != "OK":
                raise ValueError(f"{label}: unexpectedly proved")
            again, diagnostic = run([oracle], rebuilt, spec, directory, label + "-returned")
            if again != code or (again and stack_limits[label] not in diagnostic):
                raise ValueError(f"{label}: stock readback verdict changed")
            print(label, "checked", stack_limits.get(label, "") if code else "", flush=True)
            checked += 1
    print(
        f"MM0 machine controls, {checked} checked, {refused} refused, {len(different)} stock stack limits.",
        flush=True,
    )


def library(machine, stock, spec, original, work, trace):
    """A stock proof is meaningful only relative to the specification it accompanies."""
    statement = spec.read_bytes()
    subprocess.run([stock, original], input=statement, check=True)
    returned = work / (original.stem + "-returned.mmb")
    progress = work / (original.stem + ".status.json")

    def mark(phase):
        state = {"input": original.name, "phase": phase, "calls": machine.calls, "commands": machine.cmds}
        progress.write_text(json.dumps(state, indent=2) + "\n")

    machine.calls = machine.cmds = 0
    mark("replay")
    try:
        returned.write_bytes(machine.consume(original.read_bytes(), trace))
    except ComputationError as error:
        mark(error.stage + "-" + error.verdict)
        if error.request:
            (work / (original.stem + ".unverified")).write_text(error.request + "\n")
        raise
    mark("readback")
    subprocess.run([stock, returned], input=statement, check=True)
    mark("checked")
    print(original.name, machine.calls, "replayed calls,", machine.cmds, "returned commands", flush=True)
    return machine.calls, machine.cmds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--machine-controls", action="store_true", help="also run the proof-machine controls")
    parser.add_argument(
        "--additional",
        type=Path,
        action="append",
        nargs=2,
        metavar=("SPEC", "MMB"),
        help="also check a matched public specification and its MM0B proof",
    )
    parser.add_argument("--budget", type=int, default=4000000000)
    parser.add_argument("--require-complete", action="store_true")
    args = parser.parse_args()
    binary, module = args.cetta.resolve(strict=True), args.module.resolve(strict=True)
    project = module.parents[3]
    course = project / "MettaKernel/Curriculum/MM0"
    upstream = (args.upstream or project.parent / "repos/mm0").resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    machine = Machine(binary, compile_source(binary, module, work), args.budget)
    tutorial = upstream / "examples/tutorial"
    stock = work / "mm0-c"
    required = (
        upstream / "mm0-c/main.c",
        tutorial / "03-mm1-intro.mmb",
        tutorial / "02-mm0-intro.mm0",
        course / "check_upstream_mmb.py",
        course / "EqualitySharing.mm0",
        course / "EqualitySharing.mmb",
    )
    if not shutil.which("cc") or not all(p.is_file() for p in required):
        print("SKIP stock MM0, need cc, mm0-c, upstream tutorial and MM0 curriculum")
        if args.require_complete:
            raise SystemExit(1)
        return
    sys.path.insert(0, str(course))
    from check_upstream_mmb import corrupt_reference

    subprocess.run(["cc", "-O2", upstream / "mm0-c/main.c", "-o", stock], check=True)
    for spec, original in (
        (course / "EqualitySharing.mm0", course / "EqualitySharing.mmb"),
        (tutorial / "02-mm0-intro.mm0", tutorial / "03-mm1-intro.mmb"),
    ):
        data = original.read_bytes()
        subprocess.run([stock, original], input=spec.read_bytes(), check=True)
        rebuilt = work / (original.stem + "-returned.mmb")
        rebuilt.write_bytes(machine.consume(data, args.trace))
        subprocess.run([stock, rebuilt], input=spec.read_bytes(), check=True)
        print(original.name, machine.calls, "replayed calls,", machine.cmds, "returned commands", flush=True)
        edited, offset = corrupt_reference(data)
        wrong = work / (original.stem + "-wrong.mmb")
        wrong.write_bytes(edited)
        bad = subprocess.run([stock, wrong], input=spec.read_bytes(), capture_output=True)
        assert bad.returncode == 255 and b"bad ref step" in bad.stdout + bad.stderr
        try:
            machine.consume(edited)
        except Rejected as exc:
            assert exc.reason == "err.bad-ref"
            print("Wrong heap reference", offset, exc)
        else:
            raise ValueError("changed reference accepted")
    if args.require_complete:
        scope_examples(machine, stock, upstream, work, args.trace)
    if args.require_complete or args.machine_controls:
        machine_controls(machine, stock, upstream, work)
    if args.require_complete:
        fixtures = HERE.parent / "mm0/fixtures"
        counts = library(machine, stock, fixtures / "hol.mm0", fixtures / "hol.mmb", work, args.trace)
        assert counts == (621, 15506), counts
    for spec, original in args.additional or []:
        library(machine, stock, spec, original, work, args.trace)


if __name__ == "__main__":
    main()
