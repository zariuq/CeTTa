"""Rules stated in a module, compiled by rulec to Transform programs and to C.

BinaryArithmetic.module states rules for sums and products twice. As one step
of a machine they become a Transform program, which computes the numbers. As
entries of a catalogue they become C, where a recognized product must cost and
answer what the single rules do (binary_product.c). StagedInventory.module
has entries that consume, read, forbid and compare: its C fires in the same
order and publishes the same atoms, whether its patterns are matched one by one or
by the plan prepared for all of them (staged_inventory.c).

With --plan-checker, that program must also accept the prepared plans and refuse
changed ones.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODULES = ROOT / "tests/tcalc/modules"
OPERANDS = [(0, 0), (0, 5), (5, 0), (1, 1), (7, 11), (11, 7), (8, 8), (255, 255), (2**32 - 1, 3), (2**70, 2**65 + 1)]


def run(*args):
    return subprocess.run([str(a) for a in args], check=True, capture_output=True, text=True, timeout=600).stdout


def numeral(value):
    return f"({'odd' if value % 2 else 'even'} {numeral(value // 2)})" if value else "zero"


def atoms(text):
    """The atoms on one line, as they are written."""
    out, start, depth = [], 0, 0
    for i, c in enumerate(text):
        if c == "(":
            start = start if depth else i
            depth += 1
        elif c == ")":
            depth -= 1
            if not depth:
                out.append(text[start:i + 1])
    return out


class Tools:
    def __init__(self, args, work):
        self.args, self.work = args, work

    def core(self, module, theory, catalogue):
        """The declarations of a theory, as CeTTa's module reader gives them."""
        schema = ROOT / "native/tcalc/reference/TcalcCatalogue.module"
        entries = f' "{schema.name}" {json.dumps(str(schema))}' if catalogue else ""
        program = self.work / f"{theory}.metta"
        program.write_text(f"!(import! &self {json.dumps(str(ROOT / 'tools/rulec/dump_wire.metta'))})\n"
                           f"!(wire:dump {json.dumps(str(MODULES / module))} \"{theory}\"{entries})\n")
        wire = self.work / f"{theory}.wire"
        wire.write_text(run(self.args.cetta, "--lang", "petta", program))
        return wire

    def compiled(self, module, theory, entry, driver, linked):
        """The catalogue in C, built with a program that runs it."""
        rules = self.work / f"{entry}.c"
        run(self.args.rulec, self.core(module, theory, True), "--emit-tcalc-native", entry, rules)
        program = self.work / entry
        run(self.args.cc, "-O2", "-std=c11", "-D_POSIX_C_SOURCE=200809L", "-Wall", "-Wextra", "-Werror",
            "-I", ROOT / "native/tcalc", "-I", ROOT / "native/tcalc/reference", "-I", self.work,
            driver, *([rules] if linked else []), *self.args.link, "-o", program)
        return program


def check_machine(tools):
    """Each operation on each pair twice at once: equal atoms are separate occurrences."""
    program = tools.work / "arithmetic.tcalc"
    run(tools.args.rulec, tools.core("BinaryArithmetic.module", "Machine", False),
        "--functional", "--emit-tcalc-step", "advance", program)
    rules = program.read_text()
    calls, answers = [], []
    for left, right in OPERANDS:
        for operation, value in ("plus", left + right), ("carry", left + right + 1), ("times", left * right):
            calls.extend(2 * [f"({operation} {numeral(left)} {numeral(right)} done)"])
            answers.extend(2 * [f"(return done {numeral(value)})"])
    program.write_text(rules + "(observe run)\n(budget 1000000)\n" + "\n".join(calls) + "\n")
    result = run(tools.args.cetta, "--lang", "tcalc", program)
    assert "(finished true)" in result, result[-2000:]
    final = [line for line in result.splitlines() if line.startswith("(state ")][-1]
    assert sorted(atoms(final[len("(state "):-1])) == sorted(answers), final
    print(f"PASS: one step of a machine as a Transform program: {len(calls)} sums and products")


def check_inventory(tools):
    program = tools.compiled("StagedInventory.module", "Inventory", "staged_inventory", MODULES / "staged_inventory.c", True)
    checker, traces = tools.args.plan_checker, []
    for mode in "interpreted", "staged", "warm":
        plan = [tools.work / f"inventory-{mode}.json"] if checker and mode != "interpreted" else []
        traces.append(subprocess.run([program, mode, *plan], check=True, capture_output=True, timeout=600).stdout)
        if plan:
            print(run(checker, *plan).strip())
    assert traces[0] and all(trace == traces[0] for trace in traces[1:])
    print("PASS: a prepared catalogue fires and publishes as its single rules do")
    if checker:
        check_plans(checker, tools.work)


def check_plans(checker, work):
    """A plan that forgets, reorders or misreads an entry is refused."""
    original = json.loads((work / "inventory-staged.json").read_text())

    def erase_live_candidates(plan):
        row = next(row for row in plan["dispatch"] if row[8] > 1)
        row[8] = 1

    def change_priority(plan):
        rows = plan["dispatch"]
        before, after = next((a, b) for a, b in zip(rows, rows[1:]) if a[1:3] == b[1:3])
        before[0], after[0] = after[0], before[0]

    def shorten_bucket(plan):
        slot = next(slot for slot in plan["keyed"] if slot[0] != 0)
        slot[3] = slot[2]

    def change_projection(plan):
        row = next(row for row in plan["dispatch"] if row[6] != 0)
        row[6] = 1 if row[6] == 2 else 2

    def cycle(plan):
        plan["nodes"][0][2] = 2

    def erase_materializing_candidate(plan):
        index = next(i for i, row in enumerate(plan["dispatch"])
                     if row[4] != 0 and plan["terms"][row[4]][0] == 0)
        span = next(span for span in plan["nodes"] if span[0] == index and span[1] > index + 1)
        span[0] += 1

    def opaque_key(plan):
        producer = next(row for row in plan["dispatch"] if row[8] > 1)
        terms = plan["terms"]
        local = next(i for i, term in enumerate(terms) if term is not None and term[0] == 3)
        result = deepcopy(terms[producer[7]])
        result[2][1] = local
        producer[7] = len(terms)
        terms.append(result)

    changes = [("erased-candidate", erase_live_candidates, "residual omits or reorders a live candidate"),
               ("changed-priority", change_priority, "dispatch violates authored priority"),
               ("short-key-range", shorten_bucket, "key table range"),
               ("changed-projection", change_projection, "invalid binding projection"),
               ("cyclic-suffix", cycle, "invalid residual node"),
               ("erased-materialization", erase_materializing_candidate, "residual omits or reorders a live candidate"),
               ("dynamic-key", opaque_key, "unknown product key")]
    for name, change, reason in changes:
        altered = deepcopy(original)
        change(altered)
        plan = work / f"{name}.json"
        plan.write_text(json.dumps(altered))
        result = subprocess.run([checker, plan], capture_output=True, text=True, timeout=600)
        assert result.returncode == 1 and reason in result.stderr, (name, result.stderr)
    print(f"PASS: the plan checker refuses {len(changes)} changed plans")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in "cetta", "rulec":
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--link", nargs="+", required=True, type=Path, help="the Transform sources and objects of the C programs")
    parser.add_argument("--plan-checker", type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cetta-catalogues-") as work:
        tools = Tools(args, Path(work))
        check_machine(tools)
        product = tools.compiled("BinaryArithmetic.module", "Entries", "binary_arithmetic", ROOT / "tests/tcalc/binary_product.c", False)
        print(run(product).strip())
        check_inventory(tools)


if __name__ == "__main__":
    main()
