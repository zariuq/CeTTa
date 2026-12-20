"""Check the generated Lean work module through rulec and CeTTa's tcalc lane."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from test_lean_host import GOOD_CLOSED_NDJSON


def run(*args, env=None):
    return subprocess.run(args, check=True, capture_output=True, text=True, timeout=60, env=env).stdout


def numeral(value):
    if value == 0:
        return "bn_z"
    return f"(bn_{value % 2} {numeral(value // 2)})"


def check_inventory(cetta, rulec, dump_wire, schema, work, checker, link):
    root = dump_wire.parents[2]
    fixture = root / "tests/tcalc/modules"
    module = fixture / "StagedInventory.module"
    loader = work / "inventory.metta"
    loader.write_text(
        f"!(import! &self {json.dumps(str(dump_wire))})\n"
        f"!(wire:dump {json.dumps(str(module))} \"Inventory\" "
        f"\"TcalcCatalogue.module\" {json.dumps(str(schema))})\n"
    )
    wire = work / "inventory.wire"
    wire.write_text(run(cetta, "--lang", "petta", loader))
    compiled = work / "inventory.c"
    run(rulec, wire, "--emit-tcalc-native", "staged_inventory", compiled)
    native = root / "native/tcalc"
    driver = work / "inventory"
    run("cc", "-O2", "-std=c11", "-D_POSIX_C_SOURCE=200809L", "-Wall", "-Wextra", "-Werror",
        "-I", native, "-I", native / "reference", fixture / "staged_inventory.c", compiled,
        *link, "-o", driver)
    traces = []
    for mode in ("interpreted", "staged", "warm"):
        command = [driver, mode]
        if checker and mode != "interpreted":
            plan = work / f"inventory-{mode}.json"
            command.append(plan)
        traces.append(subprocess.run(command, check=True, capture_output=True, timeout=30).stdout)
        if checker and mode != "interpreted":
            print(run(checker, plan).strip())
    assert traces[0] and all(trace == traces[0] for trace in traces[1:])


def refuse_plan(checker, work, original, name, edit, reason):
    altered = deepcopy(original)
    edit(altered)
    fixture = work / f"{name}.json"
    fixture.write_text(json.dumps(altered))
    result = subprocess.run([checker, fixture], capture_output=True, text=True, timeout=60)
    assert result.returncode == 1 and reason in result.stderr, (name, result.stderr)


def check_plans(cetta, checker, work):
    proof = work / "id-prop.ndjson"
    proof.write_text(GOOD_CLOSED_NDJSON)
    lean = work / "lean-plan.json"
    run(cetta, "--lang", "lean", "--explain", proof,
        env={**os.environ, "CETTA_TCALC_MATCHER": "staged",
             "CETTA_TCALC_PLAN_FILE": str(lean)})
    print(run(checker, lean).strip())

    inventory = json.loads((work / "inventory-staged.json").read_text())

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

    for name, edit, reason in (
        ("erased-candidate", erase_live_candidates, "residual omits or reorders a live candidate"),
        ("changed-priority", change_priority, "dispatch violates authored priority"),
        ("short-key-range", shorten_bucket, "key table range"),
        ("changed-projection", change_projection, "invalid binding projection"),
        ("cyclic-suffix", cycle, "invalid residual node"),
        ("erased-materialization", erase_materializing_candidate,
         "residual omits or reorders a live candidate"),
        ("dynamic-key", opaque_key, "unknown product key"),
    ):
        refuse_plan(checker, work, inventory, name, edit, reason)
    print("PASS: plan checker rejected seven invalid native plan artifacts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cetta", "rulec", "source", "schema"):
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("--plan-checker", type=lambda path: Path(path).resolve())
    parser.add_argument("--tcalc-link", nargs="+", required=True, type=Path,
                        help="the same Transform sources and objects as the binary product control")
    args = parser.parse_args()
    cetta, rulec, source, schema = args.cetta, args.rulec, args.source, args.schema
    dump_wire = Path(__file__).resolve().parents[2] / "tools/rulec/dump_wire.metta"
    with tempfile.TemporaryDirectory(prefix="cetta-lean-module-") as temporary:
        work = Path(temporary)
        dump = work / "dump.metta"
        dump.write_text(
            f"!(import! &self {json.dumps(str(dump_wire))})\n"
            f"!(wire:dump {json.dumps(str(source / 'LeanKernel.module'))} \"ArithmeticStep\")\n"
        )
        wire = work / "LeanKernel.wire"
        wire.write_text(run(cetta, "--lang", "petta", dump))
        compiled = work / "LeanKernel.tcalc"
        run(rulec, wire, "--functional", "--emit-tcalc-step", "advance", compiled)
        lowered = compiled.read_text()

        original = (source / "lean_kernel.tcalc").read_text()
        source_rules = dict(re.findall(
            r"\(rule (\w+) \(locals \d+\) \(fresh 0\)\n  (\(take 0 .*\)\n  \(make 0 .*\))\)",
            original,
        ))
        emitted_rules = dict(re.findall(r"^\(rule (\w+) (.*)\)$", lowered, re.MULTILINE))
        assert len(emitted_rules) == 53
        for name, body in emitted_rules.items():
            expected = source_rules[name].replace("\n  ", " ").replace("(take 0 ", "(take ").replace("(make 0 ", "(make ")
            assert re.sub(r"\$v(\d+)", r"$\1", body) == expected, name

        request = work / "request.tcalc"
        for operation, value in (("bn_add", 18), ("bn_mul", 77)):
            row = f"({operation} {numeral(11)} {numeral(7)} done)"
            request.write_text(lowered + f"(observe run)\n(budget 10000)\n{row}\n{row}\n")
            result = run(cetta, "--lang", "tcalc", request)
            final = [line for line in result.splitlines() if line.startswith("(state ")][-1]
            output = f"(ret done {numeral(value)})"
            assert final == f"(state {output} {output})", final
            assert "(finished true)" in result, result
        check_inventory(cetta, rulec, dump_wire, schema, work, args.plan_checker, args.tcalc_link)
        if args.plan_checker:
            check_plans(cetta, args.plan_checker, work)
    print("PASS: 53 Lean work rules round-trip through the GSLT compiler and preserve duplicate occurrences")
    print("PASS: inventory module shares residual nodes and preserves its firing and publication trace")


if __name__ == "__main__":
    main()
