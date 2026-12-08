#!/usr/bin/env python3
"""Build a worker from a paper region exported by the prepared evaluator."""

import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]


def build(rulec, paper, output):
    source = paper.read_bytes()
    shape = re.match(rb"; prepared scalar region ([0-9]+) instructions ([0-9]+) heads\n", source)
    mode = re.search(rb"^\(mode run \(in((?: \$v[0-9]+)*)\) \(out \$result\) export\)$",
                     source, re.MULTILINE)
    if not shape or not mode or len(mode[1].split()) > 16:
        raise ValueError("the exported program must declare a run entry with up to 16 inputs")
    code_count, head_count = map(int, shape.groups())
    arity = len(mode[1].split())
    with TemporaryDirectory(prefix="prepared-worker-", dir=output.parent) as temp:
        work = Path(temp)
        generated = work / "region.c"
        subprocess.run([rulec, "--tcalc-paper", paper, "--emit", generated,
                        "--emit-h", work / "region.h"], check=True)
        literal = ",\n    ".join(
            ", ".join(str(byte) for byte in source[i:i + 16])
            for i in range(0, len(source), 16)
        )
        arithmetic = "\n".join(f"""
static TbTerm integer_{name}(void *unused, TbTerm a, TbTerm b) {{
    (void)unused;
    if (!TB_IS_INT(a) || !TB_IS_INT(b)) return TB_NONE;
    int64_t left = (int64_t)TB_INT_VAL(a) - CETTA_PREPARED_RULEC_BIAS;
    int64_t right = (int64_t)TB_INT_VAL(b) - CETTA_PREPARED_RULEC_BIAS;
    return pack(left {operator} right);
}}
""" for name, operator in (("add", "+"), ("sub", "-"), ("mul", "*")))
        comparisons = "\n".join(f"""
static TbTerm integer_{name}(void *unused, TbTerm a, TbTerm b) {{
    (void)unused;
    if (!TB_IS_INT(a) || !TB_IS_INT(b)) return TB_NONE;
    return TB_INT(TB_INT_VAL(a) {operator} TB_INT_VAL(b));
}}
""" for name, operator in (("eq", "=="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")))
        inputs = "".join(f", words[{i}]" for i in range(arity))
        prepare_inputs = f"""    TbTerm words[{arity}];
    for (unsigned i = 0; i < {arity}; ++i) {{
        words[i] = pack(arguments[i]);
        if (words[i] == TB_NONE) return false;
    }}""" if arity else "    (void)arguments;"
        wrapper = work / "worker.c"
        wrapper.write_text(f"""#include "src/prepared_pure_rulec.h"
#include "region.c"

_Static_assert(2 * CETTA_PREPARED_RULEC_BIAS - 1 == TB_IMM_PAY,
               "prepared scalar carrier must use the full immediate payload");
_Static_assert(CETTA_PREPARED_RULEC_BIAS <= (INT64_C(1) << 31),
               "prepared scalar multiplication must fit in int64_t");

static TbTerm pack(int64_t value) {{
    if (value < -CETTA_PREPARED_RULEC_BIAS || value >= CETTA_PREPARED_RULEC_BIAS)
        return TB_NONE;
    return TB_INT(value + CETTA_PREPARED_RULEC_BIAS);
}}
{arithmetic}
{comparisons}
static bool run(const int64_t *arguments, int64_t *result) {{
    prepared_rulec_Ctx context = {{
        .rel_integer_add = integer_add,
        .rel_integer_sub = integer_sub,
        .rel_integer_mul = integer_mul,
        .rel_integer_eq = integer_eq,
        .rel_integer_lt = integer_lt,
        .rel_integer_le = integer_le,
        .rel_integer_gt = integer_gt,
        .rel_integer_ge = integer_ge,
    }};
{prepare_inputs}
    TbTerm value = prepared_rulec_fn_ask_run(&context{inputs});
    if (!TB_IS_INT(value)) return false;
    *result = (int64_t)TB_INT_VAL(value) - CETTA_PREPARED_RULEC_BIAS;
    return true;
}}

static const char paper[] = {{
    {literal}
}};

__attribute__((visibility("default")))
const CettaPreparedRulecWorker cetta_prepared_rulec_worker = {{
    CETTA_PREPARED_RULEC_ABI, {arity}, {code_count}, {head_count}, paper, sizeof paper, run
}};
""")
        artifact = work / "worker.so"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3",
                        "-Wall", "-Wextra", "-Wpedantic", "-Werror",
                        "-fPIC", "-fvisibility=hidden", "-shared",
                        "-I", ROOT, wrapper, "-o", artifact], check=True)
        artifact.replace(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("rulec", "paper", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    build(args.rulec.resolve(), args.paper.resolve(), args.output.resolve())
