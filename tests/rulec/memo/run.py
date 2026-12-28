#!/usr/bin/env python3
"""Compare warm and uncached compiled calls across real publications."""

import argparse
from collections import Counter
import os
from pathlib import Path
import random
import re
import shlex
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COLOUR = (HERE / "colour.tcalc").read_text()
CC = shlex.split(os.environ.get("CC", "cc"))

# The fourth command reproduces the stale-colour defect. The later
# commands exercise selective validity, alias rebinding, deletion,
# replacement of the backing view or provider, and policy changes.
CONTROL = [
    ("p", 0, 4), ("r", 0, 0), ("p", 0, 7), ("r", 0, 0),
    ("i", 0, 0), ("i", 0, 0), ("r", 0, 0), ("m", 0, 42), ("r", 0, 0),
    ("a", 1, 0), ("l", 1, 0), ("l", 1, 0), ("c", 1, 2), ("r", 2, 0),
    ("a", 1, 2), ("l", 1, 0), ("d", 2, 0), ("l", 1, 0),
    ("p", 2, 9), ("l", 1, 0), ("z", 0, 0), ("l", 1, 0),
    ("b", 0, 10), ("v", 0, 0), ("v", 0, 0), ("b", 0, 11), ("v", 0, 0),
    ("x", 1, 0), ("b", 0, 12), ("v", 0, 0), ("t", 1, 0), ("v", 0, 0),
    ("j", 1, 0), ("v", 0, 0), ("u", 1, 0), ("v", 0, 0), ("v", 0, 0),
    ("o", 1, 0), ("b", 0, 14), ("v", 0, 0), ("u", 1, 0),
    ("p", 0, 2), ("r", 0, 0), ("s", 0, 0), ("p", 0, 46), ("s", 0, 0),
    ("e", 0, 0), ("v", 0, 0), ("u", 0, 0), ("b", 0, 15), ("v", 0, 0),
    ("n", 4, 0), ("n", 4, 0), ("p", 4, 5), ("n", 4, 0),
]


def program(depth, repeated=0):
    head = "from-alias"
    chunks = [COLOUR.replace("(from-alias $name $shade)\n  --- (colour $target $shade)",
                             "(route-colour $name $shade)\n  --- (colour $target $shade)")]
    for level in range(depth + 1):
        name = f"relay-{level}" if level < depth else "route-colour"
        export = " export (memo 16 epoch)" if level == depth else ""
        premise = f"({head} $name $shade)"
        premises = f"{premise} {premise}" if repeated & (1 << level) else premise
        chunks.extend([
            f"(mode {name} (in $name) (out $shade){export})\n",
            f"(infer {name}/answer {premises} --- ({name} $name $shade))\n",
        ])
        head = name
    return "".join(chunks)


def encode(trace):
    return "".join(f"{kind} {a} {b}\n" for kind, a, b in trace)


def expected(trace):
    colour, alias = {}, {}
    backings = [{}, {}]
    targets, theories = [0, 0], [0, 0]
    current, shift = 0, 0
    observations = []

    def result(*values):
        return "result", Counter(v for v in values if v is not None)

    def view(a):
        value = backings[targets[current]].get(a)
        return value if value is None else value + theories[current] + shift

    for kind, a, b in trace:
        if kind == "p":
            colour[a] = b
            observations.append(("commit", Counter({1: 1})))
        elif kind == "a":
            alias[a] = b
            observations.append(("commit", Counter({1: 1})))
        elif kind == "d":
            observations.append(("commit", Counter({int(colour.pop(a, None) is not None): 1})))
        elif kind == "c":
            copied = colour.get(alias.get(a))
            if copied is not None:
                colour[b] = copied
            observations.append(("commit", Counter({int(copied is not None): 1})))
        elif kind == "m":
            observations.append(("commit", Counter({1: 1})))
        elif kind == "r":
            observations.append(result(colour.get(a)))
        elif kind == "l":
            observations.append(result(colour.get(alias.get(a))))
        elif kind == "v":
            observations.append(result(view(a)))
        elif kind == "n":
            observations.append(result(1 if a not in colour else None))
        elif kind == "i":
            observations.append(result(a))
        elif kind == "s":
            observations.append(result(*{colour.get(a), view(a)}))
        elif kind == "b":
            backings[targets[current]][a] = b
        elif kind == "e":
            backings[targets[current]].pop(a, None)
        elif kind == "x":
            targets[current] = a % 2
        elif kind == "o":
            current = a % 2
        elif kind == "t":
            theories[current] = a
        elif kind == "j":
            shift = 32 if a else 0
        elif kind == "z":
            colour.clear()
        else:
            assert kind == "u"
    return observations


def measure(binary, mode, trace):
    run = subprocess.run([binary, mode], input=encode(trace), text=True, capture_output=True, check=True)
    observed = [(tag, Counter(map(int, values))) for tag, *values in map(str.split, run.stdout.splitlines())]
    return observed, run.stderr


def disagrees(binary, trace):
    enabled, _ = measure(binary, "on", trace)
    disabled, _ = measure(binary, "off", trace)
    return enabled != disabled or disabled != expected(trace)


def shrink(binary, trace):
    """Reduce a failing history until removing any operation loses the discrepancy."""
    partitions = 2
    while trace:
        stride = (len(trace) + partitions - 1) // partitions
        for start in range(0, len(trace), stride):
            shorter = trace[:start] + trace[start + stride:]
            if disagrees(binary, shorter):
                trace = shorter
                partitions = max(2, partitions - 1)
                break
        else:
            if partitions >= len(trace):
                break
            partitions = min(len(trace), partitions * 2)
    return trace


def lower(rulec, folder, source, *flags):
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "source.tcalc"
    path.write_text(source)
    return subprocess.run([rulec, "--tcalc-paper", path, *flags], text=True, capture_output=True, check=True)


def executable(rulec, folder, depth, repeated, checked_image):
    flags = ("--checked-admissions",) if checked_image else ()
    emitted = lower(rulec, folder, program(depth, repeated), *flags,
                    "--emit", folder / "colour.c", "--emit-h", folder / "colour.h")
    assert "declined" not in emitted.stderr, emitted.stderr
    c = (folder / "colour.c").read_text()
    assert re.search(r"memo_colour_fn_ask_has_report\([^\n]*\n  if \(!ctx->calls", c)
    assert not re.search(r"memo_colour_fn_ask_colour_at\([^\n]*\n  if \(!ctx->calls", c)
    binary = folder / "check"
    subprocess.run([
        *CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
        "-DRC_CHECK_BINDERS", "-I", ROOT, "-I", folder, HERE / "colour.c", folder / "colour.c", "-o", binary,
    ], check=True)
    return binary


def verify_trace(binary, trace, failure_file):
    if disagrees(binary, trace):
        reduced = shrink(binary, trace)
        failure_file.write_text(encode(reduced))
        raise AssertionError(f"memo verdict differs on minimal history: {reduced!r}")


def check_hints(rulec, folder):
    source = program(3).replace("(out $shade) export (memo 16 epoch)", "(out $shade) export (memo 16 pure)")
    for mode in ("native", "reference"):
        out = folder / mode
        flags = ("--emit", out / "probe.c", "--emit-h", out / "probe.h") if mode == "native" else (
            "--emit-reference", out / "probe.c")
        observed = lower(rulec, out, source, *flags)
        assert re.search(r"declined pure read of (alias|colour) .*ask-route-colour -> ask-relay-2", observed.stderr)
        if mode == "native":
            header = (out / "probe.h").read_text()
            emitted = (out / "probe.c").read_text()
            assert "memo_ask_route_colour;" in header
            assert "tb_memo1_init(&ctx->memo_ask_route_colour" not in emitted
            assert "tb_memo1_get(&ctx->memo_ask_route_colour" not in emitted


def check_effectful_helper(rulec, folder):
    """The legacy binder route can write while answering a function."""
    folder.mkdir(parents=True, exist_ok=True)
    rules, bindings = folder / "rules.tcalc", folder / "rules.bindings"
    rules.write_text("""(space set)
(transform update (read (update $key)) (make (updated $key red) (colour $key red)))
(transform inspect (read (inspect $key) (updated $key $shade)) (make (inspected $key $shade)))
""")
    bindings.write_text("""(prefix "memo_effect_")
(store-map colour)
(func update updated 1 1)
(func inspect inspected 1 1 export)
(memo inspect 16 epoch)
""")
    code = folder / "effect.c"
    run = subprocess.run([
        rulec, "--tcalc-binder", rules, "--bindings", bindings, "--emit", code,
        "--emit-h", folder / "effect.h",
    ], text=True, capture_output=True, check=True)
    assert "declined write to colour in update (inspect -> update)" in run.stderr, run.stderr
    driver = folder / "check.c"
    driver.write_text("""#include "effect.h"
#include <assert.h>
int main(void) {
    memo_effect_Ctx ctx;
    memo_effect_init(&ctx, 64);
    TbTerm key = TB_INT(0);
    TbTerm red = memo_effect_fn_inspect(&ctx, key);
    assert(red != TB_NONE && tb_map_del(&ctx.map_colour, key));
    assert(memo_effect_fn_inspect(&ctx, key) == red);
    assert(tb_map_get(&ctx.map_colour, key) == red);
    memo_effect_free(&ctx);
}
""")
    subprocess.run([
        *CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        "-I", ROOT, code, driver, "-o", folder / "check",
    ], check=True)
    subprocess.run([folder / "check"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rulec", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cases", type=int, default=16)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--checked-image", action="store_true", help="exercise the evidence-producing compiler image")
    args = parser.parse_args()
    if args.cases < 1:
        parser.error("--cases must be positive")
    rulec, output = args.rulec.resolve(), args.output.resolve()
    control = executable(rulec, output / "colour", 2, 0, args.checked_image)
    verify_trace(control, CONTROL, output / "colour" / "minimal.trace")
    _, stats = measure(control, "on", CONTROL)
    for name in ("ask-colour-at", "ask-same-name", "ask-from-view", "ask-route-colour", "ask-unpainted"):
        assert re.search(rf"memo {name}\s+hits=[1-9]", stats), stats
    assert re.search(r"memo ask-from-view\s+bypasses=[1-9]", stats), stats
    assert re.search(r"hits inside a private table: [1-9]", stats), stats
    check_hints(rulec, output / "hints")
    check_effectful_helper(rulec, output / "effects")
    programs = []
    for i in range(min(args.cases, 12)):
        depth = 1 + i % 6
        repeated = ((1 << (depth + 1)) - 1) if i < 6 else (1 << depth)
        programs.append(executable(rulec, output / f"program-{i:02}", depth, repeated, args.checked_image))
    for i in range(args.cases):
        seed = args.seed + i
        randomizer = random.Random(seed)
        # Always warm a read through the generated alias chain and then
        # invoke it again from an admission after its backing changed.
        trace = [
            ("p", 0, 3), ("a", 1, 0), ("l", 1, 0),
            ("p", 0, 7), ("c", 1, 2), ("r", 2, 0),
        ]
        trace.extend(
            (randomizer.choice("ppdacmrrllvsibbxteuojzn"), randomizer.randrange(5), randomizer.randrange(10))
            for _ in range(160)
        )
        binary = programs[i % len(programs)]
        verify_trace(binary, trace, binary.parent / f"minimal-{seed}.trace")
    print(stats, end="")
    print(f"Colour and {args.cases} generated histories across {len(programs)} programs agree with memo on and off.")


if __name__ == "__main__":
    main()
