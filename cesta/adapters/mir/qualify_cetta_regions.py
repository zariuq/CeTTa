"""Qualify & benchmark CeTTa MIR Tier-1 regions behind Slice (2) Regional Admission protocols:
- Exact opt/src/native_query.c:290-324, 569-615 semantic parity (stored vars, pre-bound slots,
  int/bool/string/HAS_VARS exactness, custom host callback binding, zero mutation on decline);
- Fair AOT gcc/clang -O2 iterative baseline vs loop-form MIR vs 16-step unrolled straight-line
  MIR across 7-, 12-, and 16-node patterns with pre-bound slots (5-run medians);
- x86-64 disassembly inspection."""

import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(cmd, cwd=ROOT, check=True, env=None):
    r = subprocess.run(list(map(str, cmd)), cwd=cwd, capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r


def admit_pattern_loop(cesta, mir_inc, work, tag, slot_count, nodes):
    c_path = work / f"{tag}_loop.c"
    m_path = work / f"{tag}_loop.man"
    kinds = ",".join(str(n["kind"]) for n in nodes)
    ids = ",".join(str(n.get("id", 0)) for n in nodes)
    arities = ",".join(str(n.get("arity", 0)) for n in nodes)
    slots = ",".join(str(n.get("slot", 0)) for n in nodes)
    run([
        cesta, "jit-check", "--mode", "host", "--no-globals", "--target", "mir",
        "--max-pp-lines", "600", "--max-header-inlines", "12",
        "--allow-foreign", "cetta_tu_host_exact_value",
        "--param", "STORE_FMT=1",
        "--param", f"SLOT_COUNT={slot_count}",
        "--param", f"PAT_KINDS={kinds}",
        "--param", f"PAT_IDS={ids}",
        "--param", f"PAT_ARITIES={arities}",
        "--param", f"PAT_SLOTS={slots}",
        "--emit-c", c_path, "-o", m_path,
        HERE / "examples/CettaNestedMatch.cesta",
        "--", "-isystem", mir_inc, f"-I{HERE}",
    ])
    return c_path, m_path


def admit_pattern_unrolled(cesta, mir_inc, work, tag, slot_count, nodes):
    c_path = work / f"{tag}_unroll.c"
    m_path = work / f"{tag}_unroll.man"
    cmd = [
        cesta, "jit-check", "--mode", "host", "--no-globals", "--target", "mir",
        "--max-pp-lines", "1200", "--max-header-inlines", "12",
        "--allow-foreign", "cetta_tu_host_exact_value",
        "--param", "STORE_FMT=1",
        "--param", f"SLOT_COUNT={slot_count}",
        "--param", f"NODE_COUNT={len(nodes)}",
    ]
    for i, n in enumerate(nodes):
        cmd += ["--param", f"N{i}_KIND={n['kind']}"]
        if i > 0:
            cmd += ["--param", f"N{i}_PARENT={n['parent']}"]
            cmd += ["--param", f"N{i}_CHILD={n['child']}"]
        if "arity" in n:
            cmd += ["--param", f"N{i}_ARITY={n['arity']}"]
        if "slot" in n:
            cmd += ["--param", f"N{i}_SLOT={n['slot']}"]
        if "id" in n:
            cmd += ["--param", f"N{i}_ID={n['id']}"]
    cmd += [
        "--emit-c", c_path, "-o", m_path,
        HERE / "examples/CettaNestedMatchUnrolled.cesta",
        "--", "-isystem", mir_inc, f"-I{HERE}",
    ]
    run(cmd)
    return c_path, m_path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta", type=Path, default=ROOT / "build/cesta")
    parser.add_argument("--mir", type=Path, default=(ROOT / "../repos/mir").resolve())
    parser.add_argument("--iters", type=int, default=1000000)
    parser.add_argument("--dump-disasm", action="store_true")
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    mir_dir = args.mir.resolve()
    assert (mir_dir / "libmir.a").is_file(), f"MIR missing at {mir_dir / 'libmir.a'}"

    # Preorder node tables matching AtomIds in cetta_region_bench.c:
    # sym_f=0, sym_g=1, sym_h=2, sym_k=6
    # kind=3 (CETTA_NQ_NODE_VAR_REPEAT) marks repeated occurrences of an already-seen slot.
    pat7 = [
        {"kind": 2, "arity": 3},
        {"kind": 0, "parent": 0, "child": 0, "id": 0},
        {"kind": 1, "parent": 0, "child": 1, "slot": 0},
        {"kind": 2, "parent": 0, "child": 2, "arity": 3},
        {"kind": 0, "parent": 3, "child": 0, "id": 1},
        {"kind": 1, "parent": 3, "child": 1, "slot": 1},
        {"kind": 3, "parent": 3, "child": 2, "slot": 0},
    ]
    pat12 = [
        {"kind": 2, "arity": 3},
        {"kind": 0, "parent": 0, "child": 0, "id": 0},
        {"kind": 1, "parent": 0, "child": 1, "slot": 0},
        {"kind": 2, "parent": 0, "child": 2, "arity": 3},
        {"kind": 0, "parent": 3, "child": 0, "id": 1},
        {"kind": 2, "parent": 3, "child": 1, "arity": 3},
        {"kind": 0, "parent": 5, "child": 0, "id": 6},
        {"kind": 1, "parent": 5, "child": 1, "slot": 1},
        {"kind": 1, "parent": 5, "child": 2, "slot": 2},
        {"kind": 2, "parent": 3, "child": 2, "arity": 2},
        {"kind": 0, "parent": 9, "child": 0, "id": 2},
        {"kind": 3, "parent": 9, "child": 1, "slot": 0},
    ]
    pat16 = [
        {"kind": 2, "arity": 3},
        {"kind": 0, "parent": 0, "child": 0, "id": 0},
        {"kind": 2, "parent": 0, "child": 1, "arity": 3},
        {"kind": 0, "parent": 2, "child": 0, "id": 6},
        {"kind": 1, "parent": 2, "child": 1, "slot": 0},
        {"kind": 1, "parent": 2, "child": 2, "slot": 1},
        {"kind": 2, "parent": 0, "child": 2, "arity": 3},
        {"kind": 0, "parent": 6, "child": 0, "id": 1},
        {"kind": 2, "parent": 6, "child": 1, "arity": 3},
        {"kind": 0, "parent": 8, "child": 0, "id": 2},
        {"kind": 3, "parent": 8, "child": 1, "slot": 1},
        {"kind": 1, "parent": 8, "child": 2, "slot": 2},
        {"kind": 2, "parent": 6, "child": 2, "arity": 3},
        {"kind": 0, "parent": 12, "child": 0, "id": 6},
        {"kind": 3, "parent": 12, "child": 1, "slot": 0},
        {"kind": 1, "parent": 12, "child": 2, "slot": 3},
    ]

    with tempfile.TemporaryDirectory(prefix="mir-cetta-regions-", dir=ROOT / "build") as tmp:
        work = Path(tmp)
        regions_h = work / "cetta_regions.generated.h"
        regions_plan = work / "cetta_regions.plan"

        # 1. Slice (2) Regional Admission protocol + pure guards + real theorem names.
        run([
            cesta, "protocol", "regions", "export",
            HERE / "examples/CettaRegions.data", "Regions",
            "-o", regions_h, "--plan", regions_plan,
            "--verify-guards", HERE / "examples/CettaRegionGuards.cesta",
            "--allow-pure-callee", "cetta_tu_host_abi_version",
            "--cc", "gcc", "--", f"-I{HERE}",
        ])

        mir_inc = HERE / "mir_include"

        # 2. Build-time --instantiable admission ONCE per region unit (zero runtime cesta/cc!).
        loop_body = work / "nm_loop.body.c"
        loop_man = work / "nm_loop.inst.man"
        run([
            cesta, "jit-check", "--instantiable", "--mode", "host", "--no-globals", "--target", "mir",
            "--max-pp-lines", "600", "--max-header-inlines", "12",
            "--allow-foreign", "cetta_tu_host_exact_value",
            "--emit-c", loop_body, "-o", loop_man,
            HERE / "examples/CettaNestedMatch.cesta",
            "--", "-isystem", mir_inc, f"-I{HERE}",
        ])
        unroll_body = work / "nm_unroll.body.c"
        unroll_man = work / "nm_unroll.inst.man"
        run([
            cesta, "jit-check", "--instantiable", "--mode", "host", "--no-globals", "--target", "mir",
            "--max-pp-lines", "1200", "--max-header-inlines", "12",
            "--allow-foreign", "cetta_tu_host_exact_value",
            "--emit-c", unroll_body, "-o", unroll_man,
            HERE / "examples/CettaNestedMatchUnrolled.cesta",
            "--", "-isystem", mir_inc, f"-I{HERE}",
        ])
        eq_body = work / "eq.body.c"
        eq_man = work / "eq.inst.man"
        run([
            cesta, "jit-check", "--instantiable", "--mode", "pure", "--no-globals", "--target", "mir",
            "--max-pp-lines", "500", "--max-header-inlines", "12",
            "--emit-c", eq_body, "-o", eq_man,
            HERE / "examples/CettaEqIds.cesta",
            "--", "-isystem", mir_inc, f"-I{HERE}",
        ])

        # 2b. Reference concrete --param outputs ONLY for AOT twins + byte-for-byte identity verification!
        nm7l_c, _ = admit_pattern_loop(cesta, mir_inc, work, "nm7", 2, pat7)
        nm7u_c, _ = admit_pattern_unrolled(cesta, mir_inc, work, "nm7", 2, pat7)
        nm12u_c, _ = admit_pattern_unrolled(cesta, mir_inc, work, "nm12", 3, pat12)
        nm16u_c, _ = admit_pattern_unrolled(cesta, mir_inc, work, "nm16", 4, pat16)

        # 3. Reference concrete Region B + negative control (EQ_DIALECT=2 refused!).
        eq_c = work / "eq_spec.c"
        eq_m = work / "eq_spec.man"
        run([
            cesta, "jit-check", "--mode", "pure", "--no-globals", "--target", "mir",
            "--max-pp-lines", "500", "--max-header-inlines", "12",
            "--param", "EQ_DIALECT=1",
            "--param", "STORE_FMT=1",
            "--param", "FIXED_LHS=68",
            "--emit-c", eq_c, "-o", eq_m,
            HERE / "examples/CettaEqIds.cesta",
            "--", "-isystem", mir_inc, f"-I{HERE}",
        ])
        # Negative control: Region B refuses EQ_DIALECT=2 (tcalc equality is identity).
        bad_eq = run([
            cesta, "jit-check", "--mode", "pure", "--no-globals", "--target", "mir",
            "--param", "EQ_DIALECT=2", "--param", "STORE_FMT=1", "--param", "FIXED_LHS=68",
            "-o", work / "bad_eq.man",
            HERE / "examples/CettaEqIds.cesta",
            "--", "-isystem", mir_inc, f"-I{HERE}",
        ], check=False)
        assert bad_eq.returncode != 0, "CettaEqIds must refuse EQ_DIALECT=2"

        # 4. Prepare AOT copies of the exact admitted Cesta TUs.
        aot7l = work / "aot7l.c"
        aot7u = work / "aot7u.c"
        aot12u = work / "aot12u.c"
        aot16u = work / "aot16u.c"
        aoteq = work / "aoteq.c"
        aot7l.write_text(nm7l_c.read_text().replace("cetta_nested_match_spec(", "cetta_nm7_loop_aot("))
        aot7u.write_text(nm7u_c.read_text().replace("cetta_nested_match_unrolled(", "cetta_nm7_unroll_aot("))
        aot12u.write_text(nm12u_c.read_text().replace("cetta_nested_match_unrolled(", "cetta_nm12_unroll_aot("))
        aot16u.write_text(nm16u_c.read_text().replace("cetta_nested_match_unrolled(", "cetta_nm16_unroll_aot("))
        aoteq.write_text(eq_c.read_text().replace("cetta_eq_ids_spec(", "cetta_eq_ids_aot("))

        for cc in ("gcc", "clang"):
            bench_exe = work / f"cetta_region_bench_{cc}"
            # Link ONLY pure in-memory cesta_mir.c + src/jit_params.c (ZERO cesta_mir_spawn.c!)
            run([
                cc, "-O2", "-g0", "-std=c11", "-Wall", "-Wextra", "-Werror",
                f"-I{ROOT / 'src'}", f"-I{HERE}", f"-I{work}",
                f"-I{mir_dir}", f"-I{mir_dir / 'c2mir'}",
                HERE / "cetta_region_bench.c",
                HERE / "cetta_tu_host.c",
                HERE / "cesta_mir.c",
                ROOT / "src/jit_params.c",
                aot7l, aot7u, aot12u, aot16u, aoteq,
                ROOT / "src/base.c", ROOT / "src/atom.c", ROOT / "src/digest.c",
                mir_dir / "libmir.a", "-lm", "-ldl", "-lpthread",
                "-o", bench_exe,
            ])
            # Execute with PATH="" proving zero runtime cesta/cc/subprocess dependency!
            res = run([
                bench_exe, work, str(args.iters),
                loop_body, loop_man, unroll_body, unroll_man, eq_body, eq_man,
                nm7l_c, nm7u_c, nm12u_c, nm16u_c, eq_c,
            ], env={"PATH": ""})
            print(f"[{cc} -O2]")
            print(res.stdout.strip())

        if args.dump_disasm:
            for label, binp in (
                ("PAT7 loop MIR", work / "mir_nm7_loop.bin"),
                ("PAT7 unrolled MIR", work / "mir_nm7_unroll.bin"),
                ("PAT16 unrolled MIR", work / "mir_nm16_unroll.bin"),
            ):
                print(f"\n=== {label} x86-64 disassembly ===")
                od = run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", binp])
                asm = [ln for ln in od.stdout.splitlines() if "\t" in ln]
                print(f"total disassembled lines (4KiB window): {len(asm)}")
                for ln in asm[:70]:
                    print(ln)


if __name__ == "__main__":
    main()
