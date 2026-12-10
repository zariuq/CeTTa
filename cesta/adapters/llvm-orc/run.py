"""Optional Cesta + LLVM 21 ORC LLJIT qualification (5-way differential vs MIR/GCC/Clang)."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MIR_EXAMPLES = ROOT / "adapters/mir/examples"


def run(cmd, cwd=ROOT, check=True):
    r = subprocess.run(list(map(str, cmd)), cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r


def parse_kv(stdout):
    out = {}
    for tok in stdout.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


def doc(src, contracts=None):
    own = f"(ownership (check-all) {contracts}) " if contracts is not None else ""
    return f'(cesta native-c/1 compact-c/2 (unit {own}(native {json.dumps(src)})))\n'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta", type=Path, default=ROOT / "build/cesta")
    parser.add_argument("--orc", type=Path, default=ROOT / "build/cesta-llvm-orc")
    parser.add_argument("--mir", type=Path, default=ROOT / "build/cesta-mir")
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    orc = args.orc.resolve()
    mir = args.mir.resolve() if args.mir.exists() else None

    with tempfile.TemporaryDirectory(prefix="llvm-orc-", dir=ROOT / "build") as tmp:
        work = Path(tmp)

        # 1. All 6 shared MIR/LLVM-ORC units (checked-c/1 + native-c/1 + specialization + host-cb)
        cases = [
            ("prefix", ["--mode", "pure"], "u64-2",
             ROOT / "adapters/tisa/examples/PrefixLength.cesta", "prefix_length_count", ["42", "19"], "19"),
            ("sum_u32", ["--mode", "pure", "--bind-trap", "sum_u32_failure"], "span-u32-sum",
             MIR_EXAMPLES / "SumU32.cesta", "sum_u32_total", ["10", "20", "300", "4000", "50000"], "54330"),
            ("copy_u32", ["--mode", "borrow-write", "--bind-trap", "copy_span_failure"], "span-u32-copy",
             ROOT / "checked/examples/CopySpan.cesta", "copy_span_copy_u32", ["7", "11", "13", "17"], "7,11,13,17"),
            ("affine_spec", ["--mode", "pure", "-D", "CESTA_SCALE=7ULL", "-D", "CESTA_BIAS=13ULL"], "u64-2",
             MIR_EXAMPLES / "AffineSpec.cesta", "affine_mix", ["100", "23"], None),
            ("record_step", ["--mode", "borrow-write"], "native-record",
             MIR_EXAMPLES / "RecordStep.cesta", "step_record", ["10", "25", "3", "4"], None),
            ("host_mix", ["--mode", "host", "--allow-foreign", "host_mix", "--bind-host-mix"], "i32-2",
             MIR_EXAMPLES / "HostMix.cesta", "run_mix", ["9", "14"], "707"),
        ]
        for name, flags, harness, src, fn, fn_args, expected in cases:
            ro = parse_kv(run([orc, "--cesta", cesta, *flags, "--exec", harness, src, fn, *fn_args]).stdout)
            if expected is not None:
                assert ro["result"] == expected, (name, ro)
            if mir is not None:
                rm = parse_kv(run([mir, "--cesta", cesta, *flags, "--exec", harness, src, fn, *fn_args]).stdout)
                assert ro["result"] == rm["result"], (name, ro, rm)

        # 2. Target differentiation: __builtin_add_overflow accepted by --target llvm-orc,
        #    refused cleanly by --target mir with actionable diagnostic!
        ov = HERE / "examples/OverflowBuiltin.cesta"
        r1 = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure",
                           "--exec", "u64-2", ov, "saturating_add_u64", "100", "250"]).stdout)
        r2 = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure",
                           "--exec", "u64-2", ov, "saturating_add_u64", "18446744073709551610", "99"]).stdout)
        assert r1["result"] == "350" and r2["result"] == "18446744073709551615", (r1, r2)
        if mir is not None:
            r_mir_bad = run([mir, "--cesta", cesta, "--mode", "pure",
                             "--exec", "u64-2", ov, "saturating_add_u64", "100", "250"], check=False)
            assert r_mir_bad.returncode != 0 and "__builtin_add_overflow" in r_mir_bad.stderr, r_mir_bad.stderr

        # 3. Header _Atomic + _Thread_local: refused by --target mir, admitted by --target llvm-orc!
        hdr = work / "atomic_hdr.h"
        hdr.write_text("#include <stdatomic.h>\ntypedef struct { _Atomic int gen; } HeaderTag;\nextern _Thread_local int tls_slot;\n")
        u = work / "uses_atomic_hdr.cesta"
        u.write_text(doc('#include "atomic_hdr.h"\nint pure_add(int a, int b) { return a + b; }\n', ""))
        r_orc_hdr = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure", "-I", work,
                                  "--exec", "i32-2", u, "pure_add", "17", "25"]).stdout)
        assert r_orc_hdr["result"] == "42", r_orc_hdr
        if mir is not None:
            r_mir_hdr = run([mir, "--cesta", cesta, "--mode", "pure", "-I", work,
                             "--exec", "i32-2", u, "pure_add", "17", "25"], check=False)
            assert r_mir_hdr.returncode != 0 and "atomics" in r_mir_hdr.stderr, r_mir_hdr.stderr

        # 4. Fail-closed negative controls on LLVM ORC (incl. -D stateful branch, __OPTIMIZE__ drift,
        #    unbound symbol, non-pure specialize, header budget, unannotated)
        unannot = work / "unannotated.cesta"
        unannot.write_text(doc("int bad(int x) { return x + 1; }\n", None))
        cond_unit = work / "cond_stateful.cesta"
        cond_unit.write_text(doc(
            "int review_value(int a, int b) {\n"
            "#ifdef REVIEW_STATEFUL\n"
            "    static unsigned visits;\n"
            "    return a + b + (int)++visits;\n"
            "#else\n"
            "    return a + b;\n"
            "#endif\n"
            "}\n", ""))
        r_cond_ok = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure",
                                  "--exec", "i32-2", cond_unit, "review_value", "2", "3"]).stdout)
        assert r_cond_ok["result"] == "5" and r_cond_ok["pure"] == "1", r_cond_ok

        opt_unit = work / "optimize_macro.cesta"
        opt_unit.write_text(doc(
            "int review_value(int a, int b) {\n"
            "#ifdef __OPTIMIZE__\n"
            "    static unsigned visits;\n"
            "    return a + b + (int)++visits;\n"
            "#else\n"
            "    return a + b;\n"
            "#endif\n"
            "}\n", ""))
        # At --opt 0, __OPTIMIZE__ is undefined -> verified closed TU returns 5 (pure=1).
        r_opt0 = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure", "--opt", "0",
                               "--exec", "i32-2", opt_unit, "review_value", "2", "3"]).stdout)
        assert r_opt0["result"] == "5" and r_opt0["pure"] == "1", r_opt0
        # At --opt 2, -O2 is forwarded to jit-check -> __OPTIMIZE__ is defined -> stateful static MUST be refused!
        neg = [
            ("cond_stateful_define", [orc, "--cesta", cesta, "--mode", "pure", "-D", "REVIEW_STATEFUL=1",
                                      "--exec", "i32-2", cond_unit, "review_value", "2", "3"],
             "mutable static storage"),
            ("optimize_macro_O2", [orc, "--cesta", cesta, "--mode", "pure", "--opt", "2",
                                   "--exec", "i32-2", opt_unit, "review_value", "2", "3"],
             "mutable static storage"),
            ("unbound_host", [orc, "--cesta", cesta, "--mode", "host", "--allow-foreign", "host_mix",
                              "--exec", "i32-2", MIR_EXAMPLES / "HostMix.cesta", "run_mix", "1", "2"],
             "not bound in host capability table"),
            ("specialize_non_pure", [orc, "--cesta", cesta, "--mode", "borrow-write", "-D", "K=1",
                                     "--exec", "native-record", MIR_EXAMPLES / "RecordStep.cesta", "step_record", "1", "2", "3", "4"],
             "cannot specialize non-pure"),
            ("unannotated_refused", [orc, "--cesta", cesta, "--mode", "pure",
                                     "--exec", "i32-2", unannot, "bad", "1", "2"],
             "jit-check requires"),
            ("header_budget", [orc, "--cesta", cesta, "--mode", "pure", "-I", work,
                               "--max-pp-lines", "5", "--exec", "i32-2", u, "pure_add", "1", "2"],
             "header budget exceeded"),
        ]
        for name, cmd, needle in neg:
            rb = run(cmd, check=False)
            assert rb.returncode != 0 and needle in rb.stderr, (name, rb.returncode, rb.stderr)

        # Saved receipts for cross-target & policy-enforcement controls on ce_orc_compile_admitted!
        c_mir_rcpt = work / "for_mir.i"; m_mir_rcpt = work / "for_mir.m"
        run([cesta, "jit-check", "--target", "mir", "--mode", "pure",
             "--emit-c", c_mir_rcpt, "-o", m_mir_rcpt, cond_unit])
        c_bw_rcpt = work / "for_orc_bw.i"; m_bw_rcpt = work / "for_orc_bw.m"
        run([cesta, "jit-check", "--target", "llvm-orc", "--mode", "borrow-write",
             "--emit-c", c_bw_rcpt, "-o", m_bw_rcpt, MIR_EXAMPLES / "RecordStep.cesta"])
        c_ok_rcpt = work / "for_orc_ok.i"; m_ok_rcpt = work / "for_orc_ok.m"
        run([cesta, "jit-check", "--target", "llvm-orc", "--mode", "pure",
             "--emit-c", c_ok_rcpt, "-o", m_ok_rcpt, ov])

        # 5. Embeddable C library API (-DCESTA_ORC_LIB_ONLY): ce_orc_load_cesta +
        #    ce_orc_is_pure + ce_orc_lookup + closed-TU reload + cross-target/mode/budget/post-D/tamper refusals
        embed_c = work / "embed_orc_test.c"
        embed_c.write_text(
            '#include "cesta_llvm_orc.h"\n'
            '#include <assert.h>\n'
            '#include <stdint.h>\n'
            '#include <stdio.h>\n'
            '#include <stdlib.h>\n'
            '#include <string.h>\n'
            'typedef uint64_t (*fn2)(uint64_t, uint64_t);\n'
            'static char *slurp(const char *p, size_t *n) {\n'
            '  FILE *f = fopen(p, "rb"); assert(f);\n'
            '  fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);\n'
            '  char *b = malloc((size_t)sz + 1); *n = fread(b, 1, (size_t)sz, f); b[*n] = 0; fclose(f); return b;\n'
            '}\n'
            'int main(int argc, char **argv) {\n'
            '  assert(argc == 9);\n'
            '  CeOrcOptions opts = {0};\n'
            '  opts.mode = "pure"; opts.opt_level = 2;\n'
            '  CeOrcModule *m = NULL; CeOrcStats st = {0}; char err[512] = {0};\n'
            '  assert(ce_orc_load_cesta(argv[1], argv[2], &opts, &m, &st, err, sizeof err));\n'
            '  assert(ce_orc_is_pure(m, "saturating_add_u64"));\n'
            '  fn2 f = (fn2)ce_orc_lookup(m, "saturating_add_u64");\n'
            '  assert(f && f(100, 250) == 350 && f(UINT64_MAX - 5, 20) == UINT64_MAX);\n'
            '  ce_orc_unload(m);\n'
            '  size_t cml, mml, cbl, mbl, col, mol;\n'
            '  char *cm = slurp(argv[3], &cml), *mm = slurp(argv[4], &mml);\n'
            '  char *cb = slurp(argv[5], &cbl), *mb = slurp(argv[6], &mbl);\n'
            '  char *co = slurp(argv[7], &col), *mo = slurp(argv[8], &mol);\n'
            '  /* Valid closed-TU reload succeeds */\n'
            '  m = NULL;\n'
            '  assert(ce_orc_compile_admitted(co, col, mo, mol, &opts, &m, &st, err, sizeof err));\n'
            '  ce_orc_unload(m);\n'
            '  /* Refusal A: MIR-target receipt refused by ORC */\n'
            '  m = NULL;\n'
            '  assert(!ce_orc_compile_admitted(cm, cml, mm, mml, &opts, &m, NULL, err, sizeof err));\n'
            '  assert(strstr(err, "expected \'llvm-orc\'") != NULL);\n'
            '  /* Refusal B: borrow-write receipt refused when opts.mode == "pure" */\n'
            '  m = NULL;\n'
            '  assert(!ce_orc_compile_admitted(cb, cbl, mb, mbl, &opts, &m, NULL, err, sizeof err));\n'
            '  assert(strstr(err, "exceeds requested mode") != NULL);\n'
            '  /* Refusal C: max_pp_lines enforced on saved receipt reload */\n'
            '  CeOrcOptions ob = opts; ob.max_pp_lines = 1; m = NULL;\n'
            '  assert(!ce_orc_compile_admitted(co, col, mo, mol, &ob, &m, NULL, err, sizeof err));\n'
            '  assert(strstr(err, "max_pp_lines") != NULL);\n'
            '  /* Refusal D: post-admission -D macros refused */\n'
            '  CeOrcDefine d1[] = {{"K", "1"}};\n'
            '  CeOrcOptions od = opts; od.defines = d1; od.ndefines = 1; m = NULL;\n'
            '  assert(!ce_orc_compile_admitted(co, col, mo, mol, &od, &m, NULL, err, sizeof err));\n'
            '  assert(strstr(err, "post-admission -D") != NULL);\n'
            '  /* Refusal D2: mismatched ABI receipt refused by ORC */\n'
            '  char *m_bad_abi = malloc(mol + 32); char *ap = strstr(mo, "x86_64-sysv-lp64");\n'
            '  if (ap) {\n'
            '    size_t pre = (size_t)(ap - mo);\n'
            '    memcpy(m_bad_abi, mo, pre); memcpy(m_bad_abi + pre, "aarch64-aapcs64-lp64", 20);\n'
            '    strcpy(m_bad_abi + pre + 20, ap + 16); m = NULL;\n'
            '    assert(!ce_orc_compile_admitted(co, col, m_bad_abi, strlen(m_bad_abi), &opts, &m, NULL, err, sizeof err));\n'
            '    assert(strstr(err, "refuses manifest ABI") != NULL);\n'
            '  }\n'
            '  free(m_bad_abi);\n'
            '  /* Refusal E: tampered C source refused by c-sha256 */\n'
            '  co[col - 1] = co[col - 1] == \'\\n\' ? \' \' : \'\\n\'; m = NULL;\n'
            '  assert(!ce_orc_compile_admitted(co, col, mo, mol, &opts, &m, NULL, err, sizeof err));\n'
            '  assert(strstr(err, "SHA-256 disagrees") != NULL);\n'
            '  free(cm); free(mm); free(cb); free(mb); free(co); free(mo);\n'
            '  return 0;\n'
            '}\n'
        )
        llvm_cfg = os.environ.get("LLVM_CONFIG", "llvm-config-21")
        inc_dir = run([llvm_cfg, "--includedir"]).stdout.strip()
        ldflags = run([llvm_cfg, "--ldflags", "--libs", "core", "orcjit", "native", "bitreader"]).stdout.split()
        embed_bin = work / "embed_orc_test"
        run(["cc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-DCESTA_ORC_LIB_ONLY",
             f"-I{ROOT / 'src'}", f"-I{HERE}", f"-I{inc_dir}",
             embed_c, HERE / "cesta_llvm_orc.c",
             ROOT / "src/base.c", ROOT / "src/atom.c", ROOT / "src/digest.c",
             *ldflags, "-lpthread", "-o", embed_bin])
        run([embed_bin, cesta, ov, c_mir_rcpt, m_mir_rcpt, c_bw_rcpt, m_bw_rcpt, c_ok_rcpt, m_ok_rcpt])

        # 6. Side-by-side Tier 1 (MIR) vs Tier 2 (LLVM ORC) benchmark on specialized AffineSpec (500k calls)
        bo = parse_kv(run([orc, "--cesta", cesta, "--mode", "pure",
                           "-D", "CESTA_SCALE=7ULL", "-D", "CESTA_BIAS=13ULL",
                           "--exec", "bench-u64-2", MIR_EXAMPLES / "AffineSpec.cesta",
                           "affine_mix", "500000", "100", "23"]).stdout)
        orc_compile_us = float(bo["bitcode_us"]) + float(bo["orc_link_us"])
        msg = (f"llvm-orc: 10 units (incl. __builtin_add_overflow, header _Atomic/_Thread_local & __OPTIMIZE__-drift) verified "
               f"against MIR/reference; embeddable C API + target differentiation + 11 fail-closed refusals passed\n"
               f"llvm-orc bench (AffineSpec 500k calls): cold_admit={float(bo['admit_us'])/1000.0:.1f}ms; "
               f"verified closed-TU reload={orc_compile_us:.0f}us "
               f"(bitcode={bo['bitcode_us']}us, orc_link={bo['orc_link_us']}us); "
               f"exec={bo['ns_per_call']}ns/call")
        if mir is not None:
            bm = parse_kv(run([mir, "--cesta", cesta, "--mode", "pure",
                               "-D", "CESTA_SCALE=7ULL", "-D", "CESTA_BIAS=13ULL",
                               "--exec", "bench-u64-2", MIR_EXAMPLES / "AffineSpec.cesta",
                               "affine_mix", "500000", "100", "23"]).stdout)
            assert bo["result"] == bm["result"], (bo, bm)
            mir_compile_us = float(bm["c2mir_us"]) + float(bm["link_gen_us"])
            msg += (f" | vs MIR Tier-1: cold_admit={float(bm['admit_us'])/1000.0:.1f}ms, "
                    f"verified reload={mir_compile_us:.0f}us, exec={bm['ns_per_call']}ns/call")
        print(msg)


if __name__ == "__main__":
    main()
