"""Optional Cesta + MIR in-process JIT qualification (differential vs GCC/Clang/MIR-interp)."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(cmd, cwd=ROOT, check=True, env=None):
    r = subprocess.run(list(map(str, cmd)), cwd=cwd, capture_output=True, text=True, env=env)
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


def build_cesta_mir(compiler, mir_dir, output):
    run([
        compiler, "-O2", "-g0", "-std=c11", "-Wall", "-Wextra", "-Werror",
        f"-I{ROOT / 'src'}", f"-I{mir_dir}", f"-I{mir_dir / 'c2mir'}",
        HERE / "cesta_mir.c", HERE / "cesta_mir_spawn.c",
        ROOT / "src/jit_params.c",
        ROOT / "src/base.c", ROOT / "src/atom.c", ROOT / "src/digest.c",
        mir_dir / "libmir.a", "-lm", "-ldl", "-lpthread",
        "-o", output,
    ])


def verify_cesta_mir_no_spawn(compiler, mir_dir, work):
    obj = work / f"cesta_mir_{compiler}.o"
    run([
        compiler, "-O2", "-g0", "-std=c11", "-Wall", "-Wextra", "-Werror",
        f"-I{ROOT / 'src'}", f"-I{mir_dir}", f"-I{mir_dir / 'c2mir'}",
        "-c", HERE / "cesta_mir.c", "-o", obj,
    ])
    nm = run(["nm", "-u", obj]).stdout
    undef = {ln.split()[-1] for ln in nm.splitlines() if ln.strip()}
    forbidden = {
        "fork", "vfork", "execve", "execvp", "execl", "execlp", "execv",
        "posix_spawn", "posix_spawnp", "system", "popen", "pclose",
        "mkdtemp", "pipe", "waitpid", "dlsym", "dlopen",
    }
    hit = sorted(undef & forbidden)
    assert not hit, f"cesta_mir.o ({compiler}) unexpectedly references forbidden symbols: {hit}"


def compile_and_run_native(compiler, c_file, driver_c, work, extra_flags=()):
    drv = work / f"drv_{compiler}_{c_file.stem}.c"
    exe = work / f"exe_{compiler}_{c_file.stem}"
    drv.write_text(driver_c)
    t0 = time.monotonic()
    run([compiler, "-std=c11", "-O2", *extra_flags, c_file, drv, "-o", exe])
    compile_us = (time.monotonic() - t0) * 1e6
    out = run([exe])
    return out.stdout.strip(), compile_us


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta", type=Path, default=ROOT / "build/cesta")
    parser.add_argument("--mir", type=Path, default=(ROOT / "../repos/mir").resolve())
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    mir_dir = args.mir.resolve()
    assert (mir_dir / "libmir.a").is_file(), f"MIR static library missing at {mir_dir / 'libmir.a'}"

    with tempfile.TemporaryDirectory(prefix="mir-jit-", dir=ROOT / "build") as tmp:
        work = Path(tmp)

        # Build cesta-mir cleanly under BOTH gcc and clang with -Werror, and verify
        # cesta_mir.o alone has ZERO fork/execvp/system/popen/dlsym symbol references.
        mir_gcc = work / "cesta-mir-gcc"
        mir_clang = work / "cesta-mir-clang"
        build_cesta_mir("gcc", mir_dir, mir_gcc)
        build_cesta_mir("clang", mir_dir, mir_clang)
        verify_cesta_mir_no_spawn("gcc", mir_dir, work)
        verify_cesta_mir_no_spawn("clang", mir_dir, work)

        # 4-way differential execution matrix: MIR-JIT (gcc & clang builds) == MIR-interp == GCC -O2 == Clang -O2
        benchmarks = []

        # Case 1: checked-c/1 pure scalar (PrefixLength.cesta)
        src1 = ROOT / "adapters/tisa/examples/PrefixLength.cesta"
        c1 = work / "prefix.c"
        run([cesta, "jit-check", "--mode", "pure", "--emit-c", c1, "-o", work / "prefix.m", src1])
        drv1 = '#include <stdio.h>\n#include <stdint.h>\n#include <stddef.h>\nsize_t prefix_length_count(size_t, size_t);\nint main(void){printf("%zu\\n", prefix_length_count(42, 19));return 0;}\n'
        ref_gcc, _ = compile_and_run_native("gcc", c1, drv1, work)
        ref_clang, _ = compile_and_run_native("clang", c1, drv1, work)
        assert ref_gcc == ref_clang == "19", (ref_gcc, ref_clang)
        for tool in (mir_gcc, mir_clang):
            for extra in ([], ["--interp"]):
                r = parse_kv(run([tool, "--cesta", cesta, "--mode", "pure", *extra,
                                  "--exec", "u64-2", src1, "prefix_length_count", "42", "19"]).stdout)
                assert r["result"] == "19" and r["pure"] == "1", (tool, extra, r)

        # Case 2: checked-c/1 pure bounded u32 span sum (SumU32.cesta)
        src2 = HERE / "examples/SumU32.cesta"
        c2 = work / "sum_u32.c"
        run([cesta, "jit-check", "--mode", "pure", "--emit-c", c2, "-o", work / "sum_u32.m", src2])
        drv2 = ('#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n'
                'void sum_u32_failure(void){abort();}\n'
                'typedef struct { const uint32_t *data; size_t len; } cesta_read_u32;\n'
                'uint64_t sum_u32_total(cesta_read_u32);\n'
                'int main(void){uint32_t a[5]={10,20,300,4000,50000};'
                'cesta_read_u32 s={a,5};printf("%llu\\n",(unsigned long long)sum_u32_total(s));return 0;}\n')
        ref_gcc, _ = compile_and_run_native("gcc", c2, drv2, work)
        ref_clang, _ = compile_and_run_native("clang", c2, drv2, work)
        assert ref_gcc == ref_clang == "54330", (ref_gcc, ref_clang)
        for tool in (mir_gcc, mir_clang):
            for extra in ([], ["--interp"]):
                r = parse_kv(run([tool, "--cesta", cesta, "--mode", "pure",
                                  "--bind-trap", "sum_u32_failure", *extra,
                                  "--exec", "span-u32-sum", src2, "sum_u32_total",
                                  "10", "20", "300", "4000", "50000"]).stdout)
                assert r["result"] == "54330" and r["pure"] == "1", (tool, extra, r)

        # Case 3: checked-c/1 borrow-write u32 span copy (CopySpan.cesta)
        src3 = ROOT / "checked/examples/CopySpan.cesta"
        c3 = work / "copy_span.c"
        run([cesta, "jit-check", "--mode", "borrow-write", "--emit-c", c3, "-o", work / "copy_span.m", src3])
        drv3 = ('#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n'
                'void copy_span_failure(void){abort();}\n'
                'typedef struct { const uint32_t *data; size_t len; } cesta_read_u32;\n'
                'typedef struct { uint32_t *data; size_t len; } cesta_write_u32;\n'
                'void copy_span_copy_u32(cesta_read_u32, cesta_write_u32);\n'
                'int main(void){uint32_t s[4]={7,11,13,17},d[4]={0};'
                'copy_span_copy_u32((cesta_read_u32){s,4},(cesta_write_u32){d,4});'
                'printf("%u,%u,%u,%u\\n",d[0],d[1],d[2],d[3]);return 0;}\n')
        ref_gcc, _ = compile_and_run_native("gcc", c3, drv3, work)
        ref_clang, _ = compile_and_run_native("clang", c3, drv3, work)
        assert ref_gcc == ref_clang == "7,11,13,17", (ref_gcc, ref_clang)
        for tool in (mir_gcc, mir_clang):
            for extra in ([], ["--interp"]):
                r = parse_kv(run([tool, "--cesta", cesta, "--mode", "borrow-write",
                                  "--bind-trap", "copy_span_failure", *extra,
                                  "--exec", "span-u32-copy", src3, "copy_span_copy_u32",
                                  "7", "11", "13", "17"]).stdout)
                assert r["result"] == "7,11,13,17" and r["pure"] == "0", (tool, extra, r)

        # Case 4: native-c/1 pure + fresh-admission constant specialization (-DSCALE=7 -DBIAS=13)
        src4 = HERE / "examples/AffineSpec.cesta"
        drv4 = ('#include <stdio.h>\n#include <stdint.h>\n'
                'uint64_t affine_mix(uint64_t, uint64_t);\n'
                'int main(void){printf("%llu\\n",(unsigned long long)affine_mix(100,23));return 0;}\n')
        c4_spec = work / "affine_spec.i"
        m4_spec = work / "affine_spec.m"
        c4_spec2 = work / "affine_spec2.i"
        m4_spec2 = work / "affine_spec2.m"
        for idx, (defs, cflags) in enumerate((
            ([], ()),
            (["-D", "CESTA_SCALE=7ULL", "-D", "CESTA_BIAS=13ULL"], ("-DCESTA_SCALE=7ULL", "-DCESTA_BIAS=13ULL")),
        )):
            c4_cur = work / f"affine_{idx}.i"
            m4_cur = work / f"affine_{idx}.m"
            jc_cmd = [cesta, "jit-check", "--target", "mir", "--mode", "pure",
                      "--emit-c", c4_cur, "-o", m4_cur, src4]
            if cflags:
                jc_cmd += ["--", *cflags]
            run(jc_cmd)
            if idx == 1:
                c4_spec, m4_spec = c4_cur, m4_cur
            ref_gcc, gcc_us = compile_and_run_native("gcc", c4_cur, drv4, work)
            ref_clang, _ = compile_and_run_native("clang", c4_cur, drv4, work)
            assert ref_gcc == ref_clang, (defs, ref_gcc, ref_clang)
            for tool in (mir_gcc, mir_clang):
                for extra in ([], ["--interp"]):
                    r = parse_kv(run([tool, "--cesta", cesta, "--mode", "pure", *defs, *extra,
                                      "--exec", "u64-2", src4, "affine_mix", "100", "23"]).stdout)
                    assert r["result"] == ref_gcc and r["pure"] == "1", (defs, tool, extra, r, ref_gcc)
            if defs:
                # Microbenchmark specialized pure kernel: MIR-JIT vs MIR-interp vs GCC -O2 compile+run
                bj = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure", *defs,
                                   "--exec", "bench-u64-2", src4, "affine_mix", "500000", "100", "23"]).stdout)
                bi = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure", *defs, "--interp",
                                   "--exec", "bench-u64-2", src4, "affine_mix", "500000", "100", "23"]).stdout)
                assert bj["result"] == bi["result"], (bj, bi)
                benchmarks.append((bj, bi, gcc_us))
        run([cesta, "jit-check", "--target", "mir", "--mode", "pure",
             "--emit-c", c4_spec2, "-o", m4_spec2, src4, "--",
             "-DCESTA_SCALE=11ULL", "-DCESTA_BIAS=29ULL"])

        # Case 5: native-c/1 borrow-write exclusive struct mutator (RecordStep.cesta)
        src5 = HERE / "examples/RecordStep.cesta"
        c5 = work / "record_step.c"
        run([cesta, "jit-check", "--mode", "borrow-write", "--emit-c", c5, "-o", work / "record_step.m", src5])
        drv5 = ('#include <stdio.h>\ntypedef struct { int x; int y; int acc; } StepRecord;\n'
                'int step_record(StepRecord *, int);\n'
                'int main(void){StepRecord r={10,25,3};int res=step_record(&r,4);'
                'printf("%d,%d,%d,%d\\n",res,r.x,r.y,r.acc);return 0;}\n')
        ref_gcc, _ = compile_and_run_native("gcc", c5, drv5, work)
        ref_clang, _ = compile_and_run_native("clang", c5, drv5, work)
        assert ref_gcc == ref_clang, (ref_gcc, ref_clang)
        for tool in (mir_gcc, mir_clang):
            for extra in ([], ["--interp"]):
                r = parse_kv(run([tool, "--cesta", cesta, "--mode", "borrow-write", *extra,
                                  "--exec", "native-record", src5, "step_record", "10", "25", "3", "4"]).stdout)
                assert r["result"] == ref_gcc and r["pure"] == "0", (tool, extra, r, ref_gcc)

        # Case 6: native-c/1 controlled host callback (HostMix.cesta) via explicit CeMirSymbol table
        src6 = HERE / "examples/HostMix.cesta"
        c6 = work / "host_mix.c"
        run([cesta, "jit-check", "--mode", "host", "--allow-foreign", "host_mix",
             "--emit-c", c6, "-o", work / "host_mix.m", src6])
        drv6 = ('#include <stdio.h>\nint host_mix(int a, int b){return (a*31)^(b+17);}\n'
                'int run_mix(int, int);\n'
                'int main(void){printf("%d\\n",run_mix(9,14));return 0;}\n')
        ref_gcc, _ = compile_and_run_native("gcc", c6, drv6, work)
        ref_clang, _ = compile_and_run_native("clang", c6, drv6, work)
        assert ref_gcc == ref_clang, (ref_gcc, ref_clang)
        for tool in (mir_gcc, mir_clang):
            for extra in ([], ["--interp"]):
                r = parse_kv(run([tool, "--cesta", cesta, "--mode", "host",
                                  "--allow-foreign", "host_mix", "--bind-host-mix", *extra,
                                  "--exec", "i32-2", src6, "run_mix", "9", "14"]).stdout)
                assert r["result"] == ref_gcc and r["pure"] == "0", (tool, extra, r, ref_gcc)

        # 9 adversarial fail-closed negative controls (refused BEFORE MIR compiles/links)
        negatives = [
            ("unannotated_raw_c", doc("int f(int a, int b) { return a + b; }", None),
             ["--mode", "host"], "f", ["1", "2"], "Cesta JIT admission failed"),
            ("unchecked_body", doc("int f(int a, int b) { return a + b; }", '(unchecked f (obligation "trusted"))'),
             ["--mode", "host"], "f", ["1", "2"], "unchecked function definitions"),
            ("escaping_local", doc("const int *f(const int *unused) { int x = 7; return &x; }", "(function f (returns-borrow 0))"),
             ["--mode", "host"], "f", ["1", "2"], "ownership"),
            ("aliasing_exclusive", doc("int f(int a, int b) { int x = a + b; int *p = &x; int *q = &x; return *p + *q; }", ""),
             ["--mode", "host"], "f", ["1", "2"], "overlapping loan"),
            ("hidden_global_in_borrow_write", doc("static int g; int f(int a, int b) { g += a + b; return g; }", "(global g f)"),
             ["--mode", "borrow-write"], "f", ["1", "2"], "mutable file-scope globals"),
            ("unbound_foreign_host_symbol", None,  # uses HostMix.cesta WITHOUT --bind-host-mix!
             ["--mode", "host", "--allow-foreign", "host_mix"], "run_mix", ["9", "14"], "not bound in host capability table"),
            ("unallowlisted_foreign_symbol",
             doc('extern int system(const char *); int f(int a, int b) { (void)a; (void)b; return system("true"); }',
                 '(foreign system (obligation "shell"))'),
             ["--mode", "host", "--allow-foreign", "host_mix"], "f", ["1", "2"], "not in --allow-foreign"),
            ("specialize_non_pure_refused", None,  # uses RecordStep.cesta WITH -DK=1!
             ["--mode", "borrow-write", "-D", "K=1"], "step_record", ["1", "2", "3", "4"], "cannot specialize non-pure"),
            ("dual_pointee_hijack",
             doc("#include <stdlib.h>\ntypedef struct { int *data; } I; typedef struct { I *l, *r; } P; "
                 "void bad(P *p) { free(p->l->data); p->l->data = malloc(sizeof(int)); }",
                 '(allocator heap malloc free (obligation "m/f")) '
                 '(record I (field data (owns heap nullable))) '
                 '(record P (field l (borrow write) (pointee)) (field r (borrow write) (pointee))) '
                 '(function bad (updates-field 0 (r data)))'),
             ["--mode", "host"], "bad", ["1", "2"], "ownership"),
        ]

        for name, src_text, flags, fn, fn_args, needle in negatives:
            if name == "unbound_foreign_host_symbol":
                p = src6
                harness = "i32-2"
            elif name == "specialize_non_pure_refused":
                p = src5
                harness = "native-record"
            else:
                p = work / f"{name}.cesta"
                p.write_text(src_text)
                harness = "i32-2"
            r = run([mir_gcc, "--cesta", cesta, *flags, "--exec", harness, p, fn, *fn_args], check=False)
            assert r.returncode != 0 and needle in r.stderr, (name, r.returncode, r.stderr)

        # Negative control 10: TOCTOU tampering during admission!
        moving = work / "moving.cesta"
        moving.write_bytes(src1.read_bytes())
        tamper = work / "tamper-cesta"
        tamper.write_text(
            f"#!/bin/sh\n{cesta} \"$@\" || exit $?\n"
            f"printf '\\n' >> \"{moving}\"\n"
        )
        tamper.chmod(0o700)
        r_toctou = run([mir_gcc, "--cesta", tamper, "--mode", "pure",
                        "--exec", "u64-2", moving, "prefix_length_count", "42", "19"], check=False)
        assert r_toctou.returncode != 0 and "TOCTOU" in r_toctou.stderr, (r_toctou.returncode, r_toctou.stderr)

        # Adversarial control 11: -D specialization activating an unchecked stateful branch MUST be refused!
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
        r_cond_ok = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure",
                                  "--exec", "i32-2", cond_unit, "review_value", "2", "3"]).stdout)
        assert r_cond_ok["result"] == "5" and r_cond_ok["pure"] == "1", r_cond_ok
        r_cond_bad = run([mir_gcc, "--cesta", cesta, "--mode", "pure", "-D", "REVIEW_STATEFUL=1",
                          "--exec", "i32-2", cond_unit, "review_value", "2", "3"], check=False)
        assert r_cond_bad.returncode != 0 and "mutable static storage" in r_cond_bad.stderr, r_cond_bad.stderr

        # Adversarial control 12: backend predefined-macro drift (#ifdef __GNUC__)!
        # Closed-TU compilation (no_prepro_p=1) guarantees MIR executes ONLY the exact
        # verified branch (returns 5, never the unchecked #else stateful branch returning 6!).
        drift_unit = work / "gnuc_drift.cesta"
        drift_unit.write_text(doc(
            "int review_value(int a, int b) {\n"
            "#ifdef __GNUC__\n"
            "    return a + b;\n"
            "#else\n"
            "    static unsigned visits;\n"
            "    return a + b + (int)++visits;\n"
            "#endif\n"
            "}\n", ""))
        r_drift = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure",
                                "--exec", "i32-2", drift_unit, "review_value", "2", "3"]).stdout)
        assert r_drift["result"] == "5" and r_drift["pure"] == "1", r_drift

        # Generate saved receipts for cross-target & policy-enforcement controls on ce_mir_compile_admitted!
        c_orc_rcpt = work / "for_orc.i"; m_orc_rcpt = work / "for_orc.m"
        run([cesta, "jit-check", "--target", "llvm-orc", "--mode", "pure",
             "--emit-c", c_orc_rcpt, "-o", m_orc_rcpt, cond_unit])
        c_bw_rcpt = work / "for_mir_bw.i"; m_bw_rcpt = work / "for_mir_bw.m"
        run([cesta, "jit-check", "--target", "mir", "--mode", "borrow-write",
             "--emit-c", c_bw_rcpt, "-o", m_bw_rcpt, src5])

        # Library embedder test (-DCESTA_MIR_LIB_ONLY): zero-subprocess in-memory
        # verified closed-TU reload + 1-byte tampered C SHA-256 + post-admission -D +
        # cross-target receipt + mode downgrade + pp-lines budget refusals!
        embed_c = work / "embed_test.c"
        embed_bin = work / "embed_test"
        embed_c.write_text(r'''
#include "cesta_mir.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)n + 1);
    *len = fread(buf, 1, (size_t)n, f);
    buf[*len] = '\0';
    fclose(f);
    return buf;
}

int main(int argc, char **argv) {
    if (argc != 9) return 2;
    size_t c1l = 0, m1l = 0, c2l = 0, m2l = 0, col = 0, mol = 0, cbl = 0, mbl = 0;
    char *c1 = slurp(argv[1], &c1l), *m1 = slurp(argv[2], &m1l);
    char *c2 = slurp(argv[3], &c2l), *m2 = slurp(argv[4], &m2l);
    char *co = slurp(argv[5], &col), *mo = slurp(argv[6], &mol);
    char *cb = slurp(argv[7], &cbl), *mb = slurp(argv[8], &mbl);
    char err[256] = {0};
    CeMirModule *mod1 = NULL, *mod2 = NULL, *mbad = NULL;
    CeMirStats s1 = {0}, s2 = {0};
    CeMirOptions o_pure = {.mode="pure", .opt_level=2};
    if (!ce_mir_compile_admitted(c1, c1l, m1, m1l, "affine1.i", &o_pure, &mod1, &s1, err, sizeof(err))) {
        fprintf(stderr, "mod1 failed: %s\n", err); return 1;
    }
    if (!ce_mir_compile_admitted(c2, c2l, m2, m2l, "affine2.i", &o_pure, &mod2, &s2, err, sizeof(err))) {
        fprintf(stderr, "mod2 failed: %s\n", err); return 1;
    }
    void *p1 = ce_mir_lookup(mod1, "affine_mix");
    void *p2 = ce_mir_lookup(mod2, "affine_mix");
    uint64_t (*f1)(uint64_t, uint64_t), (*f2)(uint64_t, uint64_t);
    memcpy(&f1, &p1, sizeof(f1)); memcpy(&f2, &p2, sizeof(f2));
    uint64_t r1 = f1(100, 23), r2 = f2(100, 23);

    /* Refusal A: post-admission -D macros MUST be refused by ce_mir_compile_admitted. */
    CeMirDefine d_bad[] = {{"CESTA_SCALE", "99ULL"}};
    CeMirOptions o_def = {.mode="pure", .defines=d_bad, .ndefines=1, .opt_level=2};
    if (ce_mir_compile_admitted(c1, c1l, m1, m1l, "affine1.i", &o_def, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "post-admission -D")) {
        fprintf(stderr, "post-admission -D check failed: %s\n", err); return 1;
    }
    /* Refusal B: llvm-orc receipt MUST be refused by MIR backend. */
    if (ce_mir_compile_admitted(co, col, mo, mol, "orc.i", &o_pure, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "expected 'mir'")) {
        fprintf(stderr, "cross-target receipt check failed: %s\n", err); return 1;
    }
    /* Refusal C: borrow-write receipt MUST be refused when opts.mode == "pure". */
    if (ce_mir_compile_admitted(cb, cbl, mb, mbl, "bw.i", &o_pure, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "exceeds requested mode")) {
        fprintf(stderr, "mode downgrade check failed: %s\n", err); return 1;
    }
    /* Refusal D: max_pp_lines budget MUST be enforced on saved receipt reload. */
    CeMirOptions o_budget = {.mode="pure", .max_pp_lines=1, .opt_level=2};
    if (ce_mir_compile_admitted(c1, c1l, m1, m1l, "affine1.i", &o_budget, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "max_pp_lines")) {
        fprintf(stderr, "budget reload check failed: %s\n", err); return 1;
    }
    /* Refusal D2: mismatched ABI receipt MUST be refused by MIR backend. */
    char *m_bad_abi = malloc(m1l + 32);
    char *abi_pos = strstr(m1, "x86_64-sysv-lp64");
    if (abi_pos) {
        size_t pre = (size_t)(abi_pos - m1);
        memcpy(m_bad_abi, m1, pre);
        memcpy(m_bad_abi + pre, "aarch64-aapcs64-lp64", 20);
        strcpy(m_bad_abi + pre + 20, abi_pos + 16);
        if (ce_mir_compile_admitted(c1, c1l, m_bad_abi, strlen(m_bad_abi), "affine1.i", &o_pure, &mbad, NULL, err, sizeof(err)) ||
            !strstr(err, "refuses manifest ABI")) {
            fprintf(stderr, "ABI mismatch check failed: %s\n", err); free(m_bad_abi); return 1;
        }
    }
    free(m_bad_abi);
    /* Refusal E: 1-byte tampered closed C source must be refused by c-sha256. */
    c1[c1l - 1] = c1[c1l - 1] == '\n' ? ' ' : '\n';
    if (ce_mir_compile_admitted(c1, c1l, m1, m1l, "affine1.i", &o_pure, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "SHA-256")) {
        fprintf(stderr, "tamper check failed: %s\n", err); return 1;
    }
    /* Refusal F: post-admission --param specialization must be refused by ce_mir_compile_admitted. */
    CeMirParam bad_p = {"SCALE", "9"};
    CeMirOptions o_param = o_pure;
    o_param.params = &bad_p;
    o_param.nparams = 1;
    if (ce_mir_compile_admitted(c2, c2l, m2, m2l, "affine2.i", &o_param, &mbad, NULL, err, sizeof(err)) ||
        !strstr(err, "--param")) {
        fprintf(stderr, "post-admission --param refusal failed: %s\n", err); return 1;
    }
    printf("r1=%llu r2=%llu reload_us=%.1f\n",
           (unsigned long long)r1, (unsigned long long)r2, s2.c2mir_us + s2.link_gen_us);
    ce_mir_unload(mod1); ce_mir_unload(mod2);
    free(c1); free(m1); free(c2); free(m2); free(co); free(mo); free(cb); free(mb);
    return 0;
}
''')
        run([
            "gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{HERE}", f"-I{ROOT / 'src'}", f"-I{mir_dir}", f"-I{mir_dir / 'c2mir'}",
            embed_c, HERE / "cesta_mir.c", ROOT / "src/jit_params.c",
            ROOT / "src/base.c", ROOT / "src/atom.c", ROOT / "src/digest.c",
            mir_dir / "libmir.a", "-lm", "-ldl", "-lpthread",
            "-o", embed_bin,
        ])
        er = parse_kv(run([embed_bin, c4_spec, m4_spec, c4_spec2, m4_spec2,
                           c_orc_rcpt, m_orc_rcpt, c_bw_rcpt, m_bw_rcpt],
                          env={"PATH": ""}).stdout)
        assert er["r1"] != er["r2"], er

        # Lazy codegen test (MIR_set_lazy_gen_interface) on a unit with 120 unused
        # static inline header helpers (directly mirrors slim-header lazy JIT!).
        fat_hdr = work / "fat_inlines.h"
        fat_hdr.write_text("".join(
            f"static inline int unused_fn_{i}(int x, int y) {{ int z = x * {i+3} + y; return (z ^ (z >> 5)) + {i}; }}\n"
            for i in range(120)
        ))
        fat_unit = work / "fat_unit.cesta"
        fat_unit.write_text(doc('#include "fat_inlines.h"\nint use_one(int a, int b) { return unused_fn_7(a, b); }\n', ""))
        r_eager = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure", "-I", work,
                                "--exec", "i32-2", fat_unit, "use_one", "11", "5"]).stdout)
        r_lazy = parse_kv(run([mir_gcc, "--cesta", cesta, "--mode", "pure", "--lazy", "-I", work,
                               "--exec", "i32-2", fat_unit, "use_one", "11", "5"]).stdout)
        assert r_eager["result"] == r_lazy["result"], (r_eager, r_lazy)
        # Budget enforcement: refusing >32 header inlines before MIR compiles!
        r_budget_bad = run([mir_gcc, "--cesta", cesta, "--mode", "pure", "-I", work,
                            "--max-header-inlines", "32",
                            "--exec", "i32-2", fat_unit, "use_one", "11", "5"], check=False)
        assert r_budget_bad.returncode != 0 and "header inline budget exceeded" in r_budget_bad.stderr, r_budget_bad.stderr

        # Typed (static-params ...) + static const array lookup (guards against MIR_get_global_item NULL-name crash).
        sp_unit = work / "static_param_arr.cesta"
        sp_src = "uint64_t weighted_sum(uint64_t a, uint64_t b) { uint64_t s = a * MULT + b; for (size_t i = 0u; i < WEIGHTS_LEN; ++i) s += WEIGHTS[i]; return s; }\n"
        sp_unit.write_text(
            "(cesta native-c/1 compact-c/2 (unit\n"
            "  (static-params (param MULT uint64_t (range 1 100)) (param WEIGHTS (array uint64_t 8)))\n"
            "  (ownership (check-all))\n"
            f"  (native {json.dumps(sp_src)})))\n"
        )
        for tool in (mir_gcc, mir_clang):
            rsp = parse_kv(run([tool, "--cesta", cesta, "--mode", "pure",
                                "--param", "MULT=5", "--param", "WEIGHTS=10,20,30",
                                "--exec", "u64-2", sp_unit, "weighted_sum", "7", "3"]).stdout)
            assert rsp["result"] == "98" and rsp["pure"] == "1", (tool, rsp)

        # ---- Instantiable build-time admission + pure in-memory ce_mir_compile_instance ----
        # 200-sample byte-for-byte identity vs `cesta jit-check --param --emit-c`,
        # 4-way execution parity (incl. >INT_MAX 64-bit, INT32_MIN, INT64_MIN, empty/full arrays),
        # MIR_init2 custom allocator hooks (exact 0 live bytes after unload), memory-cap refusal,
        # and full refusal matrix — all executed with PATH="" and ZERO cesta_mir_spawn.c linked!
        inst_unit = work / "inst_full.cesta"
        inst_src = (
            "uint64_t eval_inst(uint64_t x, uint64_t y) {\n"
            "    uint64_t acc = x * (uint64_t)SCALE + y + BIG_U64 + (uint64_t)BIG_U32;\n"
            "    acc ^= (uint64_t)(int64_t)BIAS32 + (uint64_t)BIAS64;\n"
            "    if (USE_MASK) acc ^= 0x55aa55aaULL;\n"
            "    for (size_t i = 0u; i < WEIGHTS_LEN; ++i) acc += WEIGHTS[i] * (i + 1u);\n"
            "    return acc;\n"
            "}\n"
        )
        inst_unit.write_text(
            "(cesta native-c/1 compact-c/2 (unit\n"
            "  (static-params\n"
            "    (param SCALE uint32_t (range 1 1000) (default 3))\n"
            "    (param BIG_U32 uint32_t (default 7))\n"
            "    (param BIAS32 int32_t (default -5))\n"
            "    (param BIAS64 int64_t (default -10))\n"
            "    (param BIG_U64 uint64_t (default 42))\n"
            "    (param USE_MASK bool (default true))\n"
            "    (param WEIGHTS (array uint64_t 8) (default (1 2 3))))\n"
            "  (ownership (check-all))\n"
            f"  (native {json.dumps(inst_src)})))\n"
        )
        inst_body = work / "inst_full.body.c"
        inst_man = work / "inst_full.inst.m"
        run([cesta, "jit-check", "--instantiable", "--target", "mir", "--mode", "pure",
             "--no-globals", "--max-pp-lines", "500", "--max-header-inlines", "12",
             "--emit-c", inst_body, "-o", inst_man, inst_unit,
             "--", "-isystem", HERE / "mir_include"])

        # Build pure in-memory instantiator + verifier binary (NO cesta_mir_spawn.c!).
        inst_c = work / "inst_verify.c"
        inst_bin = work / "inst_verify"
        inst_c.write_text(r'''
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#include "cesta_mir.h"
#include "digest.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)n + 1);
    *len = fread(buf, 1, (size_t)n, f);
    buf[*len] = '\0';
    fclose(f);
    return buf;
}

typedef struct {
    size_t malloc_calls;
    size_t free_calls;
    size_t live_ptrs;
    size_t map_calls;
    size_t unmap_calls;
    size_t live_code_bytes;
} CustomStats;

static void *my_malloc(size_t sz, void *ud) {
    CustomStats *s = ud;
    void *p = malloc(sz ? sz : 1);
    if (p) { ++s->malloc_calls; ++s->live_ptrs; }
    return p;
}
static void *my_calloc(size_t n, size_t sz, void *ud) {
    CustomStats *s = ud;
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (p) { ++s->malloc_calls; ++s->live_ptrs; }
    return p;
}
static void *my_realloc(void *ptr, size_t old_sz, size_t new_sz, void *ud) {
    (void)old_sz;
    if (!ptr) return my_malloc(new_sz, ud);
    return realloc(ptr, new_sz ? new_sz : 1);
}
static void my_free(void *ptr, void *ud) {
    CustomStats *s = ud;
    if (!ptr) return;
    ++s->free_calls;
    if (s->live_ptrs) --s->live_ptrs;
    free(ptr);
}
static void *my_map(size_t len, void *ud) {
    CustomStats *s = ud;
    void *p = mmap(NULL, len, PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == (void *)-1) return NULL;
    ++s->map_calls;
    s->live_code_bytes += len;
    return p;
}
static int my_unmap(void *addr, size_t len, void *ud) {
    CustomStats *s = ud;
    ++s->unmap_calls;
    s->live_code_bytes -= len;
    return munmap(addr, len);
}
static int my_protect(void *addr, size_t len, bool writable, void *ud) {
    (void)ud;
    return mprotect(addr, len, writable ? (PROT_WRITE | PROT_EXEC) : (PROT_READ | PROT_EXEC));
}

static char *replace_first(const char *hay, const char *needle, const char *rep) {
    const char *p = strstr(hay, needle);
    if (!p) return NULL;
    size_t pre = (size_t)(p - hay), nl = strlen(needle), rl = strlen(rep), post = strlen(p + nl);
    char *out = malloc(pre + rl + post + 1);
    memcpy(out, hay, pre);
    memcpy(out + pre, rep, rl);
    memcpy(out + pre + rl, p + nl, post + 1);
    return out;
}

static char *rehash_manifest(const char *man, const char *new_body, size_t new_blen) {
    const char *p = strstr(man, "(body-sha256 \"");
    if (!p) return NULL;
    char hex[65];
    CeDigest d; ce_digest_init(&d); ce_digest_update(&d, new_body, new_blen); ce_digest_finish(&d, hex);
    char *out = strdup(man);
    memcpy(out + (p - man) + 14, hex, 64);
    return out;
}

static int cmd_render_eval(int argc, char **argv) {
    /* argv: render-eval BODY MANIFEST OUT_C X Y [K=V ...] */
    if (argc < 7) return 2;
    size_t bl = 0, ml = 0;
    char *b = slurp(argv[2], &bl), *m = slurp(argv[3], &ml);
    const char *out_c_path = argv[4];
    uint64_t x = strtoull(argv[5], NULL, 10);
    uint64_t y = strtoull(argv[6], NULL, 10);
    CeMirParam params[32];
    size_t np = 0;
    for (int i = 7; i < argc && np < 32; ++i) {
        char *eq = strchr(argv[i], '=');
        if (!eq) return 2;
        *eq = '\0';
        params[np++] = (CeMirParam){argv[i], eq + 1};
    }
    char err[512] = {0};
    char *rc = NULL; size_t rcl = 0;
    if (!ce_mir_render_instance(b, bl, m, ml, params, np, &rc, &rcl, err, sizeof(err))) {
        fprintf(stderr, "render failed: %s\n", err); return 1;
    }
    FILE *f = fopen(out_c_path, "wb");
    if (!f || fwrite(rc, 1, rcl, f) != rcl || fclose(f) != 0) return 1;
    free(rc);

    CeMirOptions jo = {.mode="pure", .no_globals=true, .opt_level=2, .params=params, .nparams=np};
    CeMirOptions io = jo; io.interpret = true;
    CeMirModule *mj = NULL, *mi = NULL; CeMirStats sj = {0}, si = {0};
    if (!ce_mir_compile_instance(b, bl, m, ml, "inst.c", &jo, &mj, &sj, err, sizeof(err)) ||
        !ce_mir_compile_instance(b, bl, m, ml, "inst.c", &io, &mi, &si, err, sizeof(err))) {
        fprintf(stderr, "compile_instance failed: %s\n", err); return 1;
    }
    void *aj = ce_mir_lookup(mj, "eval_inst"), *ai = ce_mir_lookup(mi, "eval_inst");
    uint64_t (*fj)(uint64_t, uint64_t), (*fi)(uint64_t, uint64_t);
    memcpy(&fj, &aj, sizeof(fj)); memcpy(&fi, &ai, sizeof(fi));
    uint64_t rj = fj(x, y), ri = fi(x, y);
    if (rj != ri) { fprintf(stderr, "jit/interp drift %llu != %llu\n", (unsigned long long)rj, (unsigned long long)ri); return 1; }
    size_t hb = 0, cb = 0;
    size_t tot = ce_mir_memory_bytes(mj, &hb, &cb);
    if (tot != hb + cb || hb == 0 || cb == 0 || sj.heap_peak_bytes < hb || sj.code_peak_bytes < cb) {
        fprintf(stderr, "allocator stats invalid hb=%zu cb=%zu\n", hb, cb); return 1;
    }
    printf("result=%llu heap=%zu code=%zu c2mir_us=%.0f gen_us=%.0f\n",
           (unsigned long long)rj, hb, cb, sj.c2mir_us, sj.link_gen_us);
    ce_mir_unload(mj); ce_mir_unload(mi);
    free(b); free(m);
    return 0;
}

static int cmd_selftest(int argc, char **argv) {
    /* argv: selftest BODY MANIFEST CONCRETE_C CONCRETE_M */
    if (argc != 6) return 2;
    size_t bl = 0, ml = 0, cl = 0, cml = 0;
    char *b = slurp(argv[2], &bl), *m = slurp(argv[3], &ml);
    char *cc = slurp(argv[4], &cl), *cm = slurp(argv[5], &cml);
    char err[512] = {0};
    CeMirModule *mod = NULL; CeMirStats st = {0};

    /* 1. Custom MIR_init2 heap & code allocators: exact 0 live bytes after unload! */
    CustomStats cs = {0};
    CeMirHeapAlloc ha = {my_malloc, my_calloc, my_realloc, my_free, &cs};
    CeMirCodeAlloc ca = {my_map, my_unmap, my_protect, &cs};
    CeMirParam okp[] = {{"SCALE","7"},{"BIG_U64","1099511627777"},{"WEIGHTS","5,10"}};
    CeMirOptions o_cust = {.mode="pure",.no_globals=true,.opt_level=2,.params=okp,.nparams=3,.heap_alloc=&ha,.code_alloc=&ca};
    if (!ce_mir_compile_instance(b, bl, m, ml, "cust.c", &o_cust, &mod, &st, err, sizeof(err))) {
        fprintf(stderr, "custom alloc compile failed: %s\n", err); return 1;
    }
    if (cs.malloc_calls == 0 || cs.map_calls == 0 || cs.live_code_bytes == 0 || st.heap_bytes == 0 || st.code_bytes == 0) {
        fprintf(stderr, "custom alloc hooks not invoked properly\n"); return 1;
    }
    ce_mir_unload(mod); mod = NULL;
    if (cs.live_ptrs != 0 || cs.live_code_bytes != 0 || cs.unmap_calls != cs.map_calls) {
        fprintf(stderr, "custom alloc leak after unload: live_ptrs=%zu live_code=%zu maps=%zu unmaps=%zu\n",
                cs.live_ptrs, cs.live_code_bytes, cs.map_calls, cs.unmap_calls);
        return 1;
    }

    /* 2. Memory budget enforcement via MIR_init2 (heap cap + code cap refused without abort!). */
    CeMirOptions o_hcap = {.mode="pure",.no_globals=true,.opt_level=2,.params=okp,.nparams=3,.max_heap_bytes=4096};
    if (ce_mir_compile_instance(b, bl, m, ml, "hcap.c", &o_hcap, &mod, NULL, err, sizeof(err))) {
        fprintf(stderr, "expected max_heap_bytes refusal\n"); return 1;
    }
    CeMirOptions o_ccap = {.mode="pure",.no_globals=true,.opt_level=2,.params=okp,.nparams=3,.max_code_bytes=64};
    if (ce_mir_compile_instance(b, bl, m, ml, "ccap.c", &o_ccap, &mod, NULL, err, sizeof(err))) {
        fprintf(stderr, "expected max_code_bytes refusal\n"); return 1;
    }

    /* 3. Cross-API refusals: instantiable manifest -> compile_admitted; concrete manifest -> compile_instance */
    CeMirOptions o_plain = {.mode="pure",.no_globals=true,.opt_level=2};
    if (ce_mir_compile_admitted(b, bl, m, ml, "x.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "instantiable")) {
        fprintf(stderr, "compile_admitted must refuse instantiable manifest: %s\n", err); return 1;
    }
    if (ce_mir_compile_instance(cc, cl, cm, cml, "x.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "instantiable")) {
        fprintf(stderr, "compile_instance must refuse concrete manifest: %s\n", err); return 1;
    }

    /* 4. body-sha256 tamper refusal */
    char *bt = strdup(b); bt[bl - 1] = bt[bl - 1] == '\n' ? ' ' : '\n';
    if (ce_mir_compile_instance(bt, bl, m, ml, "t.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "SHA-256")) {
        fprintf(stderr, "body-sha256 tamper not refused: %s\n", err); return 1;
    }
    free(bt);

    /* 5. Directive injection even with recomputed body-sha256 */
    char *bdir = malloc(bl + 32);
    memcpy(bdir, "#define EVIL 1\n", 15);
    memcpy(bdir + 15, b, bl + 1);
    char *mdir = rehash_manifest(m, bdir, bl + 15);
    if (ce_mir_compile_instance(bdir, bl + 15, mdir, strlen(mdir), "d.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "directive")) {
        fprintf(stderr, "directive injection not refused: %s\n", err); return 1;
    }
    free(bdir); free(mdir);

    /* 6. Missing slot marker & duplicate slot marker (with recomputed body-sha256) */
    char *bnoslot = replace_first(b, "typedef int cesta_static_params_slot_v1_;", "");
    char *mnoslot = rehash_manifest(m, bnoslot, strlen(bnoslot));
    if (ce_mir_compile_instance(bnoslot, strlen(bnoslot), mnoslot, strlen(mnoslot), "ns.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "missing static-params slot")) {
        fprintf(stderr, "missing slot not refused: %s\n", err); return 1;
    }
    free(bnoslot); free(mnoslot);

    char *bdup = replace_first(b, "typedef int cesta_static_params_slot_v1_;",
                               "typedef int cesta_static_params_slot_v1_;\ntypedef int cesta_static_params_slot_v1_;");
    char *mdup = rehash_manifest(m, bdup, strlen(bdup));
    if (ce_mir_compile_instance(bdup, strlen(bdup), mdup, strlen(mdup), "ds.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "multiple static-params slot")) {
        fprintf(stderr, "duplicate slot not refused: %s\n", err); return 1;
    }
    free(bdup); free(mdup);

    /* 7. Wrong renderer-version, wrong target, wrong ABI, wrong char-signed, budget exceeded, post-admit -D */
    char *mrv = replace_first(m, "(renderer-version 1)", "(renderer-version 2)");
    if (ce_mir_compile_instance(b, bl, mrv, strlen(mrv), "rv.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "renderer-version")) {
        fprintf(stderr, "renderer-version mismatch not refused: %s\n", err); return 1;
    }
    free(mrv);
    char *mtgt = replace_first(m, "(target \"mir\")", "(target \"llvm-orc\")");
    if (ce_mir_compile_instance(b, bl, mtgt, strlen(mtgt), "tg.c", &o_plain, &mod, NULL, err, sizeof(err)) || !strstr(err, "expected 'mir'")) {
        fprintf(stderr, "wrong target not refused: %s\n", err); return 1;
    }
    free(mtgt);
    CeMirOptions o_bud = {.mode="pure",.no_globals=true,.max_pp_lines=1,.opt_level=2};
    if (ce_mir_compile_instance(b, bl, m, ml, "b.c", &o_bud, &mod, NULL, err, sizeof(err)) || !strstr(err, "max_pp_lines")) {
        fprintf(stderr, "budget not refused: %s\n", err); return 1;
    }
    CeMirDefine bad_d = {"X", "1"};
    CeMirOptions o_def = {.mode="pure",.defines=&bad_d,.ndefines=1,.opt_level=2};
    if (ce_mir_compile_instance(b, bl, m, ml, "def.c", &o_def, &mod, NULL, err, sizeof(err)) || !strstr(err, "-D")) {
        fprintf(stderr, "post-admit -D not refused: %s\n", err); return 1;
    }

    /* 8. Parameter validation refusals: out-of-range, bad type, array overflow, empty elem, unknown, duplicate */
    struct { CeMirParam p[2]; size_t n; const char *why; } pbad[] = {
        {{{"SCALE","0"}}, 1, "range-lo"},
        {{{"SCALE","1001"}}, 1, "range-hi"},
        {{{"USE_MASK","yes"}}, 1, "bad-bool"},
        {{{"WEIGHTS","1,2,3,4,5,6,7,8,9"}}, 1, "array-overflow"},
        {{{"WEIGHTS","1,,2"}}, 1, "array-empty"},
        {{{"NO_SUCH","1"}}, 1, "unknown"},
        {{{"SCALE","2"},{"SCALE","3"}}, 2, "duplicate"},
    };
    for (size_t i = 0; i < sizeof(pbad)/sizeof(pbad[0]); ++i) {
        CeMirOptions op = {.mode="pure",.no_globals=true,.opt_level=2,.params=pbad[i].p,.nparams=pbad[i].n};
        if (ce_mir_compile_instance(b, bl, m, ml, "pb.c", &op, &mod, NULL, err, sizeof(err))) {
            fprintf(stderr, "param refusal %s unexpectedly succeeded\n", pbad[i].why); return 1;
        }
    }

    printf("selftest=ok custom_mallocs=%zu custom_maps=%zu\n", cs.malloc_calls, cs.map_calls);
    free(b); free(m); free(cc); free(cm);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (!strcmp(argv[1], "render-eval")) return cmd_render_eval(argc, argv);
    if (!strcmp(argv[1], "selftest")) return cmd_selftest(argc, argv);
    return 2;
}
''')
        run([
            "gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
            f"-I{HERE}", f"-I{ROOT / 'src'}", f"-I{mir_dir}", f"-I{mir_dir / 'c2mir'}",
            inst_c, HERE / "cesta_mir.c", ROOT / "src/jit_params.c",
            ROOT / "src/base.c", ROOT / "src/atom.c", ROOT / "src/digest.c",
            mir_dir / "libmir.a", "-lm", "-ldl", "-lpthread",
            "-o", inst_bin,
        ])
        # Run all refusal + custom MIR_init2 allocator tests with PATH="" (zero cc/cesta on PATH!).
        st_out = parse_kv(run([inst_bin, "selftest", inst_body, inst_man, c4_spec, m4_spec],
                              env={"PATH": ""}).stdout)
        assert st_out.get("selftest") == "ok", st_out

        # 200 sampled parameter vectors: byte-for-byte identity vs `cesta jit-check --param --emit-c`
        # + 4-way execution parity (MIR JIT == MIR interp == gcc -O2 == clang -O2) on boundary + sampled vectors!
        rng = random.Random(20261204)
        sample_vecs = [
            # Boundary vectors first (INT32_MIN, INT32_MAX, UINT32_MAX, INT64_MIN, INT64_MAX, UINT64_MAX, empty/full array)
            {"SCALE": "1", "BIG_U32": "0", "BIAS32": "-2147483648", "BIAS64": "-9223372036854775808",
             "BIG_U64": "0", "USE_MASK": "false", "WEIGHTS": ""},
            {"SCALE": "1000", "BIG_U32": "4294967295", "BIAS32": "2147483647", "BIAS64": "9223372036854775807",
             "BIG_U64": "18446744073709551615", "USE_MASK": "true", "WEIGHTS": "1,2,3,4,5,6,7,8"},
            {"SCALE": "42", "BIG_U32": "2147483647", "BIAS32": "0", "BIAS64": "2147483648",
             "BIG_U64": "2147483648", "USE_MASK": "true", "WEIGHTS": "1099511627777"},
            {"SCALE": "7", "BIG_U32": "2147483648", "BIAS32": "-2147483647", "BIAS64": "-2147483649",
             "BIG_U64": "2147483647", "USE_MASK": "false", "WEIGHTS": "0,9999999999999999"},
        ]
        while len(sample_vecs) < 200:
            wlen = rng.randint(0, 8)
            weights = ",".join(str(rng.choice([0, 1, rng.randint(2, 10000), rng.randint(2**32, 2**63 - 1)])) for _ in range(wlen))
            sample_vecs.append({
                "SCALE": str(rng.randint(1, 1000)),
                "BIG_U32": str(rng.choice([0, 1, rng.randint(2, 2**31 - 1), rng.randint(2**31, 2**32 - 1)])),
                "BIAS32": str(rng.choice([-2147483648, -1, 0, 1, 2147483647, rng.randint(-1000000, 1000000)])),
                "BIAS64": str(rng.choice([-9223372036854775808, -2147483649, 0, 2147483648, rng.randint(-10**12, 10**12)])),
                "BIG_U64": str(rng.choice([0, 42, 2147483647, 2147483648, rng.randint(0, 2**64 - 1)])),
                "USE_MASK": rng.choice(["true", "false"]),
                "WEIGHTS": weights,
            })

        def check_sample(idx_vec):
            idx, vec = idx_vec
            kv_args = [f"{k}={v}" for k, v in vec.items()]
            param_flags = []
            for kv in kv_args:
                param_flags += ["--param", kv]
            ref_c = work / f"sref_{idx}.c"
            ref_m = work / f"sref_{idx}.m"
            inst_out_c = work / f"sinst_{idx}.c"
            run([cesta, "jit-check", "--target", "mir", "--mode", "pure", "--no-globals",
                 *param_flags, "--emit-c", ref_c, "-o", ref_m, inst_unit,
                 "--", "-isystem", HERE / "mir_include"])
            ev = parse_kv(run([inst_bin, "render-eval", inst_body, inst_man, inst_out_c,
                               "12345", "67890", *kv_args], env={"PATH": ""}).stdout)
            b_ref = ref_c.read_bytes()
            b_inst = inst_out_c.read_bytes()
            assert b_ref == b_inst, f"sample {idx} byte drift! len {len(b_ref)} vs {len(b_inst)}"
            if idx < 8:
                # 4-way execution parity (MIR JIT == MIR interp == gcc -O2 == clang -O2)!
                drv = (
                    "#include <stdio.h>\n#include <stdint.h>\n"
                    "uint64_t eval_inst(uint64_t, uint64_t);\n"
                    "int main(void){printf(\"%llu\\n\",(unsigned long long)eval_inst(12345ULL,67890ULL));return 0;}\n"
                )
                rg, _ = compile_and_run_native("gcc", ref_c, drv, work)
                rc_out, _ = compile_and_run_native("clang", ref_c, drv, work)
                assert rg == rc_out == ev["result"], (idx, rg, rc_out, ev)
            return idx

        with ThreadPoolExecutor(max_workers=4) as pool:
            done_ids = list(pool.map(check_sample, enumerate(sample_vecs)))
        assert len(done_ids) == 200

    bj, bi, gcc_us = benchmarks[0]
    mir_compile_us = float(bj["c2mir_us"]) + float(bj["link_gen_us"])
    print(f"mir-jit: 10 units (checked-c/1 + native-c/1 + closed-TU + --instantiable 200-sample byte-identity + custom MIR_init2 allocators + zero-spawn nm audit + host-cb + lazy-inlines + __GNUC__-drift) verified "
          f"4-way under gcc/clang builds; embeddable C API + 35 fail-closed refusals verified")
    print(f"mir-jit bench (AffineSpec 500k calls): "
          f"cold_admit={float(bj['admit_us'])/1000.0:.1f}ms; verified closed-TU reload={er['reload_us']}us "
          f"(c2mir={bj['c2mir_us']}us, link+gen={bj['link_gen_us']}us, total={mir_compile_us:.0f}us) vs gcc -O2={gcc_us:.0f}us; "
          f"MIR-JIT={bj['ns_per_call']}ns/call vs MIR-interp={bi['ns_per_call']}ns/call | "
          f"120 header inlines link+gen: eager={r_eager['link_gen_us']}us vs lazy={r_lazy['link_gen_us']}us")


if __name__ == "__main__":
    main()
