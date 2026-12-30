"""Verify Cesta's backend-independent strict-C11 JIT-scope admission (cesta jit-check)."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "build/cesta"


def doc(source, contracts=None):
    own = f"(ownership (check-all) {contracts}) " if contracts is not None else ""
    return f'(cesta native-c/1 compact-c/2 (unit {own}(native {json.dumps(source)})))\n'


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def run(args):
    return subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta", type=Path, default=BINARY)
    args = parser.parse_args()
    cesta = args.cesta

    with tempfile.TemporaryDirectory(prefix="jit-check-", dir=ROOT / "build") as tmp:
        d = Path(tmp)

        # 1. checked-c/1 pure module
        out_c = d / "prefix.c"
        out_m = d / "prefix.manifest"
        out_p = d / "prefix.plan"
        r = run([cesta, "jit-check", "--mode", "pure",
                 "--emit-c", out_c, "--plan", out_p, "-o", out_m,
                 ROOT / "adapters/tisa/examples/PrefixLength.cesta"])
        assert r.returncode == 0, r.stderr
        manifest = out_m.read_text()
        assert '(profile "checked-c/1")' in manifest, manifest
        assert '(export prefix_length_count (effect pure) (specializable 1)' in manifest, manifest
        assert f'(c-sha256 "{sha256_bytes(out_c.read_bytes())}")' in manifest, manifest
        assert out_p.read_bytes().startswith(b"(CheckedPermissions")

        # 2. checked-c/1 borrow-write module: rejected in pure mode, accepted in borrow-write
        r_bad = run([cesta, "jit-check", "--mode", "pure",
                     ROOT / "checked/examples/CopySpan.cesta"])
        assert r_bad.returncode != 0 and "exceeds mode 'pure'" in r_bad.stderr, r_bad.stderr
        out_c2 = d / "copy.c"
        out_m2 = d / "copy.manifest"
        r = run([cesta, "jit-check", "--mode", "borrow-write",
                 "--emit-c", out_c2, "-o", out_m2,
                 ROOT / "checked/examples/CopySpan.cesta"])
        assert r.returncode == 0, r.stderr
        m2 = out_m2.read_text()
        assert '(effect borrow-write) (specializable 0)' in m2, m2
        assert '(import copy_span_failure (kind trap)' in m2, m2
        assert f'(c-sha256 "{sha256_bytes(out_c2.read_bytes())}")' in m2, m2

        # 3. native-c/1 pure module (Frame.cesta)
        out_c3 = d / "frame.c"
        out_m3 = d / "frame.manifest"
        r = run([cesta, "jit-check", "--mode", "pure", "--cc", "gcc",
                 "--emit-c", out_c3, "-o", out_m3,
                 ROOT / "ownership/examples/Frame.cesta"])
        assert r.returncode == 0, r.stderr
        m3 = out_m3.read_text()
        assert '(profile "native-c/1")' in m3 and '(globals 0)' in m3, m3
        assert f'(c-sha256 "{sha256_bytes(out_c3.read_bytes())}")' in m3, m3
        for cc in ("gcc", "clang"):
            chk = run([cc, "-std=c11", "-fsyntax-only", out_c3])
            assert chk.returncode == 0, (cc, chk.stderr)

        # 4. native-c/1 borrow-write mutator: rejected in pure, accepted in borrow-write
        mut = d / "mut.cesta"
        mut.write_text(doc("typedef struct { int x, y; } P; void bump(P *p, int k) { p->x += k; p->y -= k; }", ""))
        r_bad = run([cesta, "jit-check", "--mode", "pure", mut])
        assert r_bad.returncode != 0 and "exceeds mode 'pure'" in r_bad.stderr, r_bad.stderr
        r = run([cesta, "jit-check", "--mode", "borrow-write", mut])
        assert r.returncode == 0 and "(export bump (effect borrow-write) (specializable 0)" in r.stdout, (r.stdout, r.stderr)

        # 5. native-c/1 owned global: refused in borrow-write & --no-globals, accepted in --mode host
        glob = d / "glob.cesta"
        glob.write_text(doc("static int counter; int next(void) { return ++counter; }", "(global counter next)"))
        for flags, needle in (
            (["--mode", "borrow-write"], "refuses mutable file-scope globals"),
            (["--mode", "host", "--no-globals"], "refuses mutable file-scope globals"),
        ):
            rb = run([cesta, "jit-check", *flags, glob])
            assert rb.returncode != 0 and needle in rb.stderr, (flags, rb.stderr)
        r = run([cesta, "jit-check", "--mode", "host", glob])
        assert r.returncode == 0 and "(globals 1)" in r.stdout and "(effect host-effect)" in r.stdout, r.stdout

        # 6. native-c/1 foreign call via internal static helper: transitive host-effect + allowlist
        ext = d / "ext.cesta"
        ext.write_text(doc(
            "extern int host_tick(int x); static int step(int x) { return host_tick(x + 1); } int run(int n) { return step(n); }",
            '(foreign host_tick (obligation "Pure host counter step."))'))
        r_bad = run([cesta, "jit-check", "--mode", "borrow-write", ext])
        assert r_bad.returncode != 0 and "exceeds mode 'borrow-write'" in r_bad.stderr, r_bad.stderr
        r_bad2 = run([cesta, "jit-check", "--mode", "host", "--allow-foreign", "other_fn", ext])
        assert r_bad2.returncode != 0 and "not in --allow-foreign" in r_bad2.stderr, r_bad2.stderr
        r_bad3 = run([cesta, "jit-check", "--mode", "host", "--allow-foreign", "none", ext])
        assert r_bad3.returncode != 0 and "not in --allow-foreign" in r_bad3.stderr, r_bad3.stderr
        r = run([cesta, "jit-check", "--mode", "host", "--allow-foreign", "host_tick", ext])
        assert r.returncode == 0 and "(import host_tick (kind foreign)" in r.stdout, r.stdout

        # 7. Adversarial fail-closed refusals
        refusals = [
            ("unannotated_raw_c", doc("int f(int x) { return x + 1; }", None), ["--mode", "host"],
             "requires a checked-c/1 module or a native-c/1 unit with (ownership"),
            ("unchecked_body", doc("int f(int x) { return x + 1; }", '(unchecked f (obligation "trusted"))'),
             ["--mode", "host"], "unchecked function definitions"),
            ("variadic_export", doc("int f(int n, ...) { return n; }", "(function f (variadic-read))"),
             ["--mode", "host"], "variadic exported function"),
            ("inline_asm", doc('int f(int x) { __asm__ volatile(""); return x; }', ""),
             ["--mode", "host"], "ownership"),
            ("gnu_stmt_expr", doc("int f(int x) { return ({ int y = x + 1; y; }); }", ""),
             ["--mode", "host"], "ownership"),
            ("escaping_local", doc("const int *f(const int *unused) { int x = 1; return &x; }",
                                   "(function f (returns-borrow 0))"),
             ["--mode", "host"], "ownership"),
            ("overlapping_mutable", doc("int f(void) { int x = 1; int *a = &x; int *b = &x; return *a + *b; }", ""),
             ["--mode", "host"], "ownership"),
            ("dual_pointee_hijack",
             doc("#include <stdlib.h>\ntypedef struct { int *data; } I; typedef struct { I *l, *r; } P; "
                 "void bad(P *p) { free(p->l->data); p->l->data = malloc(sizeof(int)); }",
                 '(allocator heap malloc free (obligation "m/f")) '
                 '(record I (field data (owns heap nullable))) '
                 '(record P (field l (borrow write) (pointee)) (field r (borrow write) (pointee))) '
                 '(function bad (updates-field 0 (r data)))'),
             ["--mode", "host"], "ownership"),
            ("block_static_mutable",
             doc("int sneaky(void) { static int c = 0; return ++c; }\n", ""),
             ["--mode", "pure"], "mutable static storage"),
        ]
        for name, text, flags, needle in refusals:
            p = d / f"{name}.cesta"
            p.write_text(text)
            rb = run([cesta, "jit-check", *flags, p])
            assert rb.returncode != 0 and needle in rb.stderr, (name, rb.returncode, rb.stderr)

        # 8. Backend portability targets (--target mir vs --target llvm-orc) & slim header budgets
        hdr_atomic = d / "atomic_hdr.h"
        hdr_atomic.write_text("#include <stdatomic.h>\ntypedef struct { _Atomic int gen; } Tag;\n")
        u_atomic = d / "u_atomic.cesta"
        u_atomic.write_text(doc('#include "atomic_hdr.h"\nint pure_add(int a, int b) { return a + b; }\n', ""))
        rb_at = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", u_atomic, "--", f"-I{d}"])
        assert rb_at.returncode != 0 and "refuses C11 atomics" in rb_at.stderr, rb_at.stderr
        ro_at = run([cesta, "jit-check", "--mode", "pure", "--target", "llvm-orc", u_atomic, "--", f"-I{d}"])
        assert ro_at.returncode == 0 and '(target "llvm-orc")' in ro_at.stdout, (ro_at.stdout, ro_at.stderr)

        hdr_tls = d / "tls_hdr.h"
        hdr_tls.write_text("extern _Thread_local int tls_state;\n")
        u_tls = d / "u_tls.cesta"
        u_tls.write_text(doc('#include "tls_hdr.h"\nint pure_add(int a, int b) { return a + b; }\n', ""))
        rb_tls = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", u_tls, "--", f"-I{d}"])
        assert rb_tls.returncode != 0 and "refuses _Thread_local" in rb_tls.stderr, rb_tls.stderr
        ro_tls = run([cesta, "jit-check", "--mode", "pure", "--target", "llvm-orc", u_tls, "--", f"-I{d}"])
        assert ro_tls.returncode == 0, ro_tls.stderr

        u_bi = d / "u_builtin.cesta"
        u_bi.write_text(doc("int safe_add(int a, int b) { int r = 0; return __builtin_add_overflow(a, b, &r) ? 0 : r; }\n", ""))
        rb_bi = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", u_bi])
        assert rb_bi.returncode != 0 and "refuses compiler builtin '__builtin_add_overflow'" in rb_bi.stderr, rb_bi.stderr
        ro_bi = run([cesta, "jit-check", "--mode", "pure", "--target", "llvm-orc", u_bi])
        assert ro_bi.returncode == 0, ro_bi.stderr

        hdr_bloat = d / "bloat_hdr.h"
        hdr_bloat.write_text("".join(f"static inline int helper_{i}(int x) {{ return x + {i}; }}\n" for i in range(40)))
        u_bloat = d / "u_bloat.cesta"
        u_bloat.write_text(doc('#include "bloat_hdr.h"\nint pure_id(int x) { return x; }\n', ""))
        rb_lines = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", "--max-pp-lines", "20", u_bloat, "--", f"-I{d}"])
        assert rb_lines.returncode != 0 and "header budget exceeded" in rb_lines.stderr, rb_lines.stderr
        rb_inl = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", "--max-header-inlines", "10", u_bloat, "--", f"-I{d}"])
        assert rb_inl.returncode != 0 and "header inline budget exceeded" in rb_inl.stderr, rb_inl.stderr
        ro_ok = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", "--max-pp-lines", "200", "--max-header-inlines", "50", u_bloat, "--", f"-I{d}"])
        assert ro_ok.returncode == 0 and "(header-inlines 40)" in ro_ok.stdout, (ro_ok.stdout, ro_ok.stderr)

        # 11. Typed (static-params ...) specialization: scalars, range checks, defaults, fixed arrays,
        #     closed-TU SHA-256 identity, GCC/Clang execution, and fail-closed refusals.
        sp_src = (ROOT / "tests/fixtures/specialization.c.inc").read_text()
        u_sp = d / "u_static_params.cesta"
        u_sp.write_text(
            "(cesta native-c/1 compact-c/2 (unit\n"
            "  (static-params\n"
            "    (param TARGET_ARITY size_t (range 1 8))\n"
            "    (param DIALECT int32_t (range 0 2) (default 0))\n"
            "    (param BIAS int32_t (range -10 10) (default -3))\n"
            "    (param REQUIRE_GROUND bool (default true))\n"
            "    (param PAT_IDS (array uint64_t 8) (default (10 20 30))))\n"
            "  (ownership (check-all) (function match_specialized (buffer 0)))\n"
            f"  (native {json.dumps(sp_src)})))\n"
        )
        sp_c1 = d / "sp1.c"
        sp_m1 = d / "sp1.manifest"
        r_sp1 = run([cesta, "jit-check", "--mode", "pure", "--target", "mir",
                     "--param", "TARGET_ARITY=3", "--param", "DIALECT=1",
                     "--param", "PAT_IDS=11,22,33",
                     "--emit-c", sp_c1, "-o", sp_m1, u_sp])
        assert r_sp1.returncode == 0, r_sp1.stderr
        m1_txt = sp_m1.read_text()
        assert "(static-params" in m1_txt and "(param TARGET_ARITY size_t 3)" in m1_txt, m1_txt
        assert "(param BIAS int32_t -3)" in m1_txt and "(param REQUIRE_GROUND bool true)" in m1_txt, m1_txt
        assert "(param PAT_IDS (array uint64_t 8) (11 22 33))" in m1_txt, m1_txt
        assert "(globals 0)" in m1_txt, m1_txt
        c1_txt = sp_c1.read_text()
        assert "#define" not in c1_txt and "UINT64_C(33)" not in c1_txt, "closed TU must be fully preprocessed"
        # Different --param values keep identical source-sha256 but produce distinct c-sha256!
        sp_c2 = d / "sp2.c"
        sp_m2 = d / "sp2.manifest"
        r_sp2 = run([cesta, "jit-check", "--mode", "pure", "--target", "mir",
                     "--param", "TARGET_ARITY=2", "--param", "DIALECT=0",
                     "--param", "PAT_IDS=",
                     "--emit-c", sp_c2, "-o", sp_m2, u_sp])
        assert r_sp2.returncode == 0, r_sp2.stderr
        m2_txt = sp_m2.read_text()
        src_sha1 = re.search(r'\(source-sha256 "([0-9a-f]{64})"\)', m1_txt)[1]
        src_sha2 = re.search(r'\(source-sha256 "([0-9a-f]{64})"\)', m2_txt)[1]
        c_sha1 = re.search(r'\(c-sha256 "([0-9a-f]{64})"\)', m1_txt)[1]
        c_sha2 = re.search(r'\(c-sha256 "([0-9a-f]{64})"\)', m2_txt)[1]
        assert src_sha1 == src_sha2 == hashlib.sha256(u_sp.read_bytes()).hexdigest()
        assert c_sha1 != c_sha2
        # Compile & execute sp1.c under GCC & Clang!
        sp_drv = d / "sp_drv.c"
        sp_drv.write_text((ROOT / "tests/fixtures/specialization_main.c").read_text())
        for cc in ("gcc", "clang"):
            exe = d / f"sp_exe_{cc}"
            r_cc = run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", sp_c1, sp_drv, "-o", exe])
            assert r_cc.returncode == 0, r_cc.stderr
            assert run([exe]).returncode == 0

        # Fail-closed static-params refusals.
        sp_refusals = [
            ("missing-required", [u_sp]),
            ("unknown-param", ["--param", "TARGET_ARITY=3", "--param", "NOPE=1", u_sp]),
            ("dup-param", ["--param", "TARGET_ARITY=3", "--param", "TARGET_ARITY=4", u_sp]),
            ("out-of-range-hi", ["--param", "TARGET_ARITY=9", u_sp]),
            ("out-of-range-lo", ["--param", "TARGET_ARITY=0", u_sp]),
            ("signed-out-of-range", ["--param", "TARGET_ARITY=3", "--param", "BIAS=-11", u_sp]),
            ("bad-bool", ["--param", "TARGET_ARITY=3", "--param", "REQUIRE_GROUND=maybe", u_sp]),
            ("array-overflow", ["--param", "TARGET_ARITY=3", "--param", "PAT_IDS=1,2,3,4,5,6,7,8,9", u_sp]),
            ("array-empty-elem", ["--param", "TARGET_ARITY=3", "--param", "PAT_IDS=1,,2", u_sp]),
            ("param-on-plain-unit", ["--param", "X=1", u_bloat]),
        ]
        for rname, rargs in sp_refusals:
            rr = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", *rargs])
            assert rr.returncode != 0, f"expected refusal for static-param case {rname}"

        # 12. Build-time --instantiable admission: whole-domain check, single slot marker,
        #     (instantiable 1) / (renderer-version 1) / (body-sha256 ...) / (static-params-schema ...),
        #     and fail-closed refusals for preprocessor/macro reads and ICE uses.
        inst_body = d / "u_sp.body.c"
        inst_man = d / "u_sp.inst.manifest"
        r_inst = run([cesta, "jit-check", "--instantiable", "--mode", "pure", "--target", "mir",
                      "--emit-c", inst_body, "-o", inst_man, u_sp])
        assert r_inst.returncode == 0, r_inst.stderr
        ib_txt = inst_body.read_text()
        im_txt = inst_man.read_text()
        assert "(closed-tu 1)" in im_txt and "(instantiable 1)" in im_txt and "(renderer-version 1)" in im_txt, im_txt
        assert f'(body-sha256 "{sha256_bytes(inst_body.read_bytes())}")' in im_txt, im_txt
        assert "(static-params-schema" in im_txt and "(range 1 8)" in im_txt and "(range -10 10)" in im_txt, im_txt
        assert "(default (10 20 30))" in im_txt and "(globals 0)" in im_txt, im_txt
        assert ib_txt.count("typedef int cesta_static_params_slot_v1_;") == 1, ib_txt
        assert "cesta_static_params_slot_v1_begin_" not in ib_txt and "cesta_static_params_slot_v1_end_" not in ib_txt
        assert not any(ln.lstrip().startswith("#") for ln in ib_txt.splitlines()), "instantiable body must be directive-free"

        def sp_unit_file(fname, body_c):
            p = d / f"{fname}.cesta"
            p.write_text(
                "(cesta native-c/1 compact-c/2 (unit\n"
                "  (static-params\n"
                "    (param TARGET_ARITY size_t (range 1 8))\n"
                "    (param DIALECT int32_t (range 0 2) (default 0))\n"
                "    (param REQUIRE_GROUND bool (default true))\n"
                "    (param PAT_IDS (array uint64_t 8) (default (10 20))))\n"
                "  (ownership (check-all))\n"
                f"  (native {json.dumps(body_c)})))\n"
            )
            return p

        inst_refusals = [
            ("inst-with-param", ["--instantiable", "--param", "TARGET_ARITY=3", u_sp], "cannot be combined"),
            ("inst-checked-c", ["--instantiable", ROOT / "adapters/tisa/examples/PrefixLength.cesta"], "native-c/1 units"),
            ("inst-no-params", ["--instantiable", u_bloat], "requires a native-c/1 unit with (static-params"),
            ("pp-if", ["--instantiable", sp_unit_file("pp_if",
                "#if TARGET_ARITY == 3\nint f(int x) { return x; }\n#else\nint f(int x) { return x + 1; }\n#endif\n")],
             "preprocessor"),
            ("pp-ifdef", ["--instantiable", sp_unit_file("pp_ifdef",
                "#ifdef DIALECT\nint f(int x) { return x; }\n#else\nint f(int x) { return x + 1; }\n#endif\n")],
             "preprocessor"),
            ("pp-defined", ["--instantiable", sp_unit_file("pp_defd",
                "#if defined(REQUIRE_GROUND)\nint f(int x) { return x; }\n#else\nint f(int x) { return x + 1; }\n#endif\n")],
             "preprocessor"),
            ("pp-inactive-if0", ["--instantiable", sp_unit_file("pp_if0",
                "#if 0\n#ifdef DIALECT\nint g(void);\n#endif\n#endif\nint f(int x) { return x + DIALECT; }\n")],
             "preprocessor"),
            ("pp-array-len", ["--instantiable", sp_unit_file("pp_alen",
                "#if PAT_IDS_LEN > 0\nint f(int x) { return x; }\n#else\nint f(int x) { return 0; }\n#endif\n")],
             "preprocessor"),
            ("pp-token-paste", ["--instantiable", sp_unit_file("pp_paste",
                "#define CAT(a, b) a##b\n#if CAT(DIA, LECT)\nint f(int x) { return x; }\n#else\nint f(int x) { return x + 1; }\n#endif\n")],
             "preprocessor"),
            ("pp-redefine", ["--instantiable", sp_unit_file("pp_redef",
                "#define DIALECT 1\nint f(int x) { return x + DIALECT; }\n")],
             "preprocessor"),
            ("ice-enum-use", ["--instantiable", sp_unit_file("ice_enum",
                "enum { E = DIALECT };\nint f(int x) { return x + E; }\n")],
             "ownership"),
            ("reserved-slot-name", ["--instantiable", sp_unit_file("res_slot",
                "typedef int cesta_static_params_slot_v1_fake;\nint f(int x) { return x + DIALECT; }\n")],
             "reserved Cesta slot"),
        ]
        for rname, rargs, needle in inst_refusals:
            rr = run([cesta, "jit-check", "--mode", "pure", "--target", "mir", *rargs])
            assert rr.returncode != 0 and needle in rr.stderr, (rname, rr.returncode, rr.stderr)

    print(f"jit-check: 12 positive admission profiles and {len(refusals) + 5 + len(sp_refusals) + len(inst_refusals)} fail-closed refusals "
          f"(incl. --target mir/llvm-orc, slim-header budgets, typed static-params, and --instantiable) verified")


if __name__ == "__main__":
    main()
