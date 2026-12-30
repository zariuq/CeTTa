"""Exercise exact phase-4 macro-read auditing (`cesta pp --macro-reads` / `--forbid-macro-prefix`)."""

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(cmd):
    return subprocess.run(list(map(str, cmd)), cwd=ROOT, capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta", type=Path, default=ROOT / "build/cesta")
    args = parser.parse_args()
    cesta = args.cesta.resolve()

    with tempfile.TemporaryDirectory(prefix="pp-macro-reads-", dir=ROOT / "build") as tmp:
        d = Path(tmp)
        cfg = d / "config.h"
        cfg.write_text(
            "#ifndef CONFIG_H\n"
            "#define CONFIG_H\n"
            "#define CONFIG_USED_VAL 7\n"
            "#define CONFIG_UNUSED_FLAG 0\n"
            "#define CONFIG_EMPTY\n"
            "#define CONFIG_PASTED 42\n"
            "#define CONFIG_OPT_PYTHON 0\n"
            "#define CONFIG_OPT_EMPTY\n"
            "#define CONFIG_OPT_PASTED 99\n"
            "#endif\n"
        )

        # 1. Core positive & adversarial control matrix:
        #    - unset #ifdef / #ifndef / defined() / #if
        #    - empty macro expansion (0 output tokens!)
        #    - skipped nested #if 0 group (MUST NOT appear!)
        #    - identifier formed via ## token-paste rescan (MUST appear!)
        #    - defined-but-unread header macro (MUST NOT appear!)
        #    - short-circuited 0 && UNDEF (MUST NOT appear!)
        main_c = d / "audit_case.c"
        main_c.write_text(
            '#include "config.h"\n'
            '#define JOIN(a, b) a ## b\n'
            '#define EXPAND_JOIN(a, b) JOIN(a, b)\n'
            '#ifdef CONFIG_UNSET_IFDEF\n'
            'int never_a = 1;\n'
            '#endif\n'
            '#ifndef CONFIG_UNSET_IFNDEF\n'
            'int taken_b = CONFIG_USED_VAL;\n'
            '#endif\n'
            '#if defined(CONFIG_UNSET_DEFINED) || CONFIG_IF_UNDEF\n'
            'int never_c = 2;\n'
            '#elif 0 && CONFIG_SHORT_CIRCUIT\n'
            'int never_d = 3;\n'
            '#endif\n'
            '#if 0\n'
            '#  ifdef CONFIG_SKIPPED_INNER\n'
            'int never_e = CONFIG_SKIPPED_EXP;\n'
            '#  endif\n'
            '#  if CONFIG_SKIPPED_IF\n'
            '#  endif\n'
            '#endif\n'
            'CONFIG_EMPTY\n'
            'int pasted(void) { return EXPAND_JOIN(CONFIG_, PASTED); }\n'
        )

        for cc in ("gcc", "clang"):
            r = run([cesta, "pp", "--no-output", "--macro-reads", "-",
                     "--macro-prefix", "CONFIG_",
                     "--cc", cc, "-std=c11", f"-I{d}", main_c])
            assert r.returncode == 0, (cc, r.stdout, r.stderr)
            out = r.stdout
            # Must be present:
            assert "(macro CONFIG_EMPTY (kinds expanded) (defined 1)" in out, (cc, out)
            assert "(macro CONFIG_H (kinds tested) (defined 0)" in out, (cc, out)
            assert "(macro CONFIG_IF_UNDEF (kinds if-undef) (defined 0)" in out, (cc, out)
            assert "(macro CONFIG_PASTED (kinds expanded) (defined 1)" in out, (cc, out)
            assert "(macro CONFIG_UNSET_DEFINED (kinds tested) (defined 0)" in out, (cc, out)
            assert "(macro CONFIG_UNSET_IFDEF (kinds tested) (defined 0)" in out, (cc, out)
            assert "(macro CONFIG_UNSET_IFNDEF (kinds tested) (defined 0)" in out, (cc, out)
            assert "(macro CONFIG_USED_VAL (kinds expanded) (defined 1)" in out, (cc, out)
            # Must NOT be present:
            for absent in ("CONFIG_UNUSED_FLAG", "CONFIG_OPT_PYTHON", "CONFIG_OPT_EMPTY",
                           "CONFIG_OPT_PASTED", "CONFIG_SKIPPED_INNER", "CONFIG_SKIPPED_EXP",
                           "CONFIG_SKIPPED_IF", "CONFIG_SHORT_CIRCUIT"):
                assert absent not in out, (cc, absent, out)

            # 2. --forbid-macro-prefix PASSES when header defines CONFIG_OPT_* but TU never reads it!
            r_ok = run([cesta, "pp", "--no-output",
                        "--forbid-macro-prefix", "CONFIG_OPT_",
                        "--cc", cc, "-std=c11", f"-I{d}", main_c])
            assert r_ok.returncode == 0, (cc, r_ok.stderr)

        # 3. --forbid-macro-prefix FAIL-CLOSED controls (4 distinct leakage mechanisms!)
        leaks = [
            ("unset_ifdef", '#ifdef CONFIG_OPT_UNSET\nint x;\n#endif\nint ok(void){return 0;}\n',
             "CONFIG_OPT_UNSET", "tested"),
            ("if_defined_zero", '#include "config.h"\n#if CONFIG_OPT_PYTHON\nint x;\n#endif\nint ok(void){return 0;}\n',
             "CONFIG_OPT_PYTHON", "expanded"),
            ("empty_macro_expand", '#include "config.h"\nCONFIG_OPT_EMPTY\nint ok(void){return 0;}\n',
             "CONFIG_OPT_EMPTY", "expanded"),
            ("token_paste_rescan", '#include "config.h"\n#define J(a,b) a##b\n#define EJ(a,b) J(a,b)\nint ok(void){return EJ(CONFIG_OPT_, PASTED);}\n',
             "CONFIG_OPT_PASTED", "expanded"),
            ("if_undef", '#if CONFIG_OPT_UNDEF_VAL\nint x;\n#endif\nint ok(void){return 0;}\n',
             "CONFIG_OPT_UNDEF_VAL", "if-undef"),
        ]
        for name, code, sym, kind_word in leaks:
            p = d / f"leak_{name}.c"
            p.write_text(code)
            for cc in ("gcc", "clang"):
                rb = run([cesta, "pp", "--no-output",
                          "--forbid-macro-prefix", "CONFIG_OPT_",
                          "--cc", cc, "-std=c11", f"-I{d}", p])
                assert rb.returncode != 0, (name, cc, rb.stdout, rb.stderr)
                assert sym in rb.stderr and kind_word in rb.stderr and "forbidden macro read" in rb.stderr, (name, cc, rb.stderr)

        # 4. --macro-reads to a file + regular preprocessed output together
        pp_out = d / "out.i"
        mr_out = d / "reads.sexp"
        r_both = run([cesta, "pp", "-P", "-o", pp_out, "--macro-reads", mr_out,
                      "--macro-prefix", "CONFIG_USED_",
                      "--cc", "gcc", "-std=c11", f"-I{d}", main_c])
        assert r_both.returncode == 0, r_both.stderr
        assert "return 42;" in pp_out.read_text() and "CONFIG_USED_VAL" in mr_out.read_text()
        assert "CONFIG_PASTED" not in mr_out.read_text()

    print("pp macro-reads: exact phase-4 audit (unset #ifdef, #if undef, empty expansion, skipped #if 0, ## rescan, unused header defs) + 5 fail-closed prefix gates verified under gcc/clang")


if __name__ == "__main__":
    main()
