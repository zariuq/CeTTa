"""Semantic cesta enum-use inventory, evasion resistance, allowlists and ratchets."""
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "build/cesta"
WORK = ROOT / "build/enum-use"


def run(args, ok=True):
    result = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True, text=True)
    if (result.returncode == 0) != ok:
        raise AssertionError(f"{args}: {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


SCHEMA = (ROOT / "tests/tables/enum-use/langs.data").read_text()

EXPORT = (ROOT / "tests/tables/enum-use/langs.export").read_text()

HELPER_H = (ROOT / "tests/tables/enum-use/helper.h").read_text()

CLEAN_C = (ROOT / "tests/tables/enum-use/clean.c").read_text()

EVASIONS_C = (ROOT / "tests/tables/enum-use/evasions.c").read_text()

NO_ENUM_C = (ROOT / "tests/tables/enum-use/no_enum.c").read_text()


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    (WORK / "langs.data").write_text(SCHEMA)
    (WORK / "langs.export").write_text(EXPORT)
    run([BINARY, "export-header", WORK / "langs.export", "-o", WORK / "langs.h"])
    (WORK / "helper.h").write_text(HELPER_H)
    clean_c = WORK / "clean.c"
    clean_c.write_text(CLEAN_C)
    evasions_c = WORK / "evasions.c"
    evasions_c.write_text(EVASIONS_C)
    no_enum_c = WORK / "no_enum.c"
    no_enum_c.write_text(NO_ENUM_C)

    # Verify fixtures are valid C11 under both compilers.
    for cc in ("gcc", "clang"):
        for src in (clean_c, evasions_c, no_enum_c):
            run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I", WORK, "-c", src, "-o", WORK / f"{src.stem}-{cc}.o"])

    for cc in ("gcc", "clang"):
        # 1. Clean caller passes --forbid-enum-compare with 0 comparisons (header accessors not self-flagged).
        res = run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--enclosing", "--branch-context",
                   "--require-enum", "--cc", cc, "-std=c11", f"-I{WORK}", clean_c])
        assert "(declared true) (sites 1) (comparisons 0)" in res.stdout, res.stdout
        assert '(site value "LANG_HE" (fn "clean_caller") (context call-arg)' in res.stdout, res.stdout

        # 2. --include-headers exposes the generated table-accessor switch-case sites in langs.h.
        inc = run([BINARY, "enum-use", "--enum", "TestLangId", "--enclosing", "--branch-context",
                   "--include-headers", "--cc", cc, "-std=c11", f"-I{WORK}", clean_c])
        assert '(fn "lang_bool_repr")' in inc.stdout, inc.stdout
        assert '(fn "lang_is_relational")' in inc.stdout, inc.stdout
        assert "(comparisons 6)" in inc.stdout, inc.stdout

        # 3. Every evasion in evasions.c is caught with exact per-function counts.
        inv = run([BINARY, "enum-use", "--enum", "TestLangId", "--enclosing", "--branch-context",
                   "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c])
        # direct_eq: 3, macro_hidden: 2, cast_and_alias: 4, truthiness: 2, switches: 4 (LANG_HE, <int-case>, default-only switch, LANG_PRIME)
        assert "(declared true) (sites 15) (comparisons 15)" in inv.stdout, inv.stdout
        assert '(site compare-eq "LANG_PETTA" (fn "macro_hidden") (context if-cond)' in inv.stdout, inv.stdout
        assert '(macro "IS_PETTA")' in inv.stdout, inv.stdout
        assert '(site compare-bool "<enum-expr>" (fn "macro_hidden") (context if-cond)' in inv.stdout, inv.stdout
        assert '(macro "IS_HE_NEG")' in inv.stdout, inv.stdout
        assert '(site switch-case "<int-case>" (fn "switches") (context switch-case)' in inv.stdout, inv.stdout
        assert '(site switch "<enum-expr>" (fn "switches") (context switch-cond)' in inv.stdout, inv.stdout
        assert '(site switch-case "LANG_PRIME" (fn "switches") (context switch-case)' in inv.stdout, inv.stdout

        # 4. --forbid-enum-compare without allowlist refuses evasions.c.
        bad = run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--quiet",
                   "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c], ok=False)
        for fn in ("direct_eq", "macro_hidden", "cast_and_alias", "truthiness", "switches"):
            assert f"forbidden TestLangId comparison in {fn}:" in bad.stderr, bad.stderr

        # 5. Exact allowlist (mixing FILE:FUNC, unscoped FUNC, comments, and other-file entries) passes with --ratchet!
        allow = WORK / "allow.txt"
        allow.write_text(
            "# Dialect branch allowlist\n"
            "evasions.c:direct_eq 3  # inline comment\n"
            "macro_hidden 2\n"
            "enum-use/evasions.c:cast_and_alias 4\n"
            "evasions.c:truthiness 2\n"
            "evasions.c:switches 4\n"
            "unrelated_other.c:other_fn 99\n"
        )
        run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--allowlist", allow, "--ratchet", "--quiet",
             "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c])

        # 6. Allowlist too loose fails under --ratchet, passes without --ratchet.
        loose = WORK / "loose.txt"
        loose.write_text(allow.read_text().replace("direct_eq 3", "direct_eq 4"))
        run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--allowlist", loose, "--quiet",
             "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c])
        rfail = run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--allowlist", loose, "--ratchet", "--quiet",
                     "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c], ok=False)
        assert "ratchet: direct_eq" in rfail.stderr, rfail.stderr

        # 7. Allowlist too tight fails --forbid-enum-compare.
        tight = WORK / "tight.txt"
        tight.write_text(allow.read_text().replace("switches 4", "switches 3"))
        tfail = run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--allowlist", tight, "--quiet",
                     "--cc", cc, "-std=c11", f"-I{WORK}", evasions_c], ok=False)
        assert "forbidden TestLangId comparison in switches: found 4, allowed 3" in tfail.stderr, tfail.stderr

        # 8. File without enum declaration: passes by default, fails with --require-enum.
        run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--quiet",
             "--cc", cc, "-std=c11", no_enum_c])
        run([BINARY, "enum-use", "--forbid-enum-compare", "TestLangId", "--require-enum", "--quiet",
             "--cc", cc, "-std=c11", no_enum_c], ok=False)

    # 9. Preprocessed C mode (without --cc) and tag-name lookup (`enum DirectTag`).
    direct = WORK / "direct.c"
    direct.write_text(
        "enum DirectTag { DT_A = 0, DT_B = 1 };\n"
        "int f(enum DirectTag t) { return t == DT_B ? 1 : 0; }\n"
    )
    dres = run([BINARY, "enum-use", "--enum", "DirectTag", "--enclosing", "--branch-context", direct])
    assert "(declared true) (sites 1) (comparisons 1)" in dres.stdout, dres.stdout
    assert '(site compare-eq "DT_B" (fn "f") (context ternary-cond)' in dres.stdout, dres.stdout
    run([BINARY, "enum-use", "--forbid-enum-compare", "DirectTag", "--quiet", direct], ok=False)

    # 10. Malformed allowlists and CLI errors fail closed.
    bad_allowlists = [
        ("missing-count", "fn_only\n"),
        ("negative-count", "fn -1\n"),
        ("non-numeric", "fn abc\n"),
        ("extra-token", "fn 1 2\n"),
        ("empty-file", ":fn 1\n"),
        ("empty-fn", "a.c: 1\n"),
        ("duplicate", "a.c:fn 1\na.c:fn 2\n"),
    ]
    for name, content in bad_allowlists:
        p = WORK / f"bad-allow-{name}.txt"
        p.write_text(content)
        run([BINARY, "enum-use", "--forbid-enum-compare", "DirectTag", "--allowlist", p, "--quiet", direct], ok=False)

    run([BINARY, "enum-use", "--ratchet", direct], ok=False)
    run([BINARY, "enum-use", "--enum", "DirectTag", "--allowlist", WORK / "allow.txt", direct], ok=False)
    run([BINARY, "enum-use", "--enum", "A", "--forbid-enum-compare", "B", direct], ok=False)

    (WORK / "summary.json").write_text(json.dumps({
        "compilers": ["gcc", "clang"],
        "evasions_caught": 15,
        "allowlist_refusals": len(bad_allowlists),
        "checks": ["table-accessor header exemption", "macro-hidden comparisons", "cast & typedef evasion",
                   "boolean truthiness", "switch/case + raw int case + default-only switch",
                   "nested unrelated switch", "shadowed locals & comments & #if 0",
                   "FILE:FUNC allowlist & ratchet", "require-enum", "preprocessed mode"],
    }, indent=2) + "\n")
    print(f"enum-use: 15 evasion sites caught, 0 false positives, allowlist/ratchet and {len(bad_allowlists)} malformed allowlists verified under GCC and Clang")


if __name__ == "__main__":
    main()
