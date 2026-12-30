"""Table field enums and total static inline table accessors."""
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "build/cesta"
WORK = ROOT / "build/table-accessors"


def run(args, ok=True):
    result = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True, text=True)
    if (result.returncode == 0) != ok:
        raise AssertionError(f"{args}: {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


SCHEMA = (ROOT / "tests/tables/accessors/dialects.data").read_text()


EXPORT_SPEC = (ROOT / "tests/tables/accessors/dialects.export").read_text()


HARNESS = (ROOT / "tests/tables/accessors/harness.c").read_text()


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    data = WORK / "dialects.data"
    data.write_text(SCHEMA)
    run([BINARY, "tables", "check", data])

    spec = WORK / "dialects.export"
    spec.write_text(EXPORT_SPEC)
    header = WORK / "dialects.h"
    plan = WORK / "dialects.plan"
    run([BINARY, "export-header", "--plan", plan, spec, "-o", header])
    first = header.read_bytes()
    run([BINARY, "export-header", "--plan", plan, spec, "-o", header])
    assert header.read_bytes() == first, "table-accessor export is not deterministic"

    plan_text = plan.read_text()
    assert "(cesta-table-field-enum/1 Languages bool_repr TestBoolRepr" in plan_text
    assert "(cesta-table-accessor/1 lang_bool_repr Languages (Key code) (Column bool_repr) (Default he)" in plan_text

    harness = WORK / "harness.c"
    harness.write_text(HARNESS)
    builds = []
    for cc in ("gcc", "clang"):
        for opt in ("-O0", "-O2"):
            exe = WORK / f"harness-{cc}{opt}"
            run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", opt, harness, "-o", exe])
            run([exe])
            builds.append(cc + opt)

    # Exported accessor name defined as a macro must trigger the header's #error guard.
    macro_collision = WORK / "macro_collision.c"
    macro_collision.write_text('#define lang_bool_repr 123\n#include "dialects.h"\nint main(void) { return 0; }\n')
    for cc in ("gcc", "clang"):
        run([cc, "-std=c11", "-fsyntax-only", macro_collision], ok=False)

    # Explicit overrides without prior table-field-enum / table-enum exports.
    override_spec = WORK / "override.export"
    override_spec.write_text(r'''(cesta-export/1 (header OVERRIDE_H) (profile c11)
      (table-field-enum "dialects.data" Modes mode (enum M) (prefix M_) (case exact))
      (table-accessor "dialects.data" Modes (fn mode_id) (key mode) (column mode) (default fast)
                      (key-type M) (key-prefix M_) (key-case exact)
                      (return M) (prefix M_) (case exact)))
''')
    run([BINARY, "export-header", override_spec, "-o", WORK / "override.h"])
    override_c = WORK / "override.c"
    override_c.write_text('#include "override.h"\nint main(void) { return mode_id(M_safe) != M_safe; }\n')
    for cc in ("gcc", "clang"):
        exe = WORK / f"override-{cc}"
        run([cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", override_c, "-o", exe])
        run([exe])

    # Case-folding collision data (foo vs Foo).
    case_data = WORK / "case_clash.data"
    case_data.write_text(r'''(cesta-tables/1
      (Table Clash
        (Columns (Column k (Enum foo Foo)) (Column kw (Enum if else)) (Column flag Bool))
        (Key k)
        (Rows (Row foo if true) (Row Foo else false))))
''')
    run([BINARY, "tables", "check", case_data])

    refusals = json.loads((ROOT / "tests/tables/accessors/refusals.json").read_text())
    for name, body in refusals:
        bad = WORK / f"bad-{name}.export"
        bad.write_text(body + "\n")
        out = WORK / f"bad-{name}.h"
        if out.exists():
            out.unlink()
        run([BINARY, "export-header", bad, "-o", out], ok=False)
        assert not out.exists(), f"{name}: refusal left output file behind"

    (WORK / "summary.json").write_text(json.dumps({
        "builds": builds,
        "refusals": len(refusals),
        "checks": ["table-field-enum", "table-accessor", "type inference", "Ref key/value",
                   "Nat/Bool/Text/Enum accessors", "where filter", "empty filter",
                   "parameter macro hygiene", "exported macro collision guard", "determinism"],
    }, indent=2) + "\n")
    print(f"table accessors: {len(refusals)} refusals; field enums, typed/Ref/filtered accessors, and macro hygiene passed in {len(builds)} builds")


if __name__ == "__main__":
    main()
