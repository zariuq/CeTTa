"""Regional admission protocols instantiated from cesta-tables/1 with pure-guard ownership proofs."""
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "build/cesta"
WORK = ROOT / "build/region-admission"


def run(args, ok=True):
    result = subprocess.run(list(map(str, args)), cwd=ROOT, capture_output=True, text=True)
    if (result.returncode == 0) != ok:
        raise AssertionError(f"{args}: {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


REGIONS_DATA = (ROOT / "tests/tables/regions/regions.data").read_text()

# Mirrors CeTTa's petta_eval_machine_equation_activation_relation_admissible (opt/src/eval.c:46777)
# plus a self-contained zero-foreign pure guard.
GUARDS_C = (ROOT / "tests/tables/regions/guards.c").read_text()


def guards_doc(c_src, prog_field="(field prog (borrow read nullable))"):
    return (
        "(cesta native-c/1 compact-c/2 (unit\n"
        "  (ownership\n"
        f"    (record EqActivationCtx {prog_field})\n"
        "    (foreign petta_program_relation_table_safe (obligation \"Read-only relation table safety check.\"))\n"
        "    (check-all))\n"
        f"  (native {json.dumps(c_src)})))\n"
    )


GUARDS_CESTA = guards_doc(GUARDS_C)

HARNESS = (ROOT / "tests/tables/regions/harness.c").read_text()


def main():
    WORK.mkdir(parents=True, exist_ok=True)
    data = WORK / "regions.data"
    data.write_text(REGIONS_DATA)
    run([BINARY, "tables", "check", data])

    guards = WORK / "guards.cesta"
    guards.write_text(GUARDS_CESTA)

    header = WORK / "regions.h"
    plan = WORK / "regions.plan"

    # 1. Check, export, and verify with mechanical --mode pure guard verification under GCC and Clang.
    for cc in ("gcc", "clang"):
        chk = run([BINARY, "protocol", "regions", "check", data, "Regions",
                   "--verify-guards", guards, "--allow-pure-callee", "petta_program_relation_table_safe",
                   "--cc", cc])
        assert "regions: 2 checked (guards verified pure)" in chk.stdout, chk.stdout

    run([BINARY, "protocol", "regions", "export", data, "Regions", "-o", header, "--plan", plan,
         "--verify-guards", guards, "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"])
    run([BINARY, "protocol", "regions", "verify", data, "Regions", "-o", header, "--plan", plan,
         "--verify-guards", guards, "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"])

    plan_text = plan.read_text()
    assert "(cesta-protocol-plan/2 eq_activation_relation_admit" in plan_text, plan_text
    assert "(cesta-protocol-plan/2 ground_row_fast_admit" in plan_text, plan_text
    assert "(cesta-region-admission/1 eq_activation_relation" in plan_text, plan_text
    assert "(GuardVerified true (Mode pure) (PureCallees petta_program_relation_table_safe))" in plan_text, plan_text

    # Tampered header or plan must fail verify.
    tampered = WORK / "tampered.h"
    tampered.write_text(header.read_text() + "\n/* drift */\n")
    run([BINARY, "protocol", "regions", "verify", data, "Regions", "-o", tampered], ok=False)

    # 2. Compile and execute generated header under GCC & Clang at -O0 and -O2.
    harness = WORK / "harness.c"
    harness.write_text(HARNESS)
    builds = []
    for cc in ("gcc", "clang"):
        for opt in ("-O0", "-O2"):
            exe = WORK / f"harness-{cc}{opt}"
            run([cc, "-std=c11", "-Wall", "-Wextra", "-Wpedantic", "-Werror", opt, "-I", WORK, harness, "-o", exe])
            run([exe])
            builds.append(cc + opt)

    # 3. Mechanical pure-guard refusals!
    # 3a. Missing --allow-pure-callee for foreign predicate -> REFUSED.
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", guards, "--cc", "gcc"], ok=False)
    assert "calls unapproved foreign function 'petta_program_relation_table_safe'" in r.stderr, r.stderr

    # 3b. Guard writes through mutable EqActivationCtx *ctx -> REFUSED.
    impure_write = WORK / "impure_write.cesta"
    impure_write.write_text(
        guards_doc(GUARDS_C.replace(
            "bool eq_activation_relation_guard(const EqActivationCtx *ctx) {",
            "bool eq_activation_relation_guard(EqActivationCtx *ctx) { if (ctx) ctx->result = 1u;"
        ))
    )
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", impure_write,
             "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"], ok=False)
    assert "is not pure: writes through parameter or record field" in r.stderr, r.stderr

    # 3c. Guard mutates a file-scope global -> REFUSED.
    impure_global = WORK / "impure_global.cesta"
    impure_global.write_text(
        guards_doc(GUARDS_C.replace(
            "bool ground_row_guard(const GroundRowCtx *ctx) {",
            "static uint32_t g_sneaky = 0u;\nbool ground_row_guard(const GroundRowCtx *ctx) { ++g_sneaky;"
        ))
    )
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", impure_global,
             "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"], ok=False)
    assert "mutable global" in r.stderr or "global" in r.stderr, r.stderr

    # 3d. Foreign callee with non-const (writable) pointer parameter from const ctx -> REFUSED by borrow checker!
    impure_callee = WORK / "impure_callee.cesta"
    impure_callee.write_text(
        guards_doc(
            GUARDS_C
            .replace("const PettaProgram *prog;", "PettaProgram *prog;")
            .replace("extern bool petta_program_relation_table_safe(const PettaProgram *prog,",
                     "extern bool petta_program_relation_table_safe(PettaProgram *prog,"),
            prog_field="(field prog (borrow write nullable))"
        )
    )
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", impure_callee,
             "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"], ok=False)
    assert "write through a shared loan" in r.stderr or "is not pure" in r.stderr, r.stderr

    # 3e. Foreign callee taking a writable pointer to a local -> REFUSED by pure-callee contract check even if allowlisted!
    impure_local_callee = WORK / "impure_local_callee.cesta"
    impure_local_c = GUARDS_C.replace(
        "bool ground_row_guard(const GroundRowCtx *ctx) {",
        "extern bool sneaky_out(uint32_t *out);\nbool ground_row_guard(const GroundRowCtx *ctx) { uint32_t tmp = 0u; if (!sneaky_out(&tmp)) return false;"
    )
    impure_local_callee.write_text(
        "(cesta native-c/1 compact-c/2 (unit\n"
        "  (ownership\n"
        "    (record EqActivationCtx (field prog (borrow read nullable)))\n"
        "    (foreign petta_program_relation_table_safe (obligation \"Read-only relation table safety check.\"))\n"
        "    (foreign sneaky_out (obligation \"Writes to out parameter.\"))\n"
        "    (check-all))\n"
        f"  (native {json.dumps(impure_local_c)})))\n"
    )
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", impure_local_callee,
             "--allow-pure-callee", "petta_program_relation_table_safe",
             "--allow-pure-callee", "sneaky_out", "--cc", "gcc"], ok=False)
    assert "not read-only pure (writes=1" in r.stderr, r.stderr

    # 3e. Guard missing from guards unit -> REFUSED.
    missing_guard = WORK / "missing_guard.cesta"
    missing_guard.write_text(
        guards_doc(GUARDS_C.replace("bool ground_row_guard(", "bool other_fn_name("))
    )
    r = run([BINARY, "protocol", "regions", "check", data, "Regions", "--verify-guards", missing_guard,
             "--allow-pure-callee", "petta_program_relation_table_safe", "--cc", "gcc"], ok=False)
    assert "has no ownership-checked C definition" in r.stderr, r.stderr

    # 4. Table & protocol structural refusals.
    table_refusals = [
        ("missing-column", REGIONS_DATA.replace("(Column theorem Text)", "")
            .replace('"Mettapedia.Languages.MeTTa.PeTTa.EquationActivation.relation_admissible"', "")
            .replace('"Mettapedia.Languages.MeTTa.NativeQuery.ground_row_exact"', "")),
        ("empty-theorem", REGIONS_DATA.replace("Mettapedia.Languages.MeTTa.NativeQuery.ground_row_exact", "")),
        ("guard-equals-fast", REGIONS_DATA.replace("ground_row_run_fast", "ground_row_guard")),
        ("guard-equals-fallback", REGIONS_DATA.replace("ground_row_run_fallback", "ground_row_guard")),
        ("fast-equals-fallback", REGIONS_DATA.replace("ground_row_run_fallback", "ground_row_run_fast")),
        ("keyword-id", REGIONS_DATA.replace("ground_row_fast", "switch")),
        ("empty-rows", REGIONS_DATA.split("(Rows")[0] + "(Rows)))\n"),
    ]
    for name, body in table_refusals:
        bad = WORK / f"bad-{name}.data"
        bad.write_text(body)
        run([BINARY, "protocol", "regions", "check", bad, "Regions"], ok=False)

    # 5. Output overwrite refusals.
    run([BINARY, "protocol", "regions", "export", data, "Regions", "-o", data], ok=False)
    run([BINARY, "protocol", "regions", "export", data, "Regions", "-o", header, "--plan", header], ok=False)

    (WORK / "summary.json").write_text(json.dumps({
        "builds": builds,
        "guard_refusals": 6,
        "table_refusals": len(table_refusals),
        "checks": ["cesta-tables/1 Regions -> cesta-protocol/2", "mechanical ownership --mode pure guard bridge",
                   "read-only pure foreign callee contract", "decline zero-mutation snapshot",
                   "enter/admitted/declined/fallback counters", "Lean theorem metadata", "verify tamper check"],
    }, indent=2) + "\n")
    print(f"region admission: 6 pure-guard refusals, {len(table_refusals)} table refusals, protocol/counter/decline-purity passed in {len(builds)} builds")


if __name__ == "__main__":
    main()
