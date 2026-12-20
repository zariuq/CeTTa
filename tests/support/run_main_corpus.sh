#!/usr/bin/env bash
# The main corpus: tests/test_*.metta, tests/spec_*.metta and tests/he_*.metta,
# each run as `INVOKE --profile extended --lang he FILE` and compared with its
# .expected, exactly or as bags of answers (tests/support/compare_answers.py).
# The programs run JOBS at a time; their results print in file order, so the
# report reads as a sequential run's.
#
#   run_main_corpus.sh INVOKE JOBS
#
# Lists of paths, separated by spaces, come from the environment:
# PATHMAP_REQUIRED_TESTS, PATHMAP_PROBE_TESTS, CORE_PROBE_TESTS,
# CORE_XFAIL_TESTS, BACKEND_HEAVY_TESTS, BACKEND_DEDICATED_TESTS,
# METAMATH_TEST_CORPUS_TESTS and OPT_IN_FEATURE_TESTS; also ENABLE_CPYTHON and
# METAMATH_TEST_CHECKOUT.
set -u
invoke=$1
jobs=${2:-}
# xargs interprets zero as unlimited parallelism.
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
    echo "Expected a positive number of corpus jobs" >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/cetta-main-corpus.XXXXXX") || exit 2
trap 'rm -rf -- "$work"' EXIT
export invoke work

# one FILE: writes the file's report to $work/<index>.out; its first word is
# the verdict counted below (PASS, FAIL, SKIP, XFAIL, XPASS, NOEXP, QUIET)
one() {
    local index=$1 f=$2 out="$work/$1.out" result runtime_status exp
    in_list() { case " $2 " in *" $1 "*) return 0 ;; esac; return 1; }
    {
        if [ "${ENABLE_CPYTHON:-}" != "1" ] && {
            [ "$f" = "tests/test_py_ops_syntax.metta" ] ||
            [ "$f" = "tests/test_import_foreign_python_file.metta" ] ||
            [ "$f" = "tests/test_import_foreign_pkg_error.metta" ] ||
            [ "$f" = "tests/test_namespace_sugar_guardrails.metta" ]; }; then
            echo "SKIP: $f (requires a build with CPython)"; return
        fi
        if in_list "$f" "${PATHMAP_REQUIRED_TESTS:-}"; then
            echo "SKIP: $f (covered by test-pathmap-lane)"; return
        fi
        if in_list "$f" "${PATHMAP_PROBE_TESTS:-}"; then
            echo "SKIP: $f (covered by probe-pathmap-lane)"; return
        fi
        if in_list "$f" "${CORE_PROBE_TESTS:-}"; then
            echo "SKIP: $f (covered by probe-core-lane)"; return
        fi
        if in_list "$f" "${CORE_XFAIL_TESTS:-}"; then
            runtime_status=0
            result=$($invoke --profile extended --lang he "$f" 2>&1) || runtime_status=$?
            if [ "$runtime_status" -ne 0 ]; then
                echo "FAIL: $f (runtime status $runtime_status)"
            elif printf '%s\n' "$result" | grep -Fq "(Error "; then
                echo "XFAIL: $f"
            else
                echo "XPASS: $f"
                printf '%s\n' "$result" | head -20
            fi
            return
        fi
        if in_list "$f" "${BACKEND_HEAVY_TESTS:-}"; then
            echo "SKIP: $f (covered by test-heavy)"; return
        fi
        if in_list "$f" "${BACKEND_DEDICATED_TESTS:-}"; then
            echo "QUIET: $f"; return
        fi
        if in_list "$f" "${METAMATH_TEST_CORPUS_TESTS:-}" &&
           [ ! -d "${METAMATH_TEST_CHECKOUT:-}/tests" ]; then
            echo "SKIP: $f (reads the metamath-test checkout beside this repository, which is absent)"; return
        fi
        if in_list "$f" "${OPT_IN_FEATURE_TESTS:-}"; then
            echo "SKIP: $f (covered by isolated opt-in feature gates)"; return
        fi
        exp="${f%.metta}.expected"
        if [ ! -f "$exp" ]; then
            echo "NOEXP: $f"; return
        fi
        runtime_status=0
        result=$($invoke --profile extended --lang he "$f" 2>&1) || runtime_status=$?
        if [ "$runtime_status" -eq 0 ] && [ "$result" = "$(cat "$exp")" ]; then
            echo "PASS: $f"
        elif [ "$runtime_status" -eq 0 ] && python3 tests/support/compare_answers.py \
                --lang he --program "$f" --expected "$exp" \
                --actual <(printf '%s\n' "$result") 2>/dev/null; then
            echo "PASS: $f (answers as bags)"
        else
            echo "FAIL: $f (runtime status $runtime_status)"
            diff <(cat "$exp") <(echo "$result") | head -10
        fi
    } > "$out" 2>&1
}
export -f one

files=()
for f in tests/test_*.metta tests/spec_*.metta tests/he_*.metta; do
    [ -f "$f" ] && files+=("$f")
done
for i in "${!files[@]}"; do printf '%s\t%s\n' "$i" "${files[$i]}"; done |
    xargs -P "$jobs" -L 1 bash -c 'one "$0" "$1"' || exit 2

pass=0; fail=0; skip=0; no_exp=0
for i in "${!files[@]}"; do
    out="$work/$i.out"
    if [ ! -f "$out" ]; then
        echo "FAIL: ${files[$i]} (no report)"; fail=$((fail + 1)); continue
    fi
    verdict=$(head -c 6 "$out")
    case "$verdict" in
        PASS:*) pass=$((pass + 1)); cat "$out" ;;
        FAIL:*) fail=$((fail + 1)); cat "$out" ;;
        XPASS:) fail=$((fail + 1)); cat "$out" ;;
        XFAIL:|SKIP:*) skip=$((skip + 1)); cat "$out" ;;
        NOEXP:) no_exp=$((no_exp + 1)) ;;
        QUIET:) ;;
        *) fail=$((fail + 1)); echo "FAIL: ${files[$i]} (unreadable report)"; cat "$out" ;;
    esac
done
echo "---"
summary="$pass passed, $fail failed"
if [ "$skip" -gt 0 ]; then summary="$summary, $skip skipped"; fi
if [ "$no_exp" -gt 0 ]; then summary="$summary, $no_exp no .expected file"; fi
echo "$summary"
[ "$fail" -eq 0 ]
