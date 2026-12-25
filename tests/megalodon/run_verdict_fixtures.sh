#!/usr/bin/env bash
# The native kernel's verdicts on their fixtures: mg-check on each FILE.mg,
# with the options in FILE.args, must print FILE.out and exit with
# FILE.status.  The expected reports are written from the verdict rules
# (mg_check.c), not recorded: what is verified, what rests on which of the
# document's axioms, and why a theorem has no authority.
set -euo pipefail
tool=${1:?usage: run_verdict_fixtures.sh MG_CHECK}
tool=$(cd "$(dirname "$tool")" && pwd)/$(basename "$tool")
mode=${2:-verdicts}
dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/verdict" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/mg-verdict-fixtures.XXXXXX")
cleanup() {
    rm -f -- "$work/out" "$work/log"
    rmdir -- "$work"
}
trap cleanup EXIT
pass=0
fail=0
case "$mode" in
    verdicts) files=("$dir"/*.mg);;
    --native-aby) files=("$dir/aby-search-gslt.mg" "$dir/aby-fo-hint.mg");;
    *) printf 'unknown fixture mode %s\n' "$mode" >&2; exit 2;;
esac
for input in "${files[@]}"; do
    name=$(basename "$input" .mg)
    args=()
    [[ -f "$dir/$name.args" ]] && read -r -a args < "$dir/$name.args"
    status=0
    (cd "$dir" && "$tool" "${args[@]}" "$name.mg") > "$work/out" 2>"$work/log" || status=$?
    expected=$(cat "$dir/$name.status")
    if [[ "$mode" == --native-aby ]]; then
        if ! checks=$(awk '/^\[mgaby RC_CHECK_NATIVE\] checked=[0-9]+ differed=[0-9]+$/ {
            sub(/^.*checked=/,""); count=$1+0; if (count>peak) peak=count
            if ($2!="differed=0") bad=1
        } END { if (!peak || bad) exit 1; print peak }' "$work/log"); then
            printf 'FAIL %s: expected native checks and zero differences\n' "$name"
            cat "$work/log"; fail=$((fail + 1)); continue
        fi
        printf '%s: %s native checks, zero differences\n' "$name" "$checks"
    fi
    if cmp -s "$work/out" "$dir/$name.out" && [[ "$status" == "$expected" ]]; then
        pass=$((pass + 1))
    else
        fail=$((fail + 1))
        printf 'FAIL %s (exit %s, expected %s)\n' "$name" "$status" "$expected"
        diff "$dir/$name.out" "$work/out" | head -8 || true
    fi
done

# A budget is exact: the work that a theorem is reported to take is enough for it, and with one
# unit less it is not decided, while the theorems that do not cite it are.
budget_boundary() {
    local cost=$1 code=0
    (cd "$dir" && "$tool" --theorem-work "$cost" budget.mg) > "$work/out" 2>"$work/log" &&
        grep -q '^verdict: verified$' "$work/out" || return 1
    (cd "$dir" && "$tool" --theorem-work $((cost - 1)) budget.mg) > "$work/out" 2>"$work/log" || code=$?
    [[ "$code" == "$(cat "$dir/budget.status")" ]] &&
        sed "s/work budget of [0-9]* units/work budget of $((cost - 1)) units/" "$dir/budget.out" |
        cmp -s - "$work/out"
}
if [[ "$mode" == verdicts ]]; then
    cost=$(cd "$dir" && "$tool" --verbose budget.mg 2>"$work/log" |
           sed -n 's/^theorem Large .* \([0-9]*\) work units)$/\1/p')
    if [[ -n "$cost" ]] && budget_boundary "$cost"; then
        pass=$((pass + 1))
    else
        fail=$((fail + 1))
        printf 'FAIL the budget at the cost of %s units and below it\n' "${cost:-unknown}"
        cat "$work/out" "$work/log"
    fi
fi
printf '(MegalodonVerdictFixtures %d passed %d failed)\n' "$pass" "$fail"
((fail == 0))
