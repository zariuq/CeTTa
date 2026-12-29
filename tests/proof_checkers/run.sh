#!/bin/sh
# run.sh CETTA PROGRAMS NAME ...: a right and a wrong question to each program that checks proofs.
#
# Megalodon and Dedukti use the second search to decide the wrong question.
# The HOL and MM0 inferences search for arbitrary proofs. A search cut
# establishes no refutation, so check explicit proofs of these claims too.
set -u
if [ $# -lt 3 ]; then
    echo "usage: run.sh CETTA PROGRAMS NAME ..." >&2
    exit 2
fi
cetta=$1
programs=$2
shift 2
here=$(dirname "$0")
failures=0

# The calculus runs either questions or a single proof replay in one program.
# Keep the very same declarations and replace only the questions.
replay_proof() {
    proof="$programs/$1.$2.asked"
    sed '/^(query /d' "$asked" > "$proof" || return 1
    cat "$here/$1.$2.tcalc" >> "$proof" || return 1
    answer=$("$cetta" --lang tcalc "$proof" 2>&1) || { echo "$answer"; return 1; }
    case "$1/$2:$answer" in
        hol_light/checked:"(judgment-proof checked (equal "*")"|\
        mm0/checked:"(judgment-proof checked (theorem "*")"|\
        */invalid:"(judgment-proof invalid)") ;;
        *) echo "FAIL: $1 $2 proof: $answer"; return 1 ;;
    esac
}

for name in "$@"; do
    asked="$programs/$name.asked"
    cat "$programs/$name.tcalc" "$here/$name.tcalc" > "$asked" || exit 1
    output=$("$cetta" --lang tcalc "$asked" 2>&1) || { echo "FAIL: $name: $output"; exit 1; }
    said=$(printf '%s\n' "$output" | grep -E '^\(queried |^error')
    case $(printf '%s' "$said" | tr '\n' ' ') in
        "(queried question answered) (queried question refused)") ;;
        "(queried question answered) (queried question undecided)" | \
        "(queried question answered) (queried question incomplete)")
            case "$name" in
                megalodon|dedukti) echo "FAIL: $name: $said"; failures=$((failures + 1)) ;;
                *) echo "$name: wrong question left open by search" ;;
            esac ;;
        *) echo "FAIL: $name: ${said:-no answer}"; failures=$((failures + 1)) ;;
    esac
    case "$name" in
        hol_light|mm0)
            replay_proof "$name" checked && replay_proof "$name" invalid || exit 1
            echo "PASS: $name checks the supplied derivation and rejects the changed conclusion" ;;
    esac
done
[ $failures -eq 0 ] || exit 1
echo "PASS: $# proof checkers answer the right question and not the wrong one: $*"
