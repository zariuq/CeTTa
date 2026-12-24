#!/bin/sh
# run.sh CETTA PROGRAMS NAME ...: a right and a wrong question to each program that checks proofs.
#
# NAME.tcalc beside this file has the two questions to PROGRAMS/NAME.tcalc, with what they need. They differ
# in one place only. The right one has to be answered. The wrong one must not be, for whatever reason its
# search ends.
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
for name in "$@"; do
    asked="$programs/$name.asked"
    cat "$programs/$name.tcalc" "$here/$name.tcalc" > "$asked" || failures=$((failures + 1))
    said=$("$cetta" --lang tcalc "$asked" 2>&1 | grep -E '^\(queried |^error')
    case $(printf '%s' "$said" | tr '\n' ' ') in
        "(queried question answered) (queried question refused)" | \
        "(queried question answered) (queried question undecided)" | \
        "(queried question answered) (queried question incomplete)") ;;
        *) echo "FAIL: $name: ${said:-no answer}"; failures=$((failures + 1)) ;;
    esac
done
[ $failures -eq 0 ] || exit 1
echo "PASS: $# proof checkers answer the right question and not the wrong one: $*"
