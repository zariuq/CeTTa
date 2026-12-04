#!/bin/sh
# space_fixtures.sh BIN FILE ...: the tcalc fixtures again with the atoms of
# their states in a native CeTTa space (cetta --lang tcalc --space-engine
# native, native/tcalc/tcalc_space.c).  A fixture the space store runs must
# print exactly its .expected file, explored-state counts included; one it
# does not run yet is refused before anything is printed (exit status 2, an
# error naming the store), and is counted, never compared.  The fixtures of
# the milestone must run: bag_rules_take_two_copies fires on its two copies
# and bag_rules_take_one_copy refuses the firing on its one copy.
set -u
bin=$1
shift
ran=0 refused=0 failures=0
required="bag_rules_take_two_copies bag_rules_take_one_copy"
for f in "$@"; do
    [ -f "$f" ] || continue
    profile=$(sed -n '1s/^\(;\|\/\/\|%\) profile: //p' "$f")
    expected="${f%.*}.expected"
    if [ -n "$profile" ]; then
        out=$("$bin" --lang tcalc --space-engine native --profile "$profile" "$f" 2>&1)
    else
        out=$("$bin" --lang tcalc --space-engine native "$f" 2>&1)
    fi
    status=$?
    name=$(basename "${f%.*}")
    case $out in
    "error: tcalc on a CeTTa space: "*)
        if [ $status -eq 2 ]; then
            refused=$((refused + 1))
            for r in $required; do
                [ "$r" = "$name" ] && { echo "FAIL: $f is refused: $out"; failures=$((failures + 1)); }
            done
            continue
        fi
        ;;
    esac
    ran=$((ran + 1))
    if [ "$out" != "$(cat "$expected")" ]; then
        echo "FAIL: $f (atoms in a native CeTTa space)"
        printf '%s\n' "$out" | diff "$expected" - | head -20
        failures=$((failures + 1))
    fi
done
if [ $failures -ne 0 ]; then
    echo "FAIL: $failures fixtures (atoms in a native CeTTa space)"
    exit 1
fi
echo "PASS: $ran fixtures print their expected output with their atoms in a native CeTTa space; $refused not run there yet"
