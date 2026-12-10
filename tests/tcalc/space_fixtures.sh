#!/bin/sh
# space_fixtures.sh BIN FILE ...: the tcalc fixtures again under
# `cetta --lang tcalc --space-engine native` (native/tcalc/tcalc_space.c).
# Each prints exactly its .expected file, explored-state counts included: an
# interpretation whose run the native space holds is explored there, and any
# other on tcalc's own store, with the same lines.
set -u
bin=$1
shift
ran=0 failures=0
for f in "$@"; do
    [ -f "$f" ] || continue
    profile=$(sed -n '1s/^\(;\|\/\/\|%\) profile: //p' "$f")
    expected="${f%.*}.expected"
    if [ -n "$profile" ]; then
        out=$("$bin" --lang tcalc --space-engine native --profile "$profile" "$f" 2>&1)
    else
        out=$("$bin" --lang tcalc --space-engine native "$f" 2>&1)
    fi
    ran=$((ran + 1))
    if [ "$out" != "$(cat "$expected")" ]; then
        echo "FAIL: $f (--space-engine native)"
        printf '%s\n' "$out" | diff "$expected" - | head -20
        failures=$((failures + 1))
    fi
done
if [ $failures -ne 0 ]; then
    echo "FAIL: $failures fixtures (--space-engine native)"
    exit 1
fi
echo "PASS: $ran fixtures print their expected output under --space-engine native"
