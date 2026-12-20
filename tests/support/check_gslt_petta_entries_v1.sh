#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
    echo "usage: check_gslt_petta_entries_v1.sh COMPILER RUNTIME EVIDENCE_DIRECTORY" >&2
    exit 2
fi
compiler=$1
runtime=$2
evidence=$3
mkdir -p "$evidence"
test -x "$compiler" && test -x "$runtime"
sha256sum "$compiler" "$runtime" > "$evidence/executables.sha256"
for kind in single multiple; do
    "$compiler" petta-direct \
        --source "tests/petta/gslt_entry_${kind}_v1.metta" \
        --closed-entry-mode EntryLookupV1:10 \
        --closed-entry-mode EntryLookupV1:10 \
        --out "$evidence/$kind.metta" > "$evidence/$kind-generation.txt"
    test "$(rg -c '^\(= \(gslt:entry:EntryLookupV1:10 ' "$evidence/$kind.metta")" -eq 1
    CETTA_PETTA_SEARCH_MACHINE=1 python3 tests/support/run_gslt_program.py "$runtime" --lang petta \
        "$evidence/$kind.metta" tests/petta/gslt_entry_query_v1.metta \
        > "$evidence/$kind-actual.txt"
    test "$(wc -l < "$evidence/$kind-actual.txt")" -eq 2
    test "$(rg -F -x -c '()' "$evidence/$kind-actual.txt")" -eq 1
done
rg -F -x -q '((gslt:result:EntryLookupV1:10 EntryFirstV1))' "$evidence/single-actual.txt"
rg -F -x -q '((gslt:result:EntryLookupV1:10 EntryFirstV1) (gslt:result:EntryLookupV1:10 EntrySecondV1) (gslt:result:EntryLookupV1:10 EntryFirstV1))' "$evidence/multiple-actual.txt"

# The two successor rules have the same input pattern. Their recursive guard
# outputs exclude each other when each input has at most one proof.
for kind in unique repeated; do
    {
        cat <<'EOF'
(gslt-presentation-v1 RecursiveEntryV1
  (signature (operator parity 2) (operator Next 1))
  (equations)
  (rewrites
    (rule base (head (parity Zero Even)) (body))
    (rule next-odd (head (parity (Next ?n) Odd)) (body (parity ?n Even)))
    (rule next-even (head (parity (Next ?n) Even)) (body (parity ?n Odd)))
EOF
        if [ "$kind" = repeated ]; then
            echo '    (rule repeated-base (head (parity Zero Even)) (body))'
        fi
        echo '))'
    } > "$evidence/recursive-$kind.source"
    "$compiler" petta-direct --source "$evidence/recursive-$kind.source" \
        --closed-entry-mode parity:10 --out "$evidence/recursive-$kind.metta" \
        > "$evidence/recursive-$kind-generation.txt"
    cat <<'EOF' > "$evidence/recursive-query.metta"
!(collapse (gslt:entry:parity:10 Zero))
!(collapse (gslt:entry:parity:10 (quote (Next Zero))))
!(collapse (gslt:entry:parity:10 (quote (Next (Next Zero)))))
!(collapse (gslt:entry:parity:10 Missing))
EOF
    CETTA_PETTA_SEARCH_MACHINE=1 python3 tests/support/run_gslt_program.py "$runtime" --lang petta \
        "$evidence/recursive-$kind.metta" "$evidence/recursive-query.metta" \
        > "$evidence/recursive-$kind-actual.txt"
done
rg -q 'parity/2 input=10 success=11 functional=semidet specialized=yes$' \
    "$evidence/recursive-unique.metta"
rg -q 'parity/2 input=10 success=11 functional=relational specialized=yes$' \
    "$evidence/recursive-repeated.metta"
cat <<'EOF' | diff -u - "$evidence/recursive-unique-actual.txt"
((gslt:result:parity:10 Even))
((gslt:result:parity:10 Odd))
((gslt:result:parity:10 Even))
()
EOF
cat <<'EOF' | diff -u - "$evidence/recursive-repeated-actual.txt"
((gslt:result:parity:10 Even) (gslt:result:parity:10 Even))
((gslt:result:parity:10 Odd) (gslt:result:parity:10 Odd))
((gslt:result:parity:10 Even) (gslt:result:parity:10 Even))
()
EOF

# The first alternative proves one reply. The second keeps computing
# before it reaches the guard which excludes its reply.
cat <<'EOF' > "$evidence/recursive-completion.source"
(gslt-presentation-v1 RecursiveCompletionV1
  (signature (operator parity 2) (operator Next 1) (operator spin 1) (operator observe 2))
  (equations)
  (rewrites
    (rule forever (head (spin Idle)) (body (spin Idle)))
    (rule base (head (parity Zero Even)) (body))
    (rule next-odd (head (parity (Next ?n) Odd)) (body (parity ?n Even)))
    (rule next-even (head (parity (Next ?n) Even)) (body (spin Idle) (parity ?n Odd)))
    (rule observer-one (head (observe ?x First)) (body (parity ?x ?v)))
    (rule observer-two (head (observe ?x Second)) (body (parity ?x ?v)))))
EOF
"$compiler" petta-direct --source "$evidence/recursive-completion.source" \
    --closed-entry-mode observe:10 --out "$evidence/recursive-completion.metta" \
    > "$evidence/recursive-completion-generation.txt"
rg -q 'parity/2 input=10 success=11 functional=semidet specialized=yes$' \
    "$evidence/recursive-completion.metta"
echo '!(collapse (gslt:entry:observe:10 (quote (Next Zero))))' > "$evidence/complete-query.metta"
status=0
"$runtime" --lang petta --fuel 1000 "$evidence/recursive-completion.metta" \
    "$evidence/complete-query.metta" > "$evidence/complete-actual.txt" \
    2> "$evidence/complete-error.txt" || status=$?
test "$status" -eq 1
test ! -s "$evidence/complete-actual.txt"
test "$(cat "$evidence/complete-error.txt")" = 'error: observation incomplete: fuel-exhausted'
echo '!(once (gslt:entry:observe:10 (quote (Next Zero))))' > "$evidence/prefix-query.metta"
test "$("$runtime" --lang petta --fuel 1000 "$evidence/recursive-completion.metta" \
   "$evidence/prefix-query.metta")" = '(gslt:result:observe:10 First)'
echo '(GsltPeTTaStableEntryV1Summary 21 0)'
