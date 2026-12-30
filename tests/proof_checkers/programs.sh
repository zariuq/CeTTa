#!/bin/sh
# programs.sh CETTA CETTA_LEAN CETTA_PROOFS : the programs that hold only proof kernels say what cetta says, on files
# that are right and on files that are wrong: the same text and the same exit status. Wrong use of them, which cetta
# rejects as well, is never taken for an answer about a proof.
set -u
cetta=$1 lean=$2 proofs=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/proof-programs.XXXXXX") || exit 3
trap 'rm -f "$work"/*; rmdir "$work"' EXIT
count=0 failed=0

# same COMMAND... : the program and cetta answer alike; `expect` is the exit status that both must have
same() {
	program=$1; shift
	"$program" "$@" >"$work/a" 2>&1; a=$?
	if [ "$program" = "$lean" ]; then "$cetta" --lang lean "$@" >"$work/b" 2>&1; else "$cetta" "$@" >"$work/b" 2>&1; fi
	b=$?
	for text in a b; do sed 's/"elapsed_ms":[0-9.]*/"elapsed_ms":0/' "$work/$text" >"$work/$text.said"; done
	count=$((count + 1))
	if [ "$a" -ne "$expect" ] || [ "$b" -ne "$expect" ] || ! cmp -s "$work/a.said" "$work/b.said"; then
		failed=$((failed + 1))
		echo "DIFFERENT: $* (expected $expect, program $a, cetta $b)"; cat "$work/a" "$work/b"
	fi
}

data=tests/lean/metta_kernel/data
# a wrong Lean file: the last theorem gets its own statement as its proof
sed '$s/"value":[0-9]*/"value":1/' "$data/small.ndjson" >"$work/wrong.ndjson"
for program in "$lean" "$proofs"; do
	set --; [ "$program" = "$proofs" ] && set -- --lang lean
	expect=0
	same "$program" "$@" --profile open "$data/small.ndjson"
	same "$program" "$@" --profile open -j 4 "$data/nested.ndjson"
	same "$program" "$@" --explain "$data/small.ndjson"
	expect=1; same "$program" "$@" --profile open "$work/wrong.ndjson"
	expect=2; same "$program" "$@" --profile sealed "$data/choice.ndjson"
	expect=3; same "$program" "$@" "$work/missing.ndjson"
	expect=4; same "$program" "$@" --steps 0 "$data/small.ndjson"
	same "$program" "$@" --steps 1 "$data/small.ndjson"
	same "$program" "$@" --fuel 1 "$data/small.ndjson"
done
"$lean" --emit-mmb "$work/small.mmb" "$data/small.ndjson" >/dev/null || failed=$((failed + 1))
expect=0
same "$lean" --check-mmb "$work/small.mmb" "$data/small.ndjson"
same "$proofs" --lang mm0 "$work/small.mmb" "$work/small.mm0"
same "$proofs" --lang mm0 tests/mm0/fixtures/hol.mmb tests/mm0/fixtures/hol.mm0
same "$proofs" --lang hol-light --profile open tests/hol_light/fixtures/d1-minimal.hrs
same "$proofs" --lang megalodon tests/megalodon/verdict/checked-identity.mg
expect=1; same "$proofs" --lang mm0 "$work/small.mmb" tests/mm0/fixtures/hol.mm0
printf 'N : Type.\nz : N.\ns : N -> N.\ndef add : N -> N -> N.\n[n] add n z --> n.\n[n, m] add n (s m) --> s (add n m).\n' >"$work/numbers.dk"
printf '#REQUIRE numbers.\ndef two : numbers.N := numbers.add (numbers.s numbers.z) (numbers.s numbers.z).\n#EVAL two.\n' >"$work/right.dk"
printf '#REQUIRE numbers.\ndef two : numbers.N -> numbers.N := numbers.add numbers.z numbers.z.\n' >"$work/wrong.dk"
expect=0
same "$proofs" --lang dedukti --folder "$work" "$work/numbers.dk" "$work/right.dk"
same "$proofs" --lang dedukti --quiet --guards checked --roots first "$work/numbers.dk"
same "$proofs" --lang dk "$work/numbers.dk"
expect=1; same "$proofs" --lang dedukti --folder "$work" "$work/wrong.dk"
expect=3; same "$proofs" --lang dedukti "$data/../missing.dk"

# misuse COMMAND... : both reject it, and the program says so with a status that no verdict has
misused=0
misuse() {
	program=$1; shift
	"$program" "$@" >"$work/a" 2>&1; a=$?
	if [ "$program" = "$lean" ]; then "$cetta" --lang lean "$@" >"$work/b" 2>&1; else "$cetta" "$@" >"$work/b" 2>&1; fi
	b=$?
	misused=$((misused + 1))
	if [ "$a" -ne 64 ] || [ "$b" -eq 0 ]; then
		failed=$((failed + 1)); echo "NOT REJECTED: $* (program $a, cetta $b)"; cat "$work/a"
	fi
}
small=$data/small.ndjson
misuse "$lean" --emit-mmb "$work/x.mmb" --check-mmb "$work/small.mmb" "$small"
misuse "$lean" --emit-leanb "$work/x.leanb" --check-mmb "$work/small.mmb" "$small"
misuse "$lean" --emit-leanb "$work/x.leanb" --emit-mmb "$work/x.mmb" "$small"
misuse "$lean" --emit-leanb "$work/x.leanb" --explain "$small"
misuse "$lean" --emit-leanb "$work/x.leanb" --root N.zero_add "$small"
misuse "$lean" --emit-mmb "$work/x.mmb" --emit-mmb "$work/y.mmb" "$small"
misuse "$lean" --profile anything "$small"
misuse "$lean" -j many "$small"
misuse "$lean" --steps few "$small"
misuse "$lean" --fuel 0 "$small"
misuse "$lean" --hol-max-depth 9 "$small"
misuse "$lean" "$small" "$small"
misuse "$lean"
misuse "$proofs" --lang mm0 --explain "$work/small.mmb" "$work/small.mm0"
misuse "$proofs" --lang mm0 -j 2 "$work/small.mmb" "$work/small.mm0"
misuse "$proofs" --lang mm0 "$work/small.mmb"
misuse "$proofs" --lang hol-light --emit-mmb "$work/x.mmb" tests/hol_light/fixtures/d1-minimal.hrs
misuse "$proofs" --lang hol-light -j 2 tests/hol_light/fixtures/d1-minimal.hrs
misuse "$proofs" --lang dedukti
misuse "$proofs" --lang dedukti --steps few "$work/numbers.dk"
misuse "$proofs" --lang nothing "$small"

if [ "$failed" -ne 0 ]; then echo "FAIL: $failed of $((count + misused)) cases"; exit 1; fi
echo "PASS: $count answers of cetta-lean and cetta-proofs are those of cetta, and $misused wrong uses are rejected"
