#!/bin/sh
# link.sh TOOLCHAIN OUT CC OBJECT...: a Lean toolchain in OUT/toolchain whose program `lean` asks our kernel.
# Most of the rest are links into TOOLCHAIN. OBJECT... are the objects of cetta-lean.
set -eu
[ -x "$1/bin/leanc" ] || { echo 'Set LEAN_TOOLCHAIN to a release of Lean 4.36, 4.37 or 4.38, as elan installs it' >&2; exit 2; }
lean=$(cd "$1" && pwd) out=$2 cc=$3; shift 3
case $("$lean/bin/lean" --short-version) in
4.36.*|4.37.*|4.38.*) ;;
*) echo "$lean is Lean $("$lean/bin/lean" --short-version), and this program is written for 4.36 to 4.38" >&2; exit 2;;
esac
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out/lib" "$out/toolchain/bin"
out=$(cd "$out" && pwd)

# Our kernel as one object. All of its names but these few stay inside, for Lean has functions of the same names.
for part in judge objects compare facts; do
	$cc -O2 -std=c11 -D_GNU_SOURCE -Isrc -I. -Inative -Inative/tcalc -I"$lean/include" -c "$here/$part.c" -o "$out/$part.o"
done
# Up to 4.37 a release has GMP, and Lean's large numbers go through it. Later ones have none, and our kernel brings its own.
gmp=
case $("$lean/bin/lean" --short-version) in
4.36.*|4.37.*) ;;
*) gmp=$($cc -print-file-name=libgmp.a)
   [ -f "$gmp" ] || { echo 'the static library of GMP (libgmp.a) is needed for this release of Lean' >&2; exit 2; };;
esac
ld -r -o "$out/kernel.all.o" "$out/judge.o" "$out/objects.o" "$out/compare.o" "$out/facts.o" --start-group "$@" $gmp --end-group
printf '%s\n' cetta_lean_judge cetta_lean_forget cetta_lean_compare cetta_mentioned lean_facts_open > "$out/names"
objcopy --keep-global-symbols="$out/names" "$out/kernel.all.o" "$out/kernel.o"
rm -f "$out/kernel.all.o"

# Lean's own kernel stays reachable, under other names.
objcopy --redefine-sym lean_elab_add_decl=lean_elab_add_decl_stock "$lean/lib/lean/libleancpp.a" "$out/lib/libleancpp.a"
"$lean/bin/lean" --root="$here" -c "$out/CettaKernel.c" "$here/CettaKernel.lean"
version=$(sha256sum "$out/kernel.o" | cut -c1-32)
$cc -O2 -fPIC -I"$lean/include" -DKERNEL_VERSION="\"$version\"" -c "$here/host.c" -o "$out/host.o"
LEAN_CC=$cc "$lean/bin/leanc" -O2 -rdynamic "$out/host.o" "$out/CettaKernel.c" "$out/kernel.o" \
	-L"$out/lib" -L"$lean/lib" -fuse-ld=lld -B"$lean/bin" -o "$out/lean.new"

for part in "$lean"/*; do
	[ "${part##*/}" = bin ] || ln -sfn "$part" "$out/toolchain/${part##*/}"
done
# Lake and leanc look for `lean` beside the place where they really are. So these two are copies.
for program in "$lean"/bin/*; do
	case ${program##*/} in
	lean) ;;
	lake|leanc) rm -f "$out/toolchain/bin/${program##*/}"; cp "$program" "$out/toolchain/bin/";;
	*) ln -sf "$program" "$out/toolchain/bin/${program##*/}";;
	esac
done
# What another kernel has checked does not count for this one.
rm -rf "$out/toolchain/checked"
mv -f "$out/lean.new" "$out/toolchain/bin/lean"
