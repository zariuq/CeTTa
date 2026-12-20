#!/bin/sh
# The compiled modules' cache keyed by the compiled host's identity.  A program imports a module m;
#   1. a cold cache gets one entry, named by the SHA-256 of the identity, m's path and m's text;
#   2. an entry under that name is what the import reads: the image of another module (word = "stale")
#      put there is run instead of m;
#   3. the same image under the name another identity gives (the host's source composition, which named
#      entries before) is not read: m is compiled afresh.
#   sh check_python_cache_identity.sh BIN IDENTITY-FILE HOST-WIRE WORKDIR
set -eu
BIN=$1; ID=$(cat "$2"); OLD=$(sed -n 's/^; source-composition-sha256 //p' "$3"); W=$(mktemp -d "$4/py-cache-identity.XXXXXX"); W=$(cd "$W" && pwd)
trap 'rm -rf -- "$W"' EXIT
fail() { echo "FAIL: test-python-cache-identity: $*"; exit 1; }
[ -n "$ID" ] && [ -n "$OLD" ] && [ "$ID" != "$OLD" ] || fail "no identity, or the identity is the source composition"
mkdir -p "$W/prog" "$W/other" "$W/c1" "$W/c2" "$W/c3" "$W/c4"
printf 'import m\nprint(m.word)\n' > "$W/prog/main.py"
printf 'word = "fresh"\n' > "$W/prog/m.py"
printf 'import m\nprint(m.word)\n' > "$W/other/main.py"
printf 'word = "stale"\n' > "$W/other/m.py"
ROOT=$(pwd)
run() { (cd "$W/$1" && CETTA_PY_CACHE_DIR="$W/$2" "$ROOT/$BIN" --lang python main.py); }
BIN=${BIN#./}
out=$(run prog c1) || fail "the program failed"
[ "$out" = fresh ] || fail "the program printed $out"
entry=$(cd "$W/c1" && ls *.code)
[ "$(echo "$entry" | wc -l)" = 1 ] || fail "a cold cache got $(echo "$entry" | wc -l) entries"
key() { { printf '%s\n%s\n' "$1" "$2"; cat "$W/prog/$2"; } | sha256sum | cut -c1-64; }
path=m.py   # as the import names it: the program's directory is the current one
[ "$entry" = "$(key "$ID" "$path").code" ] || fail "the entry $entry is not named by the identity, the path and the text"
run other c2 > /dev/null || fail "the other program failed"
stale=$(cd "$W/c2" && ls *.code)
cp "$W/c2/$stale" "$W/c3/$(key "$ID" "$path").code"
[ "$(run prog c3)" = stale ] || fail "an entry under the identity's name was not read"
cp "$W/c2/$stale" "$W/c4/$(key "$OLD" "$path").code"
[ "$(run prog c4)" = fresh ] || fail "an entry under another identity's name was read"
echo "PASS: test-python-cache-identity: an imported module's cache entry is named by the compiled host's identity, read under it, and missed under another"
