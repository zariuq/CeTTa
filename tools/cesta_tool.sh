#!/bin/bash
# The compiler cache and the Transform core export depend on the same files.
# Only the host compiler and this recipe also affect the cache key.
set -euo pipefail
export LC_ALL=C

host_make() {
    env -u MAKEFLAGS -u MFLAGS -u MAKELEVEL -u MAKEOVERRIDES -u MAKEFILES \
        make --no-print-directory -s -C "$@"
}

inputs() {
    host_make "$1" compiler-inputs
}

tool_id() {
    local src=$1 cc=$2 compiler manifest
    local -a files
    compiler=$(command -v -- "$cc")
    manifest=$(inputs "$src")
    mapfile -t files <<< "$manifest"
    {
        (cd "$src" && sha256sum -- "${files[@]}") || return 1
        sha256sum < "$0"
        sha256sum < "$compiler"
        "$cc" --version
        "$cc" -dumpmachine
    } | sha256sum | cut -c1-20
}

case ${1:-} in
inputs)
    inputs "$2"
    ;;
tool-id)
    tool_id "$2" "$3"
    ;;
build)
    src=$2 out=$3 key=$4 cc=${CESTA_NATIVE_CC:-gcc}
    current() {
        test -x "$out" && test -f "$out.identity" && \
            test "$(head -n 1 "$out.identity")" = "$key" && \
            test "$(tail -n 1 "$out.identity")" = "$(sha256sum "$out" | cut -d ' ' -f1)"
    }
    current && exit 0
    dir=$(dirname "$out")
    mkdir -p "$dir"
    if command -v flock >/dev/null 2>&1; then
        exec 9>"$out.lock"
        flock 9
        current && exit 0
    fi
    work=$(mktemp -d "$dir/build.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    work=$(cd "$work" && pwd -P)
    echo "building the Cesta tool from $src" >&2
    inputs "$src" | tar -C "$src" -cf - -T - | tar -C "$work" -xf -
    # Do not publish a compiler under the previous revision's name during an edit.
    if [[ $(tool_id "$work" "$cc") != "$key" ]]; then
        echo 'Cesta sources changed during bootstrap. Run make again.' >&2
        exit 1
    fi
    if ! host_make "$work" -j"${CESTA_TOOL_JOBS:-2}" build/cesta CC="$cc" CPPFLAGS= \
            CFLAGS="-O2 -g -ffile-prefix-map=$work=cesta" >"$work/build.log" 2>&1; then
        tail -n 40 "$work/build.log" >&2
        echo "building the Cesta tool from $src failed" >&2
        exit 1
    fi
    { printf '%s\n' "$key"; sha256sum < "$work/build/cesta" | cut -d ' ' -f1; } > "$work/identity"
    mv -f "$work/build/cesta" "$out"
    mv -f "$work/identity" "$out.identity"
    ;;
*)
    echo "usage: cesta_tool.sh inputs SOURCE | tool-id SOURCE CC | build SOURCE OUTPUT ID" >&2
    exit 2
    ;;
esac
