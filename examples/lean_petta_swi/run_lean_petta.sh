#!/bin/sh
# Run CeTTa's unmodified PeTTa Lean kernel (lib/lean_search.metta and
# lib/lean_check.metta) on native CeTTa PeTTa or the stable-fixed
# PeTTa translator running on SWI-Prolog or CeTTa Prolog.
# Use both for SWI-PeTTa and native PeTTa, or all to include CeTTa Prolog.
# Multi-runtime searches replay every stream on every other host.
#
# Exit status contract:
#   0  only if every started run printed a complete single-line `(Verified N ...)`
#      verdict with exit 0 and every replay agreed on N and the axioms.
#   1  if every started run found the export invalid (`(Invalid N ...)` with exit 1,
#      excluding `(Invalid 0 (Unread ...))`) and agreed on the exact verdict line
#      across the requested readers and their cross-replays.
#   2  otherwise (Declined, Unproved, Unread, Failed, signals, mktemp failure,
#      malformed/missing verdict, invalid CLI arguments, or any disagreement).
#
# Usage:
#   examples/lean_petta_swi/run_lean_petta.sh [--runtime cetta|swi|cetta-prolog|both|all] \
#       [--budget 155000] [--policy open|standard|sealed] [--petta-dir PATH] [--cetta FILE] \
#       [--conversion derivable|release] [--opaque-by-declaration] [--witnesses FILE] EXPORT.ndjson
#
# With --opaque-by-declaration an admitted opaque binary Nat operation
# on literal inputs stays neutral even if a host computes by name.
# A numeral or a nullary constructor of a nonrecursive enumeration
# without eta cannot be that application. One typed alias may expose
# the opaque name. The selected axiom policy still applies.
# Without this option a matching host result leaves that claim open.
# Conversion defaults to derivable. The release policy declines
# primitive powers and left shifts beyond the standard 64-bit limits
# and selected reflexivity paths involving hidden proof arguments
# or partial constructors. It covers these observations only.
# A policy decline leaves the declaration undecided.
# The default is open. Standard permits the three checked library axioms,
# and sealed excludes every axiom. The same choice governs fresh replay.
set -u

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd) || exit 2

RUNTIME=both
BUDGET=155000
POLICY=open
POLICY_SET=no
CONVERSION=derivable
CONVERSION_SET=no
OPAQUE_BY_DECLARATION=no
PETTA_DIR="${PETTA_DIR:-$REPO_ROOT/../PeTTa}"
CETTA_BIN="${CETTA_BIN:-$REPO_ROOT/cetta}"
WITNESSES=""
EXPORT=""

need_arg() {
    if [ "$2" -lt 2 ]; then
        echo "missing argument for $1" >&2
        exit 2
    fi
}

while [ $# -gt 0 ]; do
    case "$1" in
        --runtime)   need_arg "$1" $#; RUNTIME="$2"; shift 2 ;;
        --budget)    need_arg "$1" $#; BUDGET="$2"; shift 2 ;;
        --policy)
            need_arg "$1" "$#"
            if [ "$POLICY_SET" = yes ]; then
                echo "duplicate --policy" >&2
                exit 2
            fi
            case "$2" in
                open|standard|sealed) POLICY="$2"; POLICY_SET=yes; shift 2 ;;
                *) echo "unknown policy (expected open, standard, or sealed)" >&2; exit 2 ;;
            esac
            ;;
        --conversion)
            need_arg "$1" "$#"
            if [ "$CONVERSION_SET" = yes ]; then
                echo "duplicate --conversion" >&2
                exit 2
            fi
            case "$2" in
                derivable|release) CONVERSION="$2"; CONVERSION_SET=yes; shift 2 ;;
                *) echo "unknown conversion (expected derivable or release)" >&2; exit 2 ;;
            esac
            ;;
        --opaque-by-declaration)
            if [ "$OPAQUE_BY_DECLARATION" = yes ]; then
                echo "duplicate --opaque-by-declaration" >&2
                exit 2
            fi
            OPAQUE_BY_DECLARATION=yes
            shift
            ;;
        --petta-dir) need_arg "$1" $#; PETTA_DIR="$2"; shift 2 ;;
        --cetta)     need_arg "$1" $#; CETTA_BIN="$2"; shift 2 ;;
        --witnesses) need_arg "$1" $#; WITNESSES="$2"; shift 2 ;;
        -h|--help)
            sed -n '2,/^set -u/{ /^#/p; }' "$0"
            exit 0
            ;;
        --)
            shift
            break
            ;;
        -*)
            echo "unknown option: $1" >&2
            exit 2
            ;;
        *)
            if [ -n "$EXPORT" ]; then
                echo "unexpected extra argument: $1" >&2
                exit 2
            fi
            EXPORT="$1"
            shift
            ;;
    esac
done

if [ $# -gt 0 ]; then
    if [ -n "$EXPORT" ] || [ $# -gt 1 ]; then
        echo "unexpected extra arguments: $*" >&2
        exit 2
    fi
    EXPORT="$1"
fi

if [ -z "$EXPORT" ]; then
    echo "usage: $0 [--runtime cetta|swi|cetta-prolog|both|all] [--budget N] [--policy NAME] [--conversion NAME] [--opaque-by-declaration] [--witnesses FILE] EXPORT.ndjson" >&2
    exit 2
fi

POLICY_FORM="\"$POLICY\""
if [ "$OPAQUE_BY_DECLARATION" = yes ]; then
    POLICY_FORM="(OpaqueByDeclaration $POLICY_FORM)"
fi
if [ "$CONVERSION" = release ]; then
    POLICY_FORM="(ByRelease $POLICY_FORM)"
fi

case "$BUDGET" in
    ''|0*|*[!0-9]*)
        echo "invalid --budget (expected positive integer): $BUDGET" >&2
        exit 2
        ;;
esac

case "$RUNTIME" in
    swi|cetta|cetta-prolog|both|all) ;;
    *)
        echo "unknown --runtime: $RUNTIME (expected cetta, swi, cetta-prolog, both, or all)" >&2
        exit 2
        ;;
esac

resolve_path() {
    dir=$(dirname -- "$1") || return 1
    base=$(basename -- "$1") || return 1
    if [ -d "$dir" ]; then
        abs_dir=$(CDPATH= cd -- "$dir" && pwd) || return 1
        printf '%s/%s' "$abs_dir" "$base"
    else
        printf '%s' "$1"
    fi
}

EXPORT_ABS=$(resolve_path "$EXPORT") || exit 2
WITNESS_ABS=""
if [ -n "$WITNESSES" ]; then
    WITNESS_ABS=$(resolve_path "$WITNESSES") || exit 2
fi

metta_escape() {
    printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g'
}

REPO_ESC=$(metta_escape "$REPO_ROOT") || exit 2
EXPORT_ESC=$(metta_escape "$EXPORT_ABS") || exit 2

. "$SCRIPT_DIR/proof_process.sh" || exit 2
WORKDIR=$(mktemp -d) || exit 2
cleanup() {
    rm -rf "$WORKDIR"
}
trap cleanup EXIT
trap 'cleanup; exit 2' INT TERM HUP

is_verified_verdict() {
    # The kernel checks the format. A zero count also requires a
    # single input record and cannot carry an assumption list.
    if [ "$1" = '(Verified 0)' ]; then
        [ -f "$EXPORT_ABS" ] && awk 'NR > 1 { exit 1 } END { if (NR != 1 || !NF) exit 1 }' "$EXPORT_ABS"
        return
    fi
    if [ "$POLICY" != open ]; then
        printf '%s\n' "$1" | grep -Eq '^\(Verified [1-9][0-9]*\)$'
        return
    fi
    printf '%s\n' "$1" | grep -Eq '^\(Verified [1-9][0-9]*( \(Assuming .+\))?\)$'
}

is_invalid_verdict() {
    case "$1" in
        '(Invalid 0 (Unread '*) return 1 ;;
    esac
    printf '%s\n' "$1" | grep -Eq '^\(Invalid [0-9]+ (End|InvalidUtf8|\(InvalidUtf8 [0-9]+\)|".*")\)$'
}

is_policy_decline() {
    [ "$1" -eq 2 ] || return 1
    if [ "$POLICY" != open ] &&
        printf '%s\n' "$2" | grep -Eq '^\(Declined [0-9]+ \(AxiomPolicy \(.+\)\)\)$'; then
        return 0
    fi
    [ "$CONVERSION" = release ] &&
        printf '%s\n' "$2" | grep -Eq '^\(Declined [0-9]+ \(Conversion (PowerCount|PowerSize|ShiftSize|ProofMajor|PartialConstructor)\)\)$'
}

last_nonempty_line() {
    awk 'NF { last = $0 } END { print last }' "$1"
}

nonempty_line_count() {
    awk 'NF { n++ } END { print n + 0 }' "$1"
}

classify_run() {
    rc="$1"
    verdict="$2"
    nlines="$3"
    require_single="$4"
    if [ "$require_single" = 1 ] && [ "$nlines" -ne 1 ]; then
        echo 2
        return
    fi
    if [ "$rc" -eq 0 ] && is_verified_verdict "$verdict"; then
        echo 0
    elif [ "$rc" -eq 1 ] && is_invalid_verdict "$verdict"; then
        echo 1
    else
        echo 2
    fi
}

run_reader() (
    cd "$REPO_ROOT" || exit 2
    case "$1" in
        swi|cetta-prolog)
            tmp="$WORKDIR/run.metta"
            printf '%s\n' "!(import! &self \"$REPO_ESC/lib/petta/swi_stdlib_shim.metta\")
!(swi:foreground-gc)
!(swi:set-entry-dir \"$REPO_ESC\")" "$2" > "$tmp" || exit 2
            run_translated_petta "$1" "$tmp"
            ;;
        cetta)
            run_proof_engine "$CETTA_BIN" --lang petta --no-results -e "$2"
            ;;
        *) exit 2 ;;
    esac
)

run_search() {
    run_reader "$1" "!(import! &self \"lib/lean_search.metta\")
!(search:main-with $POLICY_FORM \"$EXPORT_ESC\" $BUDGET $2)"
}

# An external file can include a final diagnosis or a verdict. The general
# replay source also reports filesystem errors and invalid UTF-8 by line.
run_saved() {
    wfile_esc=$(metta_escape "$WITNESS_ABS") || return 2
    run_reader "$1" "!(import! &self \"lib/lean_check.metta\")
!(check:main-with $POLICY_FORM \"$EXPORT_ESC\" \"$wfile_esc\")"
}

# A completed search has exactly one final verdict. The files below contain
# just the preceding messages, consumed in order by the receiving checker.
run_transcript() {
    run_reader "$1" "!(import! &self \"lib/lean_replay.metta\")
!(stream-check:main-with $POLICY_FORM \"$EXPORT_ESC\")" < "$2"
}

run_single() {
    engine="$1"
    out="$WORKDIR/$engine.out"
    if [ -n "$WITNESS_ABS" ]; then
        run_saved "$engine" > "$out"
    else
        run_search "$engine" false > "$out"
    fi
    rc=$?
    cat "$out" || exit 2
    verdict=$(last_nonempty_line "$out") || exit 2
    nlines=$(nonempty_line_count "$out") || exit 2
    exit "$(classify_run "$rc" "$verdict" "$nlines" 1)"
}

case "$RUNTIME" in
    swi|cetta|cetta-prolog) run_single "$RUNTIME" ;;
    both) set -- swi cetta ;;
    all)  set -- swi cetta cetta-prolog ;;
esac

engine_name() {
    case "$1" in
        swi) echo SWI ;;
        cetta) echo CeTTa ;;
        cetta-prolog) echo CeTTa-Prolog ;;
    esac
}

# Search once per selected runtime. A saved witness is already an
# independent input and each checker must report just its verdict.
first=$1
agreed=yes
for engine in "$@"; do
    out="$WORKDIR/$engine.out"
    if [ -n "$WITNESS_ABS" ]; then
        run_saved "$engine" > "$out"
        rc=$?
        single=1
    else
        run_search "$engine" true > "$out"
        rc=$?
        single=0
    fi
    verdict=$(last_nonempty_line "$out") || exit 2
    nlines=$(nonempty_line_count "$out") || exit 2
    status=$(classify_run "$rc" "$verdict" "$nlines" "$single")
    label=$(engine_name "$engine")
    if [ "$engine" != cetta-prolog ]; then label="$label-PeTTa"; fi
    printf '%-11s rc=%d  %s\n' "$label" "$rc" "$verdict" || exit 2
    if [ "$engine" = "$first" ]; then
        first_rc=$rc
        first_verdict=$verdict
        first_status=$status
    elif [ "$status" -ne "$first_status" ] || [ "$rc" -ne "$first_rc" ] ||
         [ "$verdict" != "$first_verdict" ]; then
        agreed=no
    fi
done
if [ "$agreed" != yes ]; then
    echo "DISAGREEMENT on verdict between runtimes" >&2
    exit 2
fi
if [ -n "$WITNESS_ABS" ]; then exit "$first_status"; fi
# A negative result can require a checked prefix and a counterexample. Policy
# declines also replay their prefix, retaining the undecided exit status.
if [ "$first_status" -eq 2 ] && ! is_policy_decline "$first_rc" "$first_verdict"; then
    exit 2
fi

same=yes
for engine in "$@"; do
    sed '$d' "$WORKDIR/$engine.out" > "$WORKDIR/$engine.witnesses" || exit 2
    if ! cmp -s "$WORKDIR/$first.witnesses" "$WORKDIR/$engine.witnesses"; then
        same=no
    fi
done
if [ "$same" = yes ]; then
    echo "Witness stream: BYTE-EXACT MATCH ($(wc -l < "$WORKDIR/$first.witnesses") lines)" || exit 2
else
    echo "Witness stream: differs in wording (replaying across runtimes)" || exit 2
fi

# Each ordered pair gets a fresh checker process, even for equal streams.
# Continue after a mismatch to show which directions disagreed.
for writer in "$@"; do
    for reader in "$@"; do
        if [ "$reader" = "$writer" ]; then continue; fi
        out="$WORKDIR/replay.out"
        run_transcript "$reader" "$WORKDIR/$writer.witnesses" > "$out"
        rc=$?
        verdict=$(last_nonempty_line "$out") || exit 2
        nlines=$(nonempty_line_count "$out") || exit 2
        printf 'Cross-replay %s->%s (rc=%d): %s\n' "$(engine_name "$writer")" \
            "$(engine_name "$reader")" "$rc" "$verdict" || exit 2
        if [ "$nlines" -ne 1 ] || [ "$rc" -ne "$first_rc" ] ||
           [ "$verdict" != "$first_verdict" ]; then
            agreed=no
        fi
    done
done
if [ "$agreed" != yes ]; then
    echo "CROSS-REPLAY MISMATCH or FAILURE" >&2
    exit 2
fi
exit "$first_status"
