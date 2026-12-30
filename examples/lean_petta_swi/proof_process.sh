# A worker thread may report a fatal fault as the main thread exits
# with a normal status. Keep the diagnostic and withhold the verdict.
# Each calling process owns its working directory and runs one child at a time.
run_proof_engine() (
    result=0
    "$@" 2>"$WORKDIR/engine.err" || result=$?
    if [ -s "$WORKDIR/engine.err" ]; then
        cat "$WORKDIR/engine.err" >&2 || exit 3
        LC_ALL=C grep -Eiq '^[[:space:]]*(error:|fatal([[:space:]]|:)|\[fatal error|segmentation fault|aborted|received fatal signal)' \
            "$WORKDIR/engine.err" && exit 3
        [ "$?" -eq 1 ] || exit 3
    fi
    exit "$result"
)

# Both translated routes start the same PeTTa entry point with the same
# library prelude. Only the Prolog interpreter changes.
run_translated_petta() {
    case "$1" in
        swi)
            run_proof_engine sh "$PETTA_DIR/run.sh" --silent "$2"
            ;;
        cetta-prolog)
            run_proof_engine "$CETTA_BIN" --lang prolog --profile swi \
                "$PETTA_DIR/src/main.pl" -- --silent "$2"
            ;;
        *)
            echo "unknown PeTTa host $1" >&2
            return 2
            ;;
    esac
}
