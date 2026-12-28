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
