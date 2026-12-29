#!/bin/sh
# The fixture specifies the reference state graph, including visit counts.
# Automatic scheduling has its own differential checks in tests/oslf.
bin=$1; shift
if [ $# -eq 2 ]; then exec "$bin" --lang tcalc --no-oslf-schedule --profile "$1" "$2"; fi
exec "$bin" --lang tcalc --no-oslf-schedule "$1"
