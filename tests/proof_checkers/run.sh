#!/bin/sh
set -eu
if [ "$#" -lt 3 ]; then
    echo "usage: run.sh CETTA PROGRAMS NAME ..." >&2
    exit 2
fi
exec python3 -B "$(dirname "$0")/check_typed_images.py" "$@"
