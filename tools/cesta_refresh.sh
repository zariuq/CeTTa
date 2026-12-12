#!/bin/sh
# Prepare a copy of the latest Cesta as a candidate for cesta/; promotion
# follows qualification.
#
#   cesta_refresh.sh REPOSITORY REVISION DESTINATION
#
# Qualify the candidate before promoting it with cesta_refresh.py.
set -eu
exec python3 "$(dirname "$0")/cesta_refresh.py" prepare "$@"
