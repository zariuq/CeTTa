#!/bin/sh
# limit_processor_time.sh SECONDS COMMAND...: run COMMAND, ended when it has used
# that much processor time, with status 124 as from timeout(1). One that hangs
# without using any ends after twenty times as long.
seconds=$1; shift
ulimit -t "$seconds" || exit 125
timeout "$((20 * seconds))" "$@"
status=$?
# The limit ends a process with SIGKILL, which leaves no core. Others may kill
# as well, so what it used decides. A subshell would see only its own times.
if [ "$status" -eq 137 ]; then
    kept=$(mktemp) && times > "$kept"
    used=$(awk 'NR == 2 { split($1, u, "m"); split($2, s, "m"); print int(60 * (u[1] + s[1]) + u[2] + s[2]) }' "$kept"); rm -f "$kept"
    [ "$((used + 1))" -ge "$seconds" ] && exit 124
fi
exit "$status"
