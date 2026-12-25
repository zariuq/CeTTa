#!/usr/bin/env python3
"""System clocks, notifications and command-line argument queries.

system:wall-time-ns must be an integer within a second of time.time_ns().
system:cpu-time-ns is the processor time the process has used: positive
(starting the runtime costs some), not decreasing, and no more than the
process's whole run on every processor; a wall clock would exceed that by
decades. system:instructions counts from its first reading, so that reading
is small (far below the millions starting the runtime costs) and the next
is larger; where the platform has no counter, both readings are the same
(system:os-error errno message).
system:notify sends its text as one datagram to $NOTIFY_SOCKET, the systemd
notify protocol: the text must arrive byte for byte at a path socket and at
an abstract one (@name). Unset or empty, the variable gives False and nothing
is sent. A missing socket, a path that is not a socket and an address too
long for a socket give (system:os-error errno message) with Python's errno
and strerror. A manager that never reads must not stall the caller: sending
past its queue gives EAGAIN, promptly. A text that is empty or not text is
refused as an argument error. The socket is the engine's own: a program it
starts does not inherit $NOTIFY_SOCKET, the program's environment no longer
has it, and the engine still notifies through it, also renewing the watchdog
while it waits for a child or for I/O."""
import errno
import os
import socket
import subprocess
import sys
import tempfile
import time

from engine_features import languages

LANES = (("he", "extended"), ("he", "he-compat"), ("he", "he-dtt"),
         ("petta", "extended"), ("prime", None))


def command(binary, lane, lines):
    dialect, profile = lane
    library = "(library system)" if dialect == "petta" else "system"
    profile_flags = ["--profile", profile] if profile else []
    args = [binary, "--lang", dialect, *profile_flags, "-e", f"!(import! &self {library})"]
    for line in lines:
        args += ["-e", "!" + line]
    return args


def answers(binary, lane, lines, environment, timeout=60):
    """One answer per line, written as PeTTa writes it."""
    env = {key: value for key, value in os.environ.items() if key != "NOTIFY_SOCKET"}
    env.update(environment)
    started = time.monotonic()
    proc = subprocess.run(command(binary, lane, lines), capture_output=True, text=True,
                          env=env, timeout=timeout)
    elapsed = time.monotonic() - started
    if proc.returncode != 0:
        raise AssertionError(f"{lane}: exited {proc.returncode}: {proc.stderr[-400:]}")
    out = []
    for text in proc.stdout.splitlines()[1:]:
        if text.startswith("[") and text.endswith("]"):
            text = text[1:-1]
        out.append({"True": "true", "False": "false"}.get(text, text))
    return out, elapsed


def os_error(code):
    return f'(system:os-error {code} "{os.strerror(code)}")'


def receiver(address):
    sock = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
    sock.bind(address)
    sock.settimeout(5)
    return sock


def check(binary, lane, work, failures):
    dialect, profile = lane
    label = profile if dialect == "he" else dialect
    def expect(what, lines, environment, wanted):
        got, _ = answers(binary, lane, lines, environment)
        if got != wanted:
            failures.append((label, what, got, wanted))

    before = time.time_ns()
    got, _ = answers(binary, lane, ["(system:wall-time-ns)"], {})
    after = time.time_ns()
    if len(got) != 1 or not got[0].lstrip("-").isdigit() or \
            not before - 10 ** 9 <= int(got[0]) <= after + 10 ** 9:
        failures.append((label, "wall-time-ns", got, (before, after)))

    got, elapsed = answers(binary, lane, ["(system:cpu-time-ns)", "(system:cpu-time-ns)"], {})
    bound = elapsed * 10 ** 9 * (os.cpu_count() or 1)
    if len(got) != 2 or not all(value.isdigit() for value in got) or \
            not 0 < int(got[0]) <= int(got[1]) <= bound:
        failures.append((label, "cpu-time-ns", got, bound))

    got, _ = answers(binary, lane, ["(system:instructions)", "(system:instructions)"], {})
    counted = len(got) == 2 and all(value.isdigit() for value in got) and \
        int(got[0]) < 10 ** 6 and int(got[0]) < int(got[1])
    refused = len(got) == 2 and got[0] == got[1] and got[0].startswith("(system:os-error ")
    if not (counted or refused):
        failures.append((label, "instructions", got, "a fresh count, then a larger one"))

    expect("unset", ['(system:notify "READY=1")'], {}, ["false"])
    expect("empty", ['(system:notify "READY=1")'], {"NOTIFY_SOCKET": ""}, ["false"])

    path = os.path.join(work, f"{label}.sock")
    text = "STATUS=Gödel ready\nREADY=1"
    literal = '"' + text.replace("\n", "\\n") + '"'
    with receiver(path) as sock:
        expect("path socket", [f"(system:notify {literal})"],
               {"NOTIFY_SOCKET": path}, ["true"])
        try:
            data = sock.recv(4096)
        except socket.timeout:
            data = None
        if data != text.encode():
            failures.append((label, "path datagram", data, text.encode()))
    os.unlink(path)

    name = f"cetta-notify-{os.getpid()}-{label}"
    with receiver("\0" + name) as sock:
        expect("abstract socket", ['(system:notify "WATCHDOG=1")'],
               {"NOTIFY_SOCKET": "@" + name}, ["true"])
        try:
            data = sock.recv(4096)
        except socket.timeout:
            data = None
        if data != b"WATCHDOG=1":
            failures.append((label, "abstract datagram", data, b"WATCHDOG=1"))

    path = os.path.join(work, f"{label}-private.sock")
    seen = os.path.join(work, f"{label}-child.txt")
    probe = os.path.join(work, "probe.sh")
    with open(probe, "w", encoding="utf-8") as file:
        file.write('printf %s "${NOTIFY_SOCKET-unset}" > "$1"\n')
    proc = "(library proc)" if dialect == "petta" else "proc"
    with receiver(path) as sock:
        got, _ = answers(binary, lane, [f"(import! &self {proc})",
                                        f'(proc:run ("sh" "{probe}" "{seen}") "." inherit 10000 0)',
                                        '(system:getenv-or-default "NOTIFY_SOCKET" "unset")',
                                        '(system:notify "READY=1")'], {"NOTIFY_SOCKET": path})
        datagrams = []
        sock.settimeout(1)
        try:
            while True:
                datagrams.append(sock.recv(4096))
        except socket.timeout:
            pass
    os.unlink(path)
    child = open(seen, encoding="utf-8").read() if os.path.exists(seen) else None
    if child != "unset":
        failures.append((label, "a child inherits the socket", child, "unset"))
    if got[-2:-1] not in (['"unset"'], ["unset"]):
        failures.append((label, "the program's environment keeps the socket", got[-2:-1], '"unset"'))
    if got[-1:] != ["true"] or datagrams[-1:] != [b"READY=1"] or b"WATCHDOG=1" not in datagrams[:-1]:
        failures.append((label, "the engine notifies and renews while it waits",
                         (got[-1:], datagrams), (["true"], "WATCHDOG=1 during the wait, then READY=1")))

    if dialect == "petta":
        path = os.path.join(work, "petta-io.sock")
        log = os.path.join(work, "petta-io.log")
        wait = ('(case (io:submit (proc:request ("sleep" "0.2") "." inherit 5000 "' + log + '" "' + log + '")) '
                '(((io:pending $id) (io:wait $id 5000)) ($other $other)))')
        with receiver(path) as sock:
            got, _ = answers(binary, lane, ["(import! &self (library io))", "(import! &self (library proc))", wait],
                             {"NOTIFY_SOCKET": path})
            datagrams = []
            sock.settimeout(1)
            try:
                while True:
                    datagrams.append(sock.recv(4096))
            except socket.timeout:
                pass
        os.unlink(path)
        if b"WATCHDOG=1" not in datagrams:
            failures.append((label, "the engine renews while it waits for I/O", (got[-1:], datagrams), "WATCHDOG=1"))

    missing = os.path.join(work, "missing", "notify.sock")
    expect("missing socket", ['(system:notify "READY=1")'], {"NOTIFY_SOCKET": missing},
           [os_error(errno.ENOENT)])
    plain = os.path.join(work, "plain-file")
    open(plain, "w").close()
    expect("not a socket", ['(system:notify "READY=1")'], {"NOTIFY_SOCKET": plain},
           [os_error(errno.ECONNREFUSED)])
    expect("address too long", ['(system:notify "READY=1")'],
           {"NOTIFY_SOCKET": "/" + "x" * 200}, [os_error(errno.ENAMETOOLONG)])

    path = os.path.join(work, f"{label}-full.sock")
    count = 4000
    with receiver(path):
        got, elapsed = answers(binary, lane, ['(system:notify "WATCHDOG=1")'] * count,
                               {"NOTIFY_SOCKET": path})
    os.unlink(path)
    sent = got.count("true")
    full = got.count(os_error(errno.EAGAIN))
    if len(got) != count or sent == 0 or full == 0 or sent + full != count or \
            got[:sent] != ["true"] * sent:
        failures.append((label, "full queue", f"{sent} sent, {full} EAGAIN of {len(got)}",
                         "sends, then EAGAIN"))
    if elapsed > 30:
        failures.append((label, "full queue waits", elapsed, "under 30 s"))

    for what, argument in (("empty text", '""'), ("number", "5")):
        got, _ = answers(binary, lane, [f"(system:notify {argument})"], {})
        if len(got) != 1 or "expected a nonempty notification text" not in got[0]:
            failures.append((label, what, got, "an argument error"))
    return 18 if dialect == "petta" else 17


def check_he_arguments(binary, work, failures):
    script = os.path.join(work, "argv.metta")
    with open(script, "w", encoding="utf-8") as file:
        file.write("""!(import! &self system)
!(system:has-args)
!(system:argc)
!(system:args)
!(system:arg 0)
!(system:arg 1)
""")
    wanted = ["[()]", "[True]", "[2]", "[(first second)]", "[first]", "[second]"]
    profiles = ("he-compat", "he-dtt", "extended")
    for profile in profiles:
        result = subprocess.run(
            [binary, "--lang", "he", "--profile", profile, script, "first", "second"],
            capture_output=True, text=True, timeout=30,
        )
        got = result.stdout.splitlines()
        if result.returncode or got != wanted:
            failures.append((profile, "arguments", got, wanted))
    return len(profiles)


def main():
    binary = os.path.abspath(sys.argv[1])
    failures, checked = [], 0
    lanes = [lane for lane in LANES if lane[0] in languages(binary)]
    with tempfile.TemporaryDirectory(prefix="system-host-") as work:
        for lane in lanes:
            try:
                checked += check(binary, lane, work, failures)
            except (AssertionError, subprocess.TimeoutExpired) as error:
                failures.append(("/".join(part for part in lane if part),
                                 "run", str(error)[:300], "an answer"))
        try:
            checked += check_he_arguments(binary, work, failures)
        except subprocess.TimeoutExpired as error:
            failures.append(("he", "arguments", str(error)[:300], "an answer"))
    for dialect, what, got, wanted in failures[:20]:
        print(f"MISMATCH {dialect} {what}\n  got    {got!r}\n  wanted {wanted!r}")
    print(f"system-host: {checked} cases in {len(lanes)} profile and dialect lanes, {len(failures)} mismatches")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
