#!/usr/bin/env python3
"""What large answers took goes back to the system when the service is idle.

check_space_service_memory.py SPACE_SERVICE

A store holds some rows. Several answers with all of them are held at once, and
then let go. Two seconds later the service must not hold more than a quarter of
what they took. Skipped where the C library cannot give memory back.
"""
import atexit
import importlib.util
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("space_service_client", ROOT / "tools/space_service_client.py")
csp = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = csp
spec.loader.exec_module(csp)
Client, S, E, Var = csp.Client, csp.S, csp.E, csp.Var

SERVICE = str(Path(sys.argv[1]).resolve())
ROWS, ANSWERS, LIMIT = 30000, 12, 0.25

if platform.libc_ver()[0] != "glibc" or not Path("/proc/self/statm").exists():
    print("SKIP: space service memory: no glibc")
    raise SystemExit(0)

STARTED = []


def stop_started():
    for process in STARTED:
        if process.poll() is None:
            process.kill()
            process.wait()


atexit.register(stop_started)
signal.signal(signal.SIGTERM, lambda signum, frame: sys.exit(128 + signum))


def resident(process):
    for line in Path("/proc/%d/status" % process.pid).read_text().splitlines():
        if line.startswith("VmRSS:"):
            return int(line.split()[1]) / 1024
    raise SystemExit("FAIL: the service is gone")


with tempfile.TemporaryDirectory(prefix="cetta-memory-") as directory:
    socket = str(Path(directory) / "s.sock")
    process = subprocess.Popen([SERVICE, "--socket", socket, "--data", str(Path(directory) / "data")],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    STARTED.append(process)
    for _ in range(2000):
        if Path(socket).exists():
            break
        time.sleep(0.005)
    with Client(socket, timeout=60) as client:
        space = client.open("memory", "native")
        for first in range(0, ROWS, 250):
            space.batch(*(E("add", E("row", S("row-%d" % i), "%05d " % i + "x" * 20)) for i in range(first, first + 250)))
    time.sleep(2)
    before = resident(process)
    with Client(socket, timeout=60) as client:
        space = client.open("memory", "native")
        pattern = E("row", Var(0), Var(1))
        held = [space.query(pattern, pattern, limit=ROWS) for _ in range(ANSWERS)]
        most = resident(process)
        for answer in held:
            space.close_query(answer)
    time.sleep(2.5)
    after = resident(process)
    process.terminate()
    process.wait(timeout=30)

took, kept = most - before, after - before
print("memory: %.0f MB before, %.0f MB with %d answers held, %.0f MB afterwards" % (before, most, ANSWERS, after))
if took < 48:
    raise SystemExit("FAIL: the answers took only %.0f MB, too little to tell" % took)
if kept > LIMIT * took:
    raise SystemExit("FAIL: %.0f of %.0f MB were not given back" % (kept, took))
print("PASS: space service memory")
