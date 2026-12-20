#!/usr/bin/env python3
"""Exercise atomic C object publication across concurrent recursive makes."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

from cetta_readiness_model import terminate_process_session

ROOT = Path(__file__).resolve().parent.parent


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "runtime/atomic-object-publication")
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    work = args.output.resolve() / uuid.uuid4().hex
    work.mkdir(parents=True)
    (work / "payload.h").write_text("#define RETURN_VALUE 7\n")
    (work / "payload.c").write_text('#include "payload.h"\nint published_value(void) { return RETURN_VALUE; }\n')
    (work / "main.c").write_text('#include <stdio.h>\nint published_value(void);\nint main(void) { printf("%d\\n", published_value()); }\n')
    fixture = work / "fixture.mk"
    fixture.write_text("""$(ATOMIC_GATE_ROOT)/published.o: $(ATOMIC_GATE_ROOT)/payload.c $(ATOMIC_GATE_ROOT)/payload.h FORCE
\t$(call compile_c_object,$(CFLAGS) $(DEPFLAGS))
$(ATOMIC_GATE_ROOT)/unsafe.o: $(ATOMIC_GATE_ROOT)/payload.c $(ATOMIC_GATE_ROOT)/payload.h FORCE
\t$(CC) $(CFLAGS) $(DEPFLAGS) -MT "$@" -MF "$(@:.o=.d)" -c -o "$@" "$<"
""")
    driver = work / "compiler.py"
    driver.write_text("#!" + sys.executable + """
import os, pathlib, subprocess, sys, time
args = sys.argv[1:]
if '-c' not in args or os.environ.get('ATOMIC_GATE_SOURCE') not in args:
    raise SystemExit(subprocess.call(['cc', *args]))
output = pathlib.Path(args[args.index('-o') + 1])
output.write_bytes(b'')
marker = os.environ.get('ATOMIC_GATE_MARKER')
if marker:
    pathlib.Path(marker).write_text(str(output))
    deadline = time.monotonic() + float(os.environ['ATOMIC_GATE_TIMEOUT'])
    while not pathlib.Path(os.environ['ATOMIC_GATE_RELEASE']).exists():
        if time.monotonic() >= deadline:
            raise SystemExit(98)
        time.sleep(0.01)
if os.environ.get('ATOMIC_GATE_FAIL') == '1':
    raise SystemExit(42)
raise SystemExit(subprocess.call(['cc', *args]))
""")
    # The build runs its compiler through one program path (the Cesta wrapper
    # takes the native compiler as a single command), so the driver is an
    # executable script.
    driver.chmod(0o755)
    # A tag of its own: the driver is another compiler, so the configuration's
    # compiler stamp and header must not be the default build's, which every
    # other make in the tree reads.
    command = ["make", "-s", "--no-print-directory", "-f", "Makefile", "-f", str(fixture),
               "ATOMIC_GATE_ROOT=" + str(work), "CFLAGS=-O0 -Wall -Werror -std=c11",
               "CC=" + str(driver), "CETTA_DEV_TAG=atomic-publication-gate"]
    children: list[tuple[subprocess.Popen, object]] = []
    checks = 0

    def check(ok: bool, label: str) -> None:
        nonlocal checks
        if not ok:
            raise AssertionError(label)
        checks += 1
        print("PASS: atomic object " + label, flush=True)

    def launch(label: str, target: str = "published", fail: bool = False):
        env = os.environ.copy()
        # These are independent competing makes, not children sharing a jobserver.
        for key in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL"):
            env.pop(key, None)
        env.update(ATOMIC_GATE_MARKER=str(work / (label + ".started")),
                   ATOMIC_GATE_RELEASE=str(work / (label + ".release")),
                   ATOMIC_GATE_SOURCE=str(work / 'payload.c'),
                   ATOMIC_GATE_TIMEOUT=str(args.timeout),
                   ATOMIC_GATE_FAIL="1" if fail else "0")
        log = (work / (label + ".log")).open("w")
        proc = subprocess.Popen(command + [str(work / (target + ".o"))], cwd=ROOT,
                                env=env, stdout=log, stderr=subprocess.STDOUT,
                                start_new_session=True)
        children.append((proc, log))
        return proc

    def await_open(label: str, proc: subprocess.Popen) -> None:
        deadline = time.monotonic() + args.timeout
        while not (work / (label + ".started")).exists():
            if proc.poll() is not None or time.monotonic() >= deadline:
                raise AssertionError(label + " compiler did not open its output")
            time.sleep(0.01)

    def release(label: str, proc: subprocess.Popen) -> int:
        (work / (label + ".release")).write_text("continue")
        return proc.wait(timeout=args.timeout)

    def linked_value(name: str = "published") -> str:
        exe = work / (name + "-probe")
        subprocess.run(["cc", str(work / "main.c"), str(work / (name + ".o")), "-o", str(exe)],
                       check=True, capture_output=True, timeout=args.timeout)
        return subprocess.check_output([str(exe)], text=True, timeout=args.timeout).strip()

    try:
        makefile = (ROOT / 'Makefile').read_text()
        for source in ('abt', 'cetta_stdlib'):
            for suffix in ('.o', '.runtime-stats.o'):
                target = 'src/' + source + '.$(BUILD_OBJ_TAG)' + suffix
                rule = re.search(r'^' + re.escape(target) + r':[^\n]*\n(\t[^\n]*)',
                                 makefile, re.M)
                check(rule is not None and '$(call compile_c_object,' in rule[1],
                      target + ' uses the exercised publication boundary')
        # Included makefiles may run compiler probes before the requested
        # target. Their output must not release this test's synchronization.
        unrelated_marker = work / 'unrelated.started'
        unrelated_release = work / 'unrelated.release'
        unrelated_release.write_text('continue')
        probe_env = dict(os.environ, ATOMIC_GATE_SOURCE=str(work / 'payload.c'),
                         ATOMIC_GATE_MARKER=str(unrelated_marker),
                         ATOMIC_GATE_RELEASE=str(unrelated_release),
                         ATOMIC_GATE_TIMEOUT=str(args.timeout), ATOMIC_GATE_FAIL='1')
        unrelated = subprocess.run(
            [sys.executable, str(driver), '-c', str(work / 'main.c'),
             '-o', str(work / 'unrelated.o')], cwd=ROOT,
            env=probe_env,
            capture_output=True, timeout=args.timeout)
        check(unrelated.returncode == 0 and not unrelated_marker.exists(),
              'unrelated compiler calls cannot signal publication readiness')
        preprocessed = subprocess.run(
            [sys.executable, str(driver), '-E', str(work / 'payload.c'),
             '-o', str(work / 'preprocessed.i')], cwd=ROOT,
            env=probe_env, capture_output=True, timeout=args.timeout)
        check(preprocessed.returncode == 0 and not unrelated_marker.exists(),
              'source preprocessing cannot signal object publication readiness')
        seed = launch("seed")
        await_open("seed", seed)
        check(release("seed", seed) == 0 and linked_value() == "7", "initial object links")
        obj = work / "published.o"
        dep = work / "published.d"
        before = digest(obj), digest(dep)
        (work / "payload.h").write_text("#define RETURN_VALUE 11\n")
        first, second = launch("first"), launch("second")
        await_open("first", first)
        await_open("second", second)
        check((digest(obj), digest(dep)) == before and linked_value() == "7",
              "two open compiler outputs leave the published pair intact")
        check(release("first", first) == 0 and linked_value() == "11",
              "first completed compiler publishes a linkable object")
        check(release("second", second) == 0 and linked_value() == "11",
              "second completed compiler publishes a linkable object")
        check(dep.read_text().startswith(str(obj) + ":") and str(work / "payload.h") in dep.read_text(),
              "dependencies name the final target and its header")
        before = digest(obj), digest(dep)
        failed = launch("failed", fail=True)
        await_open("failed", failed)
        check((digest(obj), digest(dep)) == before and linked_value() == "11",
              "failing compiler cannot truncate the published object")
        check(release("failed", failed) != 0 and (digest(obj), digest(dep)) == before,
              "compiler failure preserves both previous outputs")
        (work / "unsafe.o").write_bytes(obj.read_bytes())
        (work / "unsafe.d").write_bytes(dep.read_bytes())
        unsafe = launch("unsafe", target="unsafe", fail=True)
        await_open("unsafe", unsafe)
        check((work / 'unsafe.started').read_text() == str(work / 'unsafe.o'),
              'negative control opened the intended object')
        check((work / "unsafe.o").stat().st_size == 0,
              "in-place negative control exposes the interrupted output")
        check(release("unsafe", unsafe) != 0,
              "in-place negative control fails without publishing a replacement")
        print(f"Atomic object publication: {checks} passed, 0 failed")
        return 0
    finally:
        for proc, log in children:
            terminate_process_session(proc)
            log.close()


if __name__ == "__main__":
    raise SystemExit(main())
