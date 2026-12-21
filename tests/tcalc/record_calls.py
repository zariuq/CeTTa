#!/usr/bin/env python3
"""A transparent test runner that captures command line and embedded Transform calls."""

import base64
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def blob(data):
    return base64.b64encode(data).decode("ascii")


def calls(stream):
    stream.seek(0)
    while header := stream.readline():
        if not header.endswith(b"\n"):
            raise ValueError("truncated transcript header")
        tag, op, status, *lengths = header.decode("ascii").split()
        keys = ("program", "profile", "extra", "answer", "error")
        if tag != "TC1" or op not in ("outcomes", "query", "step") or len(lengths) != len(keys):
            raise ValueError("invalid transcript header")
        row = dict(op=op, code=int(status))
        for key, length in zip(keys, lengths, strict=True):
            size = int(length)
            if size < 0:
                raise ValueError("negative transcript length")
            data = stream.read(size)
            if len(data) != size:
                raise ValueError("truncated transcript field")
            row[key] = blob(data)
        yield row


def main(args):
    binary = Path(os.environ["OBSERVED_CETTA"]).resolve(strict=True)
    folder = Path(os.environ["NATIVE_ANSWERS"])
    folder.mkdir(parents=True, exist_ok=True)
    before = {}
    for i, arg in enumerate(args):
        if i and args[i - 1] in ("-e", "--eval"):
            continue
        if arg.endswith((".tcalc", ".metta", ".module", ".rho", ".chr")) and "\n" not in arg:
            path = Path(arg)
            if path.is_file():
                before[str(i)] = blob(path.read_bytes())
    stdin = sys.stdin.buffer.read() if "/dev/stdin" in args else None
    if stdin is not None:
        before["stdin"] = blob(stdin)
    with tempfile.TemporaryFile(dir=folder) as stream:
        fd = stream.fileno()
        env = dict(os.environ, CETTA_TCALC_TRANSCRIPT_FD=str(fd))
        proc = subprocess.run([binary, *args], env=env, input=stdin, pass_fds=(fd,), capture_output=True)
        sys.stderr.buffer.write(proc.stderr)
        if b"tcalc: transcript write failed" in proc.stderr:
            raise OSError("the embedded transcript is incomplete")
        record = dict(arguments=args, cwd=str(Path.cwd()), sources=before,
                      stdout=blob(proc.stdout), stderr=blob(proc.stderr), code=proc.returncode,
                      embedded=list(calls(stream)))
    with tempfile.NamedTemporaryFile(dir=folder, suffix=".json.gz", delete=False) as file:
        with gzip.GzipFile(fileobj=file, mode="wb", compresslevel=2, mtime=0) as compressed:
            compressed.write(json.dumps(record, separators=(",", ":")).encode())
    sys.stdout.buffer.write(proc.stdout)
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
