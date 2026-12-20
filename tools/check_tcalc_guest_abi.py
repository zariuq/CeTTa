#!/usr/bin/env python3
"""Verify a tcalc guest header under its compilation flags."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cesta", type=Path, required=True)
    parser.add_argument("--cc", required=True)
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--directory", type=Path, default=Path("."))
    parser.add_argument("header", type=Path)
    parser.add_argument("flags", nargs=argparse.REMAINDER)
    args = parser.parse_args()

    try:
        cesta = args.cesta.resolve(strict=True)
        header = args.header.resolve(strict=True)
        lock = args.lock.resolve(strict=True)
    except OSError as error:
        parser.error(str(error))
    flags = args.flags[1:] if args.flags[:1] == ["--"] else args.flags
    encoded_flags = " ".join(json.dumps(flag, ensure_ascii=False) for flag in flags)
    runtime = Path("runtime/tcalc")
    runtime.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guest-abi.", dir=runtime) as temp:
        project = Path(temp).resolve() / "cesta.project"
        project.write_text(
            '(cesta project/1 (out "out")\n'
            f'  (package tc_guest (headers {json.dumps(str(header), ensure_ascii=False)})\n'
            f'    (flags {encoded_flags}) (abi-constants "TC_GUEST_ABI_VERSION") (pin abi)))\n'
        )
        result = subprocess.run(
            [cesta, "lock", "--check", "--cc", args.cc, "-C", args.directory,
             "-f", project, "--lock", lock]
        )
        if result.returncode:
            raise SystemExit(f"tcalc guest ABI check failed for {header}")


if __name__ == "__main__":
    main()
