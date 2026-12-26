#!/usr/bin/env python3
"""Metamath reference and Relay service qualification on pinned set.mm."""
from pathlib import Path
from hashlib import sha256
import argparse
import subprocess

from cetta import Engine, Symbol
from cetta.metamath import Metamath

ROOT = Path(__file__).resolve().parents[2]
PIN = "6ecbc6c3c8c4beb42f905a49f6442be16087b606eed6933b41b3c930a078f18b"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verifier", required=True, type=Path)
    parser.add_argument("--database", required=True, type=Path)
    args = parser.parse_args()
    db = args.database.resolve(strict=True)
    verifier = args.verifier.resolve(strict=True)
    data = db.read_bytes()
    if sha256(data).hexdigest() != PIN:
        raise SystemExit("not the pinned set.mm")
    # Independent use has no service wrapper or receipt parser.
    native = subprocess.run([str(verifier), "--mode=zar", "--show-error-code", str(db)],
                            text=True, capture_output=True, check=True)
    if native.stderr or native.stdout != "verified, 119711 objects\n":
        raise AssertionError((native.returncode, native.stdout[:250], native.stderr[:250]))
    controls = [
        ("positive_assertion_frames_compressed", "Established", 27),
        ("positive_theorem_normal_unknown", "Open", 1),
        ("positive_theorem_compressed_unknown", "Open", 1),
        ("invalid_assertion_wrong_essential_normal", "Invalid", 21),
        ("invalid_assertion_wrong_essential_compressed", "Invalid", 21),
    ]
    with Engine(language="relay") as e:
        service = Metamath(e, verifier)
        for sample, tag, count in controls:
            key = service.grant((ROOT / "tests/langdef/metamath" / (sample + ".mm")).read_bytes())
            result = service.verify(e, key).to_python()
            if result != [(Symbol(tag), key, count)]:
                raise AssertionError((sample, result))
            service.withdraw(key)
        key = service.grant(data)
        result = service.verify(e, key).to_python()
        if result != [(Symbol("Established"), PIN, 119711)]:
            raise AssertionError(("full set.mm", result))
        calls = service.invocations
        service.withdraw(key)
        result = service.verify(e, key).to_python()
        if result != [(Symbol("Unresolved"), PIN, Symbol("Unavailable"))]:
            raise AssertionError(("withdrawn database", result))
        if not service.invocations == calls == len(controls) + 1:
            raise AssertionError(("invocations before/after withdrawal", calls, service.invocations))
        print("PASS: verified 119711 objects, five controls, withdrawal;", service.identity)


if __name__ == "__main__":
    main()
