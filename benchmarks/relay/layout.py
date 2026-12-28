"""Compare PyStyle layout after checking canonical rereads and stable printing."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
EXAMPLES = ROOT / "examples/relay"


def render(binary, code, source, target):
    p = subprocess.run([binary, "--quiet", "--lang", "relay", "--syntax", source,
                        "--print-syntax", target, "-e", code],
                       text=True, capture_output=True, timeout=30, cwd=ROOT)
    if p.returncode or p.stderr:
        raise ValueError(f"{source} to {target}: {p.stderr[:220]}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="*", default=[ROOT / "cetta"])
    args = parser.parse_args()
    files = sorted([*EXAMPLES.glob("*.metta"), *EXAMPLES.glob("observations/*.metta")])
    if not files:
        raise ValueError("no Relay examples found")
    canonical = {}
    print("binary digest programs lines over_96 longest widest_program")
    for path in args.binaries:
        binary = path.resolve(strict=True)
        digest = sha256(binary.read_bytes()).hexdigest()
        lines = wide = 0
        longest = (0, "")
        for file in files:
            code = file.read_text()
            shape = render(binary, code, "metta", "atoms")
            text = render(binary, code, "metta", "py")
            if (not shape or canonical.setdefault(file, shape) != shape or
                    render(binary, text, "py", "atoms") != shape or
                    render(binary, text, "py", "py") != text):
                raise ValueError(f"{binary.name} changed structure or layout in {file.name}")
            widths = [len(line) for line in text.splitlines()]
            longest = max(longest, (max(widths), file.relative_to(EXAMPLES).as_posix()))
            lines += len(widths)
            wide += sum(width > 96 for width in widths)
        if sha256(binary.read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"{binary.name} changed during measurement")
        print(binary.name, digest[:16], len(files), lines, wide, *longest, flush=True)


if __name__ == "__main__":
    main()
