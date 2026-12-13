#!/usr/bin/env python3
"""Check linked Transform images against frozen HOL inputs and the separate HO runtime pin."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys


# Name, public symbol, offset of that symbol from the start of the image,
# complete .text length and SHA-256. Several images begin with local routines.
# The first four hashes are derived from assert_elf_slice literals, in address
# order, from the suites named in native/tcalc/SOURCES.
SUITES = {
    "core": ("tcalc_x86_deref", 0, 4793,
             "0b9fa37fce652e931d5d626cd8bffec5b5dd04938608549efaf6b2173a20ff19"),
    "ext": ("tcalc_x86_find_residual", 0x87, 3389,
            "8fd7ffd82cc1777db68a19d1786a82c2bca05e56ba484c24683674c704a4985a"),
    "queries": ("tcalc_x86_query_eval", 0x37e, 2395,
                "aeea0f51733e52ef6ee1236e90bf96c5ec716e80c897c0cc922326966d9cf0dd"),
    "eq": ("tcalc_x86_eq_cc_equiv", 0x628, 5475,
           "c41e76fe51cbec760592eb2ba8ba11a13ebff8486512e0c285b56ba493079304"),
}
HO_V2 = ("tcalc_x86_ho_intern", 0x257, 12053,
         "a1162f315e348897a529781e9a1e3379a70d5a12273376eb5041e82d05597c80")


def check_bytes(name, data, size, digest):
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{name} differs from its pinned image")


def check_proof_inputs(reference):
    """Optional independent re-extraction of the bytes named by the proof suites."""
    makefile = (reference / "Makefile").read_text().replace("\\\n", " ")
    for name, (_, _, size, digest) in SUITES.items():
        key = "HOL_" + (name.upper() + "_" if name != "core" else "") + "PROOFS"
        group = re.search(rf"^{key}\s*=\s*(.+)$", makefile, re.M)
        if not group:
            raise ValueError(f"missing proof group {key}")
        slices = []
        for source in group[1].split():
            body = (reference / "x86/proofs" / source).read_text()
            body = re.sub(r"\(\*.*?\*\)", "", body, flags=re.S)
            for offset, entries in re.findall(
                    r'assert_elf_slice\s+"[^"]+"\s+tcalc_x86_core_object\s+(\w+)\s*\[([^\]]+)\]', body):
                slices.append((int(offset, 0), bytes(int(n, 0) for n in entries.split(";") if n.strip())))
        image = bytearray()
        for start, data in sorted(slices):
            if start != len(image) or not data:
                raise ValueError(f"{name} proof slices do not partition the image at {len(image)}")
            image.extend(data)
        check_bytes(name, image, size, digest)
        print(f"{name}: {len(slices)} HOL input slices cover {size} bytes")


def check_linked(binary, four_only):
    headers = subprocess.check_output(["objdump", "-h", binary], text=True)
    sections = [line.split() for line in headers.splitlines() if line.split()[1:2] == [".text"]]
    if len(sections) != 1:
        raise ValueError(f"{binary} needs one .text section")
    length, base, _, offset = (int(field, 16) for field in sections[0][2:6])
    listing = subprocess.check_output(["nm", "-g", "--defined-only", binary], text=True)
    addresses = {fields[2]: int(fields[0], 16) for line in listing.splitlines()
                 if len(fields := line.split()) == 3 and fields[1] == "T"}
    images = SUITES.copy()
    if four_only:
        if any(symbol.startswith("tcalc_x86_ho_") for symbol in addresses):
            raise ValueError("the four-image control also links the higher-order companion")
    else:
        images["ho_v2"] = HO_V2
    with binary.open("rb") as stream:
        for name, (symbol, delta, size, digest) in images.items():
            if symbol not in addresses:
                raise ValueError(f"missing linked entry {symbol}")
            start = addresses[symbol] - base - delta
            if start < 0 or start + size > length:
                raise ValueError(f"{name} extends outside .text")
            stream.seek(offset + start)
            check_bytes(name, stream.read(size), size, digest)
            evidence = "HOL input" if name in SUITES else "runtime pin only"
            print(f"{binary.name} {name}: {size} bytes match {evidence}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--four-only", action="store_true")
    parser.add_argument("--proof-inputs", type=Path, metavar="REFERENCE",
                        help="also check the literal byte lists in a tcalc reference source release")
    args = parser.parse_args()
    if args.proof_inputs:
        check_proof_inputs(args.proof_inputs)
    check_linked(args.binary, args.four_only)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Transform image check failed: {error}")
