"""List Transform implementation dependencies for the selected CeTTa link."""
import argparse
from collections import defaultdict
from pathlib import Path
import subprocess


def symbols(paths, *flags):
    if not paths:
        return
    listing = subprocess.check_output(
        ["nm", "-A", "-P", *flags, *paths], text=True, errors="replace")
    for line in listing.splitlines():
        obj, sep, record = line.partition(": ")
        fields = record.split()
        if sep and len(fields) >= 2:
            yield obj, fields[0], fields[1]


def unit(file):
    return Path(file.split("[")[-1].removesuffix("]")).name.split(".")[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--solver", required=True, nargs="+")
    parser.add_argument("--services", required=True, nargs="+")
    parser.add_argument("--guests", nargs="*", default=[])
    parser.add_argument("--objects", required=True, nargs="+")
    args = parser.parse_args()
    owners = {}
    linked = {name for _, name, _ in symbols([args.binary], "--defined-only")}
    objects = list(dict.fromkeys(args.objects + args.services + args.solver))
    for file, name, kind in symbols(args.services + args.solver, "-g", "--defined-only"):
        if kind in "TDRB" and name in linked:
            owners[name] = unit(file)
    for file, name, kind in symbols(args.guests, "-g", "--defined-only"):
        if kind == "T" and name in linked:
            owners[name] = "guest issuers"

    # Check archive members too. A scheduler object can satisfy every
    # query import even if the build also contains the native helpers.
    for file, name, kind in symbols(objects + args.guests, "-g", "--defined-only"):
        if unit(file) == "tcalc_calls":
            raise SystemExit(f"Development scheduler in production inputs: {file}")
        if name in {"tc_query_advance", "tc_query_open_candidates", "tc_query_take_report"}:
            if kind == "T" and unit(file) != "inference":
                raise SystemExit(f"Unexpected provider of {name}: {file}")
    users = defaultdict(set)
    for file, name, kind in symbols(objects, "-g", "--undefined-only"):
        if name in owners:
            users[unit(file), owners[name]].add(name)
    required = {"tc_query_advance", "tc_query_use_index", "tc_query_take_report"}
    missing = required - users["tcalc_syntax", "inference"]
    if missing:
        raise SystemExit(f"Missing native judgment imports: {sorted(missing)}")
    if "tc_abstract_of" in users.get(("tcalc_scoped", "tcalc_premises"), ()):
        raise SystemExit("Native scope closure depends on the external abstraction provider")
    for (consumer, provider), used in sorted(users.items()):
        print(f"{consumer} -> {provider} ({len(used)})", *sorted(used))
    # The providers are packed into a relocatable object. Its private
    # Transform functions do not appear in the global import inventory.
    for archive in args.guests:
        inner = {name for _, name, kind in symbols([archive], "--defined-only")
                 if kind == "t" and name.startswith("tc_") and name in linked}
        print(f"{Path(archive).name} private guest functions ({len(inner)})", *sorted(inner))


if __name__ == "__main__":
    main()
