#!/usr/bin/env python3
"""Compare previously recorded definition runs with structural CLI observations.

For each input P in the manifest, expect P.jsonl from --run-observation
and P.sha256 containing the digest of the bytes sent to that run. Compare
complete query streams, preserving order, multiplicities and effect boundaries.
Report files with no observable query separately.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support"))
from native_observation import read_observation


def tokens(value):
    names = {}
    out = []
    for kind, data in value:
        if kind in ("symbol", "string"):
            data = bytes.fromhex(data).decode()
        elif kind == "variable":
            data = names.setdefault(data, len(names))
        elif kind == "boolean":
            kind, data = "symbol", str(data)
        elif kind == "big-integer":
            kind, data = "integer", bytes.fromhex(data).decode("ascii")
        out.append([kind, data])
    return out


def difference(result, path, digest):
    if result["sha256"] != digest:
        return "different-source", None
    if result["status"] != "derived":
        return result["status"], None
    try:
        trace = read_observation(path)
    except (ValueError, KeyError, TypeError, OSError) as exc:
        return "unobserved", str(exc)
    if trace["outside_effects"]:
        return "outside-output", None
    actual, expected = result["queries"], trace["queries"]
    final = trace["final"]
    if final["queries_unsettled"] or final["contract_exit"] or final["dialect_exit"]:
        return "unfinished-engine", None
    if len(actual) != len(expected):
        return "query-count", [len(actual), len(expected)]
    for index, ours in enumerate(actual, 1):
        theirs = expected[index]
        end = theirs["terminal"]
        if not end or not end["cleanup_ok"] or not end["output_ok"] or end["stop"] or ours["stop"]:
            return "stopped", index
        if any(channel != 0 for channel, _ in theirs["effects"]):
            return "other-channel", index
        if ours["output"].encode() != b"".join(chunk for _, chunk in theirs["effects"]):
            return "output", index
        answers = [tokens(answer) for answer in theirs["answers"]]
        for answer in ours["answers"]:
            if ["symbol", "unstated!"] in answer:
                return "unspecified", index
        if ours["answers"] != answers:
            return "answers", index
    return ("agree" if actual else "no-queries"), None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("observations", type=Path)
    args = parser.parse_args()
    sources = json.loads((args.work / "inputs.json").read_text())["sources"]
    counts = Counter()
    for name, digest in sorted(sources.items()):
        row = args.work / "runs" / (name + ".json")
        ref = args.observations / (name + ".jsonl")
        stamp = args.observations / (name + ".sha256")
        if not row.is_file():
            status, detail = "missing", None
        else:
            result = json.loads(row.read_text())
            if result["source"] != name or result["sha256"] != digest:
                status, detail = "different-source", None
            elif result["status"] != "derived":
                status, detail = result["status"], None
            elif not stamp.is_file():
                status, detail = "missing-reference", None
            else:
                status, detail = difference(result, ref, stamp.read_text().strip())
        print(json.dumps(dict(source=name, status=status, detail=detail)))
        counts[status] += 1
    print(len(sources), dict(counts), file=sys.stderr)
    return int(not sources or counts["agree"] != len(sources))


if __name__ == "__main__":
    raise SystemExit(main())
