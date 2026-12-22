"""Indexed, independent Zstandard frames for LeanScopes split exports.

Use a separately trusted catalogue digest. Selection supplies candidate
inputs for checking against the intended theorem and imports. It cannot
certify a theorem, a directory's provenance or the other frames.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import zstandard


def digest(data):
    return sha256(data).hexdigest()


def filename(name):
    if not isinstance(name, str) or not name.endswith(".ndjson") or Path(name).name != name:
        raise ValueError("invalid scope filename")
    return name


def classes(index):
    roots = {}
    files = []
    if index["common"] is not None:
        files.append(filename(index["common"]))
    for branch in index["branches"]:
        root = branch["root"]
        if not isinstance(root, str) or not root or root in roots:
            raise ValueError("ambiguous root")
        roots[root] = branch
        files.append(filename(branch["file"]))
    if not roots or len(set(files)) != len(files):
        raise ValueError("empty or duplicate scope")
    return roots, files


def pack(source, archive):
    index = json.loads((source / "index.json").read_bytes())
    _, files = classes(index)
    archive.mkdir()
    codec = zstandard.ZstdCompressor(level=3, write_checksum=True)
    records = {}
    with (archive / "scopes.zst").open("xb") as out:
        for name in files:
            raw = (source / name).read_bytes()
            wire = codec.compress(raw)
            records[name] = [out.tell(), len(wire), len(raw), digest(wire), digest(raw)]
            out.write(wire)
    directory = json.dumps(dict(index=index, frames=records), sort_keys=True).encode()
    (archive / "directory.json").write_bytes(directory)
    return digest(directory)


def select(archive, pin, names, output):
    directory = (archive / "directory.json").read_bytes()
    if digest(directory) != pin:
        raise ValueError("directory mismatch")
    data = json.loads(directory)
    index, frames = data["index"], data["frames"]
    roots, files = classes(index)
    if not names or len(set(names)) != len(names) or not set(names) <= roots.keys():
        raise ValueError("expected distinct known theorem names")
    end = 0
    for name in files:
        offset, size, raw_size, _, _ = frames[name]
        if offset != end or min(size, raw_size) <= 0:
            raise ValueError("invalid frame extent")
        end += size
    source = archive / "scopes.zst"
    if end != source.stat().st_size:
        raise ValueError("wrong archive length")
    index["branches"] = [roots[name] for name in names]
    _, wanted = classes(index)
    output.mkdir()
    total = 0
    with source.open("rb", buffering=0) as inp:
        for name in wanted:
            offset, size, raw_size, wire_hash, raw_hash = frames[name]
            inp.seek(offset)
            wire = inp.read(size)
            if len(wire) != size or digest(wire) != wire_hash:
                raise ValueError("frame mismatch")
            if zstandard.frame_content_size(wire) != raw_size:
                raise ValueError("frame size mismatch")
            raw = zstandard.ZstdDecompressor().decompress(wire, allow_extra_data=False)
            if len(raw) != raw_size or digest(raw) != raw_hash:
                raise ValueError("payload mismatch")
            (output / name).write_bytes(raw)
            total += size
    # Write the selection manifest only after every requested frame succeeds.
    (output / "index.json").write_text(json.dumps(index), encoding="utf-8")
    return total


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest="command", required=True)
    build = cmd.add_parser("pack")
    build.add_argument("source", type=Path)
    build.add_argument("archive", type=Path)
    fetch = cmd.add_parser("select")
    fetch.add_argument("archive", type=Path)
    fetch.add_argument("pin")
    fetch.add_argument("output", type=Path)
    fetch.add_argument("roots", nargs="+")
    args = cli.parse_args()
    if args.command == "pack":
        print(pack(args.source, args.archive))
    else:
        print(select(args.archive, args.pin, args.roots, args.output))
