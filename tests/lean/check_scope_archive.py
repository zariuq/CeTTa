"""Check selectively unpacked LeanScopes questions with a fresh receiver."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from lean_scope_archive import classes, pack, select


def must_refuse(archive, pin, names, output):
    try:
        select(archive, pin, names, output)
    except ValueError:
        if (output / "index.json").exists():
            raise AssertionError("failed extraction published a manifest")
        return
    raise AssertionError("accepted altered selection")


def check(source, binary):
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)
        archive = base / "frames"
        pin = pack(source, archive)
        index = json.loads((source / "index.json").read_bytes())
        names, files = classes(index)
        first, second = list(names)[:2]
        common = index["common"]
        must_refuse(archive, pin, [first, first], base / "duplicate")
        must_refuse(archive, pin, [first + ".missing"], base / "unknown")
        must_refuse(archive, "0" * 64, [second], base / "wrong")
        combined = base / "combined"
        select(archive, pin, list(names), combined)
        for f in files:
            if (source / f).read_bytes() != (combined / f).read_bytes():
                raise AssertionError(f)

        # Corrupt only an unselected frame. A selected replay can still
        # succeed, while a claim covering both frames must fail.
        frame = names[second]["file"]
        directory = json.loads((archive / "directory.json").read_bytes())
        offset, length = directory["frames"][frame][:2]
        with (archive / "scopes.zst").open("r+b") as out:
            pos = offset + length // 2
            out.seek(pos)
            byte = out.read(1)[0]
            out.seek(pos)
            out.write(bytes([byte ^ 1]))
        must_refuse(archive, pin, [first, second], base / "altered")
        out = base / "selected"
        read = select(archive, pin, [first], out)
        if (out / frame).exists():
            raise AssertionError("expanded an unrelated frame")
        question = out / names[first]["file"]
        if common is not None:
            code = f'''!(import! &self lib_lean)
!(let $base (lean:environment {json.dumps(str(out / common))} native-standard)
   (lean:check-file {json.dumps(str(question))} $base))'''
        else:
            code = f'''!(import! &self lib_lean)
!(lean:check-file {json.dumps(str(question))} native-standard)'''
        result = subprocess.run([binary, "--quiet", "--lang", "petta", "-e", code],
                                cwd=ROOT, text=True, capture_output=True, check=True)
        if not result.stdout.splitlines()[-1].startswith(f'(Checked (Root "{first}") '):
            raise AssertionError((first, result.stdout, result.stderr))
        print(f"PASS {first}, {read} compressed bytes plus directory")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--binary", type=Path, required=True)
    cli.add_argument("sources", type=Path, nargs="+", help="LeanScopes split directories")
    args = cli.parse_args()
    for path in args.sources:
        check(path, args.binary.resolve())
