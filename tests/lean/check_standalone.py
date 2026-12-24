"""Exercise a relocated CeTTa executable without a toolchain or source libraries."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def identity(version, release, proof):
    """The statement is ∀ p : Prop, p → p. The alternative body is Prop itself."""
    def binder(tag, index, domain, body):
        return {"ie": index, tag: {"binderInfo": "default", "body": body,
                                  "name": 2, "type": domain}}

    records = [
        {"meta": {"format": {"version": version}, "lean": {"version": release}}},
        {"in": 1, "str": {"pre": 0, "str": "identity"}},
        {"in": 2, "str": {"pre": 0, "str": "x"}},
        {"ie": 0, "sort": 0}, {"ie": 1, "bvar": 0}, {"ie": 2, "bvar": 1},
        binder("forallE", 3, 1, 2), binder("forallE", 4, 0, 3),
        binder("lam", 5, 1, 1), binder("lam", 6, 0, 5),
        {"thm": {"all": [1], "levelParams": [], "name": 1, "type": 4, "value": proof}},
    ]
    return b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in records)


def exercise(binary, directory):
    engine = directory / "cetta"
    shutil.copy2(binary, engine)

    def run(*args, expected):
        p = subprocess.run([engine, *args], cwd=directory, env={"PATH": "", "HOME": str(directory)},
                           capture_output=True, timeout=30)
        if p.returncode != expected:
            raise AssertionError((args, p.returncode, p.stdout[:300], p.stderr[:300]))
        return p.stdout

    program = directory / "example.metta"
    program.write_text("(= (double $x) (+ $x $x))\n!(double 21)\n")
    for dialect, answer in (("petta", b"42"), ("he", b"[42]")):
        if run("--lang", dialect, program, expected=0).strip() != answer:
            raise AssertionError(dialect)

    source = directory / "proof input.ndjson"
    for version, release in (("3.1.0", "4.36.0"), ("3.2.0", "4.38.0-rc1")):
        roots = set()
        for route in ("native", "metta", "derived"):
            flags = ("--quiet", "--lang", "lean", "--profile", "open", "--engine", route)
            for body, verdict, code in ((6, "accepted", 0), (0, "rejected", 1)):
                data = identity(version, release, body)
                source.write_bytes(data)
                report = json.loads(run(*flags, "--explain", source, expected=code))
                if (report["checker_backend"] != route or report["verdict"] != verdict
                        or report["line"] != len(data.splitlines()) or report["axioms"]
                        or report["has_sorryAx"] or report["has_trustCompiler"]):
                    raise AssertionError(report)
                if code == 0:
                    if (report["checked"] != 1 or report["root"] != "identity"
                            or report["input_sha256"] != hashlib.sha256(data).hexdigest()
                            or not report["root_type_hash"] or not report["root_proof_hash"]):
                        raise AssertionError(report)
                    roots.add((report["root_type_hash"], report["root_proof_hash"]))
                elif report.get("attempted") != "identity" or report["checked"]:
                    raise AssertionError(report)
        if len(roots) != 1:
            raise AssertionError((version, roots))
    print("PASS standalone HE, PeTTa and three Lean routes with valid and altered proofs")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    with tempfile.TemporaryDirectory() as work:
        exercise(cli.parse_args().binary.resolve(strict=True), Path(work).resolve())
