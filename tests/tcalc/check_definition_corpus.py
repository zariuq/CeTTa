#!/usr/bin/env python3
"""Run complete MeTTa files through a compiled higher-order definition.

Keep every source in the inventory, including import-only files and failures.
The ordinary run needs an exhaustive search with one answer. A --probe
instead records a first answer as a witness. Neither tests conformance.
Pass --session-runner with the built tcalc_session_main to check agreement
with a fresh search on the loaded Transform document for each guest file.
Use --record to retain paths and replay them against the original questions.
For CeTTa's additional HE library forms pass --extend-prelude langdef/definitions/ho/HE.CeTTa.metta.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

import check_petta_definition as guest


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inventory(root, suite):
    if suite == "upstream":
        paths = [*root.glob("python/tests/scripts/*.metta"), root / "lib/tests/test_stdlib.metta"]
    elif suite == "examples":
        paths = list(root.glob("examples/*.metta"))
    elif suite in ("he", "petta"):
        paths = list(root.glob(f"tests/{suite}/*.metta"))
    else:
        paths = list(root.rglob("*.metta"))
    if not paths or any(not p.is_file() for p in paths):
        raise ValueError(f"missing sources in {suite}")
    return sorted(paths, key=lambda p: (p.stat().st_size, p))


def ask(binary, text, goal, args, runner, target):
    """Compare raw answers, including the world, residual process and all choices.
    A first answer in a probe never enters a corpus of exhaustive results.
    """
    options = dict(first=args.probe, record=args.record, limit=args.timeout)
    got = guest.answered(binary, text, goal, args.budget, **options)
    row = dict(status=got.status)
    if runner:
        session = guest.answered(binary, text, goal, args.budget, session=runner, **options)
        row["session"] = session.status
        if (got.status, got.answer, got.steps) != (session.status, session.answer, session.steps):
            return dict(status="disagreement", direct=got.status, session=session.status,
                        detail=got.fault or session.fault or "different terminal answer or path")
    if got.fault:
        return dict(row, detail=got.fault)
    if args.record:
        fault = guest.verify(binary, text, goal, got, args.replay_budget, limit=args.timeout)
        if fault:
            return dict(row, status="unverified", detail=fault)
        if runner:
            fault = guest.verify(binary, text, goal, got, args.replay_budget, limit=args.timeout,
                                 session=runner)
            if fault:
                return dict(row, status="unverified", detail=f"session replay failed ({fault})")
        choices = (got.steps + "\n").encode()
        target.with_suffix(".steps").write_bytes(choices)
        row["steps"] = sha(choices)
    row["answer"] = sha(got.answer.encode())
    row["queries"] = [dict(answers=answers, output=output, stop=not ok)
                      for ok, answers, output in guest.query_stream(guest.term(got.answer))]
    return row


def reusable(target, expected, args, source, digest, question):
    """Resume only identical closed questions, including imported guest code."""
    if not target.is_file():
        return False
    row = json.loads(target.read_text())
    if (row["source"], row["sha256"]) != (source, digest):
        raise RuntimeError(f"source mismatch for {source}")
    if row["status"] != expected:
        return False
    if row["question"] != question:
        raise RuntimeError(f"guest inputs changed for {source}, use a fresh output directory")
    if (not row.get("answer") or not isinstance(row.get("queries"), list)
            or (args.session_runner and row.get("session") != expected)):
        raise RuntimeError(f"incomplete observation for {source}")
    if args.record and row["steps"] != sha(target.with_suffix(".steps").read_bytes()):
        raise RuntimeError(f"changed choices for {source}")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("suite", choices=["examples", "upstream", "petta", "he", "directory"])
    parser.add_argument("root", type=Path)
    parser.add_argument("--lang", choices=["he", "petta"])
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--budget", type=int, default=300_000_000)
    parser.add_argument("--timeout", type=float, default=1200)
    parser.add_argument("--he-library", type=Path)
    parser.add_argument("--compiled", type=Path, help="Reuse a previously compiled definition")
    parser.add_argument("--prelude", type=Path)
    parser.add_argument("--extend-prelude", type=Path, help="additional library declarations and equations")
    parser.add_argument("--session-runner", type=Path, help="compiled tests/tcalc/tcalc_session_main.c")
    parser.add_argument("--probe", action="store_true", help="seek first answers without claiming uniqueness")
    parser.add_argument("--record", action="store_true", help="retain and verify native steps")
    parser.add_argument("--replay-budget", type=int, default=10_000_000_000_000)
    args = parser.parse_args()
    lang = {"upstream": "he", "examples": "petta", "directory": args.lang}.get(args.suite, args.suite)
    if not lang or (args.lang and args.lang != lang):
        parser.error("specify the dialect matching this source suite")
    if args.jobs <= 0 or args.timeout <= 0 or args.budget <= 0 or args.replay_budget <= 0:
        parser.error("limits must be positive")
    root, binary, work = args.root.resolve(), args.binary.resolve(), args.work.resolve()
    paths = inventory(root, args.suite)
    work.mkdir(parents=True, exist_ok=True)
    if lang == "he":
        import check_he_definition as he
        args.cetta = binary
        he.LIBRARY = he.library_rows(args)
    elif args.he_library:
        parser.error("--he-library needs the HE dialect")
    program = guest.load_program(binary, work, args.compiled)
    reader = Path(os.environ.get("CETTA_ENGINE", str(binary))).resolve(strict=True)
    guest.read_signature(binary, guest.PAGE)
    expected = "witness" if args.probe else "derived"
    prelude_path = args.prelude or guest.PRELUDE
    prelude = guest.atoms_of(binary, prelude_path)
    scripts = ["check_definition_corpus", "guest_transform", "check_petta_definition", "transform_program"]
    if lang == "he":
        scripts.append("check_he_definition")
    inputs = dict(dialect=lang, binary=sha(binary.read_bytes()), reader=sha(reader.read_bytes()),
                  protocol="transform", probe=args.probe, record=args.record,
                  scripts={s: sha(Path(__file__).with_name(s + ".py").read_bytes()) for s in scripts},
                  replay_budget=args.replay_budget, program=sha(program.encode()),
                  prelude=sha(prelude_path.read_bytes()), budget=args.budget, timeout=args.timeout,
                  sources={str(p.relative_to(root)): sha(p.read_bytes()) for p in paths})
    if lang == "he":
        inputs["library"] = he.LIBRARY_HASH
    runner = args.session_runner.resolve(strict=True) if args.session_runner else None
    if runner:
        inputs["session_runner"] = sha(runner.read_bytes())
    if args.extend_prelude:
        inputs["extension"] = sha(args.extend_prelude.read_bytes())
        prelude.extend(guest.atoms_of(binary, args.extend_prelude))
    manifest = work / "inputs.json"
    if manifest.exists() and json.loads(manifest.read_text()) != inputs:
        parser.error("inputs changed, use a fresh output directory")
    manifest.write_text(json.dumps(inputs, indent=2) + "\n")

    def trial(path):
        source = str(path.relative_to(root))
        target = work / "runs" / (source + ".json")
        target.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        digest = inputs["sources"][source]
        if sha(path.read_bytes()) != digest:
            raise RuntimeError(f"source changed before run: {source}")
        try:
            text, goal = guest.question(binary, program, prelude, path)
        except guest.NoSuchAtom as err:
            row = dict(status="unrepresented", detail=str(err))
        except subprocess.TimeoutExpired as err:
            row = dict(status="timeout", detail=f"guest reader timed out ({err.timeout}s)")
        except (RuntimeError, OSError) as err:
            row = dict(status="reader", detail=str(err))
        except (ValueError, KeyError, TypeError, RecursionError, IndexError, UnicodeError) as err:
            row = dict(status="encoding", detail=repr(err))
        else:
            question = guest.fingerprint(text, goal)
            if reusable(target, expected, args, source, digest, question):
                if sha(path.read_bytes()) != digest:
                    raise RuntimeError(f"source changed while checking {source}")
                return expected
            try:
                row = ask(binary, text, goal, args, runner, target)
            except (ValueError, KeyError, TypeError, RecursionError, IndexError, guest.NoSuchAtom) as err:
                row = dict(status="observation", detail=repr(err))
            except OSError as err:
                row = dict(status="process", detail=str(err))
            row["question"] = question
        if sha(path.read_bytes()) != digest:
            raise RuntimeError(f"source changed during run: {source}")
        row.update(source=source, sha256=inputs["sources"][source], seconds=round(time.monotonic()-start, 3))
        writing = target.with_suffix(".writing")
        writing.write_text(json.dumps(row, ensure_ascii=False) + "\n")
        writing.replace(target)
        print(row["status"], source, row["seconds"], flush=True)
        return row["status"]

    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(trial, paths))
    if inputs["binary"] != sha(binary.read_bytes()) or inputs["prelude"] != sha(prelude_path.read_bytes()):
        raise RuntimeError("executable or prelude changed during run")
    if inputs["reader"] != sha(reader.read_bytes()):
        raise RuntimeError("guest reader changed during run")
    if args.compiled and inputs["program"] != sha(args.compiled.read_bytes()):
        raise RuntimeError("compiled guest program changed during run")
    if runner and inputs["session_runner"] != sha(runner.read_bytes()):
        raise RuntimeError("session runner changed during run")
    if args.extend_prelude and inputs["extension"] != sha(args.extend_prelude.read_bytes()):
        raise RuntimeError("prelude extension changed during run")
    counts = {status: results.count(status) for status in sorted(set(results))}
    print(args.suite, len(paths), counts, flush=True)
    return int(any(status != expected for status in results))


if __name__ == "__main__":
    raise SystemExit(main())
