#!/usr/bin/env python3
"""Run complete MeTTa files through a compiled higher-order definition.

Keep every source in the inventory, including import-only files and failures.
A derivation is one observation. It is not a verdict on conformance.
Pass --session-runner with the built tcalc_session_main to observe the same
answers without writing the individual steps of a derivation.
For CeTTa's additional HE library forms pass --extend-prelude langdef/definitions/ho/HE.CeTTa.metta.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import threading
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


def ask(binary, text, goal, budget, timeout):
    """Use the ordinary judgment query, retaining the final verdict and the entire answer."""
    found = []
    tail = ""
    with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as error:
        source.write(f"{text}(query {goal})\n".encode())
        source.seek(0)
        command = [binary, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"]
        expired = threading.Event()
        with subprocess.Popen(command, cwd=guest.ROOT, stdin=source, stdout=subprocess.PIPE,
                              stderr=error, text=True) as proc:
            def cancel():
                expired.set()
                proc.kill()
            timer = threading.Timer(timeout, cancel)
            timer.start()
            try:
                for line in proc.stdout:
                    if line.startswith("(answer "):
                        found.append(line)
                    tail = line
            finally:
                timer.cancel()
                timer.join()
        error.seek(0)
        if expired.is_set():
            return dict(status="timeout")
        if proc.returncode:
            return dict(status="process", code=proc.returncode, detail=error.read(500).decode(errors="replace"))
    if tail == "(queried runs refused)\n":
        return dict(status="refused")
    if tail == "(queried runs incomplete)\n":
        return dict(status="incomplete")
    if tail.startswith("(limit "):
        return dict(status="limit", detail=tail.strip())
    if tail != "(queried runs answered)\n" or len(found) != 1:
        return dict(status="unexpected", detail=tail[:300], answers=len(found))
    return decode(guest.term(found[0])[2][1:])


def session_reply(text):
    """Open a single closed 'runs' answer, keeping the shared terms and de Bruijn indices."""
    messages = guest.trees(text)
    if len(messages) != 1 or messages[0][:1] != ["asked"]:
        return dict(status="unexpected", detail=text[:300])
    _, verdict, table, *answers = messages[0]
    if table[:3] != ["terms", "t", "1"]:
        raise ValueError("unexpected term table")
    if verdict != "answered":
        return dict(status=verdict)
    if len(answers) != 1 or len(answers[0]) != 3:
        return dict(status="unexpected", answers=len(answers))
    terms = {}
    for i, node in enumerate(table[3:], 1):
        if isinstance(node, str) and node.startswith('"'):
            value = json.loads(node)
        elif node[:2] == ["app", '"@tuple"']:
            value = tuple(terms[n] for n in node[2:])
        elif node[0] == "lam" and len(node) == 2:
            value = ("lam", terms[node[1]])
        elif node[0] == "bound" and len(node) == 2:
            value = ("bound", int(node[1]))
        else:
            raise ValueError(f"unknown entry in runs reply: {node!r}")
        terms[str(i)] = value
    return decode(tuple(terms[n] for n in answers[0]))


def ask_session(runner, text, goal, budget, timeout):
    """A fresh session per file. No bindings, tables or assumptions cross files."""
    with tempfile.NamedTemporaryFile() as page:
        page.write(text.encode())
        page.flush()
        try:
            run = subprocess.run([runner, page.name, "/dev/stdin", f"budget={budget}"],
                                 input=f"(ask t ({goal}))\n", text=True, capture_output=True,
                                 cwd=guest.ROOT, timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(status="timeout")
    if run.returncode or run.stderr:
        return dict(status="process", code=run.returncode, detail=(run.stderr or run.stdout)[:500])
    return session_reply(run.stdout)


def decode(reply):
    queries = [dict(answers=answers, output=output, stop=not ok)
               for ok, answers, output in guest.query_stream(reply)]
    return dict(status="derived", queries=queries)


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
    args = parser.parse_args()
    lang = {"upstream": "he", "examples": "petta", "directory": args.lang}.get(args.suite, args.suite)
    if not lang or (args.lang and args.lang != lang):
        parser.error("specify the dialect matching this source suite")
    if args.jobs <= 0 or args.timeout <= 0 or args.budget <= 0:
        parser.error("limits must be positive")
    root, binary, work = args.root.resolve(), args.binary.resolve(), args.work.resolve()
    paths = inventory(root, args.suite)
    work.mkdir(parents=True, exist_ok=True)
    if lang == "he":
        import check_he_definition as he
        args.cetta = binary
        he.LIBRARY = he.library_rows(args)
    program = args.compiled.read_text() if args.compiled else guest.compiled(binary, work)
    prelude_path = args.prelude or guest.PRELUDE
    prelude = guest.atoms_of(binary, prelude_path)
    inputs = dict(dialect=lang, binary=sha(binary.read_bytes()), program=sha(program.encode()),
                  prelude=sha(prelude_path.read_bytes()), budget=args.budget, timeout=args.timeout,
                  sources={str(p.relative_to(root)): sha(p.read_bytes()) for p in paths})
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
        if target.exists():
            return json.loads(target.read_text())["status"]
        start = time.monotonic()
        try:
            text, goal = guest.question(binary, program, prelude, path)
            row = (ask_session(runner, text, goal, args.budget, args.timeout) if runner else
                   ask(binary, text, goal, args.budget, args.timeout))
            row["question"] = sha((text + goal).encode())
        except guest.NoSuchAtom as err:
            row = dict(status="unrepresented", detail=str(err))
        except (RuntimeError, subprocess.TimeoutExpired) as err:
            row = dict(status="reader", detail=str(err))
        except (ValueError, KeyError, TypeError, RecursionError, IndexError, UnicodeError) as err:
            row = dict(status="encoding", detail=repr(err))
        if sha(path.read_bytes()) != inputs["sources"][source]:
            raise RuntimeError(f"source changed during run: {source}")
        row.update(source=source, sha256=inputs["sources"][source], seconds=round(time.monotonic()-start, 3))
        target.parent.mkdir(parents=True, exist_ok=True)
        writing = target.with_suffix(".writing")
        writing.write_text(json.dumps(row, ensure_ascii=False) + "\n")
        writing.replace(target)
        print(row["status"], source, row["seconds"], flush=True)
        return row["status"]

    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(trial, paths))
    if inputs["binary"] != sha(binary.read_bytes()) or inputs["prelude"] != sha(prelude_path.read_bytes()):
        raise RuntimeError("executable or prelude changed during run")
    if runner and inputs["session_runner"] != sha(runner.read_bytes()):
        raise RuntimeError("session runner changed during run")
    if args.extend_prelude and inputs["extension"] != sha(args.extend_prelude.read_bytes()):
        raise RuntimeError("prelude extension changed during run")
    counts = {status: results.count(status) for status in sorted(set(results))}
    print(args.suite, len(paths), counts, flush=True)
    return int(any(status != "derived" for status in results))


if __name__ == "__main__":
    raise SystemExit(main())
