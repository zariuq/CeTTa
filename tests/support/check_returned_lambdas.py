"""Check returned functions with and without captures under partial application."""
import argparse
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile


def call(head, *args):
    return "(" + " ".join((head, *args)) + ")"


def examples():
    # Keep duplicate definitions and their order. A clause carrying a value
    # and one using only its formal parameters may share the same interface.
    for arity, width, tags in product(range(3), range(1, 5), ("C", "K", "KC", "CK", "KK", "CC", "CKC")):
        head = f"select-{arity}-{width}-{tags}"
        formals = [f"$u{i}" for i in range(arity)]
        params = [f"$x{i}" for i in range(width)]
        prefix = [str(10 + i) for i in range(arity)]
        args = [str(i + 1) for i in range(width)]
        results = []
        pairs = []
        for tag in tags:
            body = call(tag, *(formals if tag == "K" else []), *params)
            yield call("=", call(head, *formals), call("|->", call(*params), body)), None
            captured = prefix if tag == "K" else []
            value = call(tag, *captured, *args)
            results.append(value)
            pairs.append(call("Both", value, call(tag, *captured, *args[:-1], "9")))

        flat = call(head, *prefix, *args)
        yield call("let", "(Error $reason $where)", call("catch", flat), "extra"), "(extra)"
        for n in range(arity + 1):
            applied = call(head, *prefix[:n])
            if n < arity:
                applied = call(applied, *prefix[n:])
            yield call(applied, *args), call(*results)
        for n in range(width):
            uses = call("Both", call("$f", *args[n:]), call("$f", *args[n:-1], "9"))
            maker = call(head, *prefix)
            chosen = call(maker, *args[:n]) if n else maker
            yield call("let", "$f", chosen, uses), call(*pairs)


def closure_controls(binary, work):
    """Reference and native contracts for captured and returned functions."""
    data = Path(__file__).with_name("returned_lambdas.json")
    cases = json.loads(data.read_text())
    # Inspect, call and erase the same equations when loaded by import!.
    source = cases["equation-source"]
    declarations = [s for s in source["source"] if not s.startswith("!")]
    (work / "makers.metta").write_text("\n".join(declarations) + "\n")
    cases["imported-source"] = {
        "source": ['!(import! &self "makers.metta")']
                  + [s for s in source["source"] if s.startswith("!")],
        "answers": ["true", *source["answers"]]
    }
    for name, row in cases.items():
        file = work / (name + ".metta")
        file.write_text("\n".join(row["source"]) + "\n")
        for machine in (None, "0"):
            env = os.environ.copy()
            env.pop("CETTA_PETTA_SEARCH_MACHINE", None)
            if machine is not None:
                env["CETTA_PETTA_SEARCH_MACHINE"] = machine
            p = subprocess.run([binary, "--lang", "petta", file],
                               capture_output=True, text=True, env=env)
            got, want = p.stdout.splitlines(), row["answers"]
            ok = Counter(got) == Counter(want) if name == "choice" else got == want
            if not ok or p.returncode or p.stderr:
                raise AssertionError((name, machine, want, got, p.returncode, p.stderr[-500:]))
    print(f"PASS {len(cases)} closure programs with the default machine and with it disabled")

    previous = Path(__file__).resolve().parents[1] / "petta" / "definition_order_e4e345f.metta"
    for mode in ("0", "1"):
        p = subprocess.run([binary, "--lang", "petta", previous],
                           capture_output=True, text=True,
                           env=dict(os.environ, CETTA_PETTA_SEARCH_MACHINE=mode))
        if p.returncode or p.stderr or "❌" in p.stdout or p.stdout.count("✅") != 15:
            raise AssertionError((previous.name, mode, p.returncode, p.stdout, p.stderr))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    lines, questions = [], []
    for form, answer in examples():
        if answer is None:
            lines.append(form)
        else:
            questions.append((form, answer))
            lines.append("!" + call("collapse", form))
    with tempfile.TemporaryDirectory() as work:
        closure_controls(args.binary.resolve(), Path(work))
        source = Path(work) / "returned.metta"
        source.write_text("\n".join(lines) + "\n")
        for equations, pure in product(("0", "1"), repeat=2):
            env = dict(os.environ, CETTA_PETTA_SEARCH_MACHINE="1",
                       CETTA_OPEN_EQUATIONS_REFERENCE=equations, CETTA_PREPARED_PURE_REFERENCE=pure)
            p = subprocess.run([args.binary.resolve(), "--lang", "petta", source],
                               capture_output=True, text=True, env=env)
            if p.returncode or p.stderr:
                raise RuntimeError((equations, pure, p.returncode, p.stderr[-500:]))
            for (question, wanted), got in zip(questions, p.stdout.splitlines(), strict=True):
                if wanted != got:
                    raise AssertionError((equations, pure, question, wanted, got))
    print(f"PASS {len(questions)} returned-lambda applications on four routes")


if __name__ == "__main__":
    main()
