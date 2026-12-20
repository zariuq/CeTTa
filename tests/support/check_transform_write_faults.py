#!/usr/bin/env python3
"""A transform's undo under a refused write, on every route.

tests/he/transform_write_faults.metta and tests/petta/transform_write_faults.metta
print, for each firing, (fault NAME BEFORE OUTCOME AFTER): the space's atoms
before the firing, whether it committed, was refused or fired nothing, and
its atoms after.  Without faults every firing commits.  This check runs each
fixture on every route (the native transform, the HE library in
tests/reference, and PeTTa's lib_transform_swi and lib_transform_specs, the
native transform declined) with CETTA_DIAG_SPACE_WRITE_REFUSE_AT=N for
N = 1, 2, ... until the run makes fewer than N writes: the N-th write is
refused, and asked again it is refused again.  In every run, each firing
refused or firing nothing leaves its space holding the atoms it held (as a
bag); one that commits, on the setup the faultless run had, leaves it as the
faultless run does.  A write refused before a firing changes only its setup.
Each firing must meet a refusal in some run, except the native transform's
part edits, which it writes past the hook (test_transform_commit_faults
refuses those).

usage: check_transform_write_faults.py --cetta BIN [--library-root DIR]
With --library-root, the written libraries are read from DIR
(lib_transform_he.metta, lib_transform_swi.metta, lib_transform_specs.metta)
instead of the tree's.
Exit status 0 when every run holds, 1 otherwise."""
import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HE_FIXTURE = ROOT / "tests/he/transform_write_faults.metta"
PETTA_FIXTURE = ROOT / "tests/petta/transform_write_faults.metta"
LIMIT = 1000


def parse(text):
    """The s-expressions of TEXT, as nested lists of symbols."""
    tokens = re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', text)
    stack, out = [[]], None
    for token in tokens:
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError(f"unbalanced: {text}")
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError(f"unbalanced: {text}")
    out = stack[0]
    return out


def spelled(term):
    return term if isinstance(term, str) else \
        "(" + " ".join(spelled(t) for t in term) + ")"


def bag(store):
    return Counter(spelled(atom) for atom in store) \
        if isinstance(store, list) else None


def firings(stdout):
    """NAME -> (BEFORE, OUTCOME, AFTER) of each fault line."""
    found = {}
    for line in stdout.splitlines():
        line = line.strip()
        if line.startswith("[") and line.endswith("]"):
            line = line[1:-1]
        if not line.startswith("(fault "):
            continue
        terms = parse(line)
        if len(terms) != 1 or len(terms[0]) != 5:
            raise ValueError(f"not a fault line: {line}")
        _, name, before, outcome, after = terms[0]
        found[name] = (before, outcome, after)
    return found


def routes(library_root, work):
    """(NAME, ARGUMENTS, ENVIRONMENT) of each route."""
    he_library = (library_root / "lib_transform_he.metta" if library_root
                  else ROOT / "tests/reference/lib_transform_he.metta")
    reference = work / "transform_write_faults.reference.metta"
    reference.write_text(
        f"!(import! &self {os.path.relpath(he_library, work)})\n" +
        HE_FIXTURE.read_text(encoding="utf-8"), encoding="utf-8")
    declined = {"CETTA_TRANSFORM_NATIVE": "0"}
    found = [
        ("he-native", ("--lang", "he", "--profile", "extended",
                       str(HE_FIXTURE)), {}),
        ("he-reference", ("--lang", "he", "--profile", "extended",
                          str(reference)), declined),
        ("petta-native", ("--lang", "petta", "--profile", "extended",
                          str(PETTA_FIXTURE)), {}),
    ]
    for library in ("lib_transform_swi", "lib_transform_specs"):
        spelling = f"(library {library})"
        if library_root:
            spelling = os.path.relpath(
                library_root / f"{library}.metta", work)
            spelling = spelling[:-len(".metta")]
        program = work / f"transform_write_faults.{library}.metta"
        program.write_text(PETTA_FIXTURE.read_text(encoding="utf-8").replace(
            "(library lib_transform)", spelling), encoding="utf-8")
        found.append((f"petta-{library}", ("--lang", "petta", "--profile",
                                           "extended", str(program)), declined))
    return found


def run(cetta, arguments, environment, at):
    env = os.environ.copy()
    env.update(environment)
    env["CETTA_DIAG_SPACE_WRITE_REFUSE_AT"] = str(at)
    done = subprocess.run([*cetta, *arguments], cwd=ROOT, env=env,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=120)
    return (done.returncode, done.stdout.decode("utf-8", "replace"),
            done.stderr.decode("utf-8", "replace"))


def check_route(cetta, name, arguments, environment):
    """(failures, summary) of one route's sweep."""
    failures = []
    rc, out, err = run(cetta, arguments, environment, 0)
    base = firings(out)
    if rc != 0 or not base or any(o != "committed" for _, o, _ in base.values()):
        return [f"{name}: the faultless run does not commit every firing "
                f"(exit {rc}): {out.strip()[-300:]} {err.strip()[-300:]}"], ""
    refused, perturbed, swept = Counter(), 0, 0
    for at in range(1, LIMIT + 1):
        rc, out, err = run(cetta, arguments, environment, at)
        if f"[diag] write {at} refused:" not in err:
            break
        swept = at
        if rc != 0:
            failures.append(f"{name}, write {at}: exit {rc}: "
                            f"{err.strip()[-300:]}")
            continue
        try:
            got = firings(out)
        except ValueError as error:
            failures.append(f"{name}, write {at}: {error}")
            continue
        if set(got) != set(base):
            failures.append(f"{name}, write {at}: firings {sorted(got)}, "
                            f"faultless {sorted(base)}")
            continue
        for firing, (before, outcome, after) in got.items():
            base_before, _, base_after = base[firing]
            same_setup = bag(before) == bag(base_before)
            perturbed += not same_setup
            if outcome == "committed":
                if same_setup and bag(after) != bag(base_after):
                    failures.append(
                        f"{name}, write {at}: {firing} committed holding "
                        f"{spelled(after)}, faultless {spelled(base_after)}")
                continue
            if outcome == "refused" or (isinstance(outcome, list) and outcome
                                        and outcome[0] == "refused"):
                refused[firing] += 1
            elif outcome != "none":
                failures.append(f"{name}, write {at}: {firing} answered "
                                f"{spelled(outcome)}")
                continue
            if bag(after) != bag(before):
                failures.append(
                    f"{name}, write {at}: {firing} {spelled(outcome)} holding "
                    f"{spelled(after)}, before {spelled(before)}")
    else:
        failures.append(f"{name}: more than {LIMIT} writes")
    summary = (f"{name}: writes {swept}, refused firings "
               f"{sum(refused.values())} ("
               + " ".join(f"{k} {v}" for k, v in sorted(refused.items()))
               + f"), setups changed {perturbed}")
    # The native transform writes a part edit itself, past the hook
    # (test_transform_commit_faults injects its faults there).
    reached = set(base) if not name.endswith("-native") else {
        firing for firing in base if not firing.endswith("-edits")}
    missing = sorted(reached - set(refused))
    if missing:
        failures.append(f"{name}: no write of {', '.join(missing)} was "
                        "refused")
    return failures, summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cetta", required=True, nargs="+")
    parser.add_argument("--library-root", type=Path)
    arguments = parser.parse_args()
    cetta = [str(Path(arguments.cetta[0]).resolve()), *arguments.cetta[1:]]
    library_root = arguments.library_root.resolve() \
        if arguments.library_root else None
    work = ROOT / "runtime"
    work.mkdir(exist_ok=True)
    failures = []
    for name, route_arguments, environment in routes(library_root, work):
        found, summary = check_route(cetta, name, route_arguments, environment)
        if summary:
            print(summary)
        failures.extend(found)
    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
