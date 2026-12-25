#!/usr/bin/env python3
"""Compare a directory of self-contained first-order CNF problems.

Relay parses the original problem text through CeTTa's installed TPTP
grammar. E and Vampire read the same files directly. Each refutation
must also pass in a new Relay process, without the discovery library
when replaying the closed clauses.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from cnf_reference import inputs as oracle_inputs

ROOT = Path(__file__).resolve().parents[2]


def oracle(binary, flags, problem, timeout):
    try:
        p = subprocess.run([binary, *flags, problem], timeout=timeout, text=True, capture_output=True)
    except subprocess.TimeoutExpired:
        return "Timeout"
    found = re.findall(r"^\s*[%#]+\s*SZS status (\w+)", p.stdout, flags=re.MULTILINE)
    if len(found) != 1 or found[0] not in ("Unsatisfiable", "Satisfiable", "ResourceOut",
                                          "Timeout", "GaveUp"):
        raise ValueError((binary, problem.name, p.returncode, found, p.stderr[-300:]))
    return found[0]


READ = """!(import-as! &self clauses cl) !(import! &self cnf)
    !(import-as! &self lib_tptp tptp) !(bind! &r (tptp:open-reader strict)) """


def run(args, source):
    """The one answer of SOURCE that is not an import's or a binding's."""
    imports = len(re.findall(r"!\((?:import|bind)", source))
    p = subprocess.run([args.binary, "--lang", "relay", "-e", source], cwd=ROOT, timeout=args.timeout,
                       text=True, capture_output=True)
    output = p.stdout.splitlines()
    if p.returncode or p.stderr or output[:imports] != ["[()]"] * imports or len(output) != imports+1:
        raise AssertionError((p.returncode, output[-1:][0][:200] if output else "", p.stderr[:300]))
    if not output[-1].startswith("[") or not output[-1].endswith("]"):
        raise AssertionError(output[-1][:200])
    return output[-1][1:-1]


def closed(text):
    """S-expressions in the simple-symbol, closed article fragment only.
    The other readers write Relay's equality, clauses::eq, as eq."""
    text = text.replace("clauses::eq", "eq")
    if not re.fullmatch(r"[a-zA-Z0-9._() \-]+", text):
        raise ValueError("use only the simple symbol fragment of the test corpus")
    stack = [[]]
    for token in re.findall(r"\(|\)|[^ ()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) < 2:
                raise ValueError("unbalanced article")
            seq = stack.pop()
            stack[-1].append(seq)
        else:
            stack[-1].append(token)
    if len(stack) != 1 or len(stack[0]) != 1 or not isinstance(stack[0][0], list):
        raise ValueError("expected one closed article")
    return stack[0][0]


def pack(args, text):
    return run(args, READ + f"!(let (Problem $sig $xs) (cnf:problem &r {text}) "
               "(Inputs $sig (cl:pack $xs)))")


def instructions(trace):
    commands = []
    for line in closed(trace):
        if not isinstance(line, list) or len(line) != 3 or line[0] != "Line":
            raise ValueError("expected a chronological proof")
        commands.append(line[1])
    return ["Proof", commands]


def cover(args, path, packed, cases):
    # A finite cover is an alternative certificate, never inferred
    # from the prover's inability to find another inference.
    if any(arity != "0" for _, arity in closed(packed)[1][1]):
        return
    prelude = f"""!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
        !(let (Inputs $sig $roots) (quote {packed})
          (let* (($cs (map-atom $roots $c (scope:fresh $c)))
                 ($out (fm:advance {args.cover_budget} (fm:frontier $sig $cs))))
             (Confirmed (fm:verify $sig $cs $out) $out)))"""
    result = closed(run(args, prelude))
    if (len(result) != 3 or result[0] != "Confirmed" or result[1][0] != "NoModel"
            or result[2][0] != "Cover" or int(result[1][1]) != len(result[2][1])):
        raise AssertionError((path, "missing or invalid cover", result[1]))
    cases.append((path.name + ":cover", packed, result[2]))


def check_lean(project, command, cases):
    tests = []
    for name, inputs, evidence in cases:
        problem = closed(inputs)
        tests.append((name, [problem, evidence], "Accepted"))
        tests.append((name + ":malformed", [problem, evidence[:-1]], "Malformed"))
        if evidence[0] == "Proof":
            if evidence[1]:
                for k, step in enumerate(evidence[1]):
                    steps = evidence[1].copy()
                    changed = step.copy()
                    changed[2 if step[0] == "Super" else 1] = str(len(problem[2])+k)
                    steps[k] = changed
                    tests.append((f"{name}:parent-{k}", [problem, ["Proof", steps]], "Rejected"))
            for k, step in enumerate(evidence[1]):
                if step[0] == "Super":
                    steps = evidence[1].copy()
                    steps[k] = [*step[:-1], ["0"]]
                    tests.append((f"{name}:position-{k}", [problem, ["Proof", steps]], "Rejected"))
        elif evidence[0] == "Cover":
            rows = evidence[1]
            tests.append((name + ":gap", [problem, ["Cover", rows[:-1]]], "Rejected"))
            tests.append((name + ":extra", [problem, ["Cover", rows + [rows[0]]]], "Rejected"))
            for k, row in enumerate(rows):
                changed = rows.copy()
                changed[k] = [*row[:3], str(len(problem[2])), row[4]]
                tests.append((f"{name}:unknown-{k}", [problem, ["Cover", changed]], "Rejected"))
                if row[4]:
                    changed = rows.copy()
                    changed[k] = [*row[:4], [row[1], *row[4][1:]]]
                    tests.append((f"{name}:range-{k}", [problem, ["Cover", changed]], "Rejected"))
            if len(rows) > 1:
                duplicate = [rows[0], *rows[:-1]]
                tests.append((name + ":duplicate", [problem, ["Cover", duplicate]], "Rejected"))
        else:
            tests.append((name + ":empty-domain",
                          [problem, ["Model", "0", *evidence[2:]]], "Rejected"))
    if not tests:
        raise ValueError("no certificates for the Lean checker")
    data = "".join(json.dumps(test, separators=(",", ":")) + "\n" for _, test, _ in tests)
    p = subprocess.run(command, cwd=project, input=data, text=True, capture_output=True, timeout=180)
    results = p.stdout.splitlines()
    if p.returncode or p.stderr or len(results) != len(tests):
        raise AssertionError(("Lean reader", p.returncode, p.stderr[:500], p.stdout[:400]))
    for (name, article, expected), observed in zip(tests, results):
        if expected != observed:
            raise AssertionError((name, expected, observed, article))
    print("Lean:", dict(Counter(results)))


def verify(args, path, cases):
    text = json.dumps(path.read_text(encoding="utf-8"), ensure_ascii=False)
    verdict = run(args, READ + "!(import-as! &self saturation gc) "
                  f"!(cnf:prove &r gc:{args.policy} {args.fuel} {args.mode} {text})")
    if verdict.startswith("(Refuted ") and verdict.endswith(")"):
        article = verdict[len("(Refuted "):-1]
        # Never pass the result back to the main evaluator as code.
        if not re.fullmatch(r"[a-zA-Z0-9._:() \-]+", article):
            raise ValueError("use only the simple symbol fragment of the test corpus")
        problem = pack(args, text)
        if not re.fullmatch(r"\(Inputs [a-zA-Z0-9._:() \-]+\)", problem):
            raise ValueError("expected closed CNF data")
        check = f"""!(import! &self clauses (eq))
!(import-as! &self clause-check check)
        !(let (Inputs $sig $roots) (quote {problem})
            (check:refutation $sig (map-atom $roots $c (scope:fresh $c)) (quote {article})))"""
        if run(args, check) != "Accepted":
            raise AssertionError(("separate replay", path.name))
        cases.append((path.name, problem, instructions(article)))
        return "Refuted"
    for status in ("Paused", "Drained"):
        if verdict.startswith(f"({status} {args.mode} "):
            return status
    raise AssertionError((path.name, verdict[:500]))


def find_model(args, path, cases):
    text = json.dumps(path.read_text(encoding="utf-8"), ensure_ascii=False)
    read = READ + "!(import-as! &self finite-model fm) "
    for n in range(1, args.model_size + 1):
        query = f"""!(let (Problem $sig $xs) (cnf:problem &r {text})
            (let* (($work (search (fm:search $sig $xs {n})))
                   ($_ (work:schedule $work dfs)))
               (take $work 1 {args.steps})))"""
        result = run(args, read + query)
        if result == "(Page () complete)":
            continue
        match = re.fullmatch(r"\(Page \(\(Witness (\(Model [a-zA-Z0-9._() \-]+\)) (\d+)\)\) (?:more|complete)\)",
                             result)
        if not match:
            raise AssertionError((path, "model search", n, result[:320]))
        witness, checked = match.groups()
        replay = f"""!(let (Problem $sig $xs) (cnf:problem &r {text})
            (fm:check $sig $xs (quote {witness})))"""
        if run(args, read + replay) != f"(Satisfies {checked})":
            raise AssertionError((path.name, witness, checked))
        inputs = pack(args, text)
        cases.append((path.name, inputs, closed(witness)))
        return f"model/{n}"
    raise AssertionError((path.name, "no model within size bound"))


BUILTIN = ROOT / "tests" / "relay" / "cnf"
# Stated independently of the outputs of the three provers.
EXPECTED = {
    "affiliation": "Unsatisfiable",  # p(a) forces q(a).
    "alias": "Satisfiable",           # One point with p true.
    "alternatives": "Unsatisfiable", # Both possible values of f(c) are denied.
    "covary": "Unsatisfiable",       # All p values must agree.
    "distinct": "Unsatisfiable",     # Universal equality contradicts a != b.
    "empty": "Unsatisfiable",        # Equality is reflexive.
    "loop": "Satisfiable",            # Two points, flip exchanges them; rel is equality.
    "mixed": "Unsatisfiable",        # At a the equation must hold.
    "incomparable": "Unsatisfiable", # p(f(a,c)) and symmetry contradict the goal.
    "repeat": "Unsatisfiable",       # Set both arguments of each clause equal.
    "separated": "Satisfiable",       # A directed edge on distinct points.
    "shared": "Unsatisfiable",       # Congruence.
    "two_names": "Satisfiable",       # Two points; constant-false p suffices.
}


def references(args, path):
    if args.offline:
        return "Skipped", EXPECTED[path.stem]
    first = oracle(args.e, ("--tstp-format", "--auto"), path, args.timeout)
    determined = ("Unsatisfiable", "Satisfiable")
    flags = () if first in determined else ("--saturation_algorithm", "fmb")
    second = oracle(args.vampire, flags, path, args.timeout)
    if second not in determined or (first in determined and first != second):
        raise AssertionError((path, first, second))
    return first, second


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--e", default="eprover")
    parser.add_argument("--vampire", default="vampire")
    parser.add_argument("--directory", type=Path, default=BUILTIN)
    parser.add_argument("--offline", action="store_true", help="use built-in expectations only")
    parser.add_argument("--cover-budget", type=int, default=0,
                        help="also require function-free exclusion articles within this many tables")
    parser.add_argument("--mode", choices=("either", "decreasing", "resolution"), default="decreasing")
    parser.add_argument("--policy", choices=("balanced", "lightest", "oldest"), default="balanced")
    parser.add_argument("--fuel", type=int, default=10)
    parser.add_argument("--model-size", type=int, default=0,
                        help="also require Relay model certificates through this domain size")
    parser.add_argument("--steps", type=int, default=5000000, help="steps per model search")
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--lean-project", type=Path, help="directory with the Mettapedia Lean project")
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER,
                        help="optional checker command, after all other arguments")
    args = parser.parse_args()
    if args.lean_command is not None and not args.lean_project:
        parser.error("--lean-command requires --lean-project")
    cases = []
    args.binary = args.binary.resolve(strict=True)
    counts = Counter()
    problems = sorted(args.directory.glob("*.p"))
    if not problems or args.fuel < 0:
        parser.error("supply a nonempty corpus and a nonnegative selection budget")
    built_in = args.directory.resolve() == BUILTIN
    if args.offline and not built_in:
        parser.error("--offline is restricted to the built-in problem set")
    if built_in and {p.stem for p in problems} != set(EXPECTED):
        raise AssertionError("built-in cases and reference judgments differ")
    for path in problems:
        first, second = references(args, path)
        if built_in and second != EXPECTED[path.stem]:
            raise AssertionError((path, second, EXPECTED[path.stem]))
        before = len(cases)
        status = verify(args, path, cases)
        if second == "Satisfiable" and args.model_size and status != "Refuted":
            status += "+" + find_model(args, path, cases)
        if len(cases) != before:
            parsed = closed(cases[-1][1])
            expected = oracle_inputs(path.read_text(encoding="utf-8"))
            if parsed != expected:
                raise AssertionError(("source mismatch", path.name, parsed, expected))
        if args.cover_budget and status == "Refuted":
            cover(args, path, cases[-1][1], cases)
        counts[second, status] += 1
        if not args.offline:
            print(path.name, "E", first, "Vampire", second, "Relay", status, flush=True)
        if second == "Satisfiable" and status == "Refuted":
            raise AssertionError("incorrect refutation")
    print("Comparison", len(problems), dict(counts))
    rules = Counter(step[0] for _, _, ev in cases if ev[0] == "Proof" for step in ev[1])
    exclusions = [len(ev[1]) for _, _, ev in cases if ev[0] == "Cover"]
    print("Replayed", dict(rules), "exclusions", exclusions)
    if args.lean_project:
        command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_clause_check.lean"]
        check_lean(args.lean_project, command, cases)
    if args.mode != "resolution" and any(case == "Unsatisfiable" and actual != "Refuted"
                                         for case, actual in counts):
        raise SystemExit("unrefuted unsatisfiable input within this budget")


if __name__ == "__main__":
    main()
