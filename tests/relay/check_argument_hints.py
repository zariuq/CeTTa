"""Check the MeTTa hint experiments in fresh processes and read OS counters.

The programs export each request and its answer as text. Also check the
negative neighbours independently. For a batch of n requests subtract a
run of one request to isolate the cost of each extra request.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / "benchmarks/relay"
sys.path.insert(0, str(BENCH))
from normalize import measure


def run(binary, *args):
    result = subprocess.run([binary, "--lang", "relay", *args], cwd=ROOT, text=True,
                            capture_output=True, timeout=60, check=True)
    if result.stderr:
        raise ValueError(result.stderr[:160])
    return result.stdout


def emitted(binary, program, *cases):
    out = run(binary, "--quiet", BENCH / program, "emit")
    rows = out.splitlines()
    if program == "clock_hints.metta":
        if rows.pop(0) != "[((next Accepted) (back Accepted))]":
            raise ValueError("the clock declaration failed")
    result = {}
    for case, line in zip(cases, rows, strict=True):
        [body] = json.loads(line)
        name, *records = json.loads(body)
        if name != case:
            raise ValueError(f"{program} returned {name} instead of {case}")
        if case == "inputs":
            result[case] = records
        else:
            result[case] = {label: (size, code, answer) for label, size, code, answer in records}
            if len(result[case]) != len(records):
                raise ValueError(f"{case} repeated an operation")
    return result


def compare(binary, args, case, rows, programs, controls=None):
    if rows.keys() != programs.keys():
        raise ValueError(f"{case} returned operations {list(rows)}")
    output = {}
    for op, (size, code, answer) in rows.items():
        prefix = programs[op]
        if prefix not in output:
            output[prefix] = run(binary, "-e", prefix)
        start = output[prefix]
        if controls and op in controls:
            changed, expected = controls[op]
            if run(binary, "-e", prefix + changed) != start + f"[{expected}]\n":
                raise ValueError(f"{case} {op} failed its negative control")
        samples = []
        for rep in range(args.repeat):
            pair = {}
            for n in (1, args.checks)[::1 if rep % 2 == 0 else -1]:
                pair[n] = measure(binary, prefix + code * n, start + f"[{answer}]\n" * n)
            work, peak = pair[args.checks]
            samples.append(((work - pair[1][0]) / (args.checks - 1), peak, pair[1][0]))
        print(case, op, size, *(round(median(col)) for col in zip(*samples)), flush=True)


def arguments(binary, args):
    source = (ROOT / "examples/relay/implicit_arguments.metta").read_text() + "\n"
    targets = {"identity": "Clock", "nested": "Clock", "step": "(Sort 0)"}
    for case, rows in emitted(binary, "argument_hints.metta", *targets).items():
        target = targets[case]
        programs = dict.fromkeys(("produce", "inferred", "solved", "expanded"), source)
        if "$" in rows["produce"][2] or rows["produce"][2] not in rows["solved"][1]:
            raise ValueError(f"unresolved or different saved arguments for {case}")
        for op, (_, code, answer) in rows.items():
            if op == "produce":
                continue
            if answer != f"(Checked {target})" or not code.endswith(f" {target})\n"):
                raise ValueError(f"unexpected {case} {op} target")
            wrong = code.removesuffix(f" {target})\n") + " Bool)\n"
            if not run(binary, "-e", source + wrong).splitlines()[-1].startswith("[(Rejected "):
                raise ValueError(f"{case} {op} passed at Bool")
        compare(binary, args, case, rows, programs)


def transport(binary, args):
    name = "clock_hints.metta"
    rows = emitted(binary, name, "transport")["transport"]
    author = (BENCH / name).read_text().split("; Measurements")[0]
    receiver = author.split("; Local computation")[0]
    proof = rows["check"][1]
    wrong = proof.replace("(Ref back (idx 0))", "(Refl (idx 0))")
    if (wrong == proof or json.loads(rows["publish"][2]) != proof or "&time" in receiver
            or any(rows[op][2] != "Checked" for op in ("derive", "check"))):
        raise ValueError("missing or different saved transport")
    compare(binary, args, "transport", rows, {"derive": author, "publish": author, "check": receiver},
            {"check": (wrong, "Rejected")})
    for module in ("identity", "set-laws", "region"):
        source = next(s for s in author.splitlines() if s.startswith(f"!(import! &self {module}"))
        samples = [measure(binary, source, "[()]\n") for _ in range(args.repeat)]
        print("cold", module, "0 -", round(median(x[1] for x in samples)),
              round(median(x[0] for x in samples)), flush=True)


def core(binary, args):
    name = "core_hints.metta"
    data = emitted(binary, name, "core", "inputs")
    author = (BENCH / name).read_text().split("; Measurements")[0]
    receiver = author.split("; Author")[0]
    article_import = next(s for s in author.splitlines() if s.startswith("!(import! &self article"))
    q, article, shared, term = data["inputs"]
    rows = data["core"]
    supplied = rows["export"][2]
    wrong = term.replace("(proof:Initial Here)", "(proof:FalseIntro Here)")
    if (wrong == term or supplied not in term or "(has (App (App " not in q or
            any(rows[op][2] != supplied for op in ("from-article", "from-shared")) or
            any(rows[op][2] != "(Checked Dependent)" for op in ("discover", "article", "shared")) or
            rows["term"][2] != "(Checked DependentProofs)"):
        raise ValueError("the term, type or exported proof changed")
    programs = {"export": author, "discover": receiver + q, "term": receiver + term}
    for label, saved in (("article", article), ("shared", shared)):
        programs[label] = receiver + q + saved
        programs[f"from-{label}"] = programs[label] + article_import + "\n"
    if not run(binary, "-e", receiver + wrong + rows["term"][1]).endswith(
            "[(NotDerived DependentProofs)]\n"):
        raise ValueError("changed argument proof accepted")
    compare(binary, args, "core", rows, programs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--checks", type=int, default=64)
    parser.add_argument("--region", action="store_true", help="include dependent clock transport")
    parser.add_argument("--core", action="store_true", help="include generated proof terms")
    args = parser.parse_args()
    if args.repeat < 1 or args.checks < 2:
        parser.error("use positive repeats and at least two checks")
    binary = args.binary.resolve(strict=True)
    stamp = sha256(binary.read_bytes()).hexdigest()
    print(binary.name, stamp[:16], args.repeat, args.checks)
    print("case operation bytes user_instructions_per_extra_operation batch_peak_KiB "
          "user_instructions_first_including_startup")
    arguments(binary, args)
    if args.region:
        transport(binary, args)
    if args.core:
        core(binary, args)
    if sha256(binary.read_bytes()).hexdigest() != stamp:
        raise RuntimeError("executable changed during measurement")


if __name__ == "__main__":
    main()
