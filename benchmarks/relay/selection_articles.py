"""Compare ordinary and shared receipts for a selected conclusion.

Check the full recovered output, proof rule order and premise links
before measuring discovery plus conclusion-pinned replay. Article bytes
are measured separately from timing.
"""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]

SETUP = """
!(import! &self theory)
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
(= (spine $proof)
   (let $body (cdr-atom $proof)
     (let $rows (if (== (car-atom (car-atom $body)) terms) (cdr-atom $body) $body)
       (map-atom $rows $r
         (if (== (car-atom $r) assumption)
            (Assumption (index-atom $r 2))
            (Use (index-atom $r 2) (index-atom $r 4)))))))
"""


def cases():
    yield "zero", "", "(quote (Has zero Nat))", 4
    dispatch = (ROOT / "examples/relay/indexed_dispatch.metta").read_text()
    yield "dispatch", dispatch.split("(= (recheck-at", 1)[0], "&src", 6
    trails = (ROOT / "examples/relay/induction_principles.metta").read_text()
    yield "trail", (trails[trails.index("(: Trail"):trails.index("!(bind! &m ")]
                    + trails[trails.index("!(bind! &request "):trails.index("!(let* (($path")]), "&request", 5


def workloads():
    for title, source, question, count in cases():
        yield title, source + SETUP + f"""
!(bind! &goal (let (Abstract $key $ss (Has $t $a)) (interface:abstract &m {question})
   (quote (translate $t $a))))
""", count + 1
    fold = (ROOT / "examples/relay/ask_in_order.metta").read_text()
    definitions = fold[fold.index("!(bind! &questions"):fold.index("!(bind! &two")]
    for depth in (0, 1, 4, 8, 16):
        length, fields = "zero", "NoFields"
        for _ in range(depth):
            fields = f"(Field (Refl {length}) {fields})"
            length = f"(succ {length})"
        yield f"course-{depth}", SETUP + definitions + f"""
!(bind! &goal (let $f &ask
    (quote (course (App $f (Fst (Pair {length} zero))) {fields}))))
""", 7


def run(binary, program):
    proc = subprocess.run([binary, "--lang", "relay", "--quiet", "-e", program], check=True,
                          capture_output=True, text=True, timeout=60)
    if proc.stderr:
        raise ValueError(proc.stderr[:240])
    line, = proc.stdout.splitlines()
    return line


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("case shape steps bytes instructions peak_KiB")
    for title, pre, count in workloads():
        calls = {key: f"(theory:{key} ExplicitPaths &goal 5000000)" for key in ("select", "select-shared")}
        agreement = run(binary, pre + f"""
!(let* (((Derived $n $q $p) {calls['select']})
        ((Derived $m $r $s) {calls['select-shared']}))
   (Control (== $q $r) (== (spine $p) (spine $s)) (size-atom (spine $p))))
""")
        if not agreement.startswith("[(Control True True "):
            raise ValueError(agreement[:200])
        steps = int(agreement.split()[-1][:-2])
        sizes = {}
        samples = {k: [] for k in calls}
        for key, call in calls.items():
            raw = run(binary, pre + f"!(let (Derived $n $q $p) {call} (source:write metta (Source (Record $p))))")
            article, = json.loads(raw)
            sizes[key] = len(article.encode())
        for rep in range(args.repeat):
            for key in (reversed(calls) if rep % 2 else calls):
                program = pre + f"!(let (Derived $n $q $p) {calls[key]} (size-atom $p))"
                expected = steps + (2 if key == "select-shared" else 1)
                samples[key].append(measure(binary, program, "[()]\n" * count + f"[{expected}]\n"))
        for key, values in samples.items():
            print(title, key, steps, sizes[key], *(median(col) for col in zip(*values)), flush=True)


if __name__ == "__main__":
    main()
