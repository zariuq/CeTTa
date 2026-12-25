#!/usr/bin/env python3
"""Compare whole histories of equation edits, including the first compilation.

Each version is installed then called in both readings. Check all scoped
records for every version separately, outside the measurements.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median
import subprocess

from normalize import measure


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def survey(count, edit):
    path = Path(__file__).resolve().parents[2] / "examples/relay/length_after_map.metta"
    text = path.read_text().split("!(bind! &m ", 1)[0]
    setup = text[text.index("!(bind! &vec "):] + "\n!(bind! &all (cons-atom (On Vec &doc) &items))"
    setup += "\n!(bind! &basis &vec)" if edit else ""
    history = []
    for i in range(count):
        base = nat(i) if edit else "(Ref correction)"
        prepare = "" if edit else f"""
!(bind! &basis (let $defs (cdr-atom (module:inspect &vec))
   (module:install (cons-atom Source (cons-atom
      (quote (Record (: correction (Definition Nat {nat(i)})))) $defs)))))"""
        prepare += f"""
!(bind! &adjust (quote (On Nat (Source
    (Record (: rec.adjust (Pi n Nat Nat)))
    (Record (= (rec.adjust zero) {base}))
    (Record (= (rec.adjust (succ $k)) (succ (rec.adjust $k))))))))
!(bind! &inputs (cons-atom &adjust &all))"""
        mapped = "(rec.map Nat Nat (Ref rec.adjust) (succ zero) (Cons Nat zero (succ zero) (Nil Nat)))"
        queries = [(mapped, f"(Cons Nat zero {nat(i+1)} (Nil Nat))"),
                   (mapped.replace("(rec.map ", "(Ref rec.map "), f"(Cons Nat zero {nat(i+1)} (Nil Nat))"),
                   (f"(rec.length-is-index Nat (succ zero) {mapped})", "(Refl (succ zero))")]
        history.append((prepare, queries))
    return setup, history

def table(count, size):
    names = [f"c{i}" for i in range(size)]
    ctors = " ".join(f"({k} Reading)" for k in names)
    setup = f"""
!(bind! &basis (module:install (quote (Source (Record
  (: Reading (Inductive 0 (Sort 0) (Constructors {ctors}))))))))"""
    history = []
    for i in range(count):
        result = names[(i + 1) % size]
        clauses = " ".join(f"(Record (= (rec.next {x}) {y}))"
                           for x, y in reversed(list(zip(names, [result, *names[2:], names[0]]))))
        prepare = f"""
!(bind! &inputs (quote ((On Reading (Source
    (Record (: rec.next (Pi t Reading Reading))) {clauses})))))"""
        history.append((prepare, [("(rec.next c0)", result), ("(Ref rec.next c0)", result)]))
    return setup, history


def workload(setup, history, reuse, inspect=False):
    library = "import! &self build" if reuse else "import-as! &self family-equations ind"
    source = f"!({library})\n{setup}\n"
    expected = "[()]\n" * source.count("!(")
    for i, (prepare, queries) in enumerate(history):
        source += prepare + "\n"
        if reuse:
            head = "build:revise &plan" if i else "build:start"
            step = f"!(bind! &plan ({head} &basis &inputs))\n!(bind! &m (build:module &plan))\n"
        else:
            step = "!(bind! &m (ind:library &basis &inputs))\n"
        source += step
        expected += "[()]\n" * (prepare.count("!(") + step.count("!("))
        if inspect:
            source += "!(module:scoped &m)\n"
        for query, answer in queries:
            source += f"!(module:query &m (quote {query}))\n"
            expected += f"[(Answers ({answer}))]\n"
    return source, expected


def check(binary, setup, history):
    modules = []
    for reuse in [False, True]:
        source, expected = workload(setup, history, reuse, inspect=True)
        run = subprocess.run([binary, "--lang", "relay", "--expr", source],
                             check=True, capture_output=True, text=True, timeout=60)
        rows = [s for s in run.stdout.splitlines() if s.startswith("[(ScopedRecords ")]
        if len(rows) != len(history) or "".join(s for s in run.stdout.splitlines(keepends=True)
                                               if not s.startswith("[(ScopedRecords ")) != expected:
            raise AssertionError((reuse, run.stdout[-240:], expected[-240:]))
        modules.append(rows)
    if modules[0] != modules[1]:
        raise AssertionError("different scoped modules")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--versions", type=int, default=6)
    parser.add_argument("--size", type=int, default=48)
    opts = parser.parse_args()
    if opts.repeat < 1 or opts.versions < 2 or opts.size < 2:
        parser.error("use positive repetitions and at least two versions and constructors")
    binary = opts.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("workload versions builder instructions peak_KiB")
    for label, (setup, history) in [
            ("correction", survey(opts.versions, False)),
            ("equation", survey(opts.versions, True)),
            ("table", table(opts.versions, opts.size))]:
        check(binary, setup, history)
        for versions in [1, len(history)]:
            routes = {mode: workload(setup, history[:versions], mode == "retained")
                      for mode in ["fresh", "retained"]}
            samples = {mode: [] for mode in routes}
            for i in range(opts.repeat):
                for mode in list(routes)[::1 if i % 2 == 0 else -1]:
                    samples[mode].append(measure(binary, *routes[mode]))
            for mode, group in samples.items():
                print(label, versions, mode, *(median(xs) for xs in zip(*group)), flush=True)


if __name__ == "__main__":
    main()
