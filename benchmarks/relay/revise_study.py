"""Recheck a family of revised scientific tables under one fixed client.

The individual routes check a concrete certificate per table. Series
checks one open proof and tests membership; it does not materialize
individual certificates. All the compared proposals are in the family. Charge the initial proof, module admission
and each recheck. The open method additionally pays for read discovery,
generalization and admitting its opaque theorem.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def table(columns, edit):
    def row(q):
        return "(" + " ".join(str(x) for x in q) + ")"
    # The first question selects a pair. The two left candidates have
    # several interchangeable instruments; the right candidates have one.
    a = [0] + [0]*columns + [edit % 2]
    b = [0] + [1]*columns + [(edit >> 1) % 2]
    c = [1] + [(edit >> (2+j)) % 2 for j in range(columns)] + [0]
    d = [1] + [(edit >> (2+j+columns)) % 2 for j in range(columns)] + [1]
    return "(" + " ".join(row(q) for q in (a, b, c, d)) + ")"


def workload(columns, count, route):
    left = "(Probe 1 (Identified 0) (Identified 1))"
    for j in range(2, columns + 1):
        left = f"(Either {left} (Probe {j} (Identified 0) (Identified 1)))"
    tree = f"(Probe 0 {left} (Probe {columns+1} (Identified 2) (Identified 3)))"
    src = f"""!(import-as! &self mathematics math)
!(import! &self diagnose)
!(import! &self report)
!(import! &self repair)
!(import! &self repair (mask:declaration mask:instance mask:prepare
                        mask:series))
!(bind! &tree (quote {tree}))
!(bind! &rows (quote {table(columns, 0)}))
!(bind! &p (diagnose:program &tree))
!(bind! &m (math:freeze))
"""
    want = ["()"]*9
    if route == "series":
        group = " ".join(table(columns, i) for i in range(count))
        src += f"""!(let (Series $law $results)
            (mask:series &m &rows &p 2 (quote ({group}))) $results)
"""
        want.append("(" + " ".join(["Fits"]*count) + ")")
    else:
        if route == "open":
            src += """!(bind! &law (mask:prepare &m &rows &p 2))
!(let $d (mask:declaration &law stable) (add-atom &self $d))
!(bind! &active (math:freeze))
(= (inspect-table $r)
    (repair:check &active $r &tree 2 Specialized (mask:instance (quote (Named stable)) $r)))
"""
            want += ["()"]*3
        elif route == "derive":
            src += """(= (inspect-table $r) (repair:derive &m $r &tree 2 Fresh))\n"""
        else:
            src += """!(bind! &prior (report:derive &m &rows &p 2))
(= (inspect-table $r) (repair:recheck &m $r &tree 2 &prior))
"""
            want.append("()")
        src += """(= (check-table $r)
   (case (inspect-table $r)
     (((Adapted $method $t $prog $proof) Checked)
      ($bad $bad))))
"""
        for i in range(count):
            src += f"!(check-table (quote {table(columns, i)}))\n"
            want.append("Checked")
    return src, "".join(f"[{x}]\n" for x in want)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--columns", type=int, nargs="+", default=[2, 8])
    parser.add_argument("--counts", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if min(*args.columns, *args.counts, args.repeat) < 1:
        parser.error("columns, report counts and repetitions must be positive")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("alternatives tables route instructions peak_KiB")
    for d in args.columns:
        for n in args.counts:
            samples = {r: [] for r in ("derive", "recheck", "open", "series")}
            for i in range(args.repeat):
                for route in list(samples)[::1 if i % 2 == 0 else -1]:
                    samples[route].append(measure(binary, *workload(d, n, route)))
            for route, group in samples.items():
                print(d, n, route, *map(median, zip(*group)), flush=True)


if __name__ == "__main__":
    main()
