"""Whole cost of reviewing a series of independent diagnosis records.

Each program identifies a complete binary table. The decision tree is
fixed so its synthesis is not in the comparison. Charge checking, proof
discovery, storage, signature changes and the forecast of each record.
Compare the approved row, not signature identity or publication rights.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def nat(n):
    return "(succ " * n + "zero" + ")" * n


def tree(depth, q=0, prefix=0):
    if q == depth:
        return f"(Return Nat (fn i (ReadingBit i)) Nat {nat(prefix)})"
    left = tree(depth, q+1, 2*prefix)
    right = tree(depth, q+1, 2*prefix+1)
    return f"(Ref testBit {nat(q)} {left} {right})"


def record(bits):
    tape = []
    for q, x in enumerate(bits):
        reply = f"({'bright' if x == '1' else 'dark'} {nat(q)})"
        tape.append(f"(Observed (Consult {q} () dialogue {nat(q)}) station "
                    f"{reply} (ReadingBit {nat(q)}) {reply})")
    return "(" + " ".join(tape) + ")"


def workload(depth, count, mode):
    bits = [format(i, f"0{depth}b") for i in range(2**depth)]
    table = " ".join("(" + " ".join(row) + ")" for row in bits)
    src = f"""!(import! &self lists (nil))
!(import-as! &self mathematics math)
!(import! &self effects (Return))
!(import! &self policy (Vote))
!(import! &self readiness (preferReady))
!(import! &self diagnose (dark Investigation ReadingBit testBit))
!(import! &self report)
!(import! &self report (Certification Finding))
(: client (Definition (Ref Investigation) {tree(depth)}))
!(bind! &rows (quote ({table})))
!(bind! &p (quote (Ref client)))
!(bind! &m (math:freeze))
"""
    expected = ["()"]*11
    basis = "Derive"
    if mode != "derive":
        src += f"!(bind! &cache (report:derive &m &rows &p {depth}))\n"
        expected.append("()")
        basis = "&cache"
    if mode == "named":
        src += f"""!(let* (((CandidateProof $e) &cache) ($xs (report:catalog &rows)) ($p &p))
          (add-atom &self (quote (: covered (Opaque (Certification $xs $p {nat(depth)}) $e)))))
!(bind! &m (math:freeze))
"""
        expected += ["()", "()"]
        basis = "(quote (CandidateProof (Ref covered)))"
    for i in range(count):
        j = i % len(bits)
        tape = record(bits[j]).replace(" station ", f" station{i} ")
        src += f"""!(let* (($xs &rows) ($p &p)
            ($d (quote (StudyReport $xs $p {depth}
                    (Ref preferReady Nat (fn i (ReadingBit i)) Nat)
                    {tape} (nil (Pi s Finding Vote))))))
          (case (report:prepare &m $d {basis})
             (((Reviewed (Edition $s $original $result) $article) $result)
              ($bad $bad))))
"""
        expected.append(nat(j))
    return src, "".join(f"[{x}]\n" for x in expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depths", type=int, nargs="+", default=[1, 3])
    parser.add_argument("--counts", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if min(*args.depths, *args.counts, args.repeat) < 1:
        parser.error("depths, report counts and repetitions must be positive")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("worlds reports basis instructions peak_KiB")
    for d in args.depths:
        for n in args.counts:
            samples = {r: [] for r in ("derive", "evidence", "named")}
            for i in range(args.repeat):
                for route in list(samples)[::1 if i % 2 == 0 else -1]:
                    samples[route].append(measure(binary, *workload(d, n, route)))
            for route, group in samples.items():
                print(2**d, n, route, *map(median, zip(*group)), flush=True)


if __name__ == "__main__":
    main()
