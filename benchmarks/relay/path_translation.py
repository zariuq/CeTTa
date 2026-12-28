"""Cost of requesting one checked translation, including normalization.

Compare selecting a witness after full discovery, pulling a single
translation from a search, and preferring an answer at the root mode.
The observer is the normalized term AND its type, not proof syntax.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]
PRELUDE = """!(import! &self judgment)
!(import-as! &self mathematics math)
!(import! &self theory)
!(bind! &m (math:freeze))
(= (after-search $m (Has $t $a) $n)
   (let* (($claim (quote (translate $t $a)))
          ((Candidates $proofs) (theory:candidates ExplicitPaths $claim $n))
          ($proof (car-atom $proofs))
          ((translate $x $y $u $b) (theory:conclusion $claim $proof)))
     (judgment:check-translation $m (Has $t $a) (Has $u $b) $proof $n)))
(= (after-page $m $q $n)
   (let (Page ($r) $how) (take (search (judgment:translate $m $q $n)) 1) $r))
(= (observe-answer (Translation $key $src (Has $u $b) $proof))
   (type:normal (Ann $b $u)))
"""
LOW = "(Id (Sort 0) Nat Nat)"
HIGH = "(Id (Sort 1) Nat Nat)"


def lift(index):
    return f"(J (Sort 0) Nat (Lam (Lam (Id (Sort 1) Nat (idx 1)))) (Refl Nat) Nat (idx {index}))"


def problem(width):
    # Under every Sigma the index of the original path grows by one.
    if not width:
        return "(Has zero Nat)", "(Normal Nat zero)"
    term = value = goal = target = None
    for i in reversed(range(width)):
        p = lift(i)
        at = f"(Id {HIGH} p p)"
        here = f"(Id {HIGH} {p} {p})"
        result = f"(Refl {lift(0)})"
        if term is None:
            term, value, goal, target = "(Refl p)", result, at, here
        else:
            term = f"(Pair (Refl p) {term})"
            value = f"(Pair {result} {value})"
            goal = f"(Sigma r{i} {at} {goal})"
            target = f"(Sigma {here} {target})"
    source = f"(Has (fn p {LOW} {term}) (Pi p {LOW} {goal}))"
    return source, f"(Normal (Pi {LOW} {target}) (Lam {LOW} {value}))"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("fields method instructions peak_KiB")
    for width in (0, 1, 3, 5):
        claim, normal = problem(width)
        expected = "[()]\n" * 4 + f"[{normal}]\n"
        methods = ["after-search", "after-page", "judgment:translate-one"]
        if not width:
            methods.append("judgment:translate")
        samples = {key: [] for key in methods}
        for rep in range(args.repeat):
            for key in (reversed(methods) if rep % 2 else methods):
                source = PRELUDE + f"!(observe-answer ({key} &m (quote {claim}) 5000000))"
                samples[key].append(measure(binary, source, expected))
        for key, rows in samples.items():
            print(width, key, *(median(column) for column in zip(*rows)), flush=True)


if __name__ == "__main__":
    main()
