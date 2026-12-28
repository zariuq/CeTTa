"""An open equation or separately selected proofs at the same arguments.

All policies produce the exact ground terms and types, not just normal forms.
The manual path specializes this particular single-variable proof using
contextual matching. The prepared path accepts general dependent prefixes.
"""
import argparse
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]
FAMILY = (ROOT / "examples/relay/reply_depth.metta").read_text().split("!(bind! &neutral", 1)[0]


def numeral(i):
    return "(succ " * i + "zero" + ")" * i


def expected(i):
    return f"""(Has (Refl {numeral(i + 4)})
      (Id Nat
       (IndG Reply (Params Nat) (fn i (fn t Nat))
         (Cases (Case leaf (fn m (fn x x))) (Case fork (fn m (fn next (fn ih (succ (App ih m)))))))
         (Indices {numeral(i + 1)})
         (fork Nat {numeral(i)} (fn j Nat (Pair (succ (succ j))
           (fork Nat (succ j) (fn k Nat (Pair k (leaf Nat k (succ k)))))))))
       {numeral(i + 4)}))"""


def setup(n):
    return FAMILY + f"""
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &inputs (quote ({" ".join(numeral(i) for i in range(n))})))
!(bind! &wanted (quote ({" ".join(expected(i) for i in range(n))})))
!(bind! &key (math:stamp &m))
(= (record $sig $left $right)
   (if (and (== (Signature $sig) &key) (== $left $right)) $right Mismatch))
"""


POLICIES = {
    "batch": """!(let (Translations (Selections N) $rows) (interface:batch &m &wanted 3000000)
       (== &wanted (map-atom $rows (Translation $sig $ss $src $dst $proof)
                     (record $sig $src $dst))))""",
    "received": """!(let* (($p (interface:translate-one &m &law 3000000))
              ((Ready $make) (interface:instances &m &law $p 3000000)))
       (== &wanted (map-atom &inputs $x
          (let (Instance $sig $args $src $dst) (App $make (cons-atom $x ()))
            (record $sig $src $dst)))))""",
    "local": """!(let (Prepared $p $make $run) (interface:plan &m &law 3000000)
       (== &wanted (map-atom &inputs $x
          (let (Instance $sig $args $src $dst) (App $make (cons-atom $x ()))
            (record $sig $src $dst)))))""",
    "manual": """!(let* (((Translation $sig $ss $src $dst $proof)
                (interface:translate-one &m &law 3000000))
              (True (and (== $src &law) (== $src $dst)))
              ((Has (fn x Nat (ctx $t x)) (Pi y Nat (ctx $T y))) $dst)
              ($read (math:reviewer &m)))
       (== &wanted (map-atom &inputs $x
          (let* (((Judged $id $ask (Checked $a)) (App $read (quote (type:check $x Nat))))
                 ($v (ctx $t $x)) ($U (ctx $T $x))
                 ((Judged $k $q (Checked $b)) (App $read (quote (type:check $v $U))))
                 ($out (quote (Has $v $U))))
            (if (and (== $sig $k) (== $id $k)) (record $k $out $out) Mismatch)))))""",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    print("applications policy instructions peak_KiB")
    for n in (1, 4, 12):
        pre = setup(n)
        rows = {key: [] for key in POLICIES}
        order = list(POLICIES)
        for rep in range(args.repeat):
            for key in order:
                source = pre + POLICIES[key].replace("(Selections N)", f"(Selections {n})")
                rows[key].append(measure(binary, source, "[()]\n" * 7 + "[True]\n"))
            order = order[1:] + order[:1]
        for key, values in rows.items():
            print(n, key, *(median(col) for col in zip(*values)), flush=True)


if __name__ == "__main__":
    main()
