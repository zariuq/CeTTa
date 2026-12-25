"""Membership after checking nested compact descriptions.

Each clause requires one of two named members. Construct the checked
plans on every route. Compare direct evaluation against explicit
products of alternatives, pruning by absorption, and a cached table of
the candidate's answers to each different atomic membership question.
The row language of these three reference readers is Contains, Both,
Either; the production reader also admits names and self tests.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

ROOT = Path(__file__).resolve().parents[2]

PRELUDE = """!(import! &self relay (id))
!(import-as! &self evidence ev)
!(import! &self set)
!(import! &self compact)
(= (bench:prune $xs)
   (foldl-atom $xs () $out $x
     (if (foldl-atom $out False $found $y (if $found True (ev:subset $y $x)))
        $out
        (cons-atom $x (filter-atom $out $z (not (ev:subset $x $z)))))))
(= (bench:clauses $r $reduce)
    (case $r
       (((Contains $p) (($p)))
        ((Either $l $u)
           ($reduce (set:cat (bench:clauses $l $reduce) (bench:clauses $u $reduce))))
        ((Both $l $u)
           (let* (($left (bench:clauses $l $reduce)) ($right (bench:clauses $u $reduce)))
             ($reduce (foldl-atom $left () $rs $x
               (foldl-atom $right $rs $out $y (cons-atom (set:cat $x $y) $out)))))))))
(= (bench:expand $p $t $reduce)
    (foldl-atom (bench:clauses $t $reduce) False $hit $xs
      (if $hit True (foldl-atom $xs True $ok $v (if $ok (compact:in $v $p) False)))))
(= (bench:read $live (Contains $a)) (ev:has $live $a))
(= (bench:table $p $t)
    (let* (($keys (foldl-atom (compact:terms $t) () $seen $v (ev:insert $seen $v)))
           ($live (filter-atom $keys $v (compact:in $v $p))))
        (ev:test bench:read $live $t)))
(= (bench:run $mode $x $y)
    (case (compact:plan (quote (PairSet $x $y)) 60000)
      (((Plan ($a (Plan () $test)) Never)
          (case $mode
            ((direct (compact:in $a (Plan () $test)))
             (table (bench:table $a $test))
             (product (bench:expand $a $test id))
             (prune (bench:expand $a $test bench:prune)))))
       ($other $other))))
"""


def label(n):
    v = "EmptySet"
    for _ in range(n):
        v = f"(PairSet EmptySet {v})"
    return v


def combine(op, clauses):
    t = clauses[-1]
    for c in reversed(clauses[:-1]):
        t = f"({op} {c} {t})"
    return t


def query(size, subject, route):
    shared = subject == "overlap"
    leaves = [f"(Either (In {label(0 if shared else i*2)} x) (In {label(i*2+1)} x))"
              for i in range(size)]
    if subject == "repeated":
        # The same difficult positive test occurs in every clause.
        leaves = [f"(Either (In {label(2*size - 1)} x) (In {label(2*size - 2)} x))"] * size
    query = f"(Collect (fn x {combine('Both', leaves)}))"
    if subject == "full":
        source = "(Collect (fn t (Same t t)))"
    elif subject == "none":
        source = "EmptySet"
    else:
        odds = [f"(Same y {label(i*2+1)})" for i in range(size)]
        source = f"(Collect (fn y {combine('Either', odds)}))"
    return (PRELUDE + f"!(bench:run {route} (quote {source}) (quote {query}))",
            "[()]\n"*4 + f"[{subject != 'none'}]\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("groups subject route instructions peak_KiB")
    for n, subject in [(1, "full"), (4, "odd"), (7, "overlap"), (7, "repeated"), (8, "none"), (8, "full")]:
        routes = ["direct", "table"]
        if subject != "repeated":
            routes.append("product")
        if n <= 4 or subject == "overlap":
            routes.append("prune")
        samples = {route: [] for route in routes}
        for rep in range(args.repeat):
            for route in routes[::1 if rep % 2 == 0 else -1]:
                samples[route].append(measure(binary, *query(n, subject, route)))
        for route, data in samples.items():
            print(n, subject, route, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
