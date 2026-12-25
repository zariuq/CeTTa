"""First distinguishing membership depth, including stream and observer construction."""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure

SOURCE = """!(import! &self relay (reverse))
!(import! &self nat)
!(import! &self stream)
!(import! &self stream (Stream Unfold))
!(import! &self set)
!(import-as! &self stream-view stream)

(= (bench:single $x) (set:pair $x $x))
(= (bench:cell $label $rest)
   (let $x (set:interpret (set:ordinal $label) compact)
     (bench:single (set:pair (bench:single $x) (set:pair $x $rest)))))
(= (bench:explicit (Window $d $xs))
   (foldl-atom (reverse $xs) (set:interpret (Picture 0 ((0))) compact)
      $tail $x (bench:cell $x $tail)))
(= (bench:table $s $t $d)
   (set:distinguish (Depth $d) (bench:explicit (stream:window $s $d))
                                (bench:explicit (stream:window $t $d))))
(= (bench:shared $s $t $d)
   (set:distinguish (Depth $d) (stream:perspective $s) (stream:perspective $t)))
(= (bench:windows $s $t $d)
   (let* (((Window $n $xs) (stream:window $s $d))
          ((Window $m $ys) (stream:window $t $d))
          ($onset (foldl-atom (set:indices $xs) (+ $d 1) $best $i
            (let* (($x (index-atom $xs $i)) ($y (index-atom $ys $i))
                   ($k (+ (* 3 (+ 1 $i)) (+ 1 (if (< $x $y) $x $y)))))
              (if (or (== $x $y) (>= $k $best)) $best $k)))))
      (if (> $onset $d) (AgreeThrough $d) (DifferentAt $onset))))
(= (bench:signal $a $b)
   (let* (($x (nat:term $a)) ($y (nat:term $b)))
     (quote (Unfold Nat Nat $x (fn i (Pair i $y))))))
; A later, cheaper distinction may win. The first possible depth
; for position i is 3*(i+1)+1. Stop when that can no longer improve
; the best tested depth. The bound is strict on both sides.
(= (bench:plain $left $right $d)
   (if (set:nat $d)
      (case (type:check $left (Stream Nat))
        (((Checked $a)
           (case (type:check $right (Stream Nat))
             (((Checked $b) (bench:step $left $right 3 (+ 1 $d) (AgreeThrough $d)))
              ($error (Unresolved stream $error)))))
         ($error (Unresolved stream $error))))
      (Invalid depth)))
(= (bench:step $s $t $base $stop $best)
   (if (>= (+ $base 1) $stop) $best
     (case ((stream:tick Nat $s) (stream:tick Nat $t))
       ((((Tick $x $u) (Tick $y $v))
          (let* (($a (nat:read $x)) ($b (nat:read $y)))
            (if (or (== $a Unresolved) (== $b Unresolved)) (Unresolved stream label)
              (let $onset (+ 1 (+ $base (if (< $a $b) $a $b)))
                 (if (and (not (== $a $b)) (< $onset $stop))
                    (bench:step $u $v (+ 3 $base) $onset (DifferentAt $onset))
                    (bench:step $u $v (+ 3 $base) $stop $best))))))
        ($other (Unresolved stream step))))))

; A state-cycle comparator on the typed streams, without material
; observations. Label mismatch alone cannot give the earliest depth,
; so the unequal branch still needs the pointwise calculation.
(= (bench:cycle $s $t $d)
    (let $labels (if (== $d 0) 0 (// (- $d 1) 3))
       (case (stream:compare Nat $s $t $labels)
          (((Cycle $start $period) (AgreeThrough $d))
           ((Open $steps) (AgreeThrough $d))
           ($other (bench:plain $s $t $d))))))
"""


def tasks():
    # The first label can be costly to tell apart, even when it
    # differs. The second difference can overtake it.
    yield "early", (0, 0), (1, 0), 4
    yield "later", (10, 0), (11, 1), 7
    yield "equal", (1, 0), (1, 0), None


def program(route, a, b, d):
    f = "stream:distinguish" if route == "scan" else f"bench:{route}"
    return (SOURCE + f"!({f} (bench:signal {a[0]} {a[1]}) "
            f"(bench:signal {b[0]} {b[1]}) {d})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depths", type=int, nargs="+", default=[3, 7, 16, 31])
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--table-through", type=int, default=7,
                        help="include the copying set:pair baseline through this depth")
    parser.add_argument("--compact-only", action="store_true",
                        help="compare the two numerical observers without graph construction")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("depth question route instructions peak_KiB")
    for d in args.depths:
        for label, a, b, first in tasks():
            expected = (f"(DifferentAt {first})" if first is not None and first <= d
                        else f"(AgreeThrough {d})")
            routes = ["windows", "plain", "cycle", "scan"]
            if not args.compact_only:
                routes.insert(0, "shared")
            if not args.compact_only and d <= args.table_through:
                routes.insert(0, "table")
            samples = {route: [] for route in routes}
            for repeat in range(args.repeat):
                for route in routes[::1 if repeat % 2 == 0 else -1]:
                    samples[route].append(measure(binary, program(route, a, b, d),
                                                  "[()]\n"*6 + f"[{expected}]\n"))
            for route, data in samples.items():
                print(d, label, route, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
