"""Recheck a graph after actual port replacements, including preparation.

Three empty leaves share the same bounded behavior. In one workload the
parent moves between those leaves, independent of the number of unary
predecessors. In the other it loses its only successor, changing the
first reading already. A guard may be more expensive than early exit.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


PRELUDE = """!(import-as! &self evidence ev)
!(import! &self graph)
!(import! &self set)
(= (bench:make $n)
  (let* (($g (new-space))
         ($a (graph:sort $g Point))
         ($b (graph:role $g Point next Point bag))
         ($ids (map-atom (range-atom 0 $n) $i (graph:node $g $i Point state)))
         ($ports (map-atom (range-atom 3 $n) $i
                 (graph:attach $g $i next 0 (if (== $i 3) 0 (- $i 1))))))
    $g))

; Check all roots after each round, stopping at the first discrepancy
; or a stable partition. No assumption about agreement of row numbers
; between independently interned graphs.
(= (bench:early $xs $ys $cs $depth)
   (if (== $depth 0) True
     (let* (($a (set:signatures $xs $cs))
            ($b (set:signatures $ys $cs)))
       (if (== $a $b)
         (let* (($dict (foldl-atom $a () $seen $key (set:intern $seen $key)))
                ($next (map-atom $a $key (set:pos $dict $key))))
            (if (== $cs $next) True
               (bench:early $xs $ys $next (- $depth 1))))
         False))))

(= (bench:make-watch $g $n $policy)
   (if (ev:has (direct reduced) $policy) (set:prepare-monitor $g Point next $n $policy)
     (let (Frame $s $r $ids $xs $facts) (set:snapshot $g Point next)
       (fn space (bench:check $policy $n $ids $xs (set:snapshot space Point next))))))
(= (bench:check $policy $n $ids $xs (Frame $s $r $other $ys $facts))
   (if (== $ids $other)
     (let $same (if (== $policy early) (bench:early $xs $ys (set:initial $xs) $n)
                   (let $cs (set:colours $xs (set:initial $xs) (- $n 1))
                     (== (set:signatures $xs $cs) (set:signatures $ys $cs))))
        (if $same (Retained $n) (Changed $n)))
     (Rebuild vertices)))
(= (bench:update $g $event)
   (if (== $event drop)
       (count (transform:commit-one $g (take (Port 3 next 0 $old)) ()))
       (count (transform:commit-one $g (take (Port 3 next 0 $old)) (Port 3 next 0 $event)))))
(= (bench:run $n $policy $events)
   (let* (($g (bench:make $n)) ($watch (bench:make-watch $g $n $policy)))
     (map-atom $events $event
       (let $did (bench:update $g $event)
         (Event $did ($watch $g))))))
"""

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("nodes edits route instructions peak_KiB")
    for n, events in [(6, ["drop"]), (12, ["drop"]), (12, [1, 2]*3), (24, [1, 2]*3)]:
        expected = " ".join(f"(Event 1 ({'Changed' if v == 'drop' else 'Retained'} {n}))" for v in events)
        samples = {route: [] for route in ["early", "fresh", "direct", "reduced"]}
        for rep in range(args.repeat):
            for route in list(samples)[::1 if rep % 2 == 0 else -1]:
                source = PRELUDE + f"!(bench:run {n} {route} ({' '.join(map(str, events))}))"
                samples[route].append(measure(binary, source, "[()]\n"*3 + f"[({expected})]\n"))
        for route, data in samples.items():
            print(n, len(events), route, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
