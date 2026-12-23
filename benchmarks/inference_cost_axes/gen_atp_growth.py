#!/usr/bin/env python3
"""Emit ordinary MeTTa for separate given-clause and proof checking measurements."""

import argparse
import json


def discovery(pairs, phase):
    # Each positive unit has exactly one complementary negative unit. The
    # positive-first join visits each resolvable pair in just one orientation.
    clauses = " ".join(f"((pos (p a{i}))) ((neg (p a{i})))" for i in range(pairs))
    candidates = "(, (literal $a (gc:pos $p) ()) (literal $b (gc:neg $p) ()))"
    queries = {
        "clauses": "(match $kb (clause $i $c) $i)",
        "candidates": f"(match $kb {candidates} (candidate $a $b))",
        "inferences": f"(match $kb {candidates} (gc:binary $kb $a $b))",
    }
    print("!(import! &self examples/atp/given_clause.metta)")
    print(f"!(let $kb (gc:start-with (oldest none none) ({clauses}))")
    print(f"   (let $items (collapse {queries[phase]}) (size-atom $items)))")


def partners(size, shape, repetitions, program):
    # Include the given clause itself in the active set. Single matching
    # resolution partners give two ordered pairs. Rewriting the positive
    # equality with itself gives two orientations in each parental order.
    if shape == "equality":
        rows = [f"((pos (p (f a{i}))))" for i in range(size)]
        rows.append(f"((pos (eq (f a{size - 1}) (g a{size - 1}))))")
        count = 5
    else:
        rows = [f"((pos (p a{i})))" for i in range(size)]
        goal = {"sparse": f"(p a{size - 1})", "dense": "(p $x)", "miss": "(q $x)"}[shape]
        rows.append(f"((neg {goal}))")
        count = {"sparse": 2, "dense": 2 * size, "miss": 0}[shape]
    print(f"!(import! &self {json.dumps(program)})")
    print(f"""!(let* (($kb (gc:start-with (oldest none none) ({' '.join(rows)})))
        ($ids (collapse (match $kb (passive $id $w) ($id $w))))
        ($_active (collapse (let* ((($i $weight) (superpose $ids))
                                    ($_remove (remove-atom $kb (passive $i $weight))))
                              (add-atom $kb (active $i)))))
        ($total (foldl-atom ({'0 ' * repetitions}) 0 $n $_i
                   (let $hits (collapse (gc:infer $kb {size}))
                      (+ $n (size-atom $hits))))))
     (if (== $total {repetitions * count}) (Count $total) (Incorrect $total)))""")


def chain(length):
    # Emit a proof directly, so no search, proof extraction or TPTP reading
    # is charged to verification. Resolve p0 with ~p0 | p1, then p1 with
    # ~p1 | p2, and so on, ending at the negative unit.
    print("!(import! &self examples/atp/tptp_resolution/trace_check.metta)")
    print("""(= (source) (fo-resolution:source-digest "units"))
(= (occ $i) (fo-resolution:occurrence (source) $i))
(= (clause $i $name $lits)
   (fo-resolution:clause (occ $i) (fo-resolution:formula-name-integer $name)
     (fo-resolution:role "axiom") $lits))
(= (pos $name) (fo-resolution:literal-positive (pred $name)))
(= (neg $name) (fo-resolution:literal-negative (pred $name)))
(= (pred $name)
   (fo-resolution:atom-predicate
     (fo-resolution:symbol-name (fo-resolution:symbol-lower) $name)
     (fo-resolution:terms-nil)))
(= (unit $lit) (fo-resolution:literals-cons $lit (fo-resolution:literals-nil)))
(= (use $id) (fo-proof:parent $id 0 (fo-proof:substitution (fo-proof:bindings-nil))))
(= (given $i) (use (fo-proof:input-clause (occ $i))))
(= (derived $i) (fo-proof:derived-clause $i))""")
    print('(= (inputs) (fo-resolution:clauses-cons (clause 0 "0" (unit (pos "p0")))')
    for i in range(length - 1):
        print(f'  (fo-resolution:clauses-cons (clause {i + 1} "{i + 1}" '
              f'(fo-resolution:literals-cons (neg "p{i}") (unit (pos "p{i + 1}"))))')
    print(f'  (fo-resolution:clauses-cons (clause {length} "{length}" (unit (neg "p{length - 1}")))')
    print("  (fo-resolution:clauses-nil)" + ")" * (length + 2))
    print("(= (steps)")
    for i in range(length):
        left = "(given 0)" if not i else f"(use (derived {i - 1}))"
        conclusion = "(fo-resolution:literals-nil)" if i + 1 == length else f'(unit (pos "p{i + 1}"))'
        print(f"  (fo-proof:steps-cons (fo-proof:step (derived {i}) "
              f"{left} (given {i + 1}) {conclusion})")
    print("  (fo-proof:steps-nil)" + ")" * (length + 1))
    print("!(tptp-resolution-example:check:certificate (fo-resolution:problem (source) (inputs))")
    print(f"  (fo-proof:certificate (source) (steps) (derived {length - 1})))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("clauses", "candidates", "inferences", "certificate", "partners"))
    parser.add_argument("size", type=int, help="number of pairs, preceding clauses or resolution steps")
    parser.add_argument("--shape", choices=("sparse", "dense", "miss", "equality"), default="sparse",
                        help="shape of a partner query")
    parser.add_argument("--repeat", type=int, default=1, help="partner queries, zero for setup alone")
    parser.add_argument("--program", default="examples/atp/given_clause.metta",
                        help="partner search implementation to import")
    args = parser.parse_args()
    if args.size < 1:
        parser.error("size must be positive")
    if args.repeat < 0:
        parser.error("repeat must be nonnegative")
    if args.phase == "partners":
        partners(args.size, args.shape, args.repeat, args.program)
    elif args.phase == "certificate":
        chain(args.size)
    else:
        discovery(args.size, args.phase)


if __name__ == "__main__":
    main()
