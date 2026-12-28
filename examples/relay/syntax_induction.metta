; Derive syntax from installed declarations, without using guest proofs.
!(import! &self syntax)
!(bind! &resets (quote (("Seal" 0))))
!(bind! &twice (quote (Abs (fn x (Call x x)))))
!(bind! &escape (quote (Abs (fn x (Seal x)))))

; Count occurrences, not distinct rows in a proof.
(= (nodes $tag $kids) (foldl-atom $kids 1 $n $k (+ $n $k)))
!(syntax:fold Sealed &resets "Term" &twice nodes 60000)
!(syntax:fold Sealed &resets "Term" &escape nodes 60000)
!(syntax:fold Sealed &resets "Term" (quote (Seal (Abs (fn x x)))) nodes 60000)

; How often is each binder used? Names are local to one derivation.
(= (uses (Variable $sort $stage $x) ()) (Uses ($x) ()))
(= (uses (Constructor $op $sort $ports $fresh) $kids)
   (let* (($all (foldl-atom $kids () $xs (Uses $names $counts) (union-atom $xs $names)))
          ($below (foldl-atom $kids () $ys (Uses $names $counts) (union-atom $ys $counts)))
          ($here (map-atom $fresh $x
                   (size-atom (filter-atom $all $v (== $v $x))))))
     (Uses (filter-atom $all $v (== (filter-atom $fresh $x (== $x $v)) ()))
           (union-atom $here $below))))

!(syntax:fold Sealed &resets "Term" &twice uses 60000)
!(syntax:fold Sealed &resets "Term" (quote (Seal (Abs (fn x x)))) uses 60000)
!(syntax:fold Dependent () "Method" (quote (Case succ (fn n (fn ih n)))) uses 60000)
!(syntax:fold RequestReplay () "Program"
   (quote (AskFor zero (fn x (AskFor x (fn y (Return (Pair x y))))))) uses 60000)

; A revision may invalidate some derivations while leaving others intact.
(= (revise-scope $term)
   (let (Admitted $a) (syntax:prove Sealed () "Term" $term 60000)
     (syntax:replay Sealed &resets "Term" $term $a 60000)))
!(revise-scope &twice)
!(revise-scope &escape)

; The language as a whole loses terms, although some proofs survive.
!(syntax:revision Sealed () &resets)
!(syntax:revision Sealed &resets ())

; Ask many different scope questions about the very same term.
; The request may use x but its continuation may instead have to
; stand on its own. The inner binder y is local in either policy.
!(let* (($term (quote (AskFor zero (fn x (AskFor x (fn y (Return (Pair x y))))))))
        ((Watching $needs $review) (syntax:watch RequestReplay "Program" $term 60000)))
   (Changes $needs
      ($review (quote (("AskFor" 1))))
      ($review (quote (("Pair" 0) ("AskFor" 0))))
      ($review (quote (("Guard" 0))))))
