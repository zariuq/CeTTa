!(import! &self ../../examples/atp/connection.metta)
(= (law $name $test)
   (if (== $test True) (println! (pass $name)) (println! (fail $name))))

; The two branch obligations share the variable from the start clause.
!(bind! &split (new-space))
!(add-atom &split (row r (Or (pos (p $x)) (pos (q $x)))))
!(add-atom &split (row l (neg (p a))))
!(add-atom &split (row m (neg (q b))))
(= (split-article $end) (Evidence (Connection r (Split (Extend l ()) (Extend $end ()))) ((a) () ())))
!(law connection-shared-variable (== (collapse (cx:search &split r 3)) ()))
!(law connection-wrong-instance (== (collapse (cx:verify &split (split-article m))) ()))
!(add-atom &split (row z (neg (q a))))
!(law connection-found
   (== (collapse (let $p (cx:search &split r 3) (cx:verify &split $p))) (Accepted)))
!(law connection-limited (== (collapse (cx:search &split r 2)) ()))
!(law connection-replay (== (collapse (cx:verify &split (split-article z))) (Accepted)))
!(remove-atom &split (row z (neg (q a))))
!(law connection-stale (== (collapse (cx:verify &split (split-article z))) ()))

; A source nested under a conjunction and a disjunction, two live
; branches, and a reduction to the ancestor on just one of them.
!(bind! &nc (new-space))
!(add-atom &nc (row root (pos p)))
!(add-atom &nc (row mixed (And (pos q) (Or (neg p) (Or (neg p) (pos q))))))
!(add-atom &nc (row goal (neg q)))
(= (article $address $level $end)
   (Evidence (Connection root ((Extend mixed $address) Split (Reduce $level) $end)) (() () ())))
!(law nonclausal-discovery
   (let $found (collapse (cx:search &nc root 4))
     (matrix:has (article (R L) 0 (Extend goal ())) $found)))
!(law nonclausal-all-replay
   (let $found (collapse (cx:search &nc root 4))
     (foldl-atom $found True $ok $proof
       (and $ok (== (collapse (cx:verify &nc $proof)) (Accepted))))))
!(law nonclausal-replay
   (== (collapse (cx:verify &nc (article (R L) 0 (Extend goal ())))) (Accepted)))
!(law nonclausal-wrong-index
   (== (collapse (cx:verify &nc (article (R L) 1 (Extend goal ())))) ()))
!(law nonclausal-wrong-address
   (== (collapse (cx:verify &nc (article (L) 0 (Extend goal ())))) ()))
!(law nonclausal-wrong-sign
   (== (collapse (cx:verify &nc (article (R L) 0 (Reduce 0)))) ()))
!(law nonclausal-short
   (== (collapse (cx:verify &nc (Evidence (Connection root ((Extend mixed (R L)) Split (Reduce 0))) (() ())))) ()))
!(law nonclausal-variable-step
   (== (collapse (cx:verify &nc (article (R L) 0 (Extend $id ())))) ()))
!(law nonclausal-extra
   (== (collapse (cx:verify &nc
     (Evidence (Connection root ((Extend mixed (R L)) Split (Reduce 0) (Extend goal ()) Left)) (() () ())))) ()))

!(law connection-bound (== (cx:attempt &split r 2) (NoProofWithin 2)))

; Reduction to an ancestor instantiates a variable needed on a different
; branch. The first theory has a model with p(a), q(a), and neither at b.
!(bind! &reduction (new-space))
!(add-atom &reduction (row root (pos (p a))))
!(add-atom &reduction (row mixed (Or (neg (p a)) (Or (neg (p $x)) (pos (q $x))))))
!(add-atom &reduction (row wrong (neg (q b))))
(= (reduced $name) (Evidence (Connection root ((Extend mixed (L)) Split (Reduce 0) (Extend $name ()))) (() (a) ())))
!(law ancestor-sharing (== (collapse (cx:search &reduction root 4)) ()))
!(law ancestor-wrong (== (collapse (cx:verify &reduction (reduced wrong))) ()))
!(add-atom &reduction (row right (neg (q a))))
!(law ancestor-right (== (collapse (cx:verify &reduction (reduced right))) (Accepted)))
!(law ancestor-wrong-after-insert (== (collapse (cx:verify &reduction (reduced wrong))) ()))

; This matrix has a model with diagonal p and a fixed-point-free f.
; The occurs check is needed both at the first extension and after the
; two paths have shared a substitution. A ground argument breaks the cycle.
!(bind! &cycles (new-space))
!(add-atom &cycles (row same (pos (p $x $x))))
!(add-atom &cycles (row conflict (neg (p $y (f $y)))))
!(add-atom &cycles (row side (Or (neg (p $z $z)) (neg (p $z (f $z))))))
!(law occurs-search (== (collapse (cx:search &cycles same 2)) ()))
!(law occurs-extension
   (== (collapse (cx:verify &cycles (Evidence (Connection same ((Extend conflict ()))) ((a) (a))))) ()))
!(law occurs-reduction
   (== (collapse (cx:verify &cycles (Evidence (Connection same ((Extend side (L)) (Reduce 0))) ((a) (a))))) ()))
!(add-atom &cycles (row finite (neg (p $u (f a)))))
!(law finite-instance
   (== (collapse (cx:verify &cycles (Evidence (Connection same ((Extend finite ()))) (((f a)) ((f a)))))) (Accepted)))

; Reusing one open row twice requires two independently fresh instances.
!(bind! &again (new-space))
!(add-atom &again (row pair (Or (neg (p a)) (neg (p b)))))
!(add-atom &again (row universal (pos (p $x))))
(= (paired $tuples)
   (Evidence (Connection pair (Split (Extend universal ()) (Extend universal ()))) $tuples))
!(law exact-instance-count
   (== (collapse (cx:verify &again (paired (() (a) (b))))) (Accepted)))
!(law wrong-instance
   (== (collapse (cx:verify &again (paired (() (a) (a))))) ()))
!(law extra-argument
   (== (collapse (cx:verify &again (paired (() (a b) (b))))) ()))
!(law unresolved-instance
   (== (collapse (cx:verify &again (paired (() ($x) (b))))) ()))
!(law extra-instance
   (== (collapse (cx:verify &again (paired (() (a) (b) ())))) ()))
!(law iterative-deepening
   (== (cx:solve &again (pair) 3) (Refuted (paired (() (a) (b))))))
!(law short-contour (== (cx:solve &again (pair) 2) (NoProofWithin 2)))
!(law repeated-path
   (let (Indexed $index $_ids) (cx:index &again)
     (== (collapse (cx:walk $index ((Job (neg (p a)) ((neg (p a))))) (()) 1)) ())))
!(law distinct-parameters
   (and (matrix:has (pos (p $x)) ((pos (p $x))))
        (not (matrix:has (pos (p $x)) ((pos (p $y)))))))
!(law malformed-predicate (not (matrix:shape (pos ($f a)))))
!(add-atom &again (row universal (pos other)))
!(law duplicate-name (== (cx:solve &again (pair) 3) InvalidMatrix))
!(law ambiguous-reference
   (== (collapse (cx:verify &again (paired (() (a) (b))))) ()))

; No tuple has a ground argument at the first extension. The last job
; binds a nested term in the starting row and the first extension.
!(bind! &late (new-space))
!(add-atom &late (row start (Or (pos (p $x)) (pos (q $x)))))
!(add-atom &late (row first (neg (p $y))))
!(add-atom &late (row last (neg (q (f a)))))
(= (late $args) (Evidence (Connection start (Split (Extend first ()) (Extend last ()))) $args))
!(law late-all (== (collapse (cx:search &late start 3)) ((late (((f a)) ((f a)) ())))))
!(law late-first (== (cx:solve &late (start) 3) (Refuted (late (((f a)) ((f a)) ())))))
!(law late-frozen (== (collapse (cx:verify &late (late ((a) (a) ())))) ()))
!(law late-missing (== (collapse (cx:verify &late (late (((f a)) ((f a)))))) ()))
!(law no-open-article (== (collapse (cx:verify &late (Evidence $article (((f a)) ((f a)) ())))) ()))
!(law no-open-step
   (== (collapse (cx:verify &late (Evidence (Connection start (Split $a (Extend last ())))
                                            (((f a)) ((f a)) ())))) ()))
!(law no-open-id
   (== (collapse (cx:verify &late (Evidence (Connection $id (Split (Extend first ()) (Extend last ())))
                                            (((f a)) ((f a)) ())))) ()))
!(law late-reduction
   (let $all (collapse (cx:search &reduction root 4))
     (matrix:has (reduced right) $all)))

; A pair of universal units admits any common ground term. The supplied
; tuple must still be a first-order substitution with a fixed head.
!(bind! &open (new-space))
!(add-atom &open (row r (pos (p $x))))
!(add-atom &open (row s (neg (p $y))))
(= (instance $arg) (Evidence (Connection r ((Extend s ()))) (($arg) ($arg))))
!(law closed-parameter (== (collapse (cx:verify &open (instance (f a)))) (Accepted)))
!(law malformed-parameter (== (collapse (cx:verify &open (instance ((f) a)))) ()))
!(law shared-parameter
    (let (Evidence $_article (($x) ($y))) (cx:find &open (r) 0 1)
      (and (matrix:ground $x) (== $x $y))))
