; A closed HOTG derivation can be read under an explicit telescope of
; assumptions. This translates implications and set quantifiers, not
; truth by reflection. Set and proof variables share one scoped context.
!(import! &self theory)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))
!(import-as! &self equations eqs)

(= (reading:signature)
   ((Carrier Large) (In (Arrow Carrier (Arrow Carrier Small)))
    (SetInduction Induct)
    (UnivOf (Arrow Carrier Carrier)) (Closed (Arrow Carrier Small))
    (Transitive (Arrow Carrier Small)) (Power (Arrow Carrier Carrier))
    (Union (Arrow Carrier Carrier)) (EmptySet Carrier)
    (PairSet (Arrow Carrier (Arrow Carrier Carrier)))))
(= (reading:laws)
   (UniverseIn UniverseClosed UniverseTransitive UniverseLeast
    ClosedPower ClosedUnion Descend))

; Positions in the target telescope. Parameters for primitive notions
; and proofs are free only until the entire reading has been abstracted.
(= (reading:lookup $env $name)
   (foldl-atom (range-atom 0 (size-atom $env)) Unmapped $slot $i
      (if (== (index-atom $env $i) $name) $i $slot)))
(= (reading:slot $env $site $name)
   (let $i (reading:lookup $env $name)
      (if (== $i Unmapped) (Unmapped $name) (scope:make $site (Bound $i)))))
(= (reading:variable $env $site $i)
   (let $bound (filter-atom (range-atom 0 (size-atom $env)) $k
                    (== (index-atom $env $k) Local))
     (if (>= $i (size-atom $bound)) (Unmapped binder)
         (scope:make $site (Bound (index-atom $bound $i))))))
(= (reading:node $site $op $xs)
   (let $bad (filter-atom $xs $x
               (case $x (((Contextual $n $body) False) ($other True))))
     (if (== $bad ()) (eqs:node $site $op $xs) (car-atom $bad))))

; A scheme is a parameter of the reading, not a new inference rule in
; the target. Abstract membership and its carrier before any other data.
(= (reading:induction)
   (let* (($q (quote (Contextual 0
           (fn S (fn In
             (Pi P (Pi x S (Sort 0))
               (Pi step (Pi x S (Pi ih (Pi y S (Pi e (App (App In y) x) (App P y)))
                             (App P x)))
                   (Pi z S (App P z)))))))))
          ((Children ($f $inner)) (scope:view $q))
          ((Children ($g $law)) (scope:view $inner)))
     $law))

(= (reading:domain $env $site $d)
   (case $d
      ((Induct (if (== $env (In Carrier)) (reading:induction) (Unmapped induction)))
       (Large (eqs:node $site Sort ((eqs:symbol $site 1))))
       (Small (eqs:node $site Sort ((eqs:symbol $site 0))))
       ((Arrow $a $b)
          (reading:node $site Pi
            ((reading:domain $env $site $a)
             (reading:domain (cons-atom Skip $env) (eqs:deeper $site) $b))))
       ((Requires $prop) (reading:read $env $site (Contextual 0 $prop)))
       ($name (reading:slot $env $site $name)))))

; A source implication adds no object binder. Its image is a product
; binding the argument proof: free variables in its range must skip it.
(= (reading:under $env $site $child)
   (case (scope:view $child)
     (((Children ($f $body))
        (if (== (scope:view $f) (Leaf Lam))
            (reading:read (cons-atom Local $env) (eqs:deeper $site) $body)
            (Unmapped binder)))
      ($else (Unmapped binder)))))
(= (reading:app $site $f $x) (reading:node $site App ($f $x)))
(= (reading:compound $env $site $op $xs)
   (case ($op $xs)
     (((SetInduction ($pred $step))
       (let* (($s (reading:slot $env $site Carrier))
              ($p (reading:node $site Lam ($s (reading:under $env $site $pred))))
              ($f (reading:node $site Lam ($s (reading:under $env $site $step)))))
         (reading:app $site (reading:app $site (reading:slot $env $site SetInduction) $p) $f)))
      ((All ($f))
        (reading:node $site Pi
           ((reading:slot $env $site Carrier) (reading:under $env $site $f))))
      ((Generalize ($f))
        (reading:node $site Lam ((reading:slot $env $site Carrier) (reading:under $env $site $f))))
      ((Assume ($a $f))
        (reading:node $site Lam
           ((reading:read $env $site $a) (reading:under $env $site $f))))
      ((Implies ($a $b))
        (reading:node $site Pi
          ((reading:read $env $site $a)
           (reading:read (cons-atom Skip $env) (eqs:deeper $site) $b))))
      ((Apply ($p $q))
        (reading:app $site (reading:read $env $site $p) (reading:read $env $site $q)))
      ((Specialize ($p $x))
        (reading:app $site (reading:read $env $site $p) (reading:read $env $site $x)))
      ($other (foldl-atom $xs (reading:slot $env $site $op) $h $arg
                (reading:app $site $h (reading:read $env $site $arg)))))))
(= (reading:read $env $site $cut)
   (case (scope:view $cut)
     (((Leaf Falsehood) (eqs:node $site Id
        ((eqs:symbol $site Bool) (eqs:symbol $site True) (eqs:symbol $site False))))
      ((Leaf $op) (reading:slot $env $site $op))
      ((Bound $i) (reading:variable $env $site $i))
      ((Children $cs)
        (let* ((($f $args) (decons-atom $cs)) ((Leaf $op) (scope:view $f)))
           (reading:compound $env $site $op $args)))
      ($bad (Unmapped expression)))))

(= (reading:names $cut $acc)
   (case (scope:view $cut)
     (((Leaf $op) (if (ev:has $acc $op) $acc (cons-atom $op $acc)))
      ((Children $cs) (foldl-atom $cs $acc $known $c (reading:names $c $known)))
      ($else $acc))))
(= (reading:requires $law $budget)
   (case (theory:infer HOTG (quote (proves $law)) $budget)
     (((Inferred HOTG (proves $name $p)) ($name (Requires $p)))
      ($other (Unavailable $law $other)))))
(= (reading:context $claim $budget)
   (let* (($used (reading:names (Contextual 0 $claim) ()))
          ($laws (filter-atom (reading:laws) $law (ev:has $used $law)))
          ($assume (map-atom $laws $law (reading:requires $law $budget)))
          ($failed (filter-atom $assume $req (== (car-atom $req) Unavailable))))
     (if (== $failed ())
       (let* (($needed (reading:names (Contextual 0 $assume) (cons-atom Carrier $used)))
              ($basic (filter-atom (reading:signature) ($symbol $d) (ev:has $needed $symbol))))
          (Telescope (foldl-atom (reverse $basic) $assume $tel $entry
                       (cons-atom $entry $tel))))
       (car-atom $failed))))

(= (reading:bind $tel $env $site $p $q)
   (if (== $tel ())
      (BothRead (reading:read $env $site (Contextual 0 $p))
                (reading:read $env $site (Contextual 0 $q)))
      (let* (((($symbol $d) $rest) (decons-atom $tel))
             ($a (reading:domain $env $site $d))
             ((BothRead $e $b)
               (reading:bind $rest (cons-atom $symbol $env) (eqs:deeper $site) $p $q)))
         (BothRead (reading:node $site Lam ($a $e)) (reading:node $site Pi ($a $b))))))
(= (reading:interpret $tel $term $goal)
   (case (reading:bind $tel () (eqs:root) $term $goal)
     (((BothRead (Contextual 0 $p) (Contextual 0 $a))
        (case (type:check $p $a)
          (((Checked $t) (Under $tel $p $a))
           ($not (Unresolved target $not)))))
      ((BothRead (Contextual 0 $p) $bad) $bad)
      ((BothRead $bad $q) $bad))))
(= (reading:replay $claim $article $budget)
   (case (theory:replay HOTG $claim $article $budget)
     (((Checked HOTG)
         (case $claim
           (((proves $term $goal)
             (case (reading:context $claim $budget)
               (((Telescope $tel) (reading:interpret $tel $term $goal))
                ($problem $problem))))
            ($other (Unmapped judgment)))))
      ($status $status))))

(= (reading:laws-used $telescope)
   (map-atom (filter-atom $telescope ($name $d)
               (case $d ((Induct True) ((Requires $p) True) ($other False))))
      ($name $d) $name))
(= (reading:question $reading)
   (case $reading
     (((Under $tel $p $a) (quote (checks $p $a)))
      ($else $else))))
(= (reading:present $claim $budget)
   (case (theory:derive HOTG $claim $budget)
     (((Derived HOTG $q $a) (reading:replay $q $a $budget))
      ($problem $problem))))
