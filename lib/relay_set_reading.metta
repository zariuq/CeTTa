; A closed HOTG derivation can be read under an explicit telescope of
; assumptions. This translates implications and set quantifiers, not
; truth by reflection. Set and proof variables share one scoped context.
!(import! &self theory)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))
!(import-as! &self equations eqs)

; For a carrier of sets V and its small membership relation, a term
; of A contains its image and evidence for the corresponding edge.
(: Membership (Definition (Pi V (Sort 1) (Sort 1))
   (fn V (Pi x V (Pi A V (Sort 0))))))
(: El (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Sort 1))))
   (fn V (fn In (fn A (Sigma x V (App (App In x) A)))))))
(: elem (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi a (Ref El V In A) V))))
   (fn V (fn In (fn A (fn a (Fst a)))))))
(: member (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi a (Ref El V In A)
      (App (App In (Ref elem V In A a)) A)))))
   (fn V (fn In (fn A (fn a (Snd a)))))))
(: the (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi x V
      (Pi p (App (App In x) A) (Ref El V In A))))))
   (fn V (fn In (fn A (fn x (fn p (Pair x p))))))))
(: elem-the (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi x V (Pi p (App (App In x) A)
      (Id V (Ref elem V In A (Ref the V In A x p)) x))))))
   (fn V (fn In (fn A (fn x (fn p (Refl x))))))))
(: the-member (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi a (Ref El V In A)
      (Id (Ref El V In A)
          (Ref the V In A (Ref elem V In A a) (Ref member V In A a)) a)))))
   (fn V (fn In (fn A (fn a (Refl a)))))))

; To return by a different edge, supply a path at this membership
; proposition. Other proofs and other sets retain their own identities.
(: Subsingleton (Definition (Pi T (Sort 0) (Sort 0))
   (fn T (Pi p T (Pi q T (Id T p q))))))
(: the-elem (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi a (Ref El V In A)
     (Pi unique (Ref Subsingleton (App (App In (Fst a)) A))
       (Pi q (App (App In (Fst a)) A)
         (Id (Ref El V In A) (Ref the V In A (Ref elem V In A a) q) a)))))))
   (fn V (fn In (fn A (fn a (fn unique (fn q
     (J (App (App In (Fst a)) A) (Snd a)
        (fn r (App (App In (Fst a)) A)
          (fn h (Id (App (App In (Fst a)) A) (Snd a) r)
            (Id (Ref El V In A) (Ref the V In A (Fst a) r) a)))
        (Ref the-member V In A a) q (App (App unique (Snd a)) q))))))))))
(: the-independent (Definition
   (Pi V (Sort 1) (Pi In (Ref Membership V) (Pi A V (Pi x V
      (Pi unique (Ref Subsingleton (App (App In x) A))
        (Pi p (App (App In x) A) (Pi q (App (App In x) A)
          (Id (Ref El V In A) (Ref the V In A x p) (Ref the V In A x q)))))))))
   (fn V (fn In (fn A (fn x (fn unique (fn p (fn q
      (Ref the-elem V In A (Ref the V In A x q) unique p))))))))))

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
