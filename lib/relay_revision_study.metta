!(import! &self report)
!(import! &self report (Candidate candidate Certification certified Covers
                        lookupModel Model outside))
!(import! &self direction (Left Right))
!(import! &self lists (append cons List nil))
!(import! &self level)
!(import! &self family-equations (tel:bind tel:cut tel:forall tel:fresh))
!(import! &self inspect)
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self diagnose)
!(import! &self diagnose (bright dark dim Investigation lit ProfileBit
                          pushBit ReadingBit unlisted))

; Use a binder for the replacement table. Each Free occurrence
; projects its own row and column; equal old values do not impose
; a sharing constraint on the replacements.
(: cell (Definition
   (Pi rows (List (Ref Model)) (Pi i Nat (Pi q Nat ProfileBit)))
   (fn rows (fn i (fn q
      (IndG Candidate (Params) (fn entry ProfileBit)
        (Cases (Case outside unlisted) (Case candidate (fn w (App w q))))
        (Indices) (Ref lookupModel rows i)))))))

; What the all-choice certificate actually consults in one world.
; Keep the order and multiplicity here. Only the mask takes support.
(: reads (Definition
   (Pi profile (Ref Model) (Pi program (Ref Investigation) (List Nat)))
   (fn profile (fn program
     (IndG Program (Params Nat (fn i (ReadingBit i)) Nat)
       (fn p (List Nat))
       (Cases
         (Case Return (fn a (nil Nat)))
         (Case Fail (nil Nat))
         (Case Choose (fn l (fn r (fn L (fn R (Ref append Nat L R))))))
         (Case AskFor (fn q (fn k (fn answers
            (cons Nat q
              (IndG ProfileBit (Params) (fn b (List Nat))
                 (Cases (Case unlisted (nil Nat))
                        (Case dim (App answers (dark q)))
                        (Case lit (App answers (bright q))))
                 (Indices) (App profile q))))))))
       (Indices) program)))))

(= (mask:seen $q $readings)
   (case $readings
      (((nil Nat) False)
       ((cons Nat $key $rest)
          (if (== $q $key) True (mask:seen $q $rest)))
       ($neutral True))))

(= (mask:row $row $readings)
   (map-atom (range-atom 0 (size-atom $row)) $j
     (if (mask:seen (diagnose:nat $j) $readings) (index-atom $row $j) Free)))

(= (mask:discover $m $rows $program)
   (map-atom $rows $row
     (let $world (diagnose:profile $row)
       (case (module:query $m (quote (type:normal (Ref reads $world $program))))
         (((Answers ((Normal (List Nat) $readings))) (mask:row $row $readings))
          ($unknown $row))))))

; The filled positions are separate applications of one bound table.
(= (mask:profile $row $fill $i)
   (let $bits (map-atom (range-atom 0 (size-atom $row)) $j
      (case (index-atom $row $j)
        ((0 dim) (1 lit) (Free
             (let $q (diagnose:nat $j) (quote (Ref cell $fill $i $q)))))))
      (foldl-atom (inspect:reverse $bits) (quote (fn i unlisted)) $tail $b
         (quote (Ref pushBit $b $tail)))))

(= (mask:body $mask $fill $p $n)
   (let* (($worlds (map-atom (range-atom 0 (size-atom $mask)) $i
                 (mask:profile (index-atom $mask $i) $fill (diagnose:nat $i))))
          ($catalog (foldl-atom (inspect:reverse $worlds) (quote (nil (Ref Model))) $xs $w
                 (quote (cons (Ref Model) $w $xs)))))
      (quote (Certification $catalog $p $n))))

(= (mask:open $mask $program $n $body)
   (let* (($vars (tel:fresh 1))
          (($fill) $vars)
          ($domain (quote ((Contextual 0 (List (Ref Model))))))
          ($result (mask:body $mask $fill $program $n))
          ((Certification $xs $p $t) $result)
          ($ty (tel:forall $domain (tel:cut $vars $result)))
          ($proof (tel:bind $vars 0 (quote (certified $xs $p $t $body)))))
      (quote (Has $proof $ty))))

; Synthesize with concrete rows but check *one open theorem*. The
; proposed readings are a hint: the checker sees the full program.
(= (mask:prove $m $mask $program $n $body)
   (let (Has $term $T) (mask:open $mask $program $n $body)
     (case (module:query $m (quote (type:check $term $T)))
       (((Answers ((Checked $type)))
           (quote (Reusable $mask (Has $term $T))))
        ((Answers ((Rejected $why $q))) (NotGeneral $why))
        ($other (quote (NotChecked $other)))))))

(= (mask:prepare $m $rows $program $bound)
   (case (report:derive $m $rows $program $bound)
     (((CandidateProof (certified $xs $p $n $proof))
       (let $mask (mask:discover $m $rows $p)
          (mask:prove $m $mask $p $n $proof)))
      ($bad $bad))))

; A declaration is inspectable, not installed by inspection.
(= (mask:declaration (Reusable $mask (Has $h $T)) $name)
   (quote (: $name (Opaque $T $h))))

; Specialization does not grant permission to act. In both cases
; the report checker must still use the actual table, term and bound.
(= (mask:instance $law $rows)
   (let $table (report:catalog $rows)
     (case $law
       (((Reusable $mask (Has $h $T))
          (quote (CandidateProof (App (Ann $T $h) $table))))
        ((Named $label)
          (quote (CandidateProof (Ref $label $table))))
        ($bad InvalidLaw)))))

; Keep alternatives precisely at the information available at
; this node. A decision cannot distinguish candidates which have
; not yet given different readings. No new question is inserted.
(= (repair:keep $tree $rows $ids $width $depth)
   (if (== $ids ()) $tree
     (case $tree
       (((Identified $i)
          (if (== $ids (cons-atom $i ())) $tree NoPruning))
        ((Either $a $b)
          (let* (($l (repair:keep $a $rows $ids $width $depth))
                 ($r (repair:keep $b $rows $ids $width $depth)))
            (if (== $l NoPruning)
                (if (== $r NoPruning) NoPruning (quote (Via Right $r)))
                (if (== $r NoPruning) (quote (Via Left $l)) (quote (Either $l $r))))))
        ((Probe $q $a $b)
          (if (and (> $depth 0) (< $q $width))
            (let* (($off (diagnose:filter $rows $ids $q 0))
                   ($on (diagnose:filter $rows $ids $q 1))
                   ($l (repair:keep $a $rows $off $width (- $depth 1))))
              (if (== $l NoPruning) NoPruning
                (let $r (repair:keep $b $rows $on $width (- $depth 1))
                  (if (== $r NoPruning) NoPruning (quote (Probe $q $l $r))))))
            NoPruning))
        ($bad NoPruning)))))

(= (repair:tree $tree)
   (case $tree
      (((Identified $i) (level:natural $i))
       ((Probe $q $l $r) (and (level:natural $q) (and (repair:tree $l) (repair:tree $r))))
       ((Either $l $r) (and (repair:tree $l) (repair:tree $r)))
       ($bad False))))

; Open an already checked certification by its eliminator, even when
; the value itself is opaque. No hypothesis about the new table here.
(: extractCoverage (Definition
   (Pi rows (List (Ref Model)) (Pi p (Ref Investigation) (Pi budget Nat
     (Pi old (Certification rows p budget) (Ref Covers rows p budget)))))
   (fn rows (fn p (fn budget (fn old
     (IndG Certification (Params rows p budget)
        (fn h (Ref Covers rows p budget))
        (Cases (Case certified (fn body body))) (Indices) old)))))))

; A cut keeps a path into the old pair of reasons. It is not a
; decision event in the new program.
(= (repair:erase $trim)
   (case $trim
      (((Via $d $a) (repair:erase $a))
       ((Probe $q $a $b) (Probe $q (repair:erase $a) (repair:erase $b)))
       ((Either $a $b) (Either (repair:erase $a) (repair:erase $b)))
       ($leaf $leaf))))

(= (repair:reason $trim $row $proof)
   (case $trim
     (((Identified $i) $proof)
      ((Probe $q $a $b) (repair:reason (if (== (index-atom $row $q) 0) $a $b) $row $proof))
      ((Via Left $a) (repair:reason $a $row (quote (Fst $proof))))
      ((Via Right $b) (repair:reason $b $row (quote (Snd $proof))))
      ((Either $a $b)
         (let* (($l (repair:reason $a $row (quote (Fst $proof))))
                ($r (repair:reason $b $row (quote (Snd $proof)))))
           (quote (Pair $l $r)))))))

(= (repair:reasons $trim $rows $proof)
   (if (== $rows ()) ()
     (let* ((($row $more) (decons-atom $rows))
            ($x (repair:reason $trim $row (quote (Fst $proof))))
            ($xs (repair:reasons $trim $more (quote (Snd $proof)))))
       (quote (Pair $x $xs)))))

(= (repair:project $m $trim $rows $program $bound (CandidateProof $old))
   (case (module:query $m (quote (type:infer $old)))
     (((Answers ((Typed (Certification $prior $p $n))))
       (let* (($vars (tel:fresh 1))
              (($input) $vars)
              ($reasons (repair:reasons $trim $rows $input))
              ($project (tel:bind $vars 0 $reasons))
              ($xs (report:catalog $rows))
              ($budget (diagnose:nat $bound))
              ($term (quote (App (Ann (Pi h (Ref Covers $prior $p $n)
                                           (Ref Covers $xs $program $budget)) $project)
                                  (Ref extractCoverage $prior $p $n $old)))))
         (quote (CandidateProof (certified $xs $program $budget $term)))))
      ($other NoProjection))))

; Ask the receiving module about the actual target every time.
; The mask, a saved name, or a proposed repair alone is not evidence.
(= (repair:check $m $rows $tree $bound $why $basis)
   (case $basis
     (((CandidateProof $h)
        (let* (($xs (report:catalog $rows))
               ($p (diagnose:program $tree))
               ($n (diagnose:nat $bound))
               ($T (quote (Certification $xs $p $n))))
          (case (module:query $m (quote (type:check $h $T)))
             (((Answers ((Checked $type)))
                (quote (Adapted $why $tree $p $basis)))
              ((Answers ((Rejected $reason $q))) (NotCertified $reason))
              ($unresolved (quote (NotChecked $unresolved)))))))
      ($bad $bad))))

(= (repair:derive $m $rows $tree $bound $why)
   (case $tree
     ((Unresolved Unresolved)
      ($plan
        (let $p (diagnose:program $plan)
           (repair:check $m $rows $plan $bound $why
              (report:derive $m $rows $p $bound)))))))

(= (repair:adjust $m $rows $tree $width $bound $prior)
   (let $ids (range-atom 0 (size-atom $rows))
     (case (repair:keep $tree $rows $ids $width $bound)
       ((NoPruning
          (repair:derive $m $rows (diagnose:solve $rows $ids (range-atom 0 $width) $bound)
             $bound Redesigned))
        ($trim
          (if (== $trim $tree) (repair:derive $m $rows $tree $bound Reproved)
            (let* (($kept (repair:erase $trim))
                   ($p (diagnose:program $kept))
                   ($candidate (repair:project $m $trim $rows $p $bound $prior)))
              (case (repair:check $m $rows $kept $bound Projected $candidate)
                (((Adapted $why $d $client $proof)
                    (quote (Adapted $why $d $client $proof)))
                 ($other (repair:derive $m $rows $kept $bound Pruned)))))))))))

(= (repair:revise $m $tree $law $rows $bound)
   (case (diagnose:validate $rows $bound)
     (((Columns $width)
        (if (repair:tree $tree)
          (let $prior (mask:instance $law $rows)
            (case (repair:check $m $rows $tree $bound Specialized $prior)
              (((NotCertified $reason) (repair:adjust $m $rows $tree $width $bound $prior))
               ($out $out))))
          InvalidPlan))
      ($bad $bad))))
