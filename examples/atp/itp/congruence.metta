!(import! &self ../../../lib/egraph.metta)

; Ground equational advice. A fresh session receives just proved
; positive units. No ambient alias has any proof authority. Translate
; an explanation to ordinary contextual equality steps so every host
; can check it without its own congruence-closure implementation.
(= (ccp:flip LR) RL)
(= (ccp:flip RL) LR)
(= (ccp:execute $kb $table $i $way $level $rev $state)
   (case $state
     ((TooLarge TooLarge)
      ($_live (let $op (match $table (Line $i $x) $x)
          (ccp:read $kb $table $op $way $level $rev $state))))))
(= (ccp:read $kb $table (refl $_t) $way $level $rev $state) $state)
(= (ccp:read $kb $table (sym $i) $way $level $rev $state)
   (ccp:execute $kb $table $i (ccp:flip $way) $level $rev $state))
(= (ccp:read $kb $table (trans $l $r) $way $level $rev $state)
   (let* ((($a $b) (if (== $way LR) ($l $r) ($r $l)))
          ($mid (ccp:execute $kb $table $a $way $level $rev $state)))
      (ccp:execute $kb $table $b $way $level $rev $mid)))
; A gc:t node has three fields. Only the last one holds the object
; arguments. Within that tuple the child index is an object position.
(= (ccp:read $kb $table (cong ($_tag $_f $args)) $way Term $rev $state)
   (ccp:execute $kb $table $args $way Args $rev $state))
(= (ccp:read $kb $table (cong $ids) $way Args $rev $state)
   (ccp:children $kb $table $ids 0 $way $rev $state))
(= (ccp:children $kb $table $ids $i $way $rev $state)
   (if (or (== $ids ()) (== $state TooLarge)) $state
       (let* ((($x $xs) (decons-atom $ids))
              ($after (ccp:execute $kb $table $x $way Term (cons-atom $i $rev) $state)))
         (ccp:children $kb $table $xs (+ $i 1) $way $rev $after))))
; Reusing a lemma shares its proof row. Each distinct replacement
; consumes one rewrite and the full cost of the lemma on its side.
(= (ccp:read $kb $table (hyp $i $_l $_r) $way Term $rev (Write $p $k $d $q))
   (let* ((($s $e) (match $kb (Price $i $u $v) ($u $v)))
          ($cost (+ 1 $s)) ($charge (+ 1 $e)))
      (if (or (< $d $cost) (< $q $charge)) TooLarge
          (let* (($path (cons-atom 0 (matrix:reverse $rev)))
                 ($apply (Super (Parent $i 0 ()) $way (Parent $p 0 ()) $path))
                 ($_add (add-atom $kb (step $k (Recipe () $apply) ($i $p)))))
             (Write $k (+ $k 1) (- $d $cost) (- $q $charge))))))
(= (ccp:lower $kb $root $count $size $quota (EqProof $steps $last))
   (let* (($table (new-space))
          ($_n (foldl-atom $steps 0 $i $op
                 (let $_one (add-atom $table (Line $i $op)) (+ 1 $i))))
          ($state (Write $root $count (- $size 2) $quota))
          ($end (ccp:execute $kb $table $last LR Term () $state)))
      (case $end
        ((TooLarge (NoProofWithin $size $quota $count))
         ((Write $p $k $d $q)
           (let* (($_last (add-atom $kb (step $k (Recipe () (Delete (Parent $p 0 ()))) ($p))))
                  ($article (spx:article $kb $k)))
             (Found (- $size $d) (- $quota $q) (Proof 0 (+ $k 1) $k $article))))))))
; Earlier unions determine the explanation forest. Prefer equations
; in the query vocabulary, then cheaper proofs, before taking detours.
; Every available equality remains eligible.
(= (ccp:facts $kb $x $y)
   (let* (($vocabulary (gc:symbols-in-atom (gc:eq $x $y) ()))
          ($queue (new-space priority))
          ($_push (collapse (match $kb (clause $i ((gc:pos (gc:eq $l $r))))
             (let* (($s (match $kb (Price $i $n $_cost) $n))
                    ($syms (gc:symbols-in-atom (gc:eq $l $r) $vocabulary))
                    ($key ((size-atom $syms) $s $i)))
               (add-atom $queue (Advice $key (Assume $i $l $r))))))))
     (collapse (match $queue (Advice $_rank $item) $item))))
(= (ccp:finish $kb $root $count $size $quota)
   (if (< $size 2) (NoProofWithin $size $quota $count)
      (let* ((($x $y) (match $kb (clause $root ((gc:neg (gc:eq $l $r)))) ($l $r)))
             ($facts (ccp:facts $kb $x $y))
             ($commands (matrix:append $facts ((Explain $x $y))))
             ($answer (eq:answer (eq:batch (new-space) $commands))))
        (case $answer
          ((NoEquality (NoProofWithin $size $quota $count))
           ((EqProof $s $k) (ccp:lower $kb $root $count $size $quota (EqProof $s $k)))
           ($reason (NoAdvice $reason)))))))
