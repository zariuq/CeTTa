!(import! &self relay_detector)

; One receiving question. The roots are premises, not the output of a
; prover. Extra equations constrain an interpretation, never entailment.
; A finite witness and a named interpretation answer different questions.
(= (observe:ask $revision $sig $roots $extra $kind $literal)
   (case $kind
     ((SomeFinite (observe:other $revision $sig $roots $extra $kind $literal))
      ((Normal $order) (observe:other $revision $sig $roots $extra $kind $literal))
      ($usual (reading:ask $revision $sig $roots $extra $kind $literal)))))
(= (observe:other $revision $sig $roots $extra $kind $lit)
   (if (and (check:valid-input $sig $roots) (check:valid-input $sig $extra))
     (if (and (sp:closed ($revision $kind $lit)) (cl:literal $sig $lit))
       (Reading $revision $sig (cl:pack $roots) (cl:pack $extra) $kind $lit)
       (Rejected observation))
     (Rejected source)))
(= (observe:valid $q)
   (case $q
     (((Reading $rev $sig $roots $extra $kind $lit)
        (if (and (sp:closed $q) (and (cl:sequence $roots) (cl:sequence $extra)))
          (== $q (observe:ask $rev $sig (reading:unpack $roots) (reading:unpack $extra)
                              $kind $lit)) False))
      ($bad False))))

; A receiving schema for the two cancellation rules. The unary roles
; are parameters, not input names. With unit KBO weights both reductions
; strictly shorten a word. Normalized tails cannot overlap the inner b/f.
; Exchange.decide_equality and Exchange.finite_forces give the two
; distinct arguments; a certificate records exactly which one is used.
(= (observe:cancellation $sig $base $roles)
   (case $roles
     (((Roles $a $b $f $g $c)
        (and (== $sig (quote (Signature (($a 1) ($b 1) ($f 1) ($g 1) ($c 0)) ())))
          (== $base (cl:pack (quote (
            ((Pos (eq ($g ($f $x)) $x)))
            ((Pos (eq ($a ($b ($f $x))) ($f $x))))))))))
      ($other False))))

(= (observe:counter $q $m)
   (let (Reading $r $sig $xs $ys $kind $lit) $q
     (case (reading:table (Reading $r $sig $xs $ys (In $m) $lit))
       (((Table $b $k)
          (case ($kind $b)
            (((Entails False) (Checked Countermodel))
             ((SomeFinite True) (Checked (SomeFinite True)))
             ($bad (Rejected polarity)))))
        ($bad $bad)))))

(= (observe:normal $sig $xs $lit $roles $u $v)
   (case $lit
     ((($sign (eq $l $r))
        (if (observe:cancellation $sig $xs $roles)
          (let (Signature $fs $ps) $sig
            (if (and (== $u (obs:normal $fs $xs $l))
                     (== $v (obs:normal $fs $xs $r)))
              (Checked (InNormal (== (== $sign Pos) (== $u $v))))
              (Rejected reduction)))
          (Rejected presentation)))
      ($bad (Outside equality)))))

; Right cancellation of an onto f, followed by inversion of a o b.
; This refutes the existence of a finite model of the signed disequality.
(= (observe:forced $sig $xs $lit $roles)
   (case ($roles $lit)
     ((((Roles $a $b $f $g $c) (Neg (eq $left $t)))
        (if (and (observe:cancellation $sig $xs $roles) (== $left (quote ($b ($a $t)))))
          (Checked (SomeFinite False)) (Rejected identity)))
      ($bad (Rejected polarity)))))
(= (observe:replay $q $packet $budget)
   (if (and (observe:valid $q) (sp:closed $packet))
     (case $packet
       (((Evidence $asked $body)
          (if (== $asked $q)
            (let (Reading $r $sig $xs $ys $kind $lit) $q
              (case ($kind $ys $body)
                (((SomeFinite $extra (Witness $m)) (observe:counter $q $m))
                 ((Entails () (Counter $m)) (observe:counter $q $m))
                 ((SomeFinite () (InvertOnto 0 1 $roles))
                    (observe:forced $sig $xs $lit $roles))
                 (((Normal UnitKBO) () (Reduced $roles $u $v))
                    (observe:normal $sig $xs $lit $roles $u $v))
                 ($usual (reading:replay $q $packet $budget)))))
            (Rejected stale)))
        ($bad (Rejected evidence))))
     (Rejected question)))

; A model answer can choose a fresh proof obligation. No model-specific
; assumption is copied into the premises, and no proof is returned here.
(= (observe:challenge $q $packet)
   (case (observe:replay $q $packet 0)
     (((Checked (InModel $truth))
        (let (Reading $r $sig $xs $extra (In $table) ($sign $atom)) $q
          (let $side (if $truth $sign (if (== $sign Pos) Neg Pos))
            (Reading $r $sig $xs () Entails (quote ($side $atom))))))
      ($bad (Rejected observation)))))

; A verified quotient is an ordinary named model. Only its advertised
; predicates can occur in the next question. A different set of predicates
; means a different signature even if the operation tables are identical.
(= (observe:using $q $packet $literal)
   (case (mem:replay $q $packet)
     (((Verified $size $checks)
        (let (Image (Observe $rev $sig $see $xs $tests) $names $raw $p $small $tells) $packet
          (observe:ask $rev (mem:target $sig $tests) (reading:unpack $xs)
                       () (In $small) $literal)))
      ($bad $bad))))
