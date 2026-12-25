!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)
!(import! &self mixed)
!(import-as! &self model-reading reading)
!(import-as! &self finite-memory mem)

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

(= (observe:counter $q $m)
   (let (Reading $r $sig $xs $ys $kind $lit) $q
     (case (reading:table (Reading $r $sig $xs $ys (In $m) $lit))
       (((Table $b $k)
          (case ($kind $b)
            (((Entails False) (Checked Countermodel))
             ((SomeFinite True) (Checked (SomeFinite True)))
             ($bad (Rejected polarity)))))
        ($bad $bad)))))

; Laws with unique normal forms decide a question about closed terms, in
; the model whose elements are the normal forms.
(= (observe:normal $sig $claims ($sign $p) $lines $live $u $v)
   (case $p
     (((eq $l $r)
        (case (check:decides $sig $claims $lines $live)
          (((Laws $laws)
             (if (and (== $u (check:normal $laws $l)) (== $v (check:normal $laws $r)))
               (Checked (InNormal (== (== $sign Pos) (== $u $v))))
               (Rejected reduction)))
           ($why $why))))
      ($bad (Outside equality)))))
(= (observe:reduce $q $rounds)
   (case $q
     (((Reading $r $sig $xs () (Normal UnitKBO) ($sign (eq $s $t)))
        (let $claims (reading:unpack $xs)
          (case (gc:complete $rounds (gc:seed rewriting $sig $claims))
            (((Frontier $how $theory $live (Pool $history () $lines $drops))
               (let (Trimmed $kept $ends) (mixed:trim (size-atom $claims) $lines $live)
                 (case (check:decides $sig $claims $kept $ends)
                   (((Laws $laws)
                      (Evidence $q (Reduced $kept $ends (check:normal $laws $s) (check:normal $laws $t))))
                    ($why (Undetermined $q))))))
             ($open (Undetermined $q))))))
      ($bad (Rejected question)))))

; A refutation over the finite structures of the signature. It may turn a
; one-sided inverse round, so it says nothing about infinite models.
(= (observe:claims $xs $ys $lit)
   (cl:append (reading:unpack (cl:append $xs $ys)) (quote (($lit)))))
(= (observe:none $sig $claims $lines)
   (if (== (check:refutation (Finite $sig) $claims $lines) Accepted)
     (Checked (SomeFinite False)) (Rejected refutation)))
(= (observe:refute $q $rounds)
   (case $q
     (((Reading $r $sig $xs $ys SomeFinite $lit)
        (let $claims (observe:claims $xs $ys $lit)
          (case (gc:search rewriting gc:lightest $rounds (Finite $sig) $claims)
            (((Refuted $lines)
               (let* (($n (size-atom $claims)) ($end (- (+ $n (size-atom $lines)) 1))
                      ((Trimmed $kept $at) (mixed:trim $n $lines (cons-atom $end ()))))
                 (Evidence $q (Refutation $kept))))
             ($open (Undetermined $q))))))
      ($bad (Rejected question)))))
(= (observe:replay $q $packet $budget)
   (if (and (observe:valid $q) (sp:closed $packet))
     (case $packet
       (((Evidence $asked $body)
          (if (== $asked $q)
            (let (Reading $r $sig $xs $ys $kind $lit) $q
              (case ($kind $ys $body)
                (((SomeFinite $extra (Witness $m)) (observe:counter $q $m))
                 ((Entails () (Counter $m)) (observe:counter $q $m))
                 ((SomeFinite $extra (Refutation $lines))
                    (observe:none $sig (observe:claims $xs $extra $lit) $lines))
                 (((Normal UnitKBO) () (Reduced $lines $live $u $v))
                    (observe:normal $sig (reading:unpack $xs) $lit $lines $live $u $v))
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
