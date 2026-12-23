!(import! &self ../../lib/lang_datalog_transform.metta)
!(import! &self ./guidance.metta)

; Bounded SInE selection on input clauses. A symbol triggers an axiom
; when its document frequency is within the chosen tolerance of the
; rarest symbol of that axiom. The program can be reused across problems.
(= (focus:prepare)
   (let* (($catalog (new-space))
          ($module (lang:module (lang:load Datalog)))
          ($_register (module:populate $catalog $module))
          ($language (lang:def (module:from-space $catalog Datalog)))
          ($plan (lang:compile $language r#"
.decl Seed(i:number)
.decl Has(i:number,s:number)
.decl Succ(d:number,e:number)
.decl Trigger(s:number,i:number)
.decl Mentioned(s:number,d:number)
.decl Depth(i:number,d:number)
.input Seed
.input Has
.input Trigger
.input Succ
.output Depth
Depth(I,0) :- Seed(I).
Mentioned(S,D) :- Depth(I,D), Has(I,S).
Depth(I,E) :- Mentioned(S,D), Trigger(S,I), Succ(D,E).
"#)))
     (Sine $language $plan (dlt:freeze $language $plan))))

; The precedence table assigns a distinct integer to every input symbol.
; Enumerate each once per clause even when a term repeats it.
(= (focus:graph $kb $goals $depth $tolerance)
   (let* (($graph (new-space))
          ($counts (new-space))
          ($levels (range-atom 0 $depth))
          ($_goals (collapse (let $id (superpose $goals) (add-atom $graph (Seed $id)))))
          ($_steps (collapse (let $d (superpose $levels)
                             (let $e (+ $d 1) (add-atom $graph (Succ $d $e))))))
          ($_terms (collapse (match $kb (clause $i $c)
            (let* (($symbols (gc:symbols-in-literals $c ()))
                   (($f $_arity) (superpose $symbols))
                   ($s (gc:rank $kb $f)))
               (add-atom $graph (Has $i $s))))))
          ($syms (collapse (unique (match $graph (Has $_i $s) $s))))
          ($_counts (collapse
            (let* (($s (superpose $syms))
                   ($freq (size-atom (collapse (match $graph (Has $i $s) $i)))))
              (add-atom $counts (Frequency $s $freq)))))
          ($_triggers (collapse
            (match $kb (clause $i $_body)
              (let $pairs (collapse
                     (match $graph (Has $i $s) (match $counts (Frequency $s $n) ($s $n))))
                (focus:triggers $graph $i $pairs $tolerance))))))
     $graph))

; Compare only frequencies in the same clause. D0 can then compute the
; recursive closure without materializing comparisons between all values.
(= (focus:triggers $graph $i $pairs $tol)
   (if (== $pairs ()) (empty)
       (let* (($ns (collapse (let ($_sym $f) (superpose $pairs) $f)))
              ($ceiling (* $tol (gcc:minimum $ns)))
              (($s $count) (superpose $pairs)))
         (if (<= $count $ceiling) (add-atom $graph (Trigger $s $i)) (empty)))))

(= (focus:reference (Sine $language $plan $_rules) $graph $budget)
   (let* (($out (new-space))
          ($status (lang:run $language $graph $out $budget $plan)))
     (case $status
       (((LangCompleteV1 $_facts) (Focus $out))
        ($other (Incomplete $other))))))

; Both engines read one compiled Datalog program. The Transform version
; consumes whole saturation rounds. A partial set never becomes advice.
(= (focus:compute (Sine $_language $_plan $rules) $kb $goals $depth $tolerance $budget)
   (let $graph (focus:graph $kb $goals $depth $tolerance)
     (case (dlt:apply $rules $graph $budget)
       (((DltComplete $facts (("Depth" 2)))
          (let* (($out (new-space))
                 ($_emit (collapse (transform $facts (D0 "Depth" $i $d) (Depth $i $d) $out))))
             (Focus $out)))
        ($other (Incomplete $other))))))

; Depth is an initial hint. A derived clause gets the priority of a
; first-hop axiom. A disconnected clause stays eligible for age service.
(= (focus:row (Hints $out $start $depth) $kb $id $weight)
   (let $d (if (>= $id $start) 1
              (let $ds (collapse (match $out (Depth $id $j) $j))
                (if (== $ds ()) (+ $depth 1) (gcc:minimum $ds))))
      ($id $weight $d)))
(= (focus:scores $rows)
   (collapse (let ($id $w $d) (superpose $rows) ($id (- 0 (* $w (+ $d 1)))))))
(= (focus:search (Control $compiled $depth $tol $budget) $_mode $kb $clauses $limit)
   (let* (($goals (feat:goals $kb $clauses))
          ($start (match $kb (next $n) $n)))
     (case (focus:compute $compiled $kb $goals $depth $tol $budget)
       (((Focus $out)
          (agenda:run $kb (View focus:row (Hints $out $start $depth)) focus:scores priority $limit))
        ($other $other)))))
(= (focus:case-in $compiled $depth $tol $budget $file $library $limit)
   (guide:using focused (Driver focus:search (Control $compiled $depth $tol $budget))
      $file $library $limit))
(= (focus:case $compiled $budget $file $limit)
   (focus:case-in $compiled 3 1 $budget $file TPTP:NoLibraryRoot $limit))
