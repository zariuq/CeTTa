; A private finite table for raw guest steps on closed constructor inputs.
; Under set/every, all joined answers and the closed marker are published
; from the same ready snapshot. Only the next snapshot can read that marker.
; The table needs endpoint support; the occurrence runner separately retains
; every successful guest derivation and its child keys.

(= (cek:miss-relation $s) (format-args "CekClosedMiss/{}" ($s)))
(= (cek:miss-label $h) (format-args "{}/cekClosedMiss" ($h)))
(= (cek:needs-premises LNil) False)
(= (cek:needs-premises (LCons (rewrite $label $ctx $ps $lhs $rhs $bind) $rs))
   (or (cek:has-step $ps) (cek:needs-premises $rs)))
(= (cek:premise-heads LNil $heads) LNil)
(= (cek:premise-heads (LCons (rewrite $label $ctx $ps (apply $h $args) $rhs $b) $rs) $heads)
   (let $tail (cek:premise-heads $rs $heads)
     (if (and (cek:member $h $heads) (cek:has-step $ps)) (cek:add-unique $h $tail) $tail)))

; Every question is captured from the left. Later bindings may restrict
; a sibling's answer. They may contribute to the result but do not become
; new recursive questions.
(= (cek:premise-context LNil $gs $declared $initial $ctx) (Ok $ctx))
(= (cek:premise-context (LCons $p $ps) $gs $declared $initial $ctx)
   (case $p
     (((step (fvar $x) $v)
       (case (gslt:lookup-type $initial $x)
         (((some (tbase $s))
           (if (cek:root-sorted $v $s $gs $declared)
               (cek:premise-context $ps $gs $declared $initial (cek:append (disp:infer-ctx $v $s $gs) $ctx))
               (BadPremise target-sort $p)))
          ($bad (BadPremise input-outside-left $p)))))
      ($other (BadPremise non-descending-or-external $p)))))

(= (cek:closed-miss-rule $h $s $params $stage)
   (let* (((Pats $args $ctx) (cek:param-pats $params "cekArg" 0)) ($v (apply $h $args)) ($k (fvar "cekK")))
     (rewrite (cek:miss-label $h) (cek:append $ctx (LCons ("cekK" (tbase (cek:kont-sort $s))) LNil))
       (LCons (query (cek:miss-relation $s) (LCons $v LNil)) LNil)
       (cek:stage $stage $v $k) (cek:stage (cek:apply-ctor $s) $v $k) none)))

; The same variable in two child-answer reads enforces the join at rule
; matching time. The same stored answer can satisfy both read positions.
(= (cek:closed-joins LNil) (Ok LNil))
(= (cek:closed-joins (LCons $goal $goals))
   (case $goal
     (((ask step (var $x) $target)
       (case (cek:closed-joins $goals)
         (((Ok $tail) (Ok (LCons (cek-raw-answer (var $x) $target) $tail))) ($bad $bad))))
      ($other (BadPremise unsupported-goal $goal)))))
(= (cek:raw-table-rules LNil $i) (Ok LNil))
(= (cek:raw-table-rules (LCons $r $rs) $i)
   (case (gslt:rule-clause $r)
     (((Ok (clause step $in $out $goals))
       (case (cek:closed-joins $goals)
         (((Ok $joins)
           (case (cek:raw-table-rules $rs (+ 1 $i))
             (((Ok $tail)
               (let $reads (cons-atom read (cek:list-to-tuple (LCons (cek-raw-ready $in) $joins)))
                 (Ok (LCons (tcrule (str:string->symbol (format-args "cek.raw.rule.{}" ($i)))
                       (LCons $reads (LCons (make (cek-raw-answer $in $out) (cek-raw-hit $in)) LNil))) $tail))))
              ($bad $bad))))
          ($bad (cek:refused "a closed raw step needs captured child requests" $bad)))))
      ($bad (cek:refused "a closed raw step needs an ordinary constructor clause" ($r $bad))))))

(= (cek:table-args LNil $i) (Args nil LNil LNil))
(= (cek:table-args (LCons $p $ps) $i)
   (let* (((Args $args $needs $done) (cek:table-args $ps (+ $i 1))) ($x (var $i)))
     (Args (cell $x $args) (LCons (cek-raw-need $x) $needs) (LCons (cek-raw-closed $x) $done))))
(= (cek:raw-constructors LNil $i) LNil)
(= (cek:raw-constructors (LCons (grule $h $s $ps $a $r) $gs) $i)
   (let* (((Args $args $needs $closed) (cek:table-args $ps 0)) ($t (ap $h $args))
          ($need (cek-raw-need $t)) ($ready (cek-raw-ready $t))
          ($read (cons-atom read (cek:list-to-tuple (LCons $need $closed))))
          ($rule (tcrule (str:string->symbol (format-args "cek.raw.ready.{}" ($i))) (LCons $read (LCons (make $ready) LNil))))
          ($rest (LCons $rule (cek:raw-constructors $gs (+ $i 1)))))
     (if (== $needs LNil) $rest
       (LCons (tcrule (str:string->symbol (format-args "cek.raw.expand.{}" ($i)))
         (LCons (read $need) (LCons (cons-atom make (cek:list-to-tuple $needs)) LNil))) $rest))))

(= (cek:service-links LNil $gs $i) (Links LNil LNil))
(= (cek:service-links (LCons $h $hs) $gs $i)
   (let* (((Links $names $rules) (cek:service-links $hs $gs (+ $i 1)))
          ((some (grule $actual $s $ps $a $r)) (cek:find-grule $h $gs))
          ((Args $args $unused $unused2) (cek:table-args $ps 0))
          ($t (ap $h $args)) ($tuple (cell $t nil)) ($query (, (cek:miss-relation $s) $tuple))
          ($ask (tcrule (str:string->symbol (format-args "cek.raw.request.{}" ($i)))
                 (LCons (read (demand query $query)) (LCons (make (cek-raw-need $t)) LNil))))
          ($miss (tcrule (str:string->symbol (format-args "cek.raw.miss.{}" ($i)))
                  (LCons (read (demand query $query) (cek-raw-closed $t)) (LCons (absent (cek-raw-hit $t))
                    (LCons (make (answer query $query $tuple)) LNil))))))
     (Links (LCons (cek:miss-label $h) $names) (LCons $ask (LCons $miss $rules)))))

(= (cek:service-control LNil $gs $rs $state $active $live)
   (Ok (control cek $state $active (constructor-input $gs $live))))
(= (cek:service-control (LCons $h $hs) $gs $rs $state $active $live)
   (case (cek:raw-table-rules $rs 0)
     (((Ok $raw)
       (let* (((Links $names $links) (cek:service-links (LCons $h $hs) $gs 0))
              ($seal (tcrule cek.raw.close (LCons (read (cek-raw-ready (var 0))) (LCons (make (cek-raw-closed (var 0))) LNil))))
              ($rules (LCons $seal (cek:append (cek:raw-constructors (cek:constructor-grammar $gs) 0) (cek:append $raw $links)))))
         (Ok (control cek $state $active (closed-root-input $gs $live (closed-step-table set every $names $rules))))))
      ($bad $bad))))
