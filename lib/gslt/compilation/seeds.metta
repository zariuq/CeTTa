; ---- a smoke program: each rule's left side with its variables filled by closed terms ----
; the least closed term of each sort, by rounds of the constructors whose arguments have one:
; (SORT TERM) pairs
(= (gslt:least-at $known $type)
   (case $type
     (((tbase $b) (gslt:lookup-type $known $b))
      ((tcoll $k $e) (some (coll $k LNil none)))
      ((tarrow (tmulti $d) $c) (case (gslt:least-at $known $c) (((some $t) (some (mlambda 1 LNil $t))) (none none))))
      ((tarrow $d $c) (case (gslt:least-at $known $c) (((some $t) (some (lambda none $t))) (none none))))
      ($other none))))
(= (gslt:least-args $known LNil) (some LNil))
(= (gslt:least-args $known (LCons $p $ps))
   (case (gslt:parameter-type $p)
     (((some $t)
       (case (gslt:least-at $known $t)
         (((some $a) (case (gslt:least-args $known $ps) (((some $as) (some (LCons $a $as))) (none none))))
          (none none))))
      (none none))))
(= (gslt:least-by-rule $known (grule $l $c $params $alg $repr))
   (case (gslt:least-args $known $params)
     (((some $args) (some (apply $l $args))) (none none))))
(= (gslt:least-round $known $base LNil) $known)
(= (gslt:least-round $known $base (LCons $r $rs))
   (let $c (gslt:rule-category $r)
     (case (gslt:lookup-type $known $c)
       (((some $t) (gslt:least-round $known $base $rs))
        (none (case (gslt:least-by-rule $base $r)
                (((some $t) (gslt:least-round (gslt:append $known (LCons ($c $t) LNil)) $base $rs))
                 (none (gslt:least-round $known $base $rs)))))))))
(= (gslt:least-terms $known $terms)
   (let $next (gslt:least-round $known $known $terms)
     (if (== (gslt:length $next) (gslt:length $known)) $known (gslt:least-terms $next $terms))))
; a pattern with its variables filled: (some TERM), or none where a sort has no closed term
(= (gslt:least-or-name $known $type $name)
   (case $type
     (((tbase $b) (case (gslt:lookup-type $known $b) (((some $t) (some $t)) (none (some (fvar $name))))))
      ((tarrow (tmulti $d) $c) (case (gslt:least-or-name $known $c $name) (((some $t) (some (mlambda 1 LNil $t))) (none none))))
      ((tarrow $d $c) (case (gslt:least-or-name $known $c $name) (((some $t) (some (lambda none $t))) (none none))))
      ($other (gslt:least-at $known $type)))))
(= (gslt:seed $known $ctx $override $p)
   (case $p
     (((fvar $x) (case $override
        (((some ($x $value)) (some $value))
         ($_ (case (gslt:lookup-type $ctx $x)
               (((some $t) (gslt:least-or-name $known $t $x)) (none (some $p))))))))
      ((bvar $i) (some $p))
      ((apply $l $args) (case (gslt:seed-list $known $ctx $override $args) (((some $as) (some (apply $l $as))) (none none))))
      ((lambda $o $b) (case (gslt:seed $known $ctx $override $b) (((some $t) (some (lambda none $t))) (none none))))
      ((mlambda $k $ns $b) (case (gslt:seed $known $ctx $override $b) (((some $t) (some (mlambda $k LNil $t))) (none none))))
      ((coll $k $elems $rest) (case (gslt:seed-list $known $ctx $override $elems) (((some $es) (some (coll $k $es none))) (none none))))
      ($other none))))
(= (gslt:seed-list $known $ctx $override LNil) (some LNil))
(= (gslt:seed-list $known $ctx $override (LCons $p $ps))
   (case (gslt:seed $known $ctx $override $p)
     (((some $t) (case (gslt:seed-list $known $ctx $override $ps) (((some $ts) (some (LCons $t $ts))) (none none))))
      (none none))))
(= (gslt:fill $known $ctx $p) (gslt:seed $known $ctx none $p))
(= (gslt:fill-with $known $ctx $name $value $p)
   (gslt:seed $known $ctx (some ($name $value)) $p))

; the seeds: (SORT TERM) for each rule whose left side fills
(= (gslt:smoke-seeds $terms $known LNil) LNil)
; (an operation's left side, in a language of indexed families, has no sort the module states: it
; is placed at the sort unsorted, which the moves of a language without equations do not read)
(= (gslt:smoke-seeds $terms $known (LCons (rewrite $n $ctx $ps $l $r $b) $rules))
   (let $rest (gslt:smoke-seeds $terms $known $rules)
     (case (gslt:indexed-candidates $terms (gslt:get-or (gslt:root-sorts $terms $ctx $l) LNil))
       (((LCons $sort $more)
         (case (gslt:seed-fill $terms $known $ctx $l)
           (((some $t) (LCons ((if (== $sort unsorted) (tbase unsorted) $sort) $t) $rest)) (none $rest))))
        ($none $rest)))))
; in a language of indexed families a rule's variables are filled in the order of its context, each
; by the least term of its sort at the values before it (a variable no position sorts by a free name)
(= (gslt:dep-values $terms $names LNil $acc) (gslt:reverse $acc))
(= (gslt:dep-values $terms $names (LCons ($n $t) $rest) $acc)
   (let $v (case $t
             (((tbase $s)
               (case (gslt:dep-least $terms 6 (gslt:instantiate-sort $names (gslt:reverse $acc) $s)) (((some $w) $w) (none (fvar $n)))))
              ($other (fvar $n))))
     (gslt:dep-values $terms $names $rest (LCons $v $acc))))
(= (gslt:seed-fill $terms $known $ctx $l)
   (if (gslt:has-indexed $terms)
       (let $names (gslt:context-names $ctx) (some (gslt:instantiate-data $names (gslt:dep-values $terms $names $ctx LNil) $l)))
       (gslt:fill $known $ctx $l)))
; with no rule, the least term of the first sort that has one
(= (gslt:smoke-default $known)
   (case $known (((LCons ($c $t) $more) (LCons ((tbase $c) $t) LNil)) (LNil LNil))))
; ---- congruence seeds, of depth 2: a rule whose premise steps a variable of its left side, that
; variable filled by a redex of its sort (the filled left side of a premise-free rule of that sort) ----
(= (gslt:step-sources LNil) LNil)
(= (gslt:step-sources (LCons $p $ps))
   (case $p (((step (fvar $src) $tgt) (LCons $src (gslt:step-sources $ps))) ($other (gslt:step-sources $ps)))))
(= (gslt:redex-of $terms $known $sort LNil) none)
(= (gslt:redex-of $terms $known $sort (LCons (rewrite $n $ctx $ps $l $r $b) $rules))
   (if (and (== $ps LNil) (gslt:member $sort (gslt:get-or (gslt:root-sorts $terms $ctx $l) LNil)))
       (case (gslt:fill $known $ctx $l) (((some $t) (some $t)) (none (gslt:redex-of $terms $known $sort $rules))))
       (gslt:redex-of $terms $known $sort $rules)))
(= (gslt:congruence-seeds $terms $known $all LNil) LNil)
(= (gslt:congruence-seeds $terms $known $all (LCons (rewrite $n $ctx $ps $l $r $b) $rules))
   (let $later (gslt:congruence-seeds $terms $known $all $rules)
     (case (gslt:step-sources $ps)
       (((LCons $src $more)
         (case (Pt (gslt:lookup-type $ctx $src) (gslt:get-or (gslt:root-sorts $terms $ctx $l) LNil))
           (((Pt (some $srcsort) (LCons $sort $sorts))
             (case (gslt:redex-of $terms $known $srcsort $all)
               (((some $redex)
                 (case (gslt:fill-with $known $ctx $src $redex $l) (((some $t) (LCons ($sort $t) $later)) (none $later))))
                (none $later))))
            ($unsorted $later))))
        (LNil $later)))))
; per seed: a marker (fired I) once its term takes a step, and one move asked from it
(= (gslt:smoke-lines $marker $i LNil) LNil)
(= (gslt:smoke-lines $marker $i (LCons ($sort $t) $rest))
   (LCons (gslt:rule-text (tcrule (str:string->symbol (format-args "{}.{}" ($marker $i)))
                            (LCons (read (answer step (gslt:encode $t) (var 0))) (LCons (make ($marker $i)) LNil))))
     (LCons (gslt:written (reach (s z) (gslt:place-term LNil $sort $t)))
       (gslt:smoke-lines $marker (+ $i 1) $rest))))
; A program asking one move from each rule's left side, its variables filled by the least closed
; terms of their sorts (a variable of a sort with none by a free name), with a marker (fired I) for
; each that takes a step, and from each congruence rule's left side at depth 2, the variable its
; premise steps filled by a redex of its sort, with a marker (congruence I): the module's imports
; found beside it or in the directories of LIBRARY.  (tcalc:gslt-smoke-written OUT RULES SEEDS
; CONGRUENCES) or a reading diagnostic.
(= (tcalc:gslt-smoke-write $path $theory $library $out)
   (gslt:reply-or-hold (gslt:demand-smoke $path $theory $library $out) tcalc:gslt-smoke-write
     ($path $theory $library $out)))
(= (gslt:demand-smoke $path $theory $library $out)
   (case (gslt:read-module-in $path $theory $library)
     (((gslt:language $lang)
       (case (gslt:compile-language (gslt:resolve-policies LNil $lang) $lang LNil)
         (((Ok $clauses)
           (let $program (gslt:program-text (gslt:resolve-policies LNil $lang) $clauses reach)
             (case $program
               (((gslt:no-reading $_) $program)
                ((tcalc:gslt-invalid $why $what) $program)
                ($text
                  (case $lang
                    (((language $name $types $terms $eqs $rws)
                      (let* (($known (gslt:least-terms LNil $terms))
                             ($ruled (gslt:smoke-seeds $terms $known $rws))
                             ($seeds (if (== $rws LNil) (gslt:smoke-default $known) $ruled))
                             ($deep (gslt:congruence-seeds $terms $known $rws $rws))
                             ($facts (gslt:dedup (gslt:smoke-relation-facts $terms $known $rws)))
                             ($w (fs:write $out (str:concat $text (gslt:lines-text
                                   (gslt:append (gslt:repr-lines $facts)
                                   (gslt:append (gslt:smoke-lines fired 1 $seeds) (gslt:smoke-lines congruence 1 $deep))))))))
                        (tcalc:gslt-smoke-written $out (gslt:length $rws) (gslt:length $seeds) (gslt:length $deep)))))))))))
          ((NoProjection $class $name) (gslt:reading-diagnostic $class $name)))))
      ((gslt:invalid $why $what) (tcalc:gslt-invalid $why $what)))))

; the facts a seed's relation queries ask: each query premise of a rule, its arguments filled as the
; rule's left side is, given as a fact of its relation, so a rule that queries a relation fires on
; its seed when the relation holds there
(= (gslt:filled-arguments $terms $known $ctx LNil) (some nil))
(= (gslt:filled-arguments $terms $known $ctx (LCons $a $as))
   (case (gslt:seed-fill $terms $known $ctx $a)
     (((some $t) (case (gslt:filled-arguments $terms $known $ctx $as) (((some $rest) (some (cell (gslt:encode $t) $rest))) (none none))))
      (none none))))
(= (gslt:premise-facts $terms $known $ctx LNil) LNil)
(= (gslt:premise-facts $terms $known $ctx (LCons $pr $prs))
   (let $rest (gslt:premise-facts $terms $known $ctx $prs)
     (case $pr
       (((query $r $args)
         (case (gslt:filled-arguments $terms $known $ctx $args) (((some $filled) (LCons (relation $r $filled) $rest)) (none $rest))))
        ($other $rest)))))
(= (gslt:smoke-relation-facts $terms $known LNil) LNil)
(= (gslt:smoke-relation-facts $terms $known (LCons (rewrite $n $ctx $ps $l $r $b) $rules))
   (gslt:append (gslt:premise-facts $terms $known $ctx $ps) (gslt:smoke-relation-facts $terms $known $rules)))
