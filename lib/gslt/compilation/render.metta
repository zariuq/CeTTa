; Variable numbering and primitive comparison heads belong to the
; structured rule. Only a file or a text client asks for its spelling.
(= (gslt:rule-text $rule)
   (let $form (ast:tcalc-rule-form $rule) (repr $form)))
(= (gslt:rules-text LNil) "")
(= (gslt:rules-text (LCons $r $rs)) (let* (($t (gslt:rule-text $r)) ($rest (gslt:rules-text $rs))) (format-args "{}\n{}" ($t $rest))))
(= (gslt:rules-text-onto LNil $acc) $acc)
(= (gslt:rules-text-onto (LCons $r $rs) $acc) (gslt:rules-text-onto $rs (LCons (gslt:rule-text $r) $acc)))
(= (gslt:join-lines LNil) "")
(= (gslt:join-lines (LCons $l $ls)) (str:join "\n" (gslt:list-to-tuple (LCons $l $ls))))

; the run (DemandTransformation.runRules): the seed asks the moves of the current atom, the commit
; replaces it by an answer
(= (gslt:run-rules)
   (LCons (tcrule seed/move (LCons (read (current (var 0))) (LCons (make (demand move (var 0))) LNil)))
   (LCons (tcrule commit/move (LCons (take (current (var 0))) (LCons (read (answer move (var 0) (var 1))) (LCons (make (current (var 1))) LNil))))
   LNil)))
; reachability: the commit reads, with the count of moves left.  The search policy says what a
; reached atom holds (RepresentativeSearch):
;   raw            every successor: (reach M y) for each y a path of N-M moves reaches
;                  (mem_atDepth_raw);
;   raw-classes    the same, each reached atom also read at its class: (class M r), r the
;                  representative of y (the observation canonical search is compared with);
;   canonical      each successor's representative modulo the collection laws, a move within a class
;                  kept as a move from the representative to itself: (reach M r) for each class r a
;                  path of N-M moves reaches (mem_atDepth_canonical);
;   skip-internal  the representatives, a move within a class not taken: (reach M r) for each class
;                  r a path reaches with N-M moves between classes (class_path_iff).
(= (gslt:reach-rules raw)
   (LCons (tcrule reach/seed (LCons (read (reach (s (var 0)) (var 1))) (LCons (make (demand move (var 1))) LNil)))
   (LCons (tcrule reach/move (LCons (read (reach (s (var 0)) (var 1)) (answer move (var 1) (var 2))) (LCons (make (reach (var 0) (var 2))) LNil)))
   LNil)))
(= (gslt:reach-rules raw-classes)
   (gslt:append (gslt:reach-rules raw)
     (LCons (tcrule class/ask (LCons (read (reach (var 0) (var 1))) (LCons (make (demand canonPlace (var 1))) LNil)))
     (LCons (tcrule class (LCons (read (reach (var 0) (var 1)) (answer canonPlace (var 1) (var 2))) (LCons (make (class (var 0) (var 2))) LNil)))
     LNil))))
(= (gslt:raw-search raw) True)
(= (gslt:raw-search raw-classes) True)
(= (gslt:raw-search canonical) False)
(= (gslt:raw-search skip-internal) False)
(= (gslt:raw-search coverage) False)
; coverage: the canonical search, each reached representative's rule steps read at their classes,
; (successor R C), and the rule steps of its spellings within two equation moves, (spelled R C X) for
; a spelling X of R whose step reaches class C (RepresentativeSearch.CoversClasses: every spelling's
; successor classes are among the representative's)
(= (gslt:reach-rules coverage)
   (gslt:append (gslt:representative-rules LNil)
     (LCons (tcrule cover/succ.ask (LCons (read (reach (var 0) (at (var 1) (var 2) (var 3)))) (LCons (make (demand step (var 3))) LNil)))
     (LCons (tcrule cover/succ.canon (LCons (read (reach (var 0) (at (var 1) (var 2) (var 3))) (answer step (var 3) (var 4)))
                                       (LCons (make (demand canonPlace (at (var 1) (var 2) (var 4)))) LNil)))
     (LCons (tcrule cover/succ (LCons (read (reach (var 0) (at (var 1) (var 2) (var 3))) (answer step (var 3) (var 4))
                                         (answer canonPlace (at (var 1) (var 2) (var 4)) (var 5)))
                                  (LCons (make (successor (at (var 1) (var 2) (var 3)) (var 5))) LNil)))
     (LCons (tcrule cover/spell0 (LCons (read (reach (var 0) (var 1))) (LCons (make (spellAt (s (s z)) (var 1) (var 1))) LNil)))
     (LCons (tcrule cover/spell.ask (LCons (read (spellAt (s (var 0)) (var 1) (var 2))) (LCons (make (demand equation (var 2))) LNil)))
     (LCons (tcrule cover/spell (LCons (read (spellAt (s (var 0)) (var 1) (at (var 4) (var 5) (var 2))) (answer equation (at (var 4) (var 5) (var 2)) (var 3)))
                                  (LCons (make (spellAt (var 0) (var 1) (at (var 4) (var 5) (var 3)))) LNil)))
     (LCons (tcrule cover/member.ask (LCons (read (spellAt (var 0) (var 1) (var 2))) (LCons (make (demand canonPlace (var 2))) LNil)))
     (LCons (tcrule cover/member (LCons (read (spellAt (var 0) (var 1) (var 2)) (answer canonPlace (var 2) (var 1))) (LCons (make (spelling (var 1) (var 2))) LNil)))
     (LCons (tcrule cover/step.ask (LCons (read (spelling (var 1) (at (var 2) (var 3) (var 4)))) (LCons (make (demand step (var 4))) LNil)))
     (LCons (tcrule cover/step.canon (LCons (read (spelling (var 1) (at (var 2) (var 3) (var 4))) (answer step (var 4) (var 5)))
                                       (LCons (make (demand canonPlace (at (var 2) (var 3) (var 5)))) LNil)))
     (LCons (tcrule cover/spelled (LCons (read (spelling (var 1) (at (var 2) (var 3) (var 4))) (answer step (var 4) (var 5))
                                            (answer canonPlace (at (var 2) (var 3) (var 5)) (var 6)))
                                    (LCons (make (spelled (var 1) (var 6) (at (var 2) (var 3) (var 4)))) LNil)))
     LNil)))))))))))))
(= (gslt:reach-rules canonical) (gslt:representative-rules LNil))
(= (gslt:reach-rules skip-internal) (gslt:representative-rules (LCons (check (/= (var 3) (var 1))) LNil)))
(= (gslt:representative-rules $apart)
   (LCons (tcrule reach/seed (LCons (read (reach (s (var 0)) (var 1))) (LCons (make (demand move (var 1))) LNil)))
   (LCons (tcrule reach/move.ask (LCons (read (reach (s (var 0)) (var 1)) (answer move (var 1) (var 2))) (LCons (make (demand canonPlace (var 2))) LNil)))
   (LCons (tcrule reach/move (LCons (read (reach (s (var 0)) (var 1)) (answer move (var 1) (var 2)) (answer canonPlace (var 2) (var 3)))
                               (gslt:append $apart (LCons (make (reach (var 0) (var 3))) LNil))))
   (LCons (tcrule reach/start (LCons (read (start (var 0) (var 1)) (answer canonPlace (var 1) (var 2))) (LCons (make (reach (var 0) (var 2))) LNil)))
   LNil)))))
