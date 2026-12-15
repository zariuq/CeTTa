; Universal eventual values of a generated CEK machine. A complete raw
; Transform table records physical edges. Counterexamples are paths of
; ordinary machine terms, including a nonempty return path for a cycle.
; GOAL is any-value or (value "TERM"). Fuel counts Transform work.
; tcalc:cek-must GOAL FUEL SOURCE THEORY LIBRARY STRATEGY SORT START
; tcalc:cek-must-emitted GOAL FUEL MODULE THEORY LIBRARY STEM SORT START
!(import! &self "tcalc_gslt_cek_occurrences.metta")

(= (must:goal $goal $lang $sort)
   (case $goal
     ((any-value (Ok any-value))
      ((value $text)
       (let $p (occ:read-object $lang $text)
         (if (occ:object-at $lang $sort $p) (Ok (exact (gslt:encode $p)))
             (tcalc:must-refused goal-at-sort (at $sort $p)))))
      ($other (tcalc:must-refused goal $other)))))

; Check the physical observation and initialization signatures from the
; loaded module. No source rule names determine whether a term is a goal.
(= (must:field-sorts LNil) LNil)
(= (must:field-sorts (LCons $p $ps))
   (case $p (((psimple $x (tbase $sort)) (LCons $sort (must:field-sorts $ps)))
             ($other bad-field))))
(= (must:constructor $grammar $name $sort $fields)
   (case (cek:find-grule $name $grammar)
     (((some (grule $l $result $params $a $r))
       (and (== $sort $result) (== $fields (must:field-sorts $params))))
      ($other False))))
(= (must:accepts $done $goal $place)
   (case (gslt:obs-term $place)
     (((ap $head (cell $v nil))
       (and (== $head $done) (or (== $goal any-value) (== $goal (exact $v)))))
      ($other False))))
(= (must:goals $done $goal LNil) LNil)
(= (must:goals $done $goal (LCons $p $ps))
   (let $tail (must:goals $done $goal $ps)
     (if (must:accepts $done $goal $p) (LCons $p $tail) $tail)))

; Certificate search stays inside the avoiding region. An unrestricted
; shortest path may pass through a goal before reaching the same pivot.
(= (must:inside-edges LNil $region) LNil)
(= (must:inside-edges (LCons ($a $b) $es) $region)
   (let $tail (must:inside-edges $es $region)
     (if (and (gslt:member $a $region) (gslt:member $b $region)) (LCons ($a $b) $tail) $tail)))
(= (must:show LNil) LNil)
(= (must:show (LCons $p $ps))
   (LCons (gslt:show (gslt:decode (gslt:obs-term $p))) (must:show $ps)))
(= (must:failure $edges $start $end $reason)
   (case (gslt:obs-path $edges (LCons $start LNil) $end)
     (((some $p)
       (let $path (gslt:list-to-tuple (must:show $p))
         (case $reason
           ((terminal (tcalc:must no (terminal $path)))
            ((loop $back) (tcalc:must no (cycle $path $back)))))))
      (none (tcalc:must-refused invalid-prefix $end)))))
(= (must:return-path $pivot $edges LNil) none)
(= (must:return-path $pivot $edges (LCons $next $rest))
   (case (gslt:obs-path $edges (LCons $next LNil) $pivot)
     (((some $back) (some (gslt:list-to-tuple (must:show (LCons $pivot $back)))))
      (none (must:return-path $pivot $edges $rest)))))
(= (must:closed $done $goal $atoms)
   (let* (($origins (gslt:obs-firsts (gslt:obs-atoms-of origin $atoms)))
          ($seen (gslt:obs-firsts (gslt:obs-atoms-of seen $atoms)))
          ($goals (must:goals $done $goal $seen))
          ($edges (gslt:obs-edges (gslt:obs-atoms-of edge $atoms))))
     (case $origins
       (((LCons $start LNil)
         (let* (($avoid (gslt:obs-avoiding $edges (LCons $start LNil) $goals =>*))
                ($before (must:inside-edges $edges $avoid))
                ($dead (gslt:obs-first-in $avoid (gslt:obs-normal-forms raw $atoms))))
           (case $dead
             (((some $z) (must:failure $before $start $z terminal))
              (none
               (case (gslt:obs-on-cycle $before $avoid $avoid)
                 ((none (tcalc:must yes))
                  ((some $p)
                   (case (must:return-path $p $before (gslt:obs-successors $before $p))
                     (((some $loop) (must:failure $before $start $p (loop $loop)))
                      (none (tcalc:must-refused invalid-cycle $p))))))))))))
        ($other (tcalc:must-refused origin $origins))))))

(= (must:observation $target $fuel)
   (observe (target $target) (fuel $fuel) (cardinality all) (search raw)))

; Preserve the generated control, including any private closed-step table.
; A separately authored physical module has its own layout and initial term.
(= (must:prepare $lang (some $control) $stem $sort $start $fuel)
   (cek:prepare-control (must:observation (value $start) $fuel) $lang $control $sort $start))
(= (must:prepare $lang none $stem $sort $start $fuel)
   (let* (($eval (format-args "{}Eval_{}" ($stem $sort)))
          ($halt (format-args "{}Halt_{}" ($stem $sort)))
          ($initial (format-args "\"{}\"({}, \"{}\")" ($eval $start $halt))))
     (cek:prepare-language (must:observation (term $initial) $fuel) $lang (str:concat $stem "State") $initial)))

; Cardinality all asks for the closed physical graph, without observer halts.
(= (must:run $prepared $done $goal)
   (case $prepared
     (((Prepared $read $text)
       (let* (($forms (parse (str:concat "(" (str:concat (gslt:obs-after-first-line $text) ")"))))
              ($out (tcalc:outcomes (quote $forms) "")))
         (case $out
           (((Error $source $why) (tcalc:must-refused native-table $why))
            ($result (case (gslt:obs-ran (gslt:tuple-list $result))
                       (((Ran $atoms True $marks) (must:closed $done $goal $atoms))
                        ((Ran $atoms False $marks) (tcalc:must pending)))))))))
      ($bad $bad))))

(= (must:installed $g $fuel $lang $control $stem $sort $start)
   (case $lang
     (((language $n $sorts $grammar $equations $rules)
       (if (not (occ:natural $fuel)) (tcalc:must-refused fuel $fuel)
       (if (not (gslt:equation-free $lang)) (tcalc:must-refused equations $n)
         (let* (($state (str:concat $stem "State"))
                ($kont (format-args "{}Kont_{}" ($stem $sort)))
                ($eval (format-args "{}Eval_{}" ($stem $sort)))
                ($halt (format-args "{}Halt_{}" ($stem $sort)))
                ($done (format-args "{}Done_{}" ($stem $sort))))
           (if (and (must:constructor $grammar $eval $state (LCons $sort (LCons $kont LNil)))
                  (and (must:constructor $grammar $halt $kont LNil)
                       (must:constructor $grammar $done $state (LCons $sort LNil))))
               (let $input (occ:read-object $lang $start)
                 (if (occ:object-at $lang $sort $input)
                     (case (must:goal $g $lang $sort)
                       (((Ok $goal)
                         (if (== $fuel 0) (tcalc:must pending)
                             (must:run (must:prepare $lang $control $stem $sort (gslt:show $input) $fuel) $done $goal)))
                        ($bad $bad)))
                     (tcalc:must-refused start-at-sort (at $sort $input))))
               (tcalc:must-refused layout (at $stem $sort))))))))))
(= (tcalc:cek-must-emitted $goal $fuel $path $theory $library $stem $sort $start)
   (case (gslt:read-module-in $path $theory $library)
     (((gslt:language $lang) (must:installed $goal $fuel $lang none $stem $sort $start))
      ($bad $bad))))
(= (tcalc:cek-must $goal $fuel $path $theory $library $strategy $sort $start)
   (case (tcalc:cek-generate $path $theory $library $strategy)
     (((tcalc:cek-generated $lang $control $names $count)
       (must:installed $goal $fuel $lang (some $control) "Cek" $sort $start))
      ($bad $bad))))
