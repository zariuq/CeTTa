; One proof, two authors. Number hypotheses 0..3, then lines 4..6.
!(import! &self mixed)
!(import-as! &self finite-model fm)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)
!(bind! &sig (quote (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (r 1)))))
!(bind! &roots (quote (((Pos (eq (f $x) (g $x))) (Pos (t $x))) ((Neg (p (f a))))
                   ((Pos (p (g a)))) ((Neg (t a))))))

; Rewrite once in the negative premise. Its other condition t(a) survives.
!(bind! &first (mixed:submit &sig &roots () (Super decreasing 0 0 forward 1 0 (1))))
!(let (Extended $prefix $instance) &first (Opening $prefix $instance))
!(bind! &prefix (let (Extended $prefix $e) &first $prefix))
!(check:refutation &sig &roots &prefix)

; The solver has access to 3 and 4 only. Resume under another policy.
!(bind! &ask (mixed:ask &sig &roots &prefix resolution (3 4)
                        (Contextual 0 ((Neg (p (g a)))))))
!(bind! &pause (mixed:resume &sig &roots gc:oldest 1 &ask))
!(let (Paused $state) &pause (Paused after-one))
!(bind! &done (let (Paused $state) &pause (mixed:resume &sig &roots gc:lightest 1 $state)))
!(let (Proved $goal $steps) &done (Discharged $goal (index-atom $steps 1)))
!(bind! &lines (let* (((Proved $goal $steps) &done)
                      ((Extended $all $why) (mixed:submit &sig &roots $steps (Resolve 2 0 5 0))))
                 $all))
!(check:refutation &sig &roots &lines)
!(bind! &packet (mixed:export &sig &roots &lines 6 5000000))
!(mixed:replay &sig &roots &lines 6 &packet 5000000)
!(let (Imported $ls $end) (mixed:import &sig &roots decreasing &packet 5000000)
   (Recovered $end (== $ls &lines)))

; Swap authors. Finish the solver's first inference with two handwritten steps.
!(bind! &auto (mixed:ask &sig &roots () decreasing (0 1)
    (Contextual 0 ((Neg (p (g a))) (Pos (t a))))))
!(let (Proved $goal $steps) (mixed:resume &sig &roots gc:oldest 2 &auto)
    (check:refutation &sig &roots (cl:append $steps (quote
        ((Line (Resolve 4 1 3 0) (Contextual 0 ((Neg (p (g a))))))
         (Line (Resolve 2 0 5 0) (Contextual 0 ())))))))

; A different proof removes t first, before rewriting. Check it as supplied.
!(bind! &other (quote ((Line (Resolve 0 1 3 0) (Contextual 0 ((Pos (eq (f a) (g a))))))
                       (Line (Super decreasing 4 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a))))))
                       (Line (Resolve 2 0 5 0) (Contextual 0 ())))))
!(check:refutation &sig &roots &other)
!(mixed:replay &sig &roots &other 6 &packet 5000000)

; An unrelated insertion shifts addresses. A withdrawal destroys support.
!(let* (($extra (cons-atom ((Pos (t b))) &roots))
        ((Revised $ls $map ()) (mixed:revise &sig &roots &lines $extra (1 2 3 4))))
   (AfterInsertion $map (check:refutation &sig $extra $ls)))
!(bind! &new (quote (((Pos (eq (f $x) (g $x))) (Pos (t $x))) ((Neg (p (f a))))
                      ((Pos (p (g a)))) ((Neg (t b))))))
!(mixed:revise &sig &roots &lines &new (0 1 2 Gone))
!(check:refutation &sig &new &lines)
!(mixed:revise &sig &roots &lines &roots (0 1 2 Gone))
!(check:refutation &sig &roots &lines)
!(bind! &table (Model 2 ((f (0 0)) (g (1 0)) (a (0)) (b (1)))
           ((p (False True)) (q (False False False False)) (t (True False)) (r (False False)))))
!(fm:check &sig &new &table)
!(fm:check &sig &roots &table)

; The middle result is the same. Replace the first two lines and keep
; the final resolution, without pretending that old row 4 survived.
!(let* (((Proved $goal $old) &done)
        ($replacement (map-atom (0 1) $i (index-atom &other $i)))
        ($rest (cdr-atom (cdr-atom &lines)))
        ((Revised $ls $ids ()) (mixed:splice &sig &roots $old $replacement (0 1 2 3 Gone 5) $rest)))
   (Reattached (== $ls &other) $ids (check:refutation &sig &roots $ls)))

; A second family: one surviving variable, one fresh local parameter.
; The two independent uses are closed together after binding X to Z.
!(bind! &open (quote (((Pos (q $x $y)) (Pos (t $x)))
                       ((Neg (q $z $w))) ((Neg (t a))))))
!(bind! &derive (mixed:submit &sig &open () (Resolve 0 0 1 0)))
!(let (Extended $prefix $why) &derive (Generalized $prefix $why))
!(let* (((Extended $prefix $why) &derive)
        ((Extended $all $frame) (mixed:submit &sig &open $prefix (Resolve 3 0 2 0)))
        ($evidence (mixed:export &sig &open $all 4 5000000)))
   (mixed:replay &sig &open $all 4 $evidence 5000000))
