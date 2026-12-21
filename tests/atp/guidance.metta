!(import! &self ../../examples/atp/guidance.metta)
(= (law $name $test)
   (if (== $test True) (println! (pass $name)) (println! (fail $name))))

; Score a clause only when its kept ID first appears. The fourth turn
; must take 0 even though every score gives it the lowest priority.
!(bind! &requests (new-space))
(= (observe $log $kb $id $weight)
   (let $_one (add-atom $log (row $id)) ($id $weight)))
(= (latest $rows)
   (collapse (let ($id $_w) (superpose $rows) ($id $id))))
(= (board)
   (gc:start oldest (((pos a)) ((pos b)) ((pos c)) ((pos d)) ((pos e)))))
(= (active? $kb $n)
   (== (collapse (match $kb (active $n) yes)) (yes)))
!(law age-protected
   (let* (($kb (board)) ($v (agenda:run $kb (View observe &requests) latest heap 4)))
     (and (== $v out-of-fuel)
       (and (active? $kb 0) (and (== (gc:available $kb 1) (P 2 1)) (active? $kb 4))))))
!(law single-initial-batch
   (let $ids (collapse (match &requests (row $id) $id)) (== (size-atom $ids) 5)))
!(law stale-heap-entry
   (let $kb (board) (== (agenda:run $kb (View observe &requests) latest heap 6) saturated)))
!(law proposed-active-id-falls-back
   (let* (($kb (board)) ((given 3) (gc:propose $kb 3)))
     (== (gc:propose $kb 3) (given 0))))
!(law stable-score-tie
   (let (Pop $id $_q) (agenda:take (agenda:enqueue (agenda:empty heap)
        ((8 3) (2 7)) (((8 0.1) (2 0.1)))))
      (== $id 2)))
(= (invalid $answers)
   (== (agenda:enqueue (agenda:empty heap) ((1 7) (3 9)) $answers) ByAge))
!(law stale-batch (invalid (((1 5) (2 9)))))
!(law duplicate-score (invalid (((1 5) (1 3)))))
!(law bad-score (invalid (((1 1) (3 bad)))))
!(law short-batch (invalid (((1 5)))))
!(law ambiguous-batch (invalid (((1 5) (3 0)) ((1 5) (3 0)))))
!(law missing-batch (invalid ()))
!(law missing-scorer
   (let* (($kb (board)) ($v (agenda:run $kb (View observe &requests) absent heap 1)))
     (and (== $v out-of-fuel) (active? $kb 0))))
!(law initial-variant-origins
   (let $kb (gc:start oldest (((pos (p $x))) ((pos (p $y))) ((neg (p a)))))
     (and (== (collapse (match $kb (origin 0 1) yes)) (yes))
          (== (collapse (match $kb (origin 1 2) yes)) (yes)))))

; Preserve repeated paths, abstract variable spellings, and distinguish
; the same symbol at different positions in the term tree.
!(law term-paths
   (== (feat:walks ((gc:pos (gc:t p ((gc:t f ($x)) (gc:t f ($x)))))))
       ((Walk Root gc:pos p 1) (Walk gc:pos p f 2) (Walk p f Variable 3)
        (Walk gc:pos p f 2) (Walk p f Variable 3))))
!(law paths-rename
   (== (feat:walks ((gc:neg (gc:t p ($x))))) (feat:walks ((gc:neg (gc:t p ($y)))))))
!(law score-context
   (let* (($kb (gc:start oldest (((pos (p a))) ((neg (p a)) (neg (q b))))))
          ($ctx (feat:context $kb (fo-resolution:clauses-nil)))
          ((0 $fields $paths $goals) (feat:row $ctx $kb 0 3)))
     (and (== $fields (3 1 0 0 0 2 2 0 0))
          (and (== (size-atom $paths) 2) (== (size-atom $goals) 4)))))
!(law checked-guidance
   (let (Report guide:hand $_n $end)
        (guide:case guide:hand "tests/atp/problems/superposition_unit.p" 32)
      (== $end checked)))
!(law sat-counterpart
   (let (Report guide:hand $_n $end)
        (guide:case guide:hand "tests/atp/problems/superposition_unit_satisfiable.p" 32)
      (== $end saturated)))
