; The search reads what the kernel asks, and hands over data. It changes nothing in the
; kernel: what stands in its spaces and cells is the same before and after each thing that
; the search says.
!(import! &self "../../../lib/lean_search.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (witness:next (Watched $source) $goal)
   (let* (($a (contents)) ($b (cells)) ((Next $witness $rest) (witness:next $source $goal))
          ($c (contents)) ($d (cells)) ($same (and (== $a $c) (== $b $d)))
          ($_seen (change-state! &same (and $same (get-state &same)))) ($n (+ 1 (get-state &asked))) ($_n (change-state! &asked $n)))
     (Next $witness (Watched $rest))))

(= (watched $title $name $verdict)
   (let* (($_same (change-state! &same true)) ($_asked (change-state! &asked 0))
          ((Lines $lines) (check:file (str:concat (system:entry-directory) (str:concat "/data/" $name))))
          ($_begin (search:source $lines))
          ($found (collapse (check:verdict $lines (Watched (Search 1 100000))))))
     (verdict $title (and (== $found ($verdict)) (and (get-state &same) (> (get-state &asked) 0))))))

!(watched "eight declarations" "small.ndjson" (Verified 8))
!(watched "axioms of the library and the quotient" "axioms.ndjson" (Verified 13))
!(watched "nested blocks with lets" "nested.ndjson" (Verified 19 (Assuming (("A") ("a") ("g")))))
; A theorem has no equation, and a recursion on it goes on with another proof in its place. For
; the last declaration that is found only at the second try.
!(watched "recursion that a theorem holds up" "held.ndjson" (Verified 8))

; If a search fails or has two answers, then it has none.
(= (witness:next Failing $_goal) (% "a" 2))
(= (witness:next Double $_goal) (superpose ((Next End Double) (Next End Double))))
!(refused "a search that fails" (collapse (witness:next (Found false Failing) ())))
!(refused "a search with two answers" (collapse (witness:next (Found false Double) ())))
!(summary search)
