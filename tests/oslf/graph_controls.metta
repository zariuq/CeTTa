; Check negative evidence controls in Relay itself. Change one claim at
; a time. The root and final-state tests are fixed across all variants.
!(import! &self json)
!(import! &self fs)
!(import-as! &self "../../examples/oslf/graph.metta" graph)

(= (put $obj $key $v)
   (let (JsonObject $pairs) $obj
     (let $result (map-atom $pairs (JsonPair $k $x) (JsonPair $k (if (== $k $key) $v $x)))
       (JsonObject $result))))

(= (change-first $obj $key $field $v)
   (let* (($items (json:array-items (json:get $obj $key)))
          ($updated (put (car-atom $items) $field $v))
          ($replacement (JsonArray (cons-atom $updated (cdr-atom $items)))))
     (put $obj $key $replacement)))

(= (ranked $doc $initial $ranks)
   (graph:verify (put $doc "progress" $ranks) $initial (fn x True) True))
(= (looping $doc $initial $path)
   (graph:verify (put $doc "path" $path) $initial (fn x False) True))

!(bind! &good (json:parse (fs:read-text &live)))
!(bind! &ranks (json:get &good "progress"))
!(bind! &root (parse (json:get (car-atom (json:array-items (json:get &ranks "ranks"))) "term")))
!(bind! &start (fn x (== x &root)))

!(RankChecks
   (ranked &good &start &ranks)
   (ranked &good &start (put (change-first &ranks "ranks" "rank" 0) "bound" 0))
   (ranked (change-first &good "observations" "complete" False) &start &ranks)
   (ranked (change-first &good "observations" "targets" (JsonArray ("wrong"))) &start &ranks)
   (ranked (put &good "answer" "suspended") &start &ranks))

!(bind! &bad (json:parse (fs:read-text &livePoll)))
!(bind! &trace (json:get &bad "path"))
!(LoopChecks
   (looping &bad &start &trace)
   (looping &bad &start (put &trace "loop_to" 0))
   (looping &bad &start (change-first &trace "steps" "edge" 200))
   (looping &bad &start (change-first &trace "steps" "rule" "fake"))
   (looping &bad &start (change-first &trace "steps" "to" "fake")))
