; A space that is read while it is written keeps a journal of the writes.  The
; journal can still be there when the first collection begins to count the
; references to each term, and the next write ends it.  What the journal named
; stays in the space: here the answers that a conjunction writes, once from
; match and once from transform.
;
; The words of the answers are made from text while the program runs, so that
; nothing but the space holds them.

!(bind! &notes (new-space))
!(bind! &others (new-space))

(= (questions $from $to)
   (if (== $from $to)
       done
       (let $added (add-atom &notes (question $from))
         (questions (+ $from 1) $to))))
(= (fill $from $to)
   (if (== $from $to)
       done
       (let $added (add-atom &others (other $from (thing $from)))
         (fill (+ $from 1) $to))))

(= (answer match)
   (let* (($n (match &notes (, (question $n) (open $n)) $n))
          ($words (parse "(an answer to)")))
     (add-atom &notes (open ($words $n)))))
(= (answer transform)
   (transform &notes (, (question $n) (open $n))
     (let $words (parse "(the answer to)")
       (add-atom &notes (open ($words $n))))))

(= (count $pattern)
   (let $found (collapse (match &notes $pattern found)) (size-atom $found)))

!(questions 0 200)
!(add-atom &notes (open 7))
!(add-atom &notes (open 9))
!(let $all (collapse (answer match)) (size-atom $all))
!(let $all (collapse (answer transform)) (size-atom $all))
!(fill 0 1000)
!(add-atom &notes (end 1))
!(fill 1000 5000)
!(count (open (($some answer to) $n)))
!(count $any)
!(let $all (collapse (match &notes (open ((an answer $to) 9)) $to)) $all)
!(let $all (collapse (match &notes (open ((the answer $to) 9)) $to)) $all)
