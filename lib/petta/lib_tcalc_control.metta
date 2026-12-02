; Transactional search over Transform firings on live CeTTa spaces.
; (tcalc:commit-first PLAN ANSWER) returns the first successful instantiation of
; ANSWER and publishes the writes of that path together. An exhausted plan fails.
; A plan is an ordered list of (read S P), (take S P), (make S T), (absent S P),
; (fail), or (choose LEFT RIGHT), where LEFT and RIGHT are plans. A choice runs its
; continuation inside each attempted transaction. A matched value is shared
; by all later operations and the answer.

!(import! &self (library lib_transform))

(: tcalc:commit-first (-> Atom Atom %Undefined%))
(= (tcalc:commit-first $plan $answer)
   (if (tc-control:valid $plan)
       (transaction (tc-control:walk $plan $answer))
       (Error $plan InvalidTransformPlan)))

; Validate the control spine before trying alternatives. Patterns, values and
; space operands are held guest data, including variables bound by earlier reads.
(= (tc-control:valid $plan)
   (if (== (get-metatype $plan) Expression)
       (if (== $plan ()) True
           (let ($op $rest) (decons-atom $plan)
             (if (tc-control:valid-step $op) (tc-control:valid $rest) False)))
       False))

(= (tc-control:valid-step $op)
   (if (== (get-metatype $op) Expression)
       (if (== $op (fail)) True
         (if (== (size-atom $op) 3)
           (let ($name $args) (decons-atom $op)
             (if (== (get-metatype $name) Symbol)
                 (if (== $name choose)
                     (let ($left $right) $args
                       (if (tc-control:valid $left) (tc-control:valid $right) False))
                     (is-member $name (read take make absent)))
                 False))
           False))
       False))

(= (tc-control:walk $plan $answer)
   (if (== $plan ()) $answer
     (let ($first $rest) (decons-atom $plan)
       (tc-control:step $first $rest $answer))))

(= (tc-control:step (fail) $rest $answer) (empty))

(= (tc-control:step (choose $left $right) $rest $answer)
   (let $path (superpose ($left $right))
     (transaction (let $full (tc-control:append $path $rest) (tc-control:walk $full $answer)))))

(= (tc-control:append $prefix $suffix)
   (if (== $prefix ()) $suffix
     (let ($op $ops) (decons-atom $prefix)
       (let $tail (tc-control:append $ops $suffix) (cons-atom $op $tail)))))

(= (tc-control:step (read $space $pattern) $rest $answer)
   (tc-control:match read $space $pattern $rest $answer))
(= (tc-control:step (take $space $pattern) $rest $answer)
   (tc-control:match take $space $pattern $rest $answer))

; Propose without consuming. Each witness gets a separate working image for
; its firing and remaining goals. A failed tail leaves the next witness viable.
(= (tc-control:match $mode $space $pattern $rest $answer)
   (let $candidates (tf:propose $space (($mode $pattern)) (tc-control:next $rest $answer))
     (let (tf:cand (($use $where $row))) (superpose $candidates)
       (transaction
         (let (tf:fired ((tc-control:next $tail $value)))
              (tf:fire $space (($use $where $row) (tf:as $pattern $row))
                (tc-control:next $rest $answer))
           (tc-control:walk $tail $value))))))

(= (tc-control:step (make $space $term) $rest $answer)
   (let $_made (add-atom $space $term) (tc-control:walk $rest $answer)))

(= (tc-control:step (absent $space $pattern) $rest $answer)
   (let (tf:fired ((tc-control:continue))) (tf:fire $space ((absent $pattern)) (tc-control:continue))
     (tc-control:walk $rest $answer)))
