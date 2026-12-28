; Two independent completions give the same final bag. A client asking
; which clock can or must finish first can distinguish the schedules.
!(import! &self modal)

; Two clocks each send their own name to their own continuation.
(= (program)
   (quote ((step one) (native-binder lam)
      (rewrite tick
        (System (bag (Clock $i (x. (@apply $k x))) (@rest $others)))
        ~> (System (bag (@apply $k $i) (@rest $others)))))))

(= (start)
   (quote (System (bag (Clock a (x. (Done x))) (Clock b (y. (Done y)))))))
(= (document)
   (union-atom (program) (cons-atom (start) ())))

; Keep the actual successor record. It identifies a state and supplies
; no claim about how many distinct firings reached that state.
(= (next-states $options)
   (let* (($rows (transform:step (program) $options (cons-atom (start) ())))
          ($status (index-atom $rows (- (size-atom $rows) 1)))
          ($edges (filter-atom $rows $row (== (car-atom $row) successor))))
     (case $status
       (((stepped (successors $n) (finished true))
          (if (== (size-atom $edges) $n)
            (Steps (map-atom $edges (successor $x) (Step (start) $x (successor $x))))
            (Outside count)))
        ((stepped $_n (finished false)) (Pending step))
        ($other (Outside step))))))

(= (chosen $run)
   (case $run
     ((($_head (state $s) (state $x) (state $t)
         (explored (states $_m) (work $_n) (finished true) (cycle false)))
        (Steps ((Step $s $x (state $x)))))
      ($other (Outside run)))))

(= (first $name $system)
   (let (System (bag $left $right)) $system
     (or (== $left (Done $name)) (== $right (Done $name)))))

(= (ask $steps)
   (Answers
     (Some (modal:some (fn t (first a t)) $steps)
           (modal:some (fn t (first b t)) $steps))
     (Every (modal:every (fn t (first a t)) $steps)
            (modal:every (fn t (first b t)) $steps))))

!(bind! &all (transform:outcomes (document) ""))
!(bind! &one (transform:outcomes (document) "observe=run"))
!(let* ((($_head (outcome $final) (explored (states $n) (work $_w) (finished true) (cycle false))) &all)
        (($_h (state $_s) (state $_mid) (state $last)
              (explored (states $m) (work $_v) (finished true) (cycle false))) &one))
   (End $final (== $last $final) (States $n $m)))

!(Full (ask (next-states "")))
!(Chosen (ask (chosen &one)))
!(Short (ask (next-states "budget=1")))
