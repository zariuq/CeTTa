; A kernel let selects the call's bindings and result together, before
; its pattern or the rest of the kernel can further bind the answer.
!(import! &self (library lib_transform))

(= (grade 7) True)
(= (grade 8) True)
(= (grade 7) True)
(= (link $a $a) True)
(= (link $a $b) True)
(= (returning $a $b) (tag $a))
(= (returning $a $b) (tag $b))
!(bind! &desk (new-space))
!(add-atom &desk (ticket))
!(ordinary (collapse (let True (grade $x) (out $x))))
!(selected (collapse (transform &desk (, (ticket) (let True (grade $x))) (out $x))))
!(above (collapse (transform &desk (, (let True (grade $x)) (let True (> $x 7))) (out $x))))
!(later (collapse (transform &desk (, (let True (link $x $y)) (let $x 7)) (is-var $y))))
!(fixed-pattern (collapse (transform &desk
   (let (tag 7) (returning $x $y)) (open (is-var $x) (is-var $y)))))
!(joint-choice (collapse (transform &desk
   (, (let (tag $z) (returning $x $y)) (let $z 9)) (free (is-var $x) (is-var $y)))))
!(all-rows (collapse (transform &desk
   (, (let True (link $x $y)) (all (let $x 7))) (is-var $y))))
!(one-row (collapse (transform &desk
   (, (let True (link $x $y)) (once (let $x 7))) (is-var $y))))

; Reading 8 advances the state to 9. Use 8, then try the new state
; with and without a fresh ticket.
!(bind! &choice (new-state 8))
(= (sample $x)
   (let $v (get-state &choice) (let $_ (change-state! &choice 9) (let $x $v True))))
(= (dispatch)
   (collapse (transform &desk
     (, (take (ticket)) (let True (sample $x)) (let True (> $x 7))) (use $x))))
!(sampled (dispatch))
!(waiting (collapse (get-atoms &desk)))
!(spent (dispatch))
!(add-atom &desk (ticket))
!(fresh-ticket (dispatch))

; The first delivery invalidates only 8. Try a separate destination,
; a destination identical to the source, and an effect in the caller.
(= (unpaid $s) (== (collapse (match $s (award $who) found)) ()))
(= (can $s 7) True)
(= (can $s 8) (if (unpaid $s) True (empty)))
(= (issue $src $dst)
   (collapse (transform $src (, (warrant) (collect (read $dst (award $who)) $prior)
                               (let True (can $dst $x))) (award $x) $dst)))
(= (paid $s) (collapse (match $s (award $x) $x)))
!(bind! &old (new-space))
!(bind! &sink (new-space))
!(bind! &same (new-space))
!(bind! &caller (new-space))
!(add-atom &old (warrant))
!(add-atom &same (warrant))
!(separate (issue &old &sink) (paid &sink))
!(shared (issue &same &same) (paid &same))
!(in-caller (collapse (let $k (transform &old
                    (, (collect (read &caller (award $who)) $prior) (let True (can &caller $x))) $x)
                        (let $_ (add-atom &caller (award $k)) $k))))
!(fresh (issue &old &sink) (paid &sink))

; Make the service read explicit for the portable implementations.
; Publishing a job invalidates sibling answers from the same observation.
; A different job may ask again and see a different menu.
(= (fresh-menu $sink) (== (collapse (match $sink (done $job $color) seen)) ()))
(= (menu $sink $mode) (if (fresh-menu $sink) (before $mode) (after $mode)))
(= (before copies) (superpose (red red)))
(= (after copies) red)
(= (before second) (superpose (red blue)))
(= (after second) blue)
(= (before only) red)
(= (after only) (superpose (blue red)))
(= (before gone) (superpose (red blue)))
(= (after gone) green)
(= (colors $source $sink $mode)
   (let $out (collapse (transform $source
     (, (job $j) (collect (read $sink (done $who $what)) $prior)
        (let $c (menu $sink $mode))) (done $j $c) $sink))
     (issued $out (collapse (get-atoms $sink)))))
!(bind! &solo (new-space))
!(bind! &pair (new-space))
!(add-atom &solo (job a))
!(add-atom &pair (job a))
!(add-atom &pair (job b))
!(bind! &s1 (new-space))
!(bind! &s2 (new-space))
!(bind! &s3 (new-space))
!(bind! &s4 (new-space))
!(bind! &s5 (new-space))
!(bind! &s6 (new-space))
!(copies-solo (colors &solo &s1 copies))
!(copies-pair (colors &pair &s2 copies))
!(second-solo (colors &solo &s3 second))
!(second-pair (colors &pair &s4 second))
!(only-pair (colors &pair &s5 only))
!(gone-pair (colors &pair &s6 gone))
!(bind! &ids (new-space))
(= (old-link $v $v) True)
(= (old-link $w $w) True)
(= (new-link $k $k) True)
(= (current-link $x $y) (if (fresh-menu &ids) (old-link $x $y) (new-link $x $y)))
!(open-copies (collapse (transform &pair
   (, (job $j) (collect (read &ids (done $who $what)) $prior)
      (let True (current-link $x $y))) (done $j (pair $x $y)) &ids)))
!(links (collapse (match &ids (done $j (pair $x $y)) (let $x 7 (result $j $y)))))

; A smaller collection can supply a new argument to a function. An
; unrelated change does not change the argument of count-jobs.
(= (seed $s) (let $_ (add-atom $s (task a)) (add-atom $s (task b))))
!(bind! &work (new-space))
!(seed &work)
(= (how-many $xs) (size-atom $xs))
(= (bonus $n) (+ 10 $n))
!(nested-count (collapse (transform &work
   (, (take (task $j)) (collect (task $k) $rows)
      (let $n (how-many $rows)) (let $m (bonus $n)))
   (award $j $n $m))))
!(bind! &queue (new-space))
!(seed &queue)
(= (count-jobs $id) (size-atom (collapse (match &queue (task $x) $x))))
!(same-call (collapse (transform &queue
   (, (take (task $j)) (collect (task $it) $all) (let $count (count-jobs $j)))
   (live $j $count))))
!(left (collapse (get-atoms &queue)))

; Each job reads its own remaining queue. A new menu cannot replace
; a choice already saved for a different job.
(= (before many) (superpose (red blue)))
(= (after many) green)
(= (before one) red)
(= (after one) (superpose (green blue)))
(= (before twice) (superpose (red red)))
(= (after twice) green)
(= (from-rows $mode $rows)
   (if (== (size-atom $rows) 2) (before $mode) (after $mode)))
(= (dispatch-color $s $mode)
   (let $_ (seed $s)
     (let $out (collapse (transform $s
       (, (take (task $job)) (collect (task $u) $rows)
          (let $color (from-rows $mode $rows)))
       (assign $job $color)))
       (batch $out (collapse (get-atoms $s))))))
!(bind! &a (new-space))
!(bind! &b (new-space))
!(bind! &c (new-space))
!(bind! &d (new-space))
!(old-many (dispatch-color &a many))
!(new-many (dispatch-color &b one))
!(retained (dispatch-color &c second))
!(equal-twice (dispatch-color &d twice))

; An answer rejected by a later guard still belongs to the original
; choice. Keep the order of effects and never run code inside held data.
!(bind! &events (new-space))
!(bind! &jobs (new-space))
!(seed &jobs)
(= (note $x) (let $_ (add-atom &events (choice $x)) $x))
(= (choose $rows) (if (== (size-atom $rows) 2)
                      (superpose ((note red) (note blue))) (note green)))
(= (admit $x) (let $_ (add-atom &events (tested $x)) (not (== $x blue))))
!(pruned (collapse (transform &jobs
    (, (take (task $key)) (collect (task $row) $rows)
       (let $x (choose $rows)) (let True (admit $x)))
    (fired $key $x))))
!(pending-job (collapse (get-atoms &jobs)))
!(order (collapse (get-atoms &events)))
(: hold (-> Atom %Undefined%))
(= (hold $expr) (quote (box $expr)))
(= (later-code $x) (let $_ (add-atom &events (unexpected $x)) boom))
!(bind! &from (new-space))
!(bind! &to (new-space))
!(add-atom &from (request (later-code first)))
!(keeps (collapse (transform &from
   (, (request $job) (let $result (hold $job))) (kept $result) &to)))
!(kept (collapse (get-atoms &to)))
!(also-held (collapse (transform &from (let $data (quote (later-code second))) (hello $data))))
!(executions (collapse (match &events (unexpected $n) $n)))
!(bind! &clock (new-state 0))
(= (tick $s) (let $v (+ (get-state $s) 1) (let $_ (change-state! $s $v) $v)))
!(different (collapse (transform &from (let $n (tick &clock)) (count $n))))
!(effects (get-state &clock))

; The continuation of a enables the second answer to this same question.
; Draining the question before trying the continuation loses b.
!(bind! &visits (new-space))
(= (offer a) True)
(= (offer b) (match &visits (seen a) True))
(= (record $x) (let $_ (add-atom &visits (seen $x)) True))
!(arrivals (collapse (transform &visits
   (, (let True (offer $x)) (let True (record $x))) (arrived $x))))
!(recorded (collapse (match &visits (seen $x) $x)))

; A nonconstant left operand uses PeTTa's ordinary relational let.
(= (side U) result)
(= (side V) result)
(= (side W) other)
(= (test-side V) result)
(= (test-side W) result)
(= (only-left $n) (mark $n))
!(left-choice (collapse (transform &desk (let (side $x) result) (answer $x))))
!(both-sides (collapse (transform &desk (let (side $x) (test-side $x)) (answer $x))))
!(left-again (collapse (transform &desk (, (let (side $x) result) (let (test-side $x) result)) (answer $x))))
!(left-pruned (collapse (transform &desk (, (let (side $x) result) (let $x W)) (answer $x))))
!(left-under-once (collapse (transform &desk (once (let (side $x) result)) (answer $x))))
!(left-under-all (collapse (transform &desk (all (let (side $x) result)) (answer $x))))
!(left-data (collapse (transform &desk (let (pair $x $y) (pair U V)) (seen $x $y))))
!(left-shared (collapse (transform &desk (let (only-left $x) (mark U)) (answer $x))))
!(left-mismatch (collapse (transform &desk (let (only-left $x) (wrong U)) (answer $x))))
!(add-atom &desk (member V))
!(left-bound (collapse (transform &desk (, (member $x) (let (side $x) result)) (answer $x))))

; Invert a recursive relation. Each decomposition is a different solution.
(= (plus Z $y) $y)
(= (plus (S $x) $y) (S (plus $x $y)))
!(splits (collapse (transform &desk
   (let (plus $x $y) (S (S (S (S Z))))) (pair $x $y))))

; What a question itself does to the program belongs to its answer, which stands.
; So does an answer that still waits when what follows an earlier one defines
; something the question has no use for.
!(bind! &items (new-space))
!(add-atom &items (item a))
!(add-atom &items (item b))
(= (note $x) (progn (add-atom &self (= (noted $x) yes)) ok))
(= (make) (progn (add-atom &self (= (made) yes)) (superpose (1 2))))
(= (three) (superpose (1 2 3)))
(= (use-up $y) (progn (add-atom &self (= (used-up $y) yes)) (did $y)))
(= (known) no)
(= (learn) (progn (remove-atom &self (= (known) no)) (add-atom &self (= (known) yes)) learned))
!(defines (collapse (transform &items (, (item $x) (let ok (note $x))) (fired $x))))
!(defined (noted a) (noted b))
!(defines-once (once (transform &items (, (item $x) (let ok (note $x))) fired)))
!(defines-and-chooses (collapse (transform &items (let $y (make)) (fired $y))))
!(redefines-the-first (collapse (transform &items (, (let $a (known)) (let $b (learn))) (fired $a $b))))
!(followed-by-definitions (collapse (transform &items (let $y (three)) (use-up $y))))
!(add-atom &items (pass))
!(add-atom &items (pass))
!(passes (collapse (transform &items (, (take (pass)) (let $y (three))) (use-up $y))))
!(passes-left (collapse (match &items (pass) here)))
