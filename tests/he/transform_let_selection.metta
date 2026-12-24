; A condition can return True in several different substitutions.
!(import! &self (library lib_transform))
!(bind! &desk (new-space))
!(add-atom &desk (ticket))
(= (grade 7) True)
(= (grade 8) True)
(= (score 7) (cert 7))
(= (score 8) (cert 8))
(= (policy 7) True)
(= (policy 8) True)
(= (policy 7) True)
!(ordinary (collapse (let True (grade $x) (out $x))))
!(selected (collapse (transform &desk (, (ticket) (let True (grade $x))) (out $x))))
!(by-value (collapse (transform &desk (let (cert $y) (score $x)) (out $x $y))))
!(above (collapse (transform &desk (, (let True (grade $x)) (let True (> $x 7))) (out $x))))
!(independent (collapse (transform &desk
   (, (let True (grade $x)) (let True (grade $y))) (out $x $y))))
!(all-rows (collapse (transform &desk (all (let True (grade $x))) (out $x))))
!(one-row (collapse (transform &desk (once (let True (grade $x))) (out $x))))
!(copies (collapse (transform &desk (let True (policy $x)) (out $x))))

; Observe sharing after a later constraint, without inspecting fresh names.
(: free? (-> Atom Bool))
(= (free? $term) (== (get-metatype $term) Variable))
(= (link $a $a) True)
(= (link $a $b) True)
(= (returning $a $b) (tag $a))
(= (returning $a $b) (tag $b))
!(later (collapse (transform &desk (, (let True (link $x $y)) (let $x 7)) (free? $y))))
!(fixed-pattern (collapse (transform &desk
   (let (tag 7) (returning $x $y)) (open (free? $x) (free? $y)))))
!(joint-choice (collapse (transform &desk
   (, (let (tag $z) (returning $x $y)) (let $z 9)) (open (free? $x) (free? $y)))))

; Reading 8 advances the state to 9. Use 8, then try the new state
; with and without a fresh ticket.
!(bind! &choice (new-state 8))
(= (sample $x)
   (let $v (get-state &choice) (let $_ (change-state! &choice 9) (unify $x $v True (empty)))))
(= (dispatch)
   (collapse (transform &desk
     (, (take (ticket)) (let True (sample $x)) (let True (> $x 7))) (use $x))))
!(sampled (dispatch))
!(waiting (collapse (get-atoms &desk)))
!(spent (dispatch))
!(add-atom &desk (ticket))
!(fresh-ticket (dispatch))

; A former alias must survive even when a fresh name is used.
!(bind! &state (new-state yes))
!(add-atom &desk (ticket))
(= (old-link $v $v) True)
(= (new-link $k $k) True)
(= (separate $x $y) True)
(= (changed $x $y)
   (if (== (get-state &state) yes)
       (let $_ (change-state! &state no) (old-link $x $y))
       (separate $x $y)))
(= (renamed $x $y)
   (if (== (get-state &state) yes)
       (let $_ (change-state! &state no) (old-link $x $y))
       (new-link $x $y)))
!(shared-answer (collapse (transform &desk
   (, (take (ticket)) (let True (changed $x $y))) (let $x 7 (free? $y)))))
!(claimed (collapse (get-atoms &desk)))
!(add-atom &desk (ticket))
!(change-state! &state yes)
!(new-ids (collapse (transform &desk
   (, (take (ticket)) (let True (renamed $x $y))) (let $x 7 (free? $y)))))
!(left (collapse (get-atoms &desk)))

; Publishing a job invalidates sibling answers based on the old menu.
; Expose the service read so the portable reference can check it too.
(= (fresh-menu $sink) (== (collapse (match $sink (done $job $color) seen)) ()))
(= (first-colors copies) (superpose (red red)))
(= (first-colors second) (superpose (red blue)))
(= (last-color copies) red)
(= (last-color second) blue)
(= (menu $sink $mode) (if (fresh-menu $sink) (first-colors $mode) (last-color $mode)))
(= (colors $source $sink $mode)
   (let $out (collapse (transform $source
     (, (job $j) (collect (read $sink (done $who $what)) $prior)
        (let $c (menu $sink $mode))) (done $j $c) $sink))
     (issued $out (collapse (get-atoms $sink)))))
!(bind! &jobs (new-space))
!(bind! &copies (new-space))
!(bind! &second (new-space))
!(add-atom &jobs (job a))
!(add-atom &jobs (job b))
!(remaining-copy (colors &jobs &copies copies))
!(remaining-blue (colors &jobs &second second))
(= (how-many $xs) (size-atom $xs))
!(shrinking (collapse (transform &jobs
   (, (take (job $j)) (collect (job $k) $rows)
      (let $n (how-many $rows)) (let $m (+ 10 $n)))
   (award $j $n $m))))

; Recording the call and its chosen value must leave both as data.
!(bind! &events (new-space))
!(bind! &from (new-space))
!(bind! &to (new-space))
(= (activate $x) (let $_ (add-atom &events (unexpected $x)) boom))
(: hold (-> Atom %Undefined%))
(= (hold $expr) (quote (box $expr)))
!(add-atom &from (request (activate first)))
!(keeps (collapse (transform &from
   (, (request $job) (let $result (hold $job))) (kept $result) &to)))
!(kept (collapse (get-atoms &to)))
!(executions (collapse (get-atoms &events)))

; A source error suppresses a take. The second call to once-ok would fail.
!(bind! &count (new-state 0))
!(add-atom &desk (job x))
(= (broken) (Error broken failed))
(= (once-ok) (if (== (get-state &count) 0)
     (let $_ (change-state! &count 1) True)
     (Error once-ok no-longer)))
(= (mix) (superpose ((Error bad ignored) 3 4)))
(= (nothing-ok) (superpose ((Error a A) (Error b B))))
!(literal (collapse (transform &desk (, (take (job $j)) (let $x (Error bad boom))) done)))
!(computed (collapse (transform &desk (, (take (job $j)) (let $x (broken))) done)))
!(both (collapse (transform &desk (, (take (job $j)) (let $x (nothing-ok))) done)))
!(mixture (collapse (transform &desk (let $x (mix)) (got $x))))
!(pattern (collapse (transform &desk (let 2 (mix)) done)))
!(first-call (collapse (transform &desk (, (take (job $j)) (let True (once-ok))) done)))
!(claimed-once (collapse (get-atoms &desk)))
!(add-atom &desk (job x))
!(valid (collapse (transform &desk (, (take (job $j)) (let 4 (mix))) done)))
!(final (collapse (get-atoms &desk)))

; The second extension aborts the whole batch. Earlier source effects
; survive, but the third extension does not run and no write commits.
!(bind! &batch (new-space))
!(bind! &journal (new-space))
!(bind! &posted (new-space))
!(add-atom &batch (gate))
!(add-atom &batch (work first))
!(add-atom &batch (work blocked))
!(add-atom &batch (work last))
(= (allowed first) True)
(= (allowed blocked) (Error blocked denied))
(= (allowed last) True)
(= (visit $name) (let $_ (add-atom &journal (visited $name)) (allowed $name)))
!(aborted (collapse (transform &batch
   (, (take (gate)) (all (, (take (work $name)) (let True (visit $name)))))
   (approved $name) &posted)))
!(original (collapse (get-atoms &batch)))
!(unpublished (collapse (get-atoms &posted)))
!(visited (collapse (get-atoms &journal)))
!(batch-errors (collapse (transform &batch
   (all (let $v (superpose ((Error a A) (Error b B))))) yes)))
!(batch-values (collapse (transform &batch
   (all (let $v (superpose ((Error bad ignored) 3 4)))) (good $v))))
; Independent kernel branches can still publish their successes.
!(individual (collapse (transform &batch
   (, (take (work $name)) (let True (allowed $name))) (approved $name) &posted)))
!(unclaimed (collapse (get-atoms &batch)))
!(published (collapse (get-atoms &posted)))

; HE gathers the answers of one question before walking its continuations.
; The first continuation can enable b only after the answers have been gathered.
!(bind! &visits (new-space))
(= (offer a) True)
(= (offer b) (match &visits (seen a) True))
(= (record $x) (let $_ (add-atom &visits (seen $x)) True))
!(arrivals (collapse (transform &visits
   (, (let True (offer $x)) (let True (record $x))) (arrived $x))))
!(recorded (collapse (match &visits (seen $x) $x)))

; What a question itself does to the program belongs to its answer, which stands.
; So does an answer that still waits when what follows an earlier one defines
; something the question has no use for.
!(bind! &items (new-space))
!(add-atom &items (item a))
!(add-atom &items (item b))
(= (note $x) (let $_ (add-atom &self (= (noted $x) yes)) ok))
(= (make) (let $_ (add-atom &self (= (made) yes)) (superpose (1 2))))
(= (three) (superpose (1 2 3)))
(= (use-up $y) (let $_ (add-atom &self (= (used-up $y) yes)) (did $y)))
(= (known) no)
(= (learn) (let* (($_ (remove-atom &self (= (known) no))) ($_2 (add-atom &self (= (known) yes)))) learned))
!(defines (collapse (transform &items (, (item $x) (let ok (note $x))) (fired $x))))
!(defined (noted a) (noted b))
!(defines-and-chooses (collapse (transform &items (let $y (make)) (fired $y))))
!(redefines-the-first (collapse (transform &items (, (let $a (known)) (let $b (learn))) (fired $a $b))))
!(followed-by-definitions (collapse (transform &items (let $y (three)) (use-up $y))))
!(add-atom &items (pass))
!(add-atom &items (pass))
!(passes (collapse (transform &items (, (take (pass)) (let $y (three))) (use-up $y))))
!(passes-left (collapse (match &items (pass) here)))
; What an `all` reads stays, every copy of it: no firing takes one.
!(bind! &twins (new-space))
!(add-atom &twins (tok))
!(add-atom &twins (tok))
!(take-one-keep-all (collapse (transform &twins (, (take (tok)) (all (read (tok)))) fired)))
!(twins-stay (collapse (match &twins (tok) here)))
!(read-one-take-all (collapse (transform &twins (, (read (tok)) (all (take (tok)))) fired)))
!(take-one-read-one (collapse (transform &twins (, (take (tok)) (read (tok))) fired)))
!(twins-left (collapse (match &twins (tok) here)))
