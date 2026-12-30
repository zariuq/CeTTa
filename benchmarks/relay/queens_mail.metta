!(include "../../examples/relay/observations/queens_watch.metta")
!(import! &self system)
!(import! &self str)

; Compare three policies on one office. All questions at the second row
; lack replies. Later replies for one solution are hidden below them.
(= (later-replies $xs $moves)
   (if (== $moves ()) ()
     (let ($c $rest) (decons-atom $moves)
       (cons-atom (entry $c $xs) (later-replies (cell $c $xs) $rest)))))

(= (unanswered $rows $mode)
   (let (Question (proposal $c $xs)) (row-answer $rows)
     (if (== $mode all) (Need (proposal $c $xs))
       (if (== (first-hit (num:read $c) 1 (as-numbers $xs)) NoClash)
         (Need (proposal $c $xs)) (fail)))))

(= (pick-notices $mode $rows)
   (if (== $mode complete) (subscriptions $rows)
     (Listen (unique-atom (answers:values (reify (unanswered $rows $mode)))))))

(= (sleeping $watch)
   (foldl-atom $watch True $ok $reader (and $ok (== (visit $reader 8000) (Page () waiting)))))

; The office clock changes. The problem and all replies stay the same.
(= (tick $desk $watch $i)
   (let* (($next (+ $i 1))
          ($clock (world:grant $desk (quote (Rule (take (Time $i)) (Time $next)))))
          ((Committed $_) (commit $clock (propose $clock))))
     (sleeping $watch)))

(= (deliver $desk $row $watch)
   (let* (($grant (send-square $desk $row))
          ((Committed $_) (commit $grant (propose $grant))))
     (foldl-atom $watch () $answers $worker
       (case (visit $worker 8000)
          (((Page () waiting) $answers)
           ((Page ($ticket) complete)
            (cons-atom (receive-square $worker $ticket) $answers))
           ($why (cons-atom (Unexpected $why) $answers)))))))

(= (round-trip $n $first $second $other $mode $times)
   (let* (($cols (range-atom 1 (+ $n 1)))
          ($board (cell $first nil))
          ($known (union-atom (facts $cols nil) (later-replies (cell $second $board) $other)))
          ($rows (ordered-rows $cols $n nil $known))
          ($office (world:new (quote ((Open) (Time 0)))))
          ($before (system:monotonic-ns))
          ($watch (listen-for $office (pick-notices $mode $rows)))
          ($asleep (sleeping $watch))
          ($awake (foldl-atom (range-atom 0 $times) $asleep $ok $i
                    (and $ok (tick $office $watch $i))))
          (((Received $new)) (deliver $office (entry $second $board) $watch))
          ($after (more-rows (cons-atom $new $known) $rows))
          ($closed (map-atom $watch (Watch $_key $_grant $job) (work:cancel $job)))
          ($end (system:monotonic-ns)))
     (Notices $n $times (Listening (size-atom $watch)) (Slept $awake)
       (Results (answers:values (reify (let (Answer $b) (row-answer $after) (board $b)))))
       (ElapsedNs (- $end $before)))))

(= (watch-trial $mode $width $count)
   (let $times (str:string->number (str:concat $count ""))
     (if (num:integer? $times)
       (if (and (>= $times 0) (or (== $mode complete) (or (== $mode local) (== $mode all))))
         (case $width
           (("4" (round-trip 4 2 4 (1 3) $mode $times))
            ("8" (round-trip 8 1 5 (8 6 3 7 2 4) $mode $times))
            ($_ InvalidSize)))
         InvalidArguments)
       InvalidArguments)))

!(case (system:args)
  ((($policy $width $n) (watch-trial $policy (str:concat $width "") $n))
   ($_ (Usage all-local-or-complete 4-or-8 other-messages))))
