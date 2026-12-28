; The guest owns the continuation. A prepared plan grants no turn
; or letter. Use --relay-text source examples/relay/ExperimentPlans.module.
!(import! &self experiment)
!(import! &self intent)
!(import! &self consult)
!(import-as! &self equations eqs)

!(bind! &lab (experiment:book (document:text &source)))
!(bind! &stage (quote (Seq (Measure (succ zero) (fn r (Decide r (Return (succ (succ zero))) (Return zero))))
    (fn n (Measure n (fn b (Return (Pair n b))))))))

(= (prepare $name $plan)
   (let (Lab $choose) &lab (App $choose (quote (Prepare $name $plan 200000)))))
!(bind! &strict (prepare "StrictLab" &stage))
!(bind! &lenient (prepare "LenientLab" &stage))
!(bind! &task (intent:start reading 2))

(= (start $owner (Prepared $record $worker $replay))
    (intent:commission $owner measure $worker))

(= (offer $ask $bit)
   (let* (($raw (quote (Pair $bit (Refl $bit))))
          ($warrant (quote (Has $raw (Sigma b Bool (Id Bool b $bit))))))
     (consult:offer $ask observer $raw $warrant)))
(= (pull $h)
   (foldl-atom (range-atom 0 16) (Page () paused) $view $i
       (consult:more $h $view (Dispatches 10000))))
(= (queue $h $page $bit)
   (let* (($item (offer $page $bit))
          (1 (consult:submit $h $page (consult:letter $item)))
          ($selected (pull $h))
          (1 (consult:decide $h $selected Continue)))
     (Queued $item $selected)))
(= (reread (Prepared $record $worker $replay) $events)
    (App $replay $events))


(= (after $entry $plan $history)
   (let (Lab $choose) &lab (App $choose (quote (After $entry $plan $history 200000)))))

!(bind! &two (quote (Seq (Measure zero (fn r (Return r)))
                   (fn earlier (Measure (succ zero) (fn later (Return (Pair earlier later))))))))

; Replace a policy with the first confirmation queued. The original
; letter remains the sender's to withdraw. The new policy takes the
; opposite reply and asks a different second question.
!(let* (((Launched $h) (start &task &strict))
        ($question (pull $h))
        ($wrong (offer $question True))
        ((Queued $item $selected) (queue $h $question False))
        ((Launched $replacement) (start &task &lenient))
        ($late (pull $h))
        ($ask (pull $replacement))
        ($stale (offer $ask False))
        ((Queued $a $yes) (queue $replacement $ask True))
        ($more (pull $replacement))
        ((Queued $b $ok) (queue $replacement $more True))
        ((Page ($event (Finished $value (Adopted ()) (Delivered $history))) complete) (pull $replacement)))
    (Revision $wrong (consult:describe $selected) $late (consult:state $item) $stale
       (consult:describe $more) $value (size-atom $history)
       (reread &lenient $history) (reread &strict $history)
       (consult:withdraw $item)))

; Change policy after one completed delivery but before the second.
; Revalidate the earlier observation and begin at site one. Only the
; last delivery is new. Neither reread requires the sender's letter.
!(bind! &second-task (intent:start two-readings 2))

!(let* (($old-entry (prepare "StrictLab" &two))
        ((Launched $h) (start &second-task $old-entry))
        ((Queued $item $selected) (queue $h (pull $h) False))
        ($second (pull $h))
        ($prefix (consult:events $second))
        ((Queued $pending $tick) (queue $h $second False))
        ($fresh (after "LenientLab" &two $prefix))
        ((Launched $new) (start &second-task $fresh))
        ($late (pull $h))
        ($ask (pull $new))
        ((Queued $last $yes) (queue $new $ask True))
        ((Page ($event (Finished $value (Adopted $past) (Delivered $tail))) complete) (pull $new))
        ($history (eqs:append $past $tail)))
   (AfterEdit (consult:describe $ask)
      (Prior $late (consult:state $pending))
      (Split (== $past $prefix) (size-atom $tail))
      $value (reread $fresh $history) (reread $old-entry $history)
      (start &second-task $fresh)))
