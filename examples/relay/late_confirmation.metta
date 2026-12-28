; Request the successor of a reading together with evidence.
; Each invitation owns its own mailbox; two equal questions do
; not make a late confirmation transferable.
!(import! &self intent)
!(import! &self adaptive)
!(import! &self consult)
!(import! &self effects (Program AskFor Return))
!(import-as! &self mathematics math)
(: Reply (Definition (Pi i Nat (Sort 0))
   (fn i (Sigma n Nat (Id Nat n (succ i))))))
(: ask (Definition (Program Nat (Ref Reply) Nat)
   (AskFor Nat (Ref Reply) Nat (succ zero)
     (fn reply (Return Nat (Ref Reply) Nat (Fst reply))))))
!(bind! &m (math:freeze))
!(bind! &receiver (fn turn (adaptive:start &m (quote (Ref ask)))))
!(bind! &good (quote (Pair (succ (succ zero)) (Refl (succ (succ zero))))))
!(bind! &wrong (quote (Pair (succ zero) (Refl (succ zero)))))
!(bind! &permit (let $answer &good (quote (Has $answer (Ref Reply (succ zero))))))
!(bind! &task (intent:start sampling 2))

; The sender still owns its unconsumed offer after a selection.
(= (ask-station $job)
   (let* (($ask (consult:pull $job (Dispatches 5000)))
          ($bad (consult:offer $ask station &wrong &permit))
          ($offer (consult:offer $ask station &good &permit))
          (1 (consult:submit $job $ask (consult:letter $offer)))
          ($selected (consult:pull $job (Dispatches 5000)))
          (1 (consult:decide $job $selected Continue)))
     (Queued $bad $offer $selected)))

; Replace the consultation after confirmation has been queued but
; before the receiver has committed the delivery.
!(let* (((Launched $old) (intent:commission &task poll &receiver))
        ((Queued $bad $offer $page) (ask-station $old))
        ((Launched $new) (intent:commission &task poll &receiver))
        ($late (consult:pull $old (Dispatches 5000)))
        ((Queued $other $fresh $new-page) (ask-station $new))
        ((Page ($event (Finished $value $record)) complete) (consult:pull $new (Dispatches 5000))))
   (Reading $bad (consult:describe $page)
     (Earlier $late (consult:state $offer))
     (Later $value (consult:state $fresh))
     (Next (intent:commission &task poll &receiver))))
