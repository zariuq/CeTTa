; Keep what the observer said; rebuild its list-membership evidence.
!(include "second_opinion.metta")
!(import! &self lists (cons nil))
!(import! &self nat)
!(import! &self policy (pass veto Vote))
!(import! &self session (spend))
!(import! &self trail)

(= (ask-with $xs)
   (let (Session $K $R $A $P $m $c $h) (local-session)
     (quote (Session $K $R $A $P $xs $c $h))))
(= (same-slot $event) (trail:by-position &schema $event))
(= (question-index $cursor)
   (let (Question (spend Nat $i) $options) (trail:pending $cursor)
     (Waiting (nat:read $i))))

; The first report was a veto at position one. An extra pass
; changes its literal membership proof even at the same position.
!(bind! &old (trail:history &later))
!(bind! &extra (ask-with (quote (fn k (cons Vote pass (cons Vote veto (cons Vote pass (nil Vote))))))))
!(let (Stopped $why $cut $more) (trail:replay &schema &extra &old) $why)
!(bind! &repaired (trail:repair &schema &extra &old same-slot))
!(question-index &repaired)
!(== (trail:history &repaired) &old)
!(let (Complete $path $qs $r) (trail:finish (trail:advance &repaired (At 2)))
    (let (SelectedPath $checked $claim) (trail:plan &extra $path) $r))

; Swapping the entries changes which answer a position supplies.
; A second repair explicitly moves the witness to the new slot.
!(bind! &swapped (ask-with (quote (fn k (cons Vote veto (cons Vote pass (nil Vote)))))))
!(let (Stopped $why $cut $more) (trail:repair &schema &swapped &old same-slot) $why)
!(bind! &moved (trail:repair &schema &swapped &old (fn event (At 0))))
!(question-index &moved)
!(let (Complete $path $qs $r) (trail:finish (trail:advance &moved (At 0))) $r)
