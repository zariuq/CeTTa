; Transport the proofs found by rotation.metta, including the length lemma
; and the proof using it. The original book still has a proof even though
; the live program has changed. Only ask Lean about the original claim.
!(include "rotation.metta")
!(include "measure_receiver.metta")

(= (reading:series $sp $lemma $p)
   (union-atom (reading:lemmas $sp ())
     (quote ((Claim "lengthJoin" "Measure.lengthJoin" len-join $lemma)
             (Claim "lengthRotate" "Measure.lengthRotate" End $p)))))

!(bind! &article
   (let* (((Page ((Proved (Definition $T $p))) complete) &result)
          ($lemma &lemma)
          ($series (reading:series &self $lemma $p)))
      (reading:over &measure
        (reading:locals &self (quote (plus join-lists len rotate))) $series)))
; The Lean theorem made no assertion about the edited helper.
!(let* (($doc &article)
        ((Evidence $saved $current) (review &result)))
   (if (== (get-metatype $doc) Grounded)
      (Transfer (Saved $saved) (Current $current)
                (Received (reading:check $doc)))
      $doc))
