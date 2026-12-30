!(include "learned_map.metta")
!(import! &self article)
!(import! &self checker)
!(import! &self guest)
!(import! &self theory)

(= (samples $world)
   (let ((Samples $xs)) (filter-atom (world:facts $world) $row (== (car-atom $row) Samples))
     $xs))

(= (replace-samples $world $next)
   (let* (($old (samples $world))
          ($rule (quote (Rule (take (Samples $old)) (Samples $next))))
          ($edit (world:grant $world $rule)))
     (commit $edit (propose $edit))))

; Extract both functions from the learned map. Run the vector program
; on the held-out input and check the scalar application against its
; actual result. Keep the written equation in the checks judgment.
(= (prediction-proof $term $input)
   (let* (((Map (Then $f $g)) (describe $term))
          (($out) (run-candidate $term (cons-atom $input ())))
          ($n (nat:term $input))
          ($v (nat:term $out))
          ($source (quote (App (Ref $g) (App (Ref $f) $n))))
          ((has $app Nat) (article:question &self $source 5))
          ($law (quote (Id Nat $app $v)))
          ($witness (quote (Refl $app)))
          ((Checked $_) (type:check $witness $law))
          ((Certified ExplicitPathsProofs (checks $proof $witness $law))
              (article:certify ExplicitPaths (quote (checks $witness $law)) 600000)))
     (Claim $out $proof $witness $law)))

!(bind! &receiver (checker:open ExplicitPathsProofs))

(= (proof-reader $claim)
   (let (Ready $submit) &receiver
     ($submit (quote (Search (For $claim 250000) Probes)))))

(= (offer $world $action $model (checks $proof $witness $law) $job)
   (let* (($permit (world:grant $world (Requires (Has $witness $law) $action)))
          ($ticket (propose $permit)))
     (Proposal $model (checks $proof $witness $law) $job $permit $ticket)))

(= (summary (Proposal (Model $name $out) $claim $job $g $ticket))
   (From $name (Predict $out) (Proposed (preview $ticket))))

(= (watch-claim (Proposal $model $claim $job $g $ticket))
   (work:watch $job $g $ticket))

; Only a conclusive answer from the receiver goes to publication.
(= (publish (Proposal $model $claim $job $g $ticket))
   (case (guest:visit $job 2000000)
     (((Report ((accepted)) (Unproved $n) (Withheld 0) (Waiting 0))
         (commit $g $ticket))
      ($other $other))))

!(bind! &seed (answers (quote (live-obs &obs))))
!(bind! &test (probe-input &chosen-probe))
