; Compare writing the short term, recording the solved parameters,
; and checking the full elaboration in the same theory.
!(include "../../examples/relay/implicit_arguments.metta")
!(include "hint_cost.metta")

(= (sample $label $term $goal)
   (if (== (car-atom (type:check $term Bool)) Rejected)
     (Sample $label (hint:size $term) (quote (type:check $term $goal)) (Checked $goal))
     (Unexpected $label)))

(= (variants $name $target $brief $question)
   (let* (($trial (copy_term $question))
          ($saved (run $trial))
          ((Elaborated $a $expanded) (type:elaborate $brief))
          ((Elaborated $b $again) (type:elaborate $saved)))
     (if (and (== $target $a) (and (== $a $b) (== $expanded $again)))
       (hint:report $name
         ((Sample "produce" (str:byte-length (hint:ask $question)) $question $saved)
          (sample "inferred" $brief $target)
          (sample "solved" $saved $target)
          (sample "expanded" $expanded $target)))
       (Mismatch $name))))

!(variants "identity" Clock (quote (Ref id tick))
   (quote (let (Typed $T) (type:infer (Ref id $A tick)) (quote (Ref id $A tick)))))
!(variants "nested" Clock (quote (Ref keep (Ref id tick) (Ref id zero)))
   (quote (let (Typed $T) (type:infer (Ref keep $A $B (Ref id tick) (Ref id zero)))
            (quote (Ref keep $A $B (Ref id $A tick) (Ref id $B zero))))))
!(variants "step" (quote (Sort 0)) (quote (Ref can (Ref turns) (Ref is-tock) tick))
   (quote (let (Typed $T) (type:infer (Ref can $S (Ref turns) (Ref is-tock) tick))
            (quote (Ref can $S (Ref turns) (Ref is-tock) tick)))))
