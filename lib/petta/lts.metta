; Questions about any one-step behaviour; see lib/lts.metta.
; The state is handed to the step function as it is.  An answer is a truth
; value or the Error of the step function.
(: lts:transitions (-> Atom Atom %Undefined%))
(= (lts:transitions $step $state) ($step $state))

(: lts:trace-2 (-> Atom Atom %Undefined%))
(= (lts:trace-2 $step $state)
   (let $mid ($step $state)
     (let $end ($step $mid) ($mid $end))))

(: lts:is-normal-form (-> Atom Atom %Undefined%))
(= (lts:is-normal-form $step $state)
   (case (collapse ($step $state))
     ((((Error $call $why)) (Error $call $why))
      (() True)
      ($_ False))))

(: lts:is-can-step (-> Atom Atom %Undefined%))
(= (lts:is-can-step $step $state)
   (case (lts:is-normal-form $step $state)
     (((Error $call $why) (Error $call $why))
      (True False)
      (False True))))

(: lts:box (-> Atom Atom Atom %Undefined%))
(= (lts:box $step $phi $state)
   (case (collapse ($step $state))
     ((((Error $call $why)) (Error $call $why))
      ($frontier (foldl-atom $frontier True $acc $q (if $acc ($phi $q) False))))))

(: lts:diamond (-> Atom Atom Atom %Undefined%))
(= (lts:diamond $step $phi $state)
   (case (collapse ($step $state))
     ((((Error $call $why)) (Error $call $why))
      ($frontier (foldl-atom $frontier False $acc $q (if $acc True ($phi $q)))))))
