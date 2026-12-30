; Run with --relay-text source langdef/relay/Dependent.module.
!(import! &self guest)
!(import! &self article)
!(import! &self syntax)
!(import! &self theory)

; Only the proof travels. The receiver reconstructs both the term and its type.
(= (send $program)
   (let* (((Elaborated $a $t) (type:elaborate $program))
          ((Certified DependentProofs (has $proof $term $type))
           (article:certify Dependent (quote (has $t $a)) 60000)))
     $proof))

!(bind! &proof (send (quote (fn x Nat (fn y Nat (Refl x))))))
!(bind! &ports (syntax:goals DependentProofs))
!(bind! &checker (guest:compile-proofs (document:text &source) "Core"))

(= (ask (Compiled $n $frames $image) (Ready $prepare) $request $budget)
   (case (guest:replies $image ($prepare $request) $budget)
     (((Report $rows (Unproved $nmiss) (Withheld 0) (Waiting 0)) $rows)
      ($other $other))))

(= (inquiry $proof) (quote (Infer (has $proof) 60000)))

(= (check $proof (Has $t $a))
   (let $reply (ask &checker &ports (quote (For (has $proof $t $a) 60000)) 250000)
     (Program (car-atom (type:check $t $a)) (Proof $reply))))

; Contrast an exhausted total allowance with a paused state expansion.
!(ask &checker &ports (inquiry &proof) 1)
!(bind! &stream
   (let* (((Compiled $_n $_frames $image) &checker)
          ((Ready $prepare) &ports))
     (guest:frontier $image ($prepare (inquiry &proof)) 250000)))
!(guest:visit &stream 1)
!(work:view &stream)
!(bind! &statement
   (let (Report ((answer $t $a)) (Unproved $n) (Withheld 0) (Waiting 0))
        (guest:visit &stream 250000)
     (Has (theory:read-result $t) (theory:read-result $a))))
!(work:view &stream)
!(work:cancel &stream)
!(let $statement &statement $statement)
!(check &proof &statement)

; Both functions are well typed. The second refers to the other binder.
!(let (Elaborated $a $t) (type:elaborate (fn x Nat (fn y Nat (Refl y))))
   (check &proof (Has $t $a)))
