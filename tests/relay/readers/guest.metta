; Test one set of nested scopes under two rules for the same operation.
; Echo returns the supplied value. Bump returns its successor.
!(import! &self reader)
!(reader:single (ParserAcceptedV1 (yes) 0))
!(reader:single (ParserRejectedV1 2 3 wanted))
!(reader:single (ParserIncompleteV1 2 3 work))
!(reader:single (ParserAcceptedV1 (a b) 4))


!(import! &self guest)
!(bind! &read (guest:book (document:text &source)))
(= (ask $page $mode $target)
  (let* (((Book $pick) &read)
         ((Prepared $select) ($pick (quote (Prepare $page))))
         ((Guest $key $voc $sender) ($select $mode))
         ((Inferred $id $answer $proof) ($sender (quote (Query Infer (exec $target) 60000))))
         ($reply ($sender (quote (Query (Replay $proof) $answer 60000))))
         ($other ($sender (quote (Query (Replay $proof) (exec (Done Zero) Zero) 60000))))
         ($cut ($sender (quote (Query (Replay $proof) $answer 1)))))
   (Result $page $mode (index-atom $answer 2) (== $id $key) (== $reply (Checked $key)) $other $cut)))
!(bind! &target (quote (Fetch Zero (fn x (Done x)))))
!(ask "EchoService" Open &target)
!(ask "EchoService" (quote (Scoped ())) &target)
!(ask "BumpService" Open &target)
!(ask "BumpService" (quote (Scoped ())) &target)
!(let* (((Book $pick) &read)
        ((Guest $a $va $f) ($pick (quote (Open "EchoService"))))
        ((Guest $b $vb $g) ($pick (quote (Open "BumpService"))))
        ((Inferred $id $answer $proof) ($f (quote (Query Infer (exec (Fetch Zero (fn x (Done x)))) 60000)))))
   (Different (== $a $b) ($g (quote (Query (Replay $proof) $answer 60000)))
      ($g (quote (Query (Replay $proof) (exec (Fetch Zero (fn z (Done z))) (succ zero)) 60000)))))

; Renaming a binder preserves the witness. Referring to the other binder
; changes its meaning, though the new question has a separate derivation.
!(let* (((Book $pick) &read)
        ((Guest $id $grammar $f) ($pick (quote (Open "EchoService"))))
        ($nested (quote (Let Zero (fn x (Let (Succ Zero) (fn y (Done x)))))))
        ((Inferred $_a $t $proof) ($f (quote (Query Infer (exec $nested) 60000))))
        ($renamed (quote (Let Zero (fn z (Let (Succ Zero) (fn w (Done z)))))))
        ($swapped (quote (Let Zero (fn z (Let (Succ Zero) (fn w (Done w))))))))
   (Capture (index-atom $t 2)
      (== ($f (quote (Query (Replay $proof) (exec $renamed zero) 60000))) (Checked $id))
      ($f (quote (Query (Replay $proof) (exec $swapped zero) 60000)))
      (car-atom ($f (quote (Query Infer (exec $swapped) 60000))))
      (car-atom ($f (quote (Query Infer (exec $nested) 1))))))
!(let (Book $ask) &read
   (car-atom ($ask (quote (Scoped "EchoService" (("Fetch" 2)))))))
!(let (Book $ask) &read
   (car-atom ($ask (quote (Scoped "EchoService" (("Fetch" 1) ("Fetch" 1)))))))

; A closed catalog rejects duplicate keys and grants no ambient file access.
!(guest:compile (Bundle "" (("base" "a") ("base" "b"))) "")
!(guest:compile "import \"tests/module_values/BindingValues.module\" as V Module Room { Theory X() { V.Syntax() } }" "X")
