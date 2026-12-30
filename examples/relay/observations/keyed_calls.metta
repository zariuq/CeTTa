; One file for Relay, PeTTa extended and HE extended.
; Only the first field matters to score. Its successor is the answer.
!(import! &self (library receiver))

!(let* (($source (Source (Record (: score
              (Definition (Pi (Sigma Nat Nat) Nat) (fn p (succ (Fst p))))))))
        ($view (View (Sigma Nat Nat) Nat (fn p (Fst p)) Nat (Ref score)))
        ($xs ((Pair 1 4) (Pair 1 9) (Pair 2 4)))
        ($law (receiver:ask mathematics $source
                (Respects $view
                   (fn x (fn y (fn same
                     (J Nat (Fst x)
                       (fn k (fn h (Id Nat (succ (Fst x)) (succ k))))
                       (Refl (succ (Fst x))) (Fst y) same))))
                   (Levels 0 0 0))))
        ($answers (receiver:ask mathematics $source (Batch $view $law $xs)))
        ($checked (receiver:ask mathematics $source (Replay $view $law $xs $answers))))
   (let (Batch $mode (($how $x $v $p) ($how2 $y $w $q) ($how3 $z $u $r))) $answers
     (Seen $mode ($how $v) ($how2 $w) ($how3 $u) $checked)))
