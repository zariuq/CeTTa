; Find the general theorem from an ordinary equation. Pause once
; in proof discovery and once in each phase of the receiving checker.
!(import! &self develop (auto))
!(import! &self article)
!(import! &self checker)
!(import! &self system)

(: twice (-> Nat Nat))
(= (twice $n) (+ $n $n))

!(bind! &goal (quote (Pi n Nat (Id Nat (twice n) (+ n n)))))
!(bind! &search (let $t &goal (auto $t ())))
!(take &search 1 1)
!(bind! &found (take &search 3 20000))
!(work:cancel &search)

; The receiver gets only the evidence. The sender retains both
; the expanded statement and its proof term for comparison.
!(bind! &sent
    (let (Page ((Proved (Definition $t $p))) complete) &found
       (article:certify ExplicitPaths (quote (checks $p $t)) 600000)))
!(bind! &receiver (checker:open ExplicitPathsProofs))
!(bind! &mode (if (== (system:args) (quote (probes))) Probes Outcomes))

(= (review $question)
   (let* (((Ready $ask) &receiver) ($mode &mode))
      ($ask (quote (Review $question $mode)))))
(= (pause (Reviewing $phase $step)) (Paused $phase ($step (Visit 1))))
(= (finish (Reviewing $phase $step)) ($step (Visit 20000000)))
(= (current)
   (let* (((Certified $name (checks $e $p $t)) &sent)
          ($live &goal))
     (Live (twice 0) (twice 21) (car-atom (type:check $p $live)))))

!(bind! &read
   (let (Certified $name (checks $e $p $t)) &sent
     (review (quote (Infer (checks $e) 1000000)))))
!(pause &read)
!(bind! &replay (finish &read))
!(pause &replay)
!(current)

; Zero still produces zero after this edit.
!(remove-atom &self (quote (= (twice $n) (+ $n $n))))
!(add-atom &self (quote (= (twice $n) $n)))
!(current)

!(let* (((Inferred $name (checks $proof $term $claim)) (finish &replay))
        ((Certified $name (checks $old $p $t)) &sent)
        ($source &goal)
        ((Elaborated $sort $new) (type:elaborate $source))
        ($changed (review (quote (For (checks $proof $term $new) 1000000)))))
    (Result (Original (== $proof $old) (== $term $p) (== $claim $t)
                      (car-atom (type:check $term $claim)))
            (Revised (== $claim $new) (finish $changed))))
