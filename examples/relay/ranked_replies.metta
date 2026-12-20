; The same value twice: keep its ordinal among equal replies.
!(import! &self relay_reply_rank)
!(import! &self relay_nat)

(= (recording $xs)
   (quote (Session Nat (fn i Nat) Nat (fn v (Id Nat v v)) (fn k $xs)
       (AskFor (Access Nat) (fn i Nat) Nat (look Nat zero)
          (fn v (Return (Access Nat) (fn i Nat) Nat v)))
       (fn v (Refl v)))))

!(bind! &m (math:freeze))
!(bind! &xs (quote (cons Nat zero (cons Nat zero (nil Nat)))))
!(bind! &ys (quote (cons Nat zero (cons Nat (succ zero) (cons Nat zero (nil Nat))))))
!(bind! &old (recording &xs))
!(bind! &new (recording &ys))
!(bind! &short (recording (quote (cons Nat zero (nil Nat)))))
!(bind! &saved (trail:history (trail:advance (trail:start &m &old) (At 1))))
!(bind! &event (let (History ($action)) &saved $action))
!(bind! &comparison (rank:transfer &m &new (quote (Ref compare-nat)) &event))
!(let (Mapped $choice $law) &comparison (rank:check &m $law))

; Both zeros occur. A proof for the first one does not keep the rank.
!(let* (((Used $q $v $path) &event)
        ($false (rank:claim Nat (quote (Ref compare-nat)) $v &xs $path &ys
                  (hop:path Nat zero &ys 0) zero)))
   (let (Answers (($verdict $why $where))) (rank:check &m $false) $verdict))

(= (rebuild-slot $event) (trail:by-position &m $event))
(= (rebuild-rank $event) (rank:move &m &new (quote (Ref compare-nat)) $event))
!(let (Stopped $why $cut $rest) (trail:repair &m &new &saved rebuild-slot) $why)
!(bind! &moved (trail:repair &m &new &saved rebuild-rank))
!(let (History ($action)) (trail:history &moved) (trail:by-position &m $action))
!(let (Complete $p $es $a) (trail:finish &moved)
   (let (SelectedPath $out $reason) (trail:plan &new $p) $a))
!(rank:transfer &m &short (quote (Ref compare-nat)) &event)
