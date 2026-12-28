; A saved value and a new lookup need not follow the same revision.
(= (wrap $v) (fn i (Pair $v i)))
!(bind! &saved (wrap y))
!(App &saved b)
!(remove-atom &self (quote (= (wrap $new) (fn j (Pair $new j)))))
!(App &saved b)
!(wrap y)
!(add-atom &self (quote (= (wrap $new) (fn j (Pair j $new)))))
!(App &saved b)
!(App (wrap y) b)

; Small experiments on ground inputs. Each outcome is a whole final
; multiset, not one proof. A shared read does not mint a second call.
(= (experiment $facts)
   (transform:outcomes
     (foldl-atom $facts
       (quote ((step one) (native-binder lam)
         ; Save a partial application. The original source must still
         ; match the independently supplied withdrawal under its binders.
         (transform save
           (read (Source (x. (y. (@apply $f x y)))))
           (take (Capture $v $key))
           (make (Saved (z. (@apply $f $v z))) (Withdraw $key $v)))
         (transform edit
           (take (Withdraw $s $v) (Source $s))
           (make (Apply $v b) (Source (x. (y. (Pair y x))))))
         (transform resume
           (take (Apply $v $u) (Saved (i. (@apply $g i))))
           (make (Old (@apply $g $u)) (Lookup $v $u)))
         (transform lookup
           (read (Source (x. (y. (@apply $f x y)))))
           (take (Lookup $v $u))
           (make (New (@apply $f $v $u))))

         ; Only a missed first arm opens the later pattern. A known
         ; excess input rejects the direct call before its operand runs.
         (transform first (take (Case $x $x $later)) (make (Answer ok)))
         (transform next (take (Case $x $p (i. (@apply $k i))))
           (check (/= $x $p)) (make (@apply $k $x)))
         (transform excess (take (Direct $n $arity $arg $body))
           (check (< $arity $n)) (make (ArityError)))
         (transform exact (take (Direct $n $n $arg (i. (@apply $k i))))
           (make (@apply $k $arg)))

         ; One action per call occurrence with at least one witness.
         (transform enter (read (Accept $name $proof))
           (take (Call $name $arg (i. (@apply $k i))))
           (make (@apply $k $arg)))
         (transform write (take (Emit $v)) (make (Wrote $v) (Answer $v)))
         (transform same (take (Compare $x $x)) (make (Answer true)))
         (transform different (take (Compare $x $y))
           (check (/= $x $y)) (make (Answer false)))

         ; The continuation receives both bindings of the join.
         (transform path (take (Find $a (x. (y. (@apply $k x y)))))
           (read (Edge $a $b) (Edge $b $c))
           (make (@apply $k $b $c)))))
       $rules $fact (cons-atom $fact $rules))
     ""))

!(experiment (quote ((Source (u. (v. (Pair u v))))
                     (Capture y (a. (b. (Pair a b)))))))
!(experiment (quote ((Case red red (c. (Emit c))))))
!(experiment (quote ((Case red blue (c. (Emit c))))))
!(experiment (quote ((Direct 2 1 extra (v. (Emit v))))))
!(experiment (quote ((Accept f general) (Accept f specific)
                     (Call f two (x. (Emit x))) (Call f two (x. (Emit x))))))
!(experiment (quote ((Compare a a) (Compare b a) (Compare b a))))
!(experiment (quote ((Edge a b) (Edge a c) (Edge b d) (Edge c e)
                     (Find a (u. (v. (Path u v)))))))
