; Two compatible changes of scale. Keep exactly the same family
; declaration and word, and ask about both the root and its child.
!(import! &self relay_family)
!(import! &self relay_numerals)

(= (scale $offset)
    (case $offset
      ((one (quote (fn n (succ n))))
       (two (quote (fn n (succ (succ n))))))))

(= (route-module $sender $receiver)
   (let* (($f (scale $sender)) ($g (scale $receiver)))
     (module:install (quote (Source
       (Record (: provide (Definition (Pi n Nat Nat) $f)))
       (Record (: expectIndex (Definition (Pi n Nat Nat) $g)))
       (Record (: Route (Inductive 0 (Pi i Nat (Sort 0))
         (Constructors
           (entry (Pi n Nat (Route (Ref provide n))))
           (finish (Pi n Nat (Pi child (Route (Ref expectIndex n)) (Route n)))))))))))))

(= (route-read $m $t $T)
   (case (family:compare $m (quote (provide expectIndex Route)) $t $T 10000)
     (((FamilyRead $labels (Readings $q (Evidence $id $goal $proof $sub)
          (Judged $sig $req (Checked $type)))) Checked)
      ((FamilyRead $labels (Readings $q (NotDerived Dependent)
          (Judged $sig $req (Rejected $reason $bad)))) NotChecked)
      ($other $other))))

(= (transfer $s $r $i)
   (let* (($m (route-module $s $r)) ($n (nat:term $i))
          ($end (route-read $m (quote (finish $n (entry $n))) (quote (Route $n))))
          ($before (route-read $m (quote (entry $n)) (quote (Route (succ $n))))))
     (Scale $s $r (Root $end) (OldChild $before))))

!(transfer one one 3)
!(transfer one two 3)
!(transfer two one 3)
!(transfer two two 3)
