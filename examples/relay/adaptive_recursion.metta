; A setup price of six logical calls. Two small requests meet the
; threshold. The third prepares the method. At zero, use the cheaper
; source again without throwing away the prepared method.
!(import! &self relay (reverse))
!(import! &self demand)
!(import-as! &self equations eqs)
!(bind! &doc (quote (Source
    (Record (: rec.double (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.double zero $i) (succ $i)))
    (Record (= (rec.double (succ $k) $b) (rec.double $k (rec.double $k $b)))))))
!(bind! &m (eqs:install &doc))
!(bind! &session (demand:start &m 3 6))
!(let (Run $_ $events $total)
  (foldl-atom (quote (2 2 2 0 5)) (Run &session () 0) $run $n
   (let* (((Run $current $history $spent) $run)
          ((Served $y $route $cost $next) (demand:ask $current $n)))
      (Run $next (cons-atom (Visit $n $y $route $cost) $history) (+ $spent $cost))))
  (Batch (reverse $events) $total))
