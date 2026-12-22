!(import! &self "../connection.metta")

; A ground clausal producer. Keep matrix positions as source identities.
; Project non-clausal actions to the simpler clausal trace. Removing an
; address can lose a choice between duplicate literals, so this is a
; proposal only. Relay checks the projected trace against its own branch.
(= (bridge:literal (Pos $atom)) (pos $atom))
(= (bridge:literal (Neg $atom)) (neg $atom))
(= (bridge:formula $row)
   (if (== $row ()) (Bottom)
     (let ($x $tail) (decons-atom $row)
        (if (== $tail ()) (bridge:literal $x)
            (Or (bridge:literal $x) (bridge:formula $tail))))))
(= (bridge:load $s $rows $n)
   (if (== $rows ()) true
      (let* ((($row $rest) (decons-atom $rows))
             ($f (bridge:formula $row))
             ($_put (add-atom $s (row $n $f))))
         (bridge:load $s $rest (+ $n 1)))))
(= (bridge:steps $xs)
   (if (== $xs ()) ()
      (let* ((($first $rest) (decons-atom $xs))
             ($tail (bridge:steps $rest)))
         (case $first
            ((Split $tail)
             ((Extend $i $route) (cons-atom (Extend $i) $tail))
             ((Reduce $i) (cons-atom (Reduce $i) $tail))
             ($other (cons-atom $other $tail)))))))
(= (bridge:seek (Seek $who $key $task $matrix $start $fuel))
   (let* (($s (new-space))
          (true (matrix:ground $matrix))
          (true (bridge:load $s $matrix 0)))
     (case (cx:solve $s ($start) $fuel)
        (((Refuted (Evidence (Connection $i $steps) $values))
          (Draft $task $who ((Fill $key (Connection $i (bridge:steps $steps))))))
         ($other (Unfilled $key $other))))))

; Every worker allocates its own row space and search index. The caller
; chooses the number of threads. Results carry their own contribution ids.
(= (bridge:prepare $jobs)
   (if (== $jobs ()) ()
     (let ($job $rest) (decons-atom $jobs)
       (cons-atom (quote (bridge:seek $job)) (bridge:prepare $rest)))))
(= (bridge:parallel $jobs)
   (let $calls (bridge:prepare $jobs) (collapse (hyperpose $calls))))
