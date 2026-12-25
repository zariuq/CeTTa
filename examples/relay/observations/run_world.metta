!(import! &self clauses (eq))

; What to see in a finite log: did it leave a request open, or shut the
; last one, or neither? did it contain a request? an answer?
; What to see in an endless run: are there endlessly many requests?
; answers? is every request answered, starting with none open? with one?
(= (watch idle) (Log Same False False))
(= (watch req) (Log Open True False))
(= (watch ans) (Log Shut False True))
(= (watch (then $u $v))
   (case ($u $v)
     ((((Log $l $r $a) (Log $m $s $b))
        (Log (if (== $m Same) $l $m) (or $r $s) (or $a $b)))
      (((Log $l $r $a) (Endless $busy $live $fresh $owing))
        (Endless $busy $live (if (== $l Open) $owing $fresh) (if (== $l Shut) $fresh $owing)))
      ($other Skip))))
(= (watch (forever $u))
   (case $u
     (((Log $l $r $a) (Endless $r $a (or $a (not $r)) $a))
      ($other Skip))))

(= (Unending $v) (case $v (((Endless $r $a $f $o) True) ($log False))))
(= (Busy $v) (case $v (((Endless $r $a $f $o) $r) ($log False))))
(= (Answering $v) (case $v (((Endless $r $a $f $o) $a) ($log False))))
(= (Served $v) (case $v (((Endless $r $a $f $o) $f) ((Log $l $r $a) (not (== $l Open))))))

(= (runs)
   (World (quote (Signature ((forever 1) (then 2) (req 0) (ans 0) (idle 0))
                            ((Unending 1) (Busy 1) (Answering 1) (Served 1))))
     watch (quote (
     ((Pos (eq (then (then $x $y) $z) (then $x (then $y $z)))))
     ((Pos (eq (then $x (forever $x)) (forever $x))))
     ((Pos (eq (forever (then $x $y)) (then $x (forever (then $y $x))))))
     ((Pos (eq (forever (then $x $x)) (forever $x))))
     ((Pos (eq (forever (then $x (then $x $x))) (forever $x))))))))
