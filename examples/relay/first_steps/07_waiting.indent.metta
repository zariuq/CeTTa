# Two jobs wait for a reading; one is stopped before the reading arrives.
let* $w1 = work:live(Alert($reading * 2)),
     $w2 = work:live(Log($reading + 10)),
     $p1 = take($w1, 1),
     $p2 = take($w2, 1),
     $stopped = work:cancel($w2),
     $sent1 = work:input($w1, $reading, 21),
     $sent2 = work:input($w2, $reading, 21),
     $r1 = take($w1, 1),
     $r2 = take($w2, 1) in
    Waiting($p1, $p2, $stopped, $r1, $r2)
