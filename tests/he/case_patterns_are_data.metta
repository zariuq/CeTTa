; HE reads the pattern of an arm of case as data: it meets the key as it is
; written, also where it, or a part of it, is headed by a function of the
; program. The function does not run, so an arm is tried once.
(= (z 1) one)
(= (z 2) two)
(= (many $x) $x)
(= (many $x) 1)
(= (none $x) (empty))
(= (w $x) (mine $x))
(= (note $x) (let $done (add-atom &self (noted $x)) $x))

; A function with two results, and one without any.
!(collapse (case x (((many $v) x) ($v $v))))
!(collapse (case x (((none $v) x) ($v $v))))

; Below another constructor.
!(collapse (case (q 1) (((q (many $v)) x) ((q $v) $v))))
!(collapse (case (q (+ 1 1)) (((q (none $v)) x) ((q $v) $v))))

; The key is a result of w, so it no longer has the head w.
(= (whole $k) (case $k (((w $a) (found $a)) ((mine $a) (result $a)))))
!(collapse (whole (w 1)))
!(collapse (case (w 1) (((w $a) (found $a)) ((mine $a) (result $a)))))

; A call that no equation answers stays as it is, and the pattern finds it.
!(collapse (case (z 7) (((z $a) (found $a)) ($other $other))))
!(collapse (case (q (z 7)) (((q (z $a)) (found $a)) ($other $other))))
!(collapse (case one (((z $a) (found $a)) ($other $other))))

; switch reads its arms in the same way.
!(collapse (switch (w 1) (((w $a) (found $a)) ((mine $a) (result $a)))))
!(collapse (switch (mine 1) (((w $a) (found $a)) ((mine $a) (result $a)))))

; Nothing in a pattern runs, whether its arm is taken or not.
!(collapse (case 5 (((note 5) found) (5 value))))
!(collapse (case (q 6) ((7 value) ((q (note 6)) found) ($other $other))))
!(collapse (match &self (noted $x) $x))

; A key without results takes the arm for Empty.
!(collapse (case (none 1) (((many $v) x) (Empty nothing))))
