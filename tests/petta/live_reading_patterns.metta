; The live reading (P-DEF-4) of patterns and of lists.  The pattern of a let, of
; a let*'s binding, of a chain and of a case's arm is decided when it is reached,
; as every occurrence is, and so is a list whose head is written as data: it is
; an application when that head has become a call.  Each question stands in an
; equation and as a directive.
(= (put $name) (add-atom &self (= ($name $x) (pair $x))))
(= (put-op $name $op) (add-atom &self (= ($name $x) $op)))
!(bind! &other (new-space))

; A let.
(= (let1) (let $_ (put p1) (let (p1 3) (pair 3) yes)))
!(Let (collapse (let1)) (collapse (let $_ (put p2) (let (p2 3) (pair 3) yes))))
(= (let3) (let $_ (put p3) (let (p3 3) (pair 4) yes)))
!(LetOtherValue (collapse (let3)) (collapse (let $_ (put p4) (let (p4 3) (pair 4) yes))))
(= (let5) (let $_ (put p5) (let (box (p5 $x) $x) (box (pair 3) $y) $y)))
!(LetInside (collapse (let5)) (collapse (let $_ (put p6) (let (box (p6 $x) $x) (box (pair 3) $y) $y))))
; Data stays data: another name has the equation, or another space.
(= (let7) (let $_ (put p7) (let (q7 $x) (q7 3) $x)))
!(LetOtherName (collapse (let7)) (collapse (let $_ (put p8) (let (q8 $x) (q8 3) $x))))
(= (let9) (let $_ (add-atom &other (= (p9 $x) (pair $x))) (let (p9 3) (pair 3) yes)))
!(LetOtherSpace (collapse (let9)) (collapse (let $_ (add-atom &other (= (p10 $x) (pair $x))) (let (p10 3) (pair 3) yes))))

; A let* is lets, one in the other.
(= (lets1) (let* (($_ (put s1)) ((s1 3) (pair 3))) yes))
!(Lets (collapse (lets1)) (collapse (let* (($_ (put s2)) ((s2 3) (pair 3))) yes)))
(= (lets3) (let* (($a 3) ($_ (put s3)) ($b 4) ((s3 $x) (pair $a))) ($x $b)))
!(LetsLater (collapse (lets3)) (collapse (let* (($a 3) ($_ (put s4)) ($b 4) ((s4 $x) (pair $a))) ($x $b))))
(= (lets5) (let* (((s5 $x) (s5 3)) ($_ (put s5)) ((s5 $y) (pair 4))) ($x $y)))
!(LetsBefore (collapse (lets5)) (collapse (let* (((s6 $x) (s6 3)) ($_ (put s6)) ((s6 $y) (pair 4))) ($x $y))))
(= (lets7) (let $_ (put s7) (let* (((s7 $x) (pair 3))) $x)))
!(LetsOfOne (collapse (lets7)) (collapse (let $_ (put s8) (let* (((s8 $x) (pair 3))) $x))))
(= (lets9) (let* (($_ (put s9)) ((r9 $x) (r9 3))) $x))
!(LetsOtherName (collapse (lets9)) (collapse (let* (($_ (put s10)) ((r10 $x) (r10 3))) $x)))

; A chain.
(= (chain1) (chain (put c1) $_ (chain (pair 3) (c1 $x) $x)))
!(Chain (collapse (chain1)) (collapse (chain (put c2) $_ (chain (pair 3) (c2 $x) $x))))

; A case's arms, also where the key's own call makes the change.
(= (case1 $k) (let $_ (put a1) (case $k (((none $x) none) ((a1 $x) (called $x)) ($_ other)))))
!(Case (collapse (case1 (pair 3))) (collapse (let $_ (put a2) (case (pair 3) (((none $x) none) ((a2 $x) (called $x)) ($_ other))))))
!(CaseOther (collapse (case1 (box 3))))
(= (case3) (case (let $_ (put a3) (pair 3)) (((a3 $x) (called $x)) ($_ other))))
!(CaseByKey (collapse (case3)) (collapse (case (let $_ (put a4) (pair 3)) (((a4 $x) (called $x)) ($_ other)))))
(= (case5) (let $_ (put a5) (case (box (pair 3)) (((box (a5 $x)) (called $x)) ($_ other)))))
!(CaseInside (collapse (case5)) (collapse (let $_ (put a6) (case (box (pair 3)) (((box (a6 $x)) (called $x)) ($_ other))))))
(= (case7) (let $_ (put a7) (case (b7 3) (((b7 $x) (data $x)) ($_ other)))))
!(CaseOtherName (collapse (case7)) (collapse (let $_ (put a8) (case (b8 3) (((b8 $x) (data $x)) ($_ other))))))
; An answer asked for after the change reads its arms after it.
(= (reader $n) (case (pair $n) (((late $x) (called $x)) ((pair $x) (data $x)))))
!(CaseAfterAnswer (collapse (let $r (reader (superpose (1 2))) (let $_ (put late) $r))))

; The arms of a switch and the pattern of a match are no occurrences: data.
(= (switch1) (let $_ (put w1) (switch (pair 3) (((w1 $x) (called $x)) ($_ other)))))
!(Switch (collapse (switch1)) (collapse (let $_ (put w2) (switch (pair 3) (((w2 $x) (called $x)) ($_ other))))))
(pair 3)
(= (match1) (let $_ (put m1) (match &self (m1 $x) (found $x))))
!(Match (collapse (match1)) (collapse (let $_ (put m2) (match &self (m2 $x) (found $x)))))

; A list with a head that is written as data.
(= (list1) (let $_ (put-op o1 +) ((o1 b) 1 2)))
!(List (collapse (list1)) (collapse (let $_ (put-op o2 +) ((o2 b) 1 2))))
(= (list3) (let $_ (put-op o3 +) (box ((o3 b) 1 2))))
!(ListInData (collapse (list3)) (collapse (let $_ (put-op o4 +) (box ((o4 b) 1 2)))))
(= (list5) (let (box $p 3) (box (put-op o5 +) ((o5 b) 1 2)) yes))
!(ListAsValue (collapse (list5)) (collapse (let (box $p 3) (box (put-op o6 +) ((o6 b) 1 2)) yes)))
(= (minus $x) -)
(= (list7) (let $_ (put-op o7 minus) (((o7 b) c) 1 2)))
!(ListOfList (collapse (list7)) (collapse (let $_ (put-op o8 minus) (((o8 b) c) 1 2))))
(= (list9) (let $_ (put-op o9 +) ((n9 b) 1 2)))
!(ListOtherName (collapse (list9)) (collapse (let $_ (put-op o10 +) ((n10 b) 1 2))))
(= (list11) (let $_ (put-op o11 +) (let ((o11 b) $x) ((o11 b) 2) $x)))
!(ListPattern (collapse (list11)) (collapse (let $_ (put-op o12 +) (let ((o12 b) $x) ((o12 b) 2) $x))))
