; Function bodies may build ordinary data, including object-language binders.
; The data constructor, its domain, and the callable in its body stay distinct.
(= (wrap $domain $body)
   (Lam $domain (|-> ($x) (Lam $domain (|-> ($y) ($body $x $y))))))
(= (apply-data (Lam $_dom $b) $z) ($b $z))
!(apply-data (apply-data (wrap N (|-> ($p $q) (Pair $p $q))) 4) 7)
!(apply-data (apply-data (wrap 0 (|-> ($p $_q) $p)) 4) 7)
!(apply-data (apply-data (wrap (Sort 1) (|-> ($_p $q) $q)) 4) 7)

; A template with a slot in the domain returns a piece of syntax as a value.
; No implicit invocation, including under another constructor or a pattern.
(= (data $d) (|-> ($b) (Lam $d $b)))
!((data nat) unit)
!(let $make (data A) (collapse (let (Lam B $b) ($make C) $b)))
!(let $make (data (Ty Bool)) (case ($make 2) (((Lam (Ty $d) $n) (term $d $n)))))

; Equal-looking binder parameters shadow, outer values do not.
(= (shadow $x)
   (|-> ($a) (Lam $x (|-> ($x) (Lam $x (|-> ($z) (triple $a $x $z)))))))
!(apply-data (apply-data ((shadow outer) first) second) third)
!(let (Lam $d $f) ((shadow type0) first)
   (let (Lam $e $g) ($f type1) (types $d $e ($g last))))

; Returning several closures through collapse must retain each environment.
(= (selection $n)
   (apply-data (wrap N (|-> ($a $b) (Pair $a $b))) $n))
!(let $choices (collapse (selection (superpose (red blue red))))
   (map-atom $choices $h (apply-data $h end)))
!(let* (($h (selection 8)) ($t (selection 9)) ($pair (Pair $h $t)))
   (let (Pair $p $q) $pair (answers (apply-data $q 7) (apply-data $p 6))))

; Multiple references to the same open variable are still one variable.
!(let* (($h (selection $x)) ((Pair 6 8) (apply-data $h 8))) (Pair $x (apply-data $h 3)))
!(collapse (let* (($h (selection $x)) ((Pair 6 8) (apply-data $h 8))
                   ((Pair 5 3) (apply-data $h 3))) $x))

; The closure survives leaving the current machine, a space and a state.
!(bind! &test-table (new-space))
!(bind! &test-state (new-state empty))
!(let* (($h (selection 4))
        ($_a (add-atom &test-table (entry $h))) ($_b (change-state! &test-state $h))
        ($s (match &test-table (entry $k) $k)) ($v (get-state &test-state)))
   (answers (apply-data $s 1) (apply-data $v 2)))

; Delayed effects fire exactly once when the body is opened.
(= (delayed $r)
   (Lam effect (|-> ($x) (Lam $x (|-> ($y)
       (let $_one (change-state! $r (+ 1 (get-state $r)))
         (Packet $x $y (get-state $r))))))))
!(bind! &count-invocations (new-state 0))
!(let* (($v (apply-data (delayed &count-invocations) 4))
        ($before (get-state &count-invocations)) ($r1 (apply-data $v 5)) ($r2 (apply-data $v 7)))
   (steps $before $r1 $r2 (get-state &count-invocations)))

; The same shape through a variable head, a tuple, a nullary lambda and a
; case arm. The constructor need not be known when the template is prepared.
(= (make-data $f $d) (|-> ($item) ($f $d $item)))
(= (pick-data $d)
   (|-> ($x)
     (case $x (((item $v) (Lam $d $v)) ($_other (Lam $d unknown))))))
(= (snapshot $d) (|-> () (Lam $d 0)))
!((make-data Lam N) leaf)
!((make-data Node N) leaf)
!((pick-data 4) (item 7))
!((pick-data 4) skip)
!((snapshot Nat))
!(let $q (quote (+ 4 7)) ((data N) $q))
!(let $f (|-> ($d $v) ((Lam $d $v) (Lam $v $d))) ($f first second))

; A write outlives a failed alternative. The two invocations reuse a
; stack depth, but the first value has left the stack, inside another
; closure and a constructor. Its captured arguments are still the first.
(= (saved-outer $prefix)
   (|-> ($x)
     (let $cb (|-> ($y) (Triple $prefix $x $y))
       (saved-value (|-> ($z) ($cb $z))))))
(= (invoke-saved (saved-value $fn) $v) ($fn $v))
!(bind! &cell (new-state blank))
!(bind! &box (new-space))
!(collapse (let* (($id (superpose (first second)))
                   ($f ((saved-outer local) $id)))
     (if (== $id first)
         (let* (($_s (change-state! &cell $f)) ($_i (add-atom &box (seen $f)))) (empty))
         (let* (($item (match &box (seen $g) $g))
                ($before (get-state &cell)))
           (Results (invoke-saved $item file) (invoke-saved $before state)
                    (invoke-saved $f now))))))

; A delayed answer can cross a collapse boundary before a second branch
; overwrites every current place. Calling the saved values twice is stable.
!(let* (($xs (collapse (let $a (superpose (r g b)) ((saved-outer old) $a))))
        ($ys (collapse (let $b (superpose (u v w)) ((saved-outer new) $b)))))
   (Results (map-atom $xs $e (invoke-saved $e 1))
            (map-atom $ys $e (invoke-saved $e 2))
            (map-atom $xs $e (invoke-saved $e 3))))

; A resumed branch must recover its captured argument after many calls to
; the same closure. Repeated alternatives remain distinct observations.
(= (indices $n) (if (> $n 0) (cons-atom $n (indices (- $n 1))) ()))
(= (tagged $id)
   (Lam $id (|-> ($x) (Lam $x (|-> ($y) (Packet $id $x $y))))))
!(collapse
  (let* (($id (superpose (A B A)))
         ($p (apply-data (tagged $id) 7))
         ($first (apply-data $p 0))
         ($last (foldl-atom (indices 80) () $prev $v (apply-data $p $v))))
    (Results $first $last (apply-data $p after))))
