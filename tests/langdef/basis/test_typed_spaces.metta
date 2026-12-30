; Verification of `langdef/basis/TypedSpaces.module` (`TypedNewSpaceOf`,
; `SpaceLenOf`, `SpaceSetOpsOf`, `SpaceSeqOpsOf`) wired directly against live
; CeTTa typed spaces (`new-space set/map/stack/queue/priority`) for differential
; parity, plus exchanged control and `basis:same-theory` checks.
!(import! &self "../../../langdef/basis/basis_select.metta")
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(gslt:define &self (gslt:to-metta "tests/langdef/basis/TypedSpacesPrograms.module" "TypedSpacesLang" LNil))
!(gslt:define &self (gslt:to-metta "tests/langdef/basis/TypedSpacesPrograms.module" "ExchangedSpaceLen" LNil))

!(bind! &tspass (new-state 0))
!(bind! &ts-registry (new-space))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &tspass (+ (get-state &tspass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (is-diff? $res)
   (case $res (((Difference $_r $_d) True) ($_ False))))

(= (z-of $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0) ("zPos" (d-of $n)) ("zNeg" (d-of (- 0 $n))))))
(= (d-of $n)
   (if (== $n 0) ("Zero")
       (let $r (% $n 2) (if (== $r 0) ("Even" (d-of (/ $n 2))) ("Odd" (d-of (/ (- $n 1) 2)))))))
(= (d-to-int ("Zero")) 0)
(= (d-to-int ("Even" $m)) (* 2 (d-to-int $m)))
(= (d-to-int ("Odd" $m)) (+ 1 (* 2 (d-to-int $m))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $d)) (d-to-int $d))
(= (z-to-int ("zNeg" $d)) (- 0 (d-to-int $d)))
(= (n-term $n) ("Lit" ("Int" (z-of $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (tlist $t)))))
(= (expr $xs) ("Expr" (tlist $xs)))
(= (op0 $o) (expr (("Lit" ($o)))))
(= (op1 $o $a) (expr (("Lit" ($o)) $a)))
(= (op2 $o $a $b) (expr (("Lit" ($o)) $a $b)))
(= (op3 $o $a $b $c) (expr (("Lit" ($o)) $a $b $c)))
(= (run $t) (collapse (TypedSpacesLang:value $t)))

(= (to-host $t)
   (case $t
     ((("True") True)
      (("False") False)
      (("Lit" ("Int" $z)) (z-to-int $z))
      (("Lit" ("Symbol" $s)) (atom_concat $s ""))
      (("Expr" $xs) (tlist-to-host $xs))
      ($other $other))))
(= (tlist-to-host ("Nil")) ())
(= (tlist-to-host ("Cons" $h $t)) (cons-atom (to-host $h) (tlist-to-host $t)))

(= (to-def $x)
   (if (== $x ()) ("Expr" ("Nil"))
       (if (== (get-metatype $x) Expression)
           ("Expr" (list-to-def $x))
           (if (== (get-type $x) Number) (n-term $x)
               (if (== (get-type $x) Bool) (if $x ("True") ("False"))
                   (sym (repr $x)))))))
(= (list-to-def $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" (to-def $h) (list-to-def $t)))))

; Live host typed-space registry keyed by generated symbol name.
(= (lookup-sp $name)
   (once (match &ts-registry (reg $name $sp) $sp)))

(= (mk-fresh $opts)
   (let* (($hopts (tlist-to-host $opts))
          ($sp (case $hopts
                 ((() (new-space))
                  (($k) (new-space $k))
                  (($k $p) (new-space $k $p))
                  (($k $p $m) (new-space $k $p $m)))))
          ($name (sym (str:concat "&ts-" (system:uuid4-hex))))
          ($_ (add-atom &ts-registry (reg $name $sp))))
     $name))

(= (host-added $name $u)
   (let* (($sp (lookup-sp $name))
          ($atom (to-host $u))
          ($_ (add-atom $sp $atom)))
     True))
(= (host-holds $name) (to-def (get-atoms (lookup-sp $name))))
(= (host-removed $name $u)
   (let* (($sp (lookup-sp $name))
          ($atom (to-host $u)))
     (if (remove-atom $sp $atom) ("True") ("False"))))
(= (host-len $name) (z-of (space-len (lookup-sp $name))))
(= (host-clear $name)
   (let* (($sp (lookup-sp $name))
          ($_ (collapse (let $a (get-atoms $sp) (remove-atom $sp $a)))))
     True))
(= (host-map-shape $name)
   (case (space:map:shape (lookup-sp $name))
     (((MapShape $_id $ks) (expr ((sym "MapShape") (to-def $ks))))
      ($other (to-def $other)))))
(= (host-seq-res $op-name $res)
   (if (and (== (get-metatype $res) Expression) (== (car-atom $res) $op-name))
       ("SeqWrongKind")
       ("SeqVal" (to-def $res))))
(= (host-seq-pop $k $name)
   (let $sp (lookup-sp $name)
     (case $k
       ((("KindStack")    (host-seq-res space:stack:pop    (space:stack:pop $sp)))
        (("KindQueue")    (host-seq-res space:queue:pop    (space:queue:pop $sp)))
        (("KindPriority") (host-seq-res space:priority:pop (space:priority:pop $sp)))))))
(= (host-seq-peek $k $name)
   (let $sp (lookup-sp $name)
     (case $k
       ((("KindStack")    (host-seq-res space:stack:peek    (space:stack:peek $sp)))
        (("KindQueue")    (host-seq-res space:queue:peek    (space:queue:peek $sp)))
        (("KindPriority") (host-seq-res space:priority:peek (space:priority:peek $sp)))))))
(= (host-seq-get $k $name $z)
   (let ($sp $i) ((lookup-sp $name) (z-to-int $z))
     (case $k
       ((("KindStack")    (host-seq-res space:stack:get    (space:stack:get $sp $i)))
        (("KindQueue")    (host-seq-res space:queue:get    (space:queue:get $sp $i)))
        (("KindPriority") (host-seq-res space:priority:get (space:priority:get $sp $i)))))))
(= (host-seq-trunc $k $name $z)
   (let ($sp $i) ((lookup-sp $name) (z-to-int $z))
     (case $k
       ((("KindStack")    (host-seq-res space:stack:truncate    (space:stack:truncate $sp $i)))
        (("KindQueue")    (host-seq-res space:queue:truncate    (space:queue:truncate $sp $i)))
        (("KindPriority") (host-seq-res space:priority:truncate (space:priority:truncate $sp $i)))))))

!(gslt:define &self
   (Beside 11
     (LCons "(= (TypedSpacesLang:freshSpace $opts) (mk-fresh $opts))"
     (LCons "(= (TypedSpacesLang:added $s $u) (host-added $s $u))"
     (LCons "(= (TypedSpacesLang:holds $s) (host-holds $s))"
     (LCons "(= (TypedSpacesLang:removed $s $u) (host-removed $s $u))"
     (LCons "(= (TypedSpacesLang:spaceLen $s) (host-len $s))"
     (LCons "(= (TypedSpacesLang:spaceCleared $s) (host-clear $s))"
     (LCons "(= (TypedSpacesLang:spaceMapShape $s) (host-map-shape $s))"
     (LCons "(= (TypedSpacesLang:seqPop $k $s) (host-seq-pop $k $s))"
     (LCons "(= (TypedSpacesLang:seqPeek $k $s) (host-seq-peek $k $s))"
     (LCons "(= (TypedSpacesLang:seqGet $k $s $z) (host-seq-get $k $s $z))"
     (LCons "(= (TypedSpacesLang:seqTruncate $k $s $z) (host-seq-trunc $k $s $z))"
            LNil)))))))))))))

; ---- Part 1: Set & Map spaces (`new-space set`, `new-space map replace`, `space-len`, `remove-all-atoms`)
!(let* ((($s-set) (run (op1 "NewSpace" (sym "set"))))
        ($_a1 (run ("AddAtom" $s-set (sym "a"))))
        ($_a2 (run ("AddAtom" $s-set (sym "b"))))
        ($_a3 (run ("AddAtom" $s-set (sym "a"))))
        ($_01 (check-eq set-len-dedup     (run (op1 "SpaceLen" $s-set)) ((n-term 2))))
        ($_02 (check-eq set-count-atoms   (run (op1 "CountAtoms" $s-set)) ((n-term 2))))
        ($_03 (check-eq set-clear-ret     (run (op1 "RemoveAllAtoms" $s-set)) ((expr ()))))
        ($_04 (check-eq set-len-after-clr (run (op1 "SpaceLen" $s-set)) ((n-term 0))))
        (($s-map) (run (op2 "NewSpace" (sym "map") (sym "replace"))))
        ($_m1 (run ("AddAtom" $s-map (expr ((sym "x") (n-term 1))))))
        ($_m2 (run ("AddAtom" $s-map (expr ((sym "y") (n-term 2))))))
        ($_m3 (run ("AddAtom" $s-map (expr ((sym "x") (n-term 99))))))
        ($_05 (check-eq map-len-replaced  (run (op1 "SpaceLen" $s-map)) ((n-term 2))))
        ($_06 (check-eq map-shape-keys    (run (op1 "SpaceMapShape" $s-map))
                ((expr ((sym "MapShape") (n-term 2)))))))
   (println! (PART_1_SET_MAP_OK)))

; ---- Part 2: Stack, Queue, Priority (`pop`/`peek`/`get`/`truncate` + `SeqWrongKind`)
!(let* ((($st) (run (op1 "NewSpace" (sym "stack"))))
        ($_s1 (run ("AddAtom" $st (n-term 10))))
        ($_s2 (run ("AddAtom" $st (n-term 20))))
        ($_s3 (run ("AddAtom" $st (n-term 30))))
        ($_01 (check-eq stack-peek-lifo   (run (op1 "SpaceStackPeek" $st)) ((n-term 30))))
        ($_02 (check-eq stack-pop-lifo    (run (op1 "SpaceStackPop" $st))  ((n-term 30))))
        ($_03 (check-eq stack-get-0       (run (op2 "SpaceStackGet" $st (n-term 0))) ((n-term 10))))
        ($_04 (check-eq stack-trunc-1     (run (op2 "SpaceStackTruncate" $st (n-term 1))) ((expr ()))))
        ($_05 (check-eq stack-len-1       (run (op1 "SpaceLen" $st)) ((n-term 1))))
        (($qu) (run (op1 "NewSpace" (sym "queue"))))
        ($_q1 (run ("AddAtom" $qu (n-term 10))))
        ($_q2 (run ("AddAtom" $qu (n-term 20))))
        ($_06 (check-eq queue-peek-fifo   (run (op1 "SpaceQueuePeek" $qu)) ((n-term 10))))
        ($_07 (check-eq queue-pop-fifo    (run (op1 "SpaceQueuePop" $qu))  ((n-term 10))))
        ; Wrong kind stays unevaluated (`SeqWrongKind`) matching native CeTTa!
        ($_08 (check-eq stack-pop-on-queue-uneval (run (op1 "SpaceStackPop" $qu))
                ((expr (("Lit" ("SpaceStackPop")) $qu)))))
        (($pr) (run (op1 "NewSpace" (sym "priority"))))
        ($_p1 (run ("AddAtom" $pr (n-term 3))))
        ($_p2 (run ("AddAtom" $pr (n-term 1))))
        ($_p3 (run ("AddAtom" $pr (n-term 2))))
        ($_09 (check-eq prio-peek-min     (run (op1 "SpacePriorityPeek" $pr)) ((n-term 1))))
        ($_10 (check-eq prio-pop-min      (run (op1 "SpacePriorityPop" $pr))  ((n-term 1)))))
   (println! (PART_2_SEQ_SPACES_OK)))

; ---- Part 3: Exchanged control + `basis:same-theory` + pass count guard -----
!(let* (($ref (gslt:read-theory-in "tests/langdef/basis/TypedSpacesPrograms.module" "TypedSpacesLang" LNil))
        ($ex  (gslt:read-theory-in "tests/langdef/basis/TypedSpacesPrograms.module" "ExchangedSpaceLen" LNil))
        ($_01 (check-eq exchanged-len-0 (collapse (ExchangedSpaceLen:value (op1 "SpaceLen" (sym "&any")))) ((n-term 0))))
        ($_02 (check-eq same-ts-self (basis:same-theory $ref $ref ("call")) True))
        ($_03 (check-eq same-ts-rejects-exchanged (is-diff? (basis:same-theory $ex $ref ("call"))) True)))
   (println! (PART_3_EXCHANGED_OK)))

; Guard: 6 + 10 + 3 = 19 checks!
!(check-eq total-ts-pass-count (get-state &tspass) 19)
!(println! (TYPED_SPACES_PASSED))
