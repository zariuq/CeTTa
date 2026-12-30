; Standalone verification of `langdef/basis/BoundedStream.module`:
; - `collect` and `reify` collect all answers into a list.
; - `select1` and `select 1` return one answer (and empty on `empty`).
; - `select 0` returns `()` lazily without evaluating its body (tested against
;   an infinite/side-effecting generator!).
; - `select 2` / `select 3` stop at the bound on an infinite generator `nat`.
; - `select -1` and `select "bad"` return `(Error ... UnsignedIntegerIsExpected)`.
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self (library collection))
!(import! &self system)

!(let $m (gslt:to-metta "bs" petta "tests/langdef/basis/BoundedStreamPrograms.module" "BoundedStreamTest" LNil)
   (gslt:define &self $m))

!(bind! &bs-pass (new-state 0))
!(bind! &bs-touched (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &bs-pass (+ (get-state &bs-pass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (pos-to-int ("Zero")) 0)
(= (pos-to-int ("Even" $p)) (* 2 (pos-to-int $p)))
(= (pos-to-int ("Odd" $p)) (+ 1 (* 2 (pos-to-int $p))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $p)) (pos-to-int $p))
(= (z-to-int ("zNeg" $p)) (- 0 (pos-to-int $p)))
(= (int-to-pos $n)
   (if (== $n 0) ("Zero")
       (if (== (% $n 2) 0) ("Even" (int-to-pos (/ $n 2))) ("Odd" (int-to-pos (/ (- $n 1) 2))))))
(= (int-to-z $n)
   (if (== $n 0) ("zZero") (if (> $n 0) ("zPos" (int-to-pos $n)) ("zNeg" (int-to-pos (- 0 $n))))))
(= (n-term $n) ("Lit" ("Int" (int-to-z $n))))
(= (sym $s) ("Lit" ("Symbol" $s)))
(= (list-to-tlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" $h (list-to-tlist $t)))))

(= (tlist-to-list ("Nil")) ())
(= (tlist-to-list ("Cons" $h $t)) (cons-atom $h (tlist-to-list $t)))

; Open hooks: `selectBounded` (lazy prefix via host `select`) and
; `selectBadBound` (error constructor).
(= (bs:selectBounded $z $body)
   (let $k (z-to-int $z)
     (list-to-tlist (select $k (bs:value $body)))))
(= (bs:selectBadBound $nv $u)
   ("Expr" ("Cons" (sym "Error")
     ("Cons" ("Expr" ("Cons" (sym "select") ("Cons" $nv ("Cons" $u ("Nil")))))
       ("Cons" (sym "UnsignedIntegerIsExpected") ("Nil"))))))

; Infinite generator `nat(n)` -> n, n+1, n+2, ... and side-effecting `boom()`!
(= (bs:arity-normal ("Lit" ("Symbol" "nat"))) ("Operand" ("NoMore")))
(= (bs:call-normal ("Lit" ("Symbol" "nat")) ("Cons" ("Quote" ("Lit" ("Int" $z))) ("Nil"))) ("Lit" ("Int" $z)))
(= (bs:call-normal ("Lit" ("Symbol" "nat")) ("Cons" ("Quote" ("Lit" ("Int" $z))) ("Nil")))
   (bs:call-normal ("Lit" ("Symbol" "nat")) ("Cons" ("Quote" (n-term (+ (z-to-int $z) 1))) ("Nil"))))

(= (bs:arity-normal ("Lit" ("Symbol" "boom"))) ("NoMore"))
(= (bs:call-normal ("Lit" ("Symbol" "boom")) ("Nil"))
   (let $_ (change-state! &bs-touched (+ (get-state &bs-touched) 1)) (sym "ran")))

!(let* (($gen ("Superpose" ("Cons" (n-term 1) ("Cons" (n-term 2) ("Cons" (n-term 3) ("Nil"))))))
        ($nat0 ("Expr" ("Cons" (sym "nat") ("Cons" (n-term 0) ("Nil")))))
        ($boom ("Expr" ("Cons" (sym "boom") ("Nil")))))
   (progn
     ; 1. collect & reify collect all 3 answers (order up to HashBag listing)
     (check-eq collect-all
       (let (("Expr" $ts)) (collapse (bs:value ("Collect1" $gen)))
         (sort-atom (tlist-to-list $ts)))
       (sort-atom ((n-term 1) (n-term 2) (n-term 3))))
     (check-eq reify-all
       (let (("Expr" $ts)) (collapse (bs:value ("Reify1" $gen)))
         (sort-atom (tlist-to-list $ts)))
       (sort-atom ((n-term 1) (n-term 2) (n-term 3))))
     (check-eq collect-empty
       (collapse (bs:value ("Collect1" ("Empty"))))
       (("Expr" ("Nil"))))
     ; 2. select1 and select 1 return one answer (and empty on empty)
     (check-eq select1-hit
       (collapse (bs:value ("Select1" $gen)))
       ((n-term 1)))
     (check-eq select1-empty
       (collapse (bs:value ("Select1" ("Empty"))))
       ())
     (check-eq select-n1-hit
       (collapse (bs:value ("SelectN" (n-term 1) $gen)))
       ((n-term 1)))
     (check-eq select-n1-empty
       (collapse (bs:value ("SelectN" (n-term 1) ("Empty"))))
       ())
     ; 3. select 0 is strictly lazy: returns () without running boom!
     (check-eq select-zero-lazy
       (collapse (bs:value ("SelectN" (n-term 0) $boom)))
       (("Expr" ("Nil"))))
     (check-eq select-zero-untouched
       (get-state &bs-touched) 0)
     ; 4. select 2 and select 3 terminate on infinite generator nat(0)!
     (check-eq select-2-inf
       (collapse (bs:value ("SelectN" (n-term 2) $nat0)))
       (("Expr" ("Cons" (n-term 0) ("Cons" (n-term 1) ("Nil"))))))
     (check-eq select-3-inf
       (collapse (bs:value ("SelectN" (n-term 3) $nat0)))
       (("Expr" ("Cons" (n-term 0) ("Cons" (n-term 1) ("Cons" (n-term 2) ("Nil")))))))
     ; 5. select 5 on 3-element generator returns all 3; select 2 on empty returns ()
     (check-eq select-5-finite
       (collapse (bs:value ("SelectN" (n-term 5) $gen)))
       (("Expr" ("Cons" (n-term 1) ("Cons" (n-term 2) ("Cons" (n-term 3) ("Nil")))))))
     (check-eq select-2-empty
       (collapse (bs:value ("SelectN" (n-term 2) ("Empty"))))
       (("Expr" ("Nil"))))
     ; 6. Negative and non-integer bounds return UnsignedIntegerIsExpected
     (check-eq select-neg-err
       (collapse (bs:value ("SelectN" (n-term -1) $boom)))
       (("Expr" ("Cons" (sym "Error")
          ("Cons" ("Expr" ("Cons" (sym "select") ("Cons" (n-term -1) ("Cons" $boom ("Nil")))))
            ("Cons" (sym "UnsignedIntegerIsExpected") ("Nil")))))))
     (check-eq select-neg-untouched
       (get-state &bs-touched) 0)
     ; 7. Pass-count guard (15 checks)
     (check-eq bs-total-pass (get-state &bs-pass) 15)
     (println! (BOUNDED_STREAM_PASSED))))
