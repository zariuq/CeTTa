; The laws that license the kernel's operations on number literals: one family
; for each operation, and one for each helper that several operations share. A
; family is a list of clauses, read in order.
;   (family KEY KIND..)       an earlier family of one of the kinds, cited
;   (have NAME VARS A TERM)   a term that the laws speak about: the function of
;                             the variables with value TERM, of type A
;   (law KEY VARS L R A)      L = R at A, for all values of the variables
;   (abbrev NAME TERM)        a name for a term
;   (unfold NAME TERM)        a definition, and an equal term to unfold it to
; The reader asks for the keys, the types and the laws exactly as they stand
; here. The terms are suggestions. They must have their types, and the laws must
; follow from the declarations of the file, or the operation is not used.
; In a statement (all x A B) and (fun x A B) bind x, (at C LEVELS) takes a
; constant at universe levels, (proj S n E) is a field, and (argument n C ..) is
; the argument in the body of the definition C applied to the rest. A number is
; a successor of Nat.zero, and (lit N) is a literal.

; The operations: the name of the step, the number of operands, the operand that
; the definition looks at first, and the family.
(= (literal:operation $name)
   (case $name
     (("add" (Operation "add" 2 1 add))
      ("sub" (Operation "sub" 2 1 sub))
      ("mul" (Operation "mul" 2 1 mul))
      ("pow" (Operation "pow" 2 1 pow))
      ("shiftLeft" (Operation "shiftLeft" 2 1 shiftLeft))
      ("beq" (Operation "beq" 2 0 beq))
      ("ble" (Operation "ble" 2 0 ble))
      ("div" (Operation "div" 2 1 div))
      ("mod" (Operation "mod" 2 0 modWrap))
      ("modCore" (Operation "mod" 2 1 modCore))
      ("gcd" (Operation "gcd" 2 0 gcd))
      ("log2" (Operation "log2" 1 0 log2))
      ("land" (Operation "land" 2 0 land))
      ("lor" (Operation "lor" 2 0 lor))
      ("xor" (Operation "xor" 2 0 xor))
      ("shiftRight" (Operation "shiftRight" 2 1 shiftRight))
      ($_ (empty)))))

; The value, as the reader computes it. A power or a shift to the left pays
; for the size of its result first.
(= (literal:value $op $numbers $charge)
   (if (== (size-atom $numbers) 1) (literal:unary $op (car-atom $numbers))
       (literal:binary $op (index-atom $numbers 0) (index-atom $numbers 1) $charge)))

(= (literal:unary $op $n)
   (case $op (("log2" (Number (max 0 (- (integer:bit-length $n) 1)))))))

(= (literal:binary $op $m $n $charge)
   (case $op
     (("add" (Number (+ $m $n)))
      ("sub" (Number (max 0 (- $m $n))))
      ("mul" (Number (* $m $n)))
      ("pow" (Number (proof:power $m $n $charge)))
      ("shiftLeft" (Number (if (== $m 0) 0 (let true ($charge $n) (integer:shift-left $m $n)))))
      ("shiftRight" (Number (if (>= $n (integer:bit-length $m)) 0 (integer:shift-right $m $n))))
      ("beq" (Truth (== $m $n)))
      ("ble" (Truth (<= $m $n)))
      ("div" (Number (if (== $n 0) 0 (/ (- $m (% $m $n)) $n))))
      ("mod" (Number (literal:remainder $m $n)))
      ("gcd" (Number (literal:gcd $m $n)))
      ("land" (Number (integer:and $m $n)))
      ("lor" (Number (integer:or $m $n)))
      ("xor" (Number (integer:xor $m $n))))))

(= (literal:remainder $m $n) (if (== $n 0) $m (% $m $n)))
(= (literal:gcd $m $n) (if (== $m 0) $n (let $r (% $n $m) (literal:gcd $r $m))))

; How Lean writes x < y, x <= y, x - y, x + y, 0 and 1.
(= (literal:notation) (quote (
  (lt ((at LT.lt (0)) Nat instLTNat))
  (le ((at LE.le (0)) Nat instLENat))
  (minus ((at HSub.hSub (0 0 0)) Nat Nat Nat ((at instHSub (0)) Nat instSubNat)))
  (plus ((at HAdd.hAdd (0 0 0)) Nat Nat Nat ((at instHAdd (0)) Nat instAddNat)))
  (zero ((at OfNat.ofNat (0)) Nat (lit 0) (instOfNatNat (lit 0))))
  (one ((at OfNat.ofNat (0)) Nat (lit 1) (instOfNatNat (lit 1)))))))

; ---- Recursion on the second operand.
(= (literal:family add) (Family add Nat.add (quote (
  (law zero ((m Nat)) (Nat.add m 0) m Nat)
  (law succ ((m Nat) (n Nat)) (Nat.add m (Nat.succ n)) (Nat.succ (Nat.add m n)) Nat)))))
(= (literal:family pred) (Family pred Nat.pred (quote (
  (law zero () (Nat.pred 0) (lit 0) Nat)
  (law succ ((n Nat)) (Nat.pred (Nat.succ n)) n Nat)))))
(= (literal:family sub) (Family sub Nat.sub (quote (
  (family pred pred)
  (law zero ((m Nat)) (Nat.sub m 0) m Nat)
  (law succ ((m Nat) (n Nat)) (Nat.sub m (Nat.succ n)) (Nat.pred (Nat.sub m n)) Nat)))))
(= (literal:family mul) (Family mul Nat.mul (quote (
  (family add add)
  (law zero ((m Nat)) (Nat.mul m 0) (lit 0) Nat)
  (law succ ((m Nat) (n Nat)) (Nat.mul m (Nat.succ n)) (Nat.add (Nat.mul m n) m) Nat)))))
(= (literal:family pow) (Family pow Nat.pow (quote (
  (family mul mul)
  (law zero ((m Nat)) (Nat.pow m 0) (lit 1) Nat)
  (law succ ((m Nat) (n Nat)) (Nat.pow m (Nat.succ n)) (Nat.mul (Nat.pow m n) m) Nat)))))
(= (literal:family shiftLeft) (Family shiftLeft Nat.shiftLeft (quote (
  (family mul mul)
  (law zero ((m Nat)) (Nat.shiftLeft m 0) m Nat)
  (law succ ((m Nat) (n Nat)) (Nat.shiftLeft m (Nat.succ n)) (Nat.shiftLeft (Nat.mul (lit 2) m) n) Nat)))))
(= (literal:family shiftRight) (Family shiftRight Nat.shiftRight (quote (
  (family div div)
  (law zero ((m Nat)) (Nat.shiftRight m 0) m Nat)
  (law succ ((m Nat) (n Nat)) (Nat.shiftRight m (Nat.succ n)) (Nat.div (Nat.shiftRight m n) 2) Nat)))))
(= (literal:family beq) (Family beq Nat.beq (quote (
  (law zz () (Nat.beq 0 0) Bool.true Bool)
  (law zs ((n Nat)) (Nat.beq 0 (Nat.succ n)) Bool.false Bool)
  (law sz ((m Nat)) (Nat.beq (Nat.succ m) 0) Bool.false Bool)
  (law ss ((m Nat) (n Nat)) (Nat.beq (Nat.succ m) (Nat.succ n)) (Nat.beq m n) Bool)))))
(= (literal:family ble) (Family ble Nat.ble (quote (
  (law zz () (Nat.ble 0 0) Bool.true Bool)
  (law zs ((n Nat)) (Nat.ble 0 (Nat.succ n)) Bool.true Bool)
  (law sz ((m Nat)) (Nat.ble (Nat.succ m) 0) Bool.false Bool)
  (law ss ((m Nat) (n Nat)) (Nat.ble (Nat.succ m) (Nat.succ n)) (Nat.ble m n) Bool)))))

; ---- Helpers. The case distinction of dite, for a proposition P that the
; Boolean b reflects. R b P is the evidence, P itself or its negation.
(= (literal:family branch) (Family branch None (quote (
  (have R () (all b Bool (all P Prop Prop)) Bool.Reflects)
  (have br ((P Prop) (b Bool) (r (R b P)) (t (all h (R Bool.true P) Nat)) (e (all h (R Bool.false P) Nat))) Nat
    ((at Bool.rec (1)) (fun x Bool (all h (R x P) Nat)) e t b r))
  (law true ((P Prop) (r (R Bool.true P)) (t (all h (R Bool.true P) Nat)) (e (all h (R Bool.false P) Nat)))
    (br P Bool.true r t e) (t r) Nat)
  (law false ((P Prop) (r (R Bool.false P)) (t (all h (R Bool.true P) Nat)) (e (all h (R Bool.false P) Nat)))
    (br P Bool.false r t e) (e r) Nat)))))

; A choice between two numbers, by the recursor or by if-then-else on b = true.
(= (literal:family cond) (Family cond None (quote (
  (have cond ((b Bool) (t Nat) (e Nat)) Nat ((at Bool.rec (1)) (fun x Bool Nat) e t b))
  (law true ((t Nat) (e Nat)) (cond Bool.true t e) t Nat)
  (law false ((t Nat) (e Nat)) (cond Bool.false t e) e Nat)))))
(= (literal:family ite) (Family cond None (quote (
  (have cond ((b Bool) (t Nat) (e Nat)) Nat
    ((at ite (1)) Nat ((at Eq (1)) Bool b Bool.true) (instDecidableEqBool b Bool.true) t e))
  (law true ((t Nat) (e Nat)) (cond Bool.true t e) t Nat)
  (law false ((t Nat) (e Nat)) (cond Bool.false t e) e Nat)))))

; The identity on numbers that well-founded recursion wraps around its fuel.
(= (literal:family eagerBeq) (Family eagerBeq None (quote (
  (family beq beq) (family cond ite)
  (have eager () (all n Nat Nat) WellFounded.Nat.eager)
  (law eq ((n Nat)) (eager n) (cond (Nat.beq n n) n n) Nat)))))

; ---- Division and remainder subtract y from x for as long as y <= x. The
; fuel bounds x and shows that the recursion ends.
(= (literal:subtracting) (quote (
  (family sub sub) (family ble ble) (family branch branch)
  (have ltP () (all a Nat (all b Nat Prop)) lt)
  (have leP () (all a Nat (all b Nat Prop)) le)
  (have decLtR ((y Nat)) (R (Nat.ble 1 y) (ltP 0 y)) (proj Decidable 1 (Nat.decLt 0 y)))
  (have decLeR ((y Nat) (x Nat)) (R (Nat.ble y x) (leP y x)) (proj Decidable 1 (Nat.decLe y x)))
  (have ltSucc () (all x Nat (ltP x (Nat.succ x))) Nat.lt_succ_self)
  (have fuelStep
    ((y Nat) (hy (R Bool.true (ltP 0 y))) (fuel Nat) (x Nat) (hf (ltP x (Nat.succ fuel))) (h (R Bool.true (leP y x))))
    (ltP (Nat.sub x y) fuel)
    (Nat.lt_of_lt_of_le (Nat.sub x y) x fuel
      (Nat.div_rec_lemma x y (And.intro (ltP 0 y) (leP y x) hy h)) (Nat.le_of_lt_succ x fuel hf))))))

; The step of the recursion as Lean compiles it, for a given result of the
; two branches. The recursive call takes a proof that uses hf as it is, while
; the library's lemma first turns succ fuel into fuel + 1.
(= (literal:compiled-step $then $else) (quote
  (fun y Nat (fun hy (lt zero y) (fun fuel Nat (fun f (below fuel) (fun x Nat (fun hf (lt x fuel)
    ((at Nat.div.go.match_1 (1)) x
      (fun fuel Nat (fun hf (lt x fuel) (all f (below fuel) Nat)))
      fuel hf
      (fun fuel Nat (fun hf (lt x (Nat.succ fuel)) (fun f (below (Nat.succ fuel))
        ((at dite (1)) Nat (le y x) (Nat.decLe y x)
          (fun h (le y x) $then)
          (fun h (Not (le y x)) $else)))))
      f)))))))))
(= (literal:recursive-call) (quote
  ((proj PProd 0 f) (minus x y)
    (Nat.lt_of_lt_of_le (minus x y) x fuel
      (Nat.div_rec_lemma x y (And.intro (lt zero y) (le y x) hy h)) (Nat.le_of_lt_succ x fuel hf)))))

(= (literal:go-type) (quote
  (all y Nat (all hy (R Bool.true (ltP 0 y)) (all fuel Nat (all x Nat (all hf (ltP x fuel) Nat)))))))
(= (literal:recursion-names) (quote (
  (abbrev motive (fun fuel Nat (all x Nat (all hf (lt x fuel) Nat))))
  (abbrev below ((at Nat.below (1)) motive)))))

(= (literal:family div)
   (let* (($type (literal:go-type)) ($rest (literal:recursive-call))
          ($step (literal:compiled-step (quote (plus $rest one)) (quote zero)))
          ($helpers (append (literal:subtracting) (literal:recursion-names))))
     (Family div Nat.div (append $helpers (quote (
       (family add add)
       (have go () $type Nat.div.go)
       (unfold Nat.div.go._f $step)
       (law top ((x Nat) (y Nat))
         (Nat.div x y)
         (br (ltP 0 y) (Nat.ble 1 y) (decLtR y)
           (fun hy (R Bool.true (ltP 0 y)) (go y hy (Nat.succ x) x (ltSucc x)))
           (fun h (R Bool.false (ltP 0 y)) 0)) Nat)
       (law step ((y Nat) (hy (R Bool.true (ltP 0 y))) (fuel Nat) (x Nat) (hf (ltP x (Nat.succ fuel))))
         (go y hy (Nat.succ fuel) x hf)
         (br (leP y x) (Nat.ble y x) (decLeR y x)
           (fun h (R Bool.true (leP y x))
             (Nat.add (go y hy fuel (Nat.sub x y) (fuelStep y hy fuel x hf h)) 1))
           (fun h (R Bool.false (leP y x)) 0)) Nat)))))))

(= (literal:family modCore)
   (let* (($type (literal:go-type)) ($rest (literal:recursive-call))
          ($step (literal:compiled-step $rest x))
          ($helpers (append (literal:subtracting) (literal:recursion-names))))
     (Family modCore Nat.modCore (append $helpers (quote (
       (have go () $type Nat.modCore.go)
       (unfold Nat.modCore.go._f $step)
       (law top ((x Nat) (y Nat))
         (Nat.modCore x y)
         (br (ltP 0 y) (Nat.ble 1 y) (decLtR y)
           (fun hy (R Bool.true (ltP 0 y)) (go y hy (Nat.succ x) x (ltSucc x)))
           (fun h (R Bool.false (ltP 0 y)) x)) Nat)
       (law step ((y Nat) (hy (R Bool.true (ltP 0 y))) (fuel Nat) (x Nat) (hf (ltP x (Nat.succ fuel))))
         (go y hy (Nat.succ fuel) x hf)
         (br (leP y x) (Nat.ble y x) (decLeR y x)
           (fun h (R Bool.true (leP y x)) (go y hy fuel (Nat.sub x y) (fuelStep y hy fuel x hf h)))
           (fun h (R Bool.false (leP y x)) x)) Nat)))))))

; Nat.mod answers without its recursion when x < y.
(= (literal:family modWrap) (Family modWrap Nat.mod (quote (
  (family ble ble) (family branch branch) (family core modCore)
  (have leP () (all a Nat (all b Nat Prop)) le)
  (have decLeR ((y Nat) (x Nat)) (R (Nat.ble y x) (leP y x)) (proj Decidable 1 (Nat.decLe y x)))
  (law zero ((y Nat)) (Nat.mod 0 y) 0 Nat)
  (law succ ((x Nat) (y Nat))
    (Nat.mod (Nat.succ x) y)
    (br (leP y (Nat.succ x)) (Nat.ble y (Nat.succ x)) (decLeR y (Nat.succ x))
      (fun h (R Bool.true (leP y (Nat.succ x))) (Nat.modCore (Nat.succ x) y))
      (fun h (R Bool.false (leP y (Nat.succ x))) (Nat.succ x))) Nat)))))

; The logarithm halves n while 2 <= n, at most k times.
(= (literal:family log2) (Family log2 Nat.log2 (quote (
  (family ble ble) (family div div) (family cond cond)
  (have go ((k Nat) (n Nat)) Nat
    ((at Nat.rec (1)) (fun x Nat (all n Nat Nat)) (fun n Nat 0)
      (fun k Nat (fun ih (all n Nat Nat) (fun n Nat (cond (Nat.ble 2 n) (Nat.succ (ih (Nat.div n 2))) 0)))) k n))
  (law top ((n Nat)) (Nat.log2 n) (go n n) Nat)
  (law base ((n Nat)) (go 0 n) 0 Nat)
  (law step ((k Nat) (n Nat))
    (go (Nat.succ k) n) (cond (Nat.ble 2 n) (Nat.succ (go k (Nat.div n 2))) 0) Nat)))))

; ---- Well-founded recursion. Nat.gcd and Nat.bitwise are defined through
; WellFounded.Nat.fix on a pair of arguments. Its recursion on fuel is go.
(= (literal:well-founded) (quote (
  (family add add) (family beq beq)
  (family mod modWrap) (family branch branch) (family eager eagerBeq)
  (have ltP () (all a Nat (all b Nat Prop)) lt)
  (have eqP () (all a Nat (all b Nat Prop)) ((at Eq (1)) Nat))
  (have decEqR ((a Nat)) (R (Nat.beq a 0) (eqP a 0)) (proj Decidable 1 (Nat.decEq a 0)))
  (have ltSucc ((m Nat) (n Nat)) (ltP m (eager (Nat.add m 1)))
    ((at WellFounded.Nat.fix._proof_2 (1)) Nat (fun x Nat x) m))
  (abbrev pair ((at PSigma.mk (1 1)) Nat (fun x Nat Nat))))))

; gcd m n = gcd (n mod m) m, until m = 0.
(= (literal:family gcd)
   (let $helpers (literal:well-founded)
     (Family gcd Nat.gcd (append $helpers (quote (
       (have fuelStep
         ((fuel Nat) (m Nat) (n Nat) (hf (ltP m (Nat.succ fuel))) (h (R Bool.false (eqP m 0))))
         (ltP (Nat.mod n m) fuel)
         (Nat.lt_of_lt_of_le (Nat.mod n m) m fuel
           (Nat.mod_lt n m (Nat.zero_lt_of_ne_zero m h)) (Nat.le_of_lt_succ m fuel hf)))
       (have go ((fuel Nat) (m Nat) (n Nat) (hf (ltP m fuel))) Nat
         ((at WellFounded.Nat.fix.go (1 1))
           (argument 0 Nat.gcd._unary) (argument 1 Nat.gcd._unary)
           (argument 2 Nat.gcd._unary) (argument 3 Nat.gcd._unary) fuel (pair m n) hf))
       (law top ((m Nat) (n Nat)) (Nat.gcd m n) (go (eager (Nat.add m 1)) m n (ltSucc m n)) Nat)
       (law step ((fuel Nat) (m Nat) (n Nat) (hf (ltP m (Nat.succ fuel))))
         (go (Nat.succ fuel) m n hf)
         (br (eqP m 0) (Nat.beq m 0) (decEqR m)
           (fun h (R Bool.true (eqP m 0)) n)
           (fun h (R Bool.false (eqP m 0)) (go fuel (Nat.mod n m) m (fuelStep fuel m n hf h)))) Nat)))))))

; One bit of each number at a time. f is the operation on bits.
(= (literal:family bitwise)
   (let* (($helpers (literal:well-founded))
          ($next (quote (go f fuel (Nat.div n 2) (Nat.div m 2) (fuelStep fuel n m hf h)))))
     (Family bitwise Nat.bitwise (append $helpers (quote (
       (family div div) (family cond ite)
       (have fuelStep
         ((fuel Nat) (n Nat) (m Nat) (hf (ltP n (Nat.succ fuel))) (h (R Bool.false (eqP n 0))))
         (ltP (Nat.div n 2) fuel)
         (Nat.lt_of_lt_of_le (Nat.div n 2) n fuel
           (Nat.bitwise_rec_lemma n h) (Nat.le_of_lt_succ n fuel hf)))
       (have go ((f (all a Bool (all b Bool Bool))) (fuel Nat) (n Nat) (m Nat) (hf (ltP n fuel))) Nat
         ((at WellFounded.Nat.fix.go (1 1))
           (argument 0 Nat.bitwise._unary f) (argument 1 Nat.bitwise._unary f)
           (argument 2 Nat.bitwise._unary f) (argument 3 Nat.bitwise._unary f) fuel (pair n m) hf))
       (law top ((f (all a Bool (all b Bool Bool))) (n Nat) (m Nat))
         (Nat.bitwise f n m) (go f (eager (Nat.add n 1)) n m (ltSucc n m)) Nat)
       (law step ((f (all a Bool (all b Bool Bool))) (fuel Nat) (n Nat) (m Nat) (hf (ltP n (Nat.succ fuel))))
         (go f (Nat.succ fuel) n m hf)
         (br (eqP n 0) (Nat.beq n 0) (decEqR n)
           (fun h (R Bool.true (eqP n 0)) (cond (f Bool.false Bool.true) m 0))
           (fun h (R Bool.false (eqP n 0))
             (br (eqP m 0) (Nat.beq m 0) (decEqR m)
               (fun k (R Bool.true (eqP m 0)) (cond (f Bool.true Bool.false) n 0))
               (fun k (R Bool.false (eqP m 0))
                 (cond (f (Nat.beq (Nat.mod n 2) 1) (Nat.beq (Nat.mod m 2) 1))
                   (Nat.add (Nat.add $next $next) 1) (Nat.add $next $next)))))) Nat)))))))

; The three instances of Nat.bitwise, each with the table of its bits.
(= (literal:of-bits $kind $constant $ff $ft $tf $tt) (Family $kind $constant (quote (
  (family bitwise bitwise)
  (have g () (all a Bool (all b Bool Bool)) (argument 0 $constant))
  (law ff () (g Bool.false Bool.false) $ff Bool)
  (law ft () (g Bool.false Bool.true) $ft Bool)
  (law tf () (g Bool.true Bool.false) $tf Bool)
  (law tt () (g Bool.true Bool.true) $tt Bool)
  (law op ((m Nat) (n Nat)) ($constant m n) (Nat.bitwise g m n) Nat)))))
(= (literal:family land) (literal:of-bits land Nat.land Bool.false Bool.false Bool.false Bool.true))
(= (literal:family lor) (literal:of-bits lor Nat.lor Bool.false Bool.true Bool.true Bool.true))
(= (literal:family xor) (literal:of-bits xor Nat.xor Bool.false Bool.true Bool.true Bool.false))
