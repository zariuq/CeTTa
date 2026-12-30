; The live reading (P-DEF-4) against every fast path that reuses a reading of
; the program: an occurrence is decided when it is reached, so a definition
; or a type assignment installed before the reach, a definition replaced
; after an earlier call could have inlined or specialized it, and clauses
; added to or removed from a callable head all show at the next reach.  Each
; section first runs its code enough to prepare it (plans, compiled bodies,
; specializations, prepared regions, tables, memo entries), then changes the
; program, then reaches the same code again.  The answers agree on every
; route and profile.
!(import! &self (library lib_tabling))
!(import! &self (library lib_memo))

; Plans and compiled bodies: a head installed after its body ran as data, in
; the same query and in a body.
(= (wait1 $n) (if (== $n 0) (Box (late1 0)) (wait1 (- $n 1))))
!(Plan (wait1 40))
!(PlanInstalled (let $u (add-atom &self (= (late1 $x) (Got $x))) (wait1 40)))
(= (wait2 $n) (if (== $n 0) (Pair (late2 0) (keep2 0)) (wait2 (- $n 1))))
(= (install2) (let $u (add-atom &self (= (late2 $x) (Got $x))) (wait2 40)))
!(Body (wait2 40))
!(BodyInstalled (install2))

; Argument modes: a type assignment installed before an argument it holds is
; reached, and removed again.
(= (hold3 $x) (Held $x))
(= (wait3 $n) (if (== $n 0) (hold3 (+ 1 2)) (wait3 (- $n 1))))
!(Modes (wait3 40))
!(ModesDeclared (let $u (add-atom &self (: hold3 (-> Atom Atom))) (wait3 40)))
!(ModesRemoved (let $u (remove-atom &self (: hold3 (-> Atom Atom))) (wait3 40)))
; A type assignment and the first definition, both before the reach.
(= (wait4 $n) (if (== $n 0) (hold4 (+ 1 2)) (wait4 (- $n 1))))
!(ModesUndefined (wait4 40))
!(ModesDefined (let $u (add-atom &self (: hold4 (-> Atom Atom)))
                 (let $w (add-atom &self (= (hold4 $x) (Held $x))) (wait4 40))))

; Inlining: a callee replaced after its caller ran, before the next call.
(= (callee5) old)
(= (caller5) (callee5))
(= (wait5 $n) (if (== $n 0) (caller5) (wait5 (- $n 1))))
!(Inlined (wait5 40))
!(InlinedReplaced (let $u (remove-atom &self (= (callee5) old))
                    (let $w (add-atom &self (= (callee5) new)) (wait5 40))))
(= (sq6 $x) (* $x $x))
(= (sumsq6 $n $acc) (if (== $n 0) $acc (sumsq6 (- $n 1) (+ $acc (sq6 $n)))))
!(Arithmetic (sumsq6 20 0))
!(ArithmeticReplaced (let $u (remove-atom &self (= (sq6 $x) (* $x $x)))
                       (let $w (add-atom &self (= (sq6 $x) $x)) (sumsq6 20 0))))
!(ArithmeticRemoved (let $u (remove-atom &self (= (sq6 $x) $x)) (catch (sumsq6 2 0))))

; Clauses of a callable head added and removed, by key and in general; one
; head's last clause removed while another head gains its first, so the
; number of defined heads stays the same.
(= (key7 1) one)
(= (key7 2) two)
(= (wait7 $n $k) (if (== $n 0) (collapse (key7 $k)) (wait7 (- $n 1) $k)))
!(Keyed (wait7 40 3))
!(KeyedAdded (let $u (add-atom &self (= (key7 3) three)) (wait7 40 3)))
!(KeyedGeneral (let $u (add-atom &self (= (key7 $x) any)) (sort-atom (wait7 40 3))))
!(KeyedRemoved (let $u (remove-atom &self (= (key7 3) three)) (wait7 40 3)))
(= (wait8 $n) (if (== $n 0) (Pair (ha8) (hb8)) (wait8 (- $n 1))))
(= (ha8) a)
!(Swap (wait8 40))
!(Swapped (let $u (remove-atom &self (= (ha8) a))
            (let $w (add-atom &self (= (hb8) b)) (wait8 40))))

; Prepared regions: a fold whose step replaces the function it calls.
(= (f9 $x) (* $x 10))
(= (swap9) (let $u (remove-atom &self (= (f9 $x) (* $x 10)))
             (add-atom &self (= (f9 $x) (* $x 100)))))
(= (step9 $acc $x) (let $u (if (== $x 2) (swap9) ()) (+ $acc (f9 $x))))
!(Region (foldl-atom (1 2 3) 0 $acc $x (step9 $acc $x)))
(= (k10 $x) (K $x))
(= (swap10) (let $u (remove-atom &self (= (k10 $x) (K $x)))
              (add-atom &self (= (k10 $x) (J $x)))))
!(RegionMap (map-atom (1 2 3) $x (let $u (if (== $x 2) (swap10) ()) (k10 $x))))

; Specialization of a function to its function argument: a declaration that
; holds the function's body as data, before and after the call that would
; specialize it, and the argument's definition replaced afterwards.
(= (inc11 $x) (+ $x 1))
(: apply11 (-> Atom Atom Atom))
(= (apply11 $f $x) ($f $x))
!(SpecializedHeld (apply11 inc11 (+ 1 2)))
(= (apply12 $f $x) ($f $x))
!(Specialized (apply12 inc11 (+ 1 2)))
!(SpecializedDeclared (let $u (add-atom &self (: apply12 (-> Atom Atom Atom)))
                        (apply12 inc11 (+ 1 2))))
!(SpecializedRemoved (let $u (remove-atom &self (: apply12 (-> Atom Atom Atom)))
                       (apply12 inc11 (+ 1 2))))
(= (twice13 $f $x) ($f ($f $x)))
!(SpecializedTwice (twice13 inc11 1))
!(SpecializedReplaced (let $u (remove-atom &self (= (inc11 $x) (+ $x 1)))
                        (let $w (add-atom &self (= (inc11 $x) (* $x 10))) (twice13 inc11 1))))

; Tables: a tabled relation's answers are those of the program a call
; reaches.  Its own head gains a clause in the same query and by a later
; definition, a head it calls gains one, and that head loses its last one; a
; data write it does not read keeps its answers.
(= (rel14 $x) (Direct $x))
!(tabled (rel14 $x))
!(Tabled (collapse (rel14 1)))
!(TabledAdded (let $u (add-atom &self (= (rel14 $x) (Added $x))) (sort-atom (collapse (rel14 1)))))
(= (rel14 $x) (Later $x))
!(TabledDefined (sort-atom (collapse (rel14 1))))
(= (rel15 $x) (leaf15 $x))
(= (leaf15 $x) (Old $x))
!(tabled (rel15 $x))
!(TabledCallee (collapse (rel15 1)))
!(TabledCalleeAdded (let $u (add-atom &self (= (leaf15 $x) (New $x))) (sort-atom (collapse (rel15 1)))))
!(TabledCalleeRemoved (let $u (remove-atom &self (= (leaf15 $x) (Old $x)))
                        (let $w (remove-atom &self (= (leaf15 $x) (New $x))) (collapse (rel15 1)))))
!(TabledDataWrite (let $u (add-atom &self (unrelated15 fact)) (collapse (rel15 1))))

; Memo entries: a memoized function's answers are those of the program a
; call reaches.  A head it calls gains a type assignment that holds its
; argument, is replaced, and gains its first definition in a body.
(= (memo16 $x) (leaf16 (+ $x 1)))
(= (leaf16 $y) (Got $y))
!(memoize memo16)
!(Memo (memo16 5))
!(MemoDeclared (let $u (add-atom &self (: leaf16 (-> Atom Atom))) (memo16 5)))
!(MemoReplaced (let $u (remove-atom &self (= (leaf16 $y) (Got $y)))
                 (let $w (add-atom &self (= (leaf16 $y) (New $y))) (memo16 5))))
(= (memo17 $x) (leaf17 $x))
!(memoize memo17)
!(MemoUndefined (memo17 5))
(= (install17) (let $u (add-atom &self (= (leaf17 $x) (Defined $x))) (memo17 5)))
!(MemoDefined (install17))

; A tabled call already entered replays its own answers after its consumer
; changes the program; a tabled relation whose own body changes the program
; finishes its table.
(= (rel21 $x) (A $x))
(= (rel21 $x) (B $x))
!(tabled (rel21 $x))
!(TabledEntered (collapse (let $r (rel21 1)
                  (let $u (add-atom &self (= (late21 $y) $y)) $r))))
!(tabled (rel22 $x))
!(tabled (leaf22 $x))
(= (leaf22 $x) $x)
(= (rel22 $x) (let $v (add-atom &self (= (mark22) 1)) (leaf22 $x)))
!(TabledEffect (collapse (rel22 1)))

; A term translated at run time: a call-free part of it is data only while
; no definition has made it a call, across queries and within one.
(= (wrap23 $x) $x)
(term23 (wrap23 (late23)))
!(Translated (match &self (term23 $t) (eval $t)))
!(add-atom &self (= (late23) 42))
!(TranslatedAgain (match &self (term23 $t) (eval $t)))
(term24 (let $u (add-atom &self (= (late24) 7)) (wrap23 (late24))))
!(TranslatedInstalled (match &self (term24 $t) (eval $t)))

; Fields of a typing term, and a destination the caller demands, meet a
; head installed in the same query when they are reached.
!(TypingFields (let $u (add-atom &self (= (late25 $y) (* $y 10))) (: (late25 2) T)))
(= (last26) 3)
!(Destination (let $u (add-atom &self (= (first26) (add-atom &self (= (middle26) 5))))
                (let (Pair $a $b $c) (Pair (first26) (middle26) (last26)) $b)))

; A run-time translation decides at once only the parts reached before any
; goal of the term runs.  A part a goal precedes is decided when it is
; reached, even when an earlier translation found that same value call-free.
(= (wrap27 $x) $x)
!(let $d (box27 (late27))
   (let $a (eval (wrap27 $d))
     (CertifiedBehind (eval (let $u (add-atom &self (= (late27) 9)) $d)))))
!(Front (eval (pair28 (late28) (add-atom &self (= (late28) 8)))))
!(AfterGoal (eval (pair29 (add-atom &self (= (late29) 9)) (late29))))

; A data occurrence in an operand can itself acquire an equation
; before the dispatch is reached. The newly active operand then
; supplies both the argument and the equation that consumes it.
(= (carry30 $x) $x)
!(let $f answer30
   (let $_ (add-atom &self (= (make30)
             (let $_ (add-atom &self (= (answer30 key) chosen)) key)))
      ($f (make30))))
!(let $f answer31
   (let $_ (add-atom &self (= (make31)
             (let $_ (add-atom &self (= (answer31 key) nested)) key)))
      ($f (carry30 (make31)))))
