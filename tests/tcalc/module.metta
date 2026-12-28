; tcalc as a module of MeTTa (lib/tcalc.metta).  Each answer is what
; cetta --lang tcalc prints, as atoms.
!(import! &self tcalc)

; a program written in MeTTa: two rules race for one token
!(tcalc:outcomes ((step one) (token 1) (transform a (take (token $x)) (make (got a $x))) (transform b (take (token $x)) (make (got b $x)))) "")

; one step from a given state
!(tcalc:step ((transform a (take (token $x)) (make (got a $x)))) "step=one" ((token 1) (token 2)))

; Reading a server and recreating it give the same one-client result.
; Only the read lets both clients use the same server in a joint step.
!(tcalc:step ((transform serve (read (server $x)) (take (client $x)) (make)))
    "step=one" ((server a) (client a) (client a)))
!(tcalc:step ((transform serve (take (server $x) (client $x)) (make (server $x))))
    "step=one" ((server a) (client a) (client a)))
!(tcalc:step ((transform serve (read (server $x)) (take (client $x)) (make)))
    "step=bag" ((server a) (client a) (client a)))
!(tcalc:step ((transform serve (take (server $x) (client $x)) (make (server $x))))
    "step=bag" ((server a) (client a) (client a)))

; a program MeTTa builds keeps its variables apart: the let renames $x and
; $y, and they stay two variables of the rule
!(let $p ((pair 1 2) (transform second (read (pair $x $y)) (make (got $y)))) (tcalc:outcomes $p "step=one;space=set"))

; a state with an unknown: reading (slot a) decides it
!(tcalc:step ((transform pick (read (slot a)) (make (chosen a)))) "step=one;space=set" ((slot $u)))

; a state is atoms: (step one) here is an atom, not a declaration
!(tcalc:step ((transform a (take (t)) (make (u)))) "step=one" ((step one) (t)))

; a string keeps its characters: the letter r is no carriage return
!(tcalc:step ((transform reads (take (text "r")) (make (letter)))) "step=one" ((text "r")))
!(tcalc:step ((transform reads (take (text "r")) (make (letter)))) "step=one" ((text "\r")))

; a symbol made from a text is one word of the program, or an Error
!(import! &self str)
!(let $name (str:string->symbol "ab") (tcalc:outcomes ((step one) (name $name)) ""))
!(let $name (str:string->symbol "a) (name b")
   (case (tcalc:outcomes ((step one) (name $name)) "") (((Error $s $m) (refused $m)) ($x $x))))

; in each outcome, the atoms a read of the pattern can select
!(tcalc:query ((step one) (space set) (slot $u) (transform pick-a (read (slot a)) (make (chosen a))) (transform pick-b (read (slot b)) (make (chosen b)))) "" (chosen $x))

; programs loaded from files in the three notations: the same race
!(let $p (tcalc:load "tests/tcalc/chr_token_race.chr") (tcalc:outcomes $p "step=one"))
!(let $p (tcalc:load "tests/tcalc/rho_token_race.rho") (tcalc:outcomes $p "step=one"))
!(tcalc:load "tests/tcalc/chr_simpagation.chr")

; refusals are Errors with the runner's message (caught here, since an
; Error at the top level ends the file)
!(case (tcalc:outcomes ((token 1)) "step=sideways") (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:load "tests/tcalc/refused_rho_new.rho") (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:load "tests/tcalc/plans") (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:step ((transform a (take (t)) (make (u)))) "step=one" token) (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:outcomes program "") (((Error $s $m) (refused $m)) ($x $x)))

; A request beyond the work counter must fail, and the next request can
; still use the largest representable allowance.
!(case (tcalc:outcomes ((step one) (token 1)) "budget=18446744073709551616")
    (((Error $s $m) refused) ($other $other)))
!(case (tcalc:outcomes ((step one) (token 1)) "budget=18446744073709551615")
    ((($interpretation (outcome (token $x)) $evidence) (accepted $x)) ($other $other)))

; The profile query uses the same parser and work counter.
!(tcalc:profile-budget "")
!(tcalc:profile-budget "budget=731;internal=presentation")
!(case (tcalc:profile-budget "budget=731,budget=2")
    (((Error $s $m) refused) ($other $other)))
!(tcalc:profile-budget "budget=18446744073709551615")

; A proof for every x has to hold at each x.  Act takes F x to G x only when x
; is not A, so no proof may say it for every x, and one written by hand is not
; accepted either.  Asked about G x, which is never A, the same rule gives one.
(= (for-every-x $x $asked $goal)
   (case (tcalc:outcomes ((step one)
         (result-sort "A" "T") (result-sort "F" "T") (congruence "F" 0 "T") (result-sort "G" "T") (congruence "G" 0 "T")
         (rewrite "Act" (at "T" ("F" $x) ~> ("G" $x) (when (relation "can" (sorts "T") $asked))))
         (object-signature) (mode can (in $p) (out) (sorts "T"))
         (infer ExceptA (($y "T")) (check (apart $y ("A"))) --- (can $y))
         (under (schematic (parameters "x") (premises)) $goal)) "")
     ((((conditional-proof $verdict $work)) (every-x $verdict))
      (($proof (conditional-proof $verdict $work)) (every-x $verdict)) ($other $other))))
!(for-every-x $x $x (prove "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))))
!(for-every-x $x $x (read-proof "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x")) (derivation
    (inference (sequent 0 (arguments ((Free "T") "x")) arguments (context)) 0 (fresh 0 0) (parents) (reads) (members))
    (computed (sequent 1 (arguments "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))) arguments (context)) 1
      (prove "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))
        (witness (rewrite "Act" (at) ("G" ((Free "T") "x")) (premises (judgment 1))))) (parents 1)))))
!(for-every-x $x ("G" $x) (prove "T" ("F" ((Free "T") "x")) ~> ("G" ((Free "T") "x"))))

; A computed step whose sorts are arguments.  The first two choose where the
; step starts and ends, so hop reads an object of A and gives one of B.
!(case (tcalc:outcomes ((step one) (native-binder lam)
      (result-sort "A" "Sort") (result-sort "B" "Sort") (result-sort "X" "A") (result-sort "Z" "B")
      (rewrite "Shift" (at (sorts "A" "B") ("X") ~> ("Z"))) (object-signature)
      (mode hop (in 0 1 2) (out 3) (telescope
        (Pi "Sort" (S. (Pi "Sort" (T. (Pi S (i. (Pi T (j. (result "hop")))))))))) (observe ~>))
      (query hop ("A") ("B") ("X")) (query hop ("B") ("A") ("Z"))) "")
    ((((answer hop $found $evidence) $proof $first $second) ($found $first $second)) ($x $x)))
; T and (T) are one sort in the columns of a relation, whichever way each is
; written, so one table serves both.
!(case (tcalc:outcomes ((step one) (native-binder lam)
      (result-sort "T" "Sort") (result-sort "Z" "T") (result-sort "F" "T") (congruence "F" 0 "T")
      (rewrite "Known" (at "T" ("F" $x) ~> $x (when (relation "known" (sorts "Sort" "T") ("T") $x))))
      (relation-table "known" (sorts "Sort" ("T")) (tuple ("T") ("Z"))) (object-signature)
      (prove "T" ("F" ("Z")) ~> ("Z"))) "")
    ((($proof (proof $verdict $work)) (known $verdict)) ($x $x)))
; The rest of a collection may stay unknown in a proof that both sides are the
; same.  Nothing can take a step out of the unknown part.
!(let $s ((HashBag "T") ("A") (@rest ((Free (HashBag "T")) "tail")))
  (case (tcalc:outcomes ((step one) (native-binder lam) (result-sort "A" "T") (object-signature)
      (under (schematic (parameters "tail") (premises)) (prove (HashBag "T") $s = $s))) "")
    ((($proof (conditional-proof $verdict $work)) (unknown-rest = $verdict)) ($x $x))))
!(let $s ((HashBag "T") ("A") (@rest ((Free (HashBag "T")) "tail")))
  (case (tcalc:outcomes ((step one) (native-binder lam) (result-sort "A" "T") (object-signature)
      (under (schematic (parameters "tail") (premises)) (prove (HashBag "T") $s ~> $s))) "")
    ((((conditional-proof $verdict $work)) (unknown-rest ~> $verdict)) ($x $x))))

; What a rule with binders may do.  An answer leaves out the interpretation.
(= (steps $rules $state)
   (let $report (tcalc:step $rules "step=one" $state) (cdr-atom $report)))
; $u belongs to the state and stands for a closed term, which the text (g x) is not.
!(steps "(transform same (read (Closed $z)) (take (Text (x. (@text $z)))) (make (Same)))"
    ((Closed $u) (Text (x. (g x)))))
; The text of $u is $u itself.
!(case (steps "(transform copy (take (R $u)) (make (Q (x. (@text $u)))))" ((R $u)))
   ((((successor (Q ($x $u))) $finished) copied) ($other $other)))
; An atom that stays is written out once its unknown has a value.
!(steps "(transform name (take (Name (x. (f x)))) (make (Named)))"
    ((Name $u) (Keep (x. (@apply $u x)))))
; The text of (g $u) is g and the text of $u.
!(steps "(transform text (take (Start)) (tell (= $z (g $u)) (= (x. (@text $z)) (x. (g (h x)))))
    (make (Got (x. (@text $u)))))" ((Start)))
!(steps "(transform text (take (Start $u)) (tell (= $z (g $u)))
    (check (= (x. (@text $z)) (x. (g (@text $u))))) (make (Same)))" ((Start $s)))
; The first pattern holds for every $a.  The check is about the $a of the second.
!(steps "(transform late (take (P (@apply (x. f) $a)) (Q $a)) (check (/= $a f)) (make (Got $a)))"
    ((P f) (Q c)))

; An answer may leave open whether there is a step.  It may not deny a step
; that some value of the unknowns gives, nor take one that no value gives.
(= (denied $rules $state)
   (let $answer (steps $rules $state) (== $answer ((stepped (successors 0) (finished true))))))
; $f is c, and $h is (y. c)
!(denied "(transform apply (take (P (x. (@apply $f x))) (Q $f)) (make (Got $f)))"
    ((P (x. (@apply $h x x))) (Q c)))
; $f is d
!(denied "(transform apply (take (P (x. (@apply $f x))) (Q $f)) (check (= $f d)) (make (Got $f)))"
    ((P (x. (@apply d x))) (Q d)))
; (x. (g x)) is the text of no closed $f, and (x. c) is the text of c
!(denied "(transform none (take (P (x. (@apply $f x)))) (absent (D (x. (@text $f)))) (make (Got)))"
    ((P $u) (D (x. (g x)))))
!(denied "(transform none (take (P (x. (@apply $f x)))) (absent (D (x. (@text $f)))) (make (Got)))"
    ((P $u) (D (x. c))))
; $w is (h x) as text, so (g $w) below another binder is no text of a $z
!(let ((stepped (successors $steps) $finished))
      (steps "(transform none (take (Start)) (tell (= $z (g $u)) (= (x. (@text $z)) (x. (g $w)))
        (= (y. (@text $w)) (y. (h y)))) (make (Got (x. (@text $z)))))" ((Start)))
      $steps)
; Both rules match, the second at $f = (y. (z. (g z))), so neither is the only one.
!(let ($interpretation (stepped (successors $steps) $finished))
      (tcalc:step "(transform a (take (A)) (make (B))) (transform b (take (P (x. (@apply $f $f x)))) (make (Got $f)))"
        "step=unique" ((A) (P (x. (g x)))))
      $steps)
; told holds at $f = c, so its absence may not be used.
!(let $report (tcalc:outcomes "(mode told (in $a $b)) (mode untold (in $a $b))
      (infer tell (= $a (x. ($f x))) (= $b $f) --- (told $a $b))
      (infer miss (absent (told $a $b)) --- (untold $a $b))
      (query told (x. (@apply c x)) c) (query untold (x. (@apply c x)) c)" "")
    (collapse (let $wrong (superpose ((queried told refused) (queried untold answered)))
      (let $wrong (superpose $report) $wrong))))
; A query reads atoms with binders too.
!(let ($interpretation $answers $explored)
      (tcalc:query "(F (x. (g x))) (F (x. c)) (F d)" "step=one" (F (x. (@apply $f x)))) $answers)
; Listing the steps of a term asks for judgments about its free names.
!(let $report (tcalc:outcomes "(step one) (result-sort B T) (result-sort V T) (congruence V 0 N)
      (result-sort U T) (congruence U 0 N) (congruence U 1 T)
      (mode two (in $x $y) (out) (sorts T T)) (infer any (($x T) ($y T)) --- (two $x $y))
      (rewrite second (at T (U $n $u) ~> $u (when (relation two (sorts T T) $u (V $n)))))
      (successors T (U ((Free N) b) B))" "")
  (let (successor $term $proof) (superpose $report) $term))
