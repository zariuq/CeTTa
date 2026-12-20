; Forged inductive blocks. Each is consistent in itself, the recursor says what the wrong
; block would generate, and it breaks one rule. Next to it stands a right one of the same form.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (A) (Const ("A") ()))
(= (P) (Const ("P") ()))
(= (c $name) (Const ($name) ()))
(= (k $name $ctor) (Const ($name $ctor) ()))
(= (type) (Sort (Succ Zero)))
(= (line $e) (typed () $e))
!(assume ("A") 0 (type))
!(assume ("a") 0 (A))
!(assume ("b") 0 (A))
!(assume ("P") 0 (Sort Zero))
!(answers "a name for Type" (collapse (give "def" ("Kind") 0 (Sort (Succ (Succ Zero))) (type))) Accepted)

; ---- The record of a block from its types (Ty C T KS NP NI REC REFL), its constructors
; (Co K T C I NP NF), and its recursors (Re R US T NP NT NM NI K RULES) with their rules
; (Ru K NF RHS). Names are lists of parts.
(= (block-record $nested $types $ctors $recs)
   (let* (($_n (change-state! &nested $nested)) ($all (each-name (firsts $types))) ($ts (each-record $all $types))
          ($cs (each-record $all $ctors)) ($rs (each-record $all $recs)))
     (declare "inductive" ((JsonPair "ctors" (JsonArray $cs)) (JsonPair "recs" (JsonArray $rs)) (JsonPair "types" (JsonArray $ts))))))
(= (firsts $records) (case $records ((() ()) ((cons $x $more) (cons (index-atom $x 1) (firsts $more))))))
(= (each-name $names) (case $names ((() ()) ((cons $x $more) (cons (name $x) (each-name $more))))))
(= (each-record $all $xs)
   (case $xs ((() ()) ((cons $x $more) (let $r (record-of $all $x) (cons (JsonObject $r) (each-record $all $more)))))))
(= (record-of $all $x)
   (case $x
     (((Ty $c $t $ks $np $ni $rec $refl)
       (let* (($n (name $c)) ($i (term $t)) ($ids (each-name $ks)) ($nn (get-state &nested)))
         ((JsonPair "all" (JsonArray $all)) (JsonPair "ctors" (JsonArray $ids)) (JsonPair "isRec" $rec)
          (JsonPair "isReflexive" $refl) (JsonPair "isUnsafe" false) (JsonPair "levelParams" (JsonArray ()))
          (JsonPair "name" $n) (JsonPair "numIndices" $ni) (JsonPair "numNested" $nn) (JsonPair "numParams" $np) (JsonPair "type" $i))))
      ((Co $k $t $c $place $np $nf)
       (let* (($n (name $k)) ($i (term $t)) ($m (name $c)))
         ((JsonPair "cidx" $place) (JsonPair "induct" $m) (JsonPair "isUnsafe" false) (JsonPair "levelParams" (JsonArray ()))
          (JsonPair "name" $n) (JsonPair "numFields" $nf) (JsonPair "numParams" $np) (JsonPair "type" $i))))
      ((Re $r $us $t $np $nt $nm $ni $k $rules)
       (let* (($n (name $r)) ($i (term $t)) ($ps (parameters $us)) ($rs (each-record $all $rules)))
         ((JsonPair "all" (JsonArray $all)) (JsonPair "isUnsafe" false) (JsonPair "k" $k) (JsonPair "levelParams" $ps)
          (JsonPair "name" $n) (JsonPair "numIndices" $ni) (JsonPair "numMinors" $nm) (JsonPair "numMotives" $nt)
          (JsonPair "numParams" $np) (JsonPair "rules" (JsonArray $rs)) (JsonPair "type" $i))))
      ((Ru $k $nf $rhs)
       (let* (($n (name $k)) ($i (term $rhs))) ((JsonPair "ctor" $n) (JsonPair "nfields" $nf) (JsonPair "rhs" $i)))))))

; What becomes of a block whose types have the lines IS and whose constructors are proved by
; FIELDS.
(= (decided $types $ctors $recs $is $fields)
   (let $found (collapse (last-answer $types $ctors $recs $is $fields))
     (case $found ((() (let $_ (change-state! &kernel:asked Nothing) No)) ((cons $x ()) $x)))))
(= (last-answer $types $ctors $recs $is $fields)
   (let* (($_goal (block-record 0 $types $ctors $recs)) ($_block (kernel:hear (Types $is))) ($_g (kernel:hear (Fields $fields ()))))
     (kernel:hear (Proof () () ()))))

; The sort in which a motive ends: every sort, or propositions only.
(= (end $large) (if $large (Sort (Param 0)) (Sort Zero)))
(= (levels $large) (if $large 1 0))

; ---- One constructor with one field: T : Sort S with mk : D -> T. The recursor may be written
; for another field E.
(= (box $t $s $d $e $large $recursive $fields)
   (let* (($T (c $t)) ($mk (k $t "mk")) ($m (Pi $T (end $large))) ($h (Pi $e (App 1 (App $mk 0)))) ($i (line (Sort $s))))
     (decided ((Ty ($t) (Sort $s) (($t "mk")) 0 0 $recursive $recursive)) ((Co ($t "mk") (Pi $d $T) ($t) 0 0 1))
              ((Re ($t "rec") (levels $large) (Pi $m (Pi $h (Pi $T (App 2 0)))) 0 1 1 0 false
                   ((Ru ($t "mk") 1 (Lam $m (Lam $h (Lam $e (App 1 0))))))))
              ($i) ((Fields () $fields ())))))
(= (plain $e) (let $i (line $e) ((Field $i $i None))))
(= (A-box $t $s $d $large) (box $t $s $d $d $large false (plain $d)))
!(answers "data in a type" (collapse (A-box "B1" (Succ Zero) (A) true)) Accepted)
!(answers "data in a proposition" (collapse (A-box "B2" Zero (A) false)) Accepted)
!(answers "a proof in a proposition, which gives everything" (collapse (A-box "B3" Zero (P) true)) Accepted)
!(answers "data in a proposition, which gives everything" (collapse (A-box "F" Zero (A) true)) No)
!(answers "a type in a type" (collapse (A-box "F" (Succ Zero) (type) true)) No)
!(answers "a type in a larger one" (collapse (A-box "B4" (Succ (Succ Zero)) (type) true)) Accepted)
!(answers "a type in a proposition" (collapse (A-box "B5" Zero (type) false)) Accepted)
!(answers "a field of one type, read as one of another" (collapse (box "F" (Succ Zero) (P) (A) true false (plain (A)))) No)
!(answers "the same, where the constructor is right" (collapse (box "F" (Succ Zero) (A) (P) true false (plain (A)))) No)
; T -> A for the type T itself, in the sort Type. H is the line of the variable for T.
(= (into-A)
   (let* (($i (line (type))) ($H (step (Var 0 $i))) ($one (Succ Zero)) ($s (step (Sort (IMax $one $one) $one))))
     (step (Conv $s (typed ($H) (Pi 0 (A)))))))
!(answers "a function from the type, said to be a field without it"
  (collapse (let* (($i (into-A)) ($d (Pi (c "F") (A)))) (box "F" (Succ Zero) $d $d true true ((Field $i $i None))))) No)
!(answers "the same, with a line about another type"
  (collapse (let* (($i (into-A)) ($j (line (A))) ($d (Pi (c "F") (A)))) (box "F" (Succ Zero) $d $d true true ((Field $i $j None)))))
  No)

; A field x : A that is read as one of the type itself, through a line put in by hand that says
; A = T. No steps prove such a line. The record must call the type recursive.
!(let* (($a (known (A))) ($s (known (type))) ($H (kernel:node (Local 0 $s)))) (add-atom &kernel:lines (Line -5 ((Free 0 $H)) $a $H $s)))
(= (read-as-itself $t $recursive)
   (let* (($T (c $t)) ($mk (k $t "mk")) ($m (Pi $T (end true))) ($h (Pi (A) (Pi (App 1 0) (App 2 (App $mk 1))))) ($i (line (type)))
          ($j (line (A))) ($call (App (App (App (Const ($t "rec") ((Param 0))) 2) 1) 0)))
     (decided ((Ty ($t) (type) (($t "mk")) 0 0 $recursive false)) ((Co ($t "mk") (Pi (A) $T) ($t) 0 0 1))
              ((Re ($t "rec") 1 (Pi $m (Pi $h (Pi $T (App 2 0)))) 0 1 1 0 false
                   ((Ru ($t "mk") 1 (Lam $m (Lam $h (Lam (A) (App (App 1 0) $call))))))))
              ($i) ((Fields () ((Field $j -5 (At 0 0 ()))) ())))))
!(answers "a field that is read as recursive in a type that is not" (collapse (read-as-itself "F" false)) No)
!(answers "a field that is read as recursive in a type that is" (collapse (read-as-itself "R1" true)) Accepted)

; ---- One constructor with a function F -> T, where F is E or a function from T: the
; inductive hypothesis is for all y : F. DOM is F with the number of T in place of T.
(= (tree $t $f $dom)
   (let* (($T (c $t)) ($mk (k $t "mk")) ($m (Pi $T (end true))) ($d (Pi $f $T))
          ($h (Pi $d (Pi (Pi $f (App 2 (App 1 0))) (App 2 (App $mk 1))))) ($i (line (type))) ($H (step (Var 0 $i)))
          ($r (k $t "rec")) ($j (typed ($H) (Pi $dom 1)))
          ($call (Lam $f (App (App (App (Const ($t "rec") ((Param 0))) 3) 2) (App 1 0)))))
     (decided ((Ty ($t) (type) (($t "mk")) 0 0 true true)) ((Co ($t "mk") (Pi $d $T) ($t) 0 0 1))
              ((Re ($t "rec") 1 (Pi $m (Pi $h (Pi $T (App 2 0)))) 0 1 1 0 false
                   ((Ru ($t "mk") 1 (Lam $m (Lam $h (Lam $d (App (App 1 0) $call))))))))
              ($i) ((Fields () ((Field $j $j (At 0 1 ()))) ())))))
!(answers "a function into the type" (collapse (tree "T1" (A) (A))) Accepted)
!(answers "a function into the type from functions on it" (collapse (tree "F" (Pi (c "F") (A)) (Pi 0 (A)))) No)

; ---- One constructor without fields of a family T : I -> Type: mk : RESULT, and the minor
; premise is CLAIM. KS are the lines of the index.
(= (family $t $index $result $claim $ks)
   (let* (($T (c $t)) ($m (Pi $index (Pi (App $T 0) (end true)))) ($i (line (Pi $index (type)))))
     (decided ((Ty ($t) (Pi $index (type)) (($t "mk")) 0 1 false false)) ((Co ($t "mk") $result ($t) 0 0 0))
              ((Re ($t "rec") 1 (Pi $m (Pi $claim (Pi $index (Pi (App $T 0) (App (App 3 1) 0))))) 0 1 1 1 false
                   ((Ru ($t "mk") 0 (Lam $m (Lam $claim 0))))))
              ($i) ((Fields () () $ks)))))
(= (at $t $x) (App (c $t) (c $x)))
(= (holds-at $t $x) (App (App 0 (c $x)) (k $t "mk")))
!(answers "a family" (collapse (let $i (line (c "a")) (family "I1" (A) (at "I1" "a") (holds-at "I1" "a") ($i)))) Accepted)
!(answers "a claim at another index" (collapse (let $i (line (c "b")) (family "F" (A) (at "F" "a") (holds-at "F" "b") ($i)))) No)
!(answers "a result without its index" (collapse (family "F" (A) (c "F") (App 0 (k "F" "mk")) ())) No)
!(answers "a result whose index mentions the type"
  (collapse (let* (($t (line (Pi (type) (type)))) ($H (step (Var 0 $t))) ($i (step (App $H (line (A))))) ($x (App (c "F") (A))))
              (family "F" (type) (App (c "F") $x) (App (App 0 $x) (k "F" "mk")) ($i)))) No)

; ---- Two names for one thing. The constructor is called as the recursor.
(= (unit $t $k) (unit-of $t $k (type)))
(= (unit-of $t $k $type)
   (let* (($T (c $t)) ($m (Pi $T (end true))) ($h (App 0 (k $t $k))) ($i (line (type))))
     (decided ((Ty ($t) $type (($t $k)) 0 0 false false)) ((Co ($t $k) $T ($t) 0 0 0))
              ((Re ($t "rec") 1 (Pi $m (Pi $h (Pi $T (App 2 0)))) 0 1 1 0 false ((Ru ($t $k) 0 (Lam $m (Lam $h 0))))))
              ($i) ((Fields () () ())))))
!(answers "a type with one element" (collapse (unit "U1" "mk")) Accepted)
!(answers "a constructor with the name of the recursor" (collapse (unit "F" "rec")) No)

; ---- Lets. They are read with their values in their places, so a wrong one that is not used
; shows only in its claim. No line is given for it here.
(= (with-let $t $a $v)
   (let* (($d (Let $a $v (A))) ($i (line (A)))) (box $t (Succ Zero) $d $d true false ((Field $i $i None)))))
!(answers "a let of a wrong type in the type" (collapse (unit-of "F" "mk" (Let (A) (P) (type)))) No)
!(answers "a let of a wrong type in a field" (collapse (with-let "F" (A) (P))) No)
!(answers "a let, the claim of which is not proved" (collapse (with-let "F" (type) (A))) No)
(= (result-let $t $let)
   (let* (($T (c $t)) ($m (Pi $T (end true))) ($h (App 0 (k $t "mk"))) ($i (line (type))))
     (last-of-let ((Ty ($t) (type) (($t "mk")) 0 0 false false)) ((Co ($t "mk") (if $let (Let (type) (A) $T) $T) ($t) 0 0 0))
              ((Re ($t "rec") 1 (Pi $m (Pi $h (Pi $T (App 2 0)))) 0 1 1 0 false ((Ru ($t "mk") 0 (Lam $m (Lam $h 0))))))
              ($i) ((Fields () () ())))))
(= (last-of-let $types $ctors $recs $is $fields)
   (let* (($_goal (block-record 0 $types $ctors $recs)) ($_block (kernel:hear (Types $is))) ($found (collapse (kernel:hear (Fields $fields ()))))
          ($_ (change-state! &kernel:asked Nothing)))
     (if (== $found ()) No Generated)))
!(answers "a constructor without a let before its result" (collapse (result-let "F" false)) Generated)
!(answers "a let before the result of the constructor" (collapse (result-let "F" true)) No)

; ---- Two constructors without fields.
(= (two $t $s $large)
   (let* (($T (c $t)) ($m (Pi $T (end $large))) ($h (App 0 (k $t "l"))) ($g (App 1 (k $t "r"))) ($i (line (Sort $s))))
     (decided ((Ty ($t) (Sort $s) (($t "l") ($t "r")) 0 0 false false))
              ((Co ($t "l") $T ($t) 0 0 0) (Co ($t "r") $T ($t) 1 0 0))
              ((Re ($t "rec") (levels $large) (Pi $m (Pi $h (Pi $g (Pi $T (App 3 0))))) 0 1 2 0 false
                   ((Ru ($t "l") 0 (Lam $m (Lam $h (Lam $g 1)))) (Ru ($t "r") 0 (Lam $m (Lam $h (Lam $g 0)))))))
              ($i) ((Fields () () ()) (Fields () () ())))))
!(answers "two constructors" (collapse (two "D1" (Succ Zero) true)) Accepted)
!(answers "two proofs of a proposition" (collapse (two "D2" Zero false)) Accepted)
!(answers "two proofs of a proposition that can be told apart" (collapse (two "F" Zero true)) No)

; ---- Two types with one constructor each.
(= (pair-of $t $u $r $s $large)
   (let* (($T (c $t)) ($U (c $u)) ($m (Pi $T (end $large))) ($n (Pi $U (end $large))) ($h (App 1 (k $t "mk"))) ($g (App 1 (k $u "mk")))
          ($i (line (Sort $r))) ($j (line (Sort $s))))
     (decided ((Ty ($t) (Sort $r) (($t "mk")) 0 0 false false) (Ty ($u) (Sort $s) (($u "mk")) 0 0 false false))
              ((Co ($t "mk") $T ($t) 0 0 0) (Co ($u "mk") $U ($u) 0 0 0))
              ((Re ($t "rec") (levels $large) (Pi $m (Pi $n (Pi $h (Pi $g (Pi $T (App 4 0)))))) 0 2 2 0 false
                   ((Ru ($t "mk") 0 (Lam $m (Lam $n (Lam $h (Lam $g 1)))))))
               (Re ($u "rec") (levels $large) (Pi $m (Pi $n (Pi $h (Pi $g (Pi $U (App 3 0)))))) 0 2 2 0 false
                   ((Ru ($u "mk") 0 (Lam $m (Lam $n (Lam $h (Lam $g 0))))))))
              ($i $j) ((Fields () () ()) (Fields () () ())))))
!(answers "two types at once" (collapse (pair-of "M1" "N1" (Succ Zero) (Succ Zero) true)) Accepted)
!(answers "two propositions at once" (collapse (pair-of "M2" "N2" Zero Zero false)) Accepted)
!(answers "two propositions at once that give everything" (collapse (pair-of "F" "G" Zero Zero true)) No)
; The second type has no constructor, so there is one in all.
(= (one-and-none $t $u $s $large)
   (let* (($T (c $t)) ($U (c $u)) ($m (Pi $T (end $large))) ($n (Pi $U (end $large))) ($h (App 1 (k $t "mk"))) ($i (line (Sort $s))))
     (decided ((Ty ($t) (Sort $s) (($t "mk")) 0 0 false false) (Ty ($u) (Sort $s) () 0 0 false false))
              ((Co ($t "mk") $T ($t) 0 0 0))
              ((Re ($t "rec") (levels $large) (Pi $m (Pi $n (Pi $h (Pi $T (App 3 0))))) 0 2 1 0 false
                   ((Ru ($t "mk") 0 (Lam $m (Lam $n (Lam $h 0))))))
               (Re ($u "rec") (levels $large) (Pi $m (Pi $n (Pi $h (Pi $U (App 2 0))))) 0 2 1 0 false ()))
              ($i $i) ((Fields () () ())))))
!(answers "a type next to an empty one" (collapse (one-and-none "O1" "Q1" (Succ Zero) true)) Accepted)
!(answers "a proposition next to an empty one" (collapse (one-and-none "O2" "Q2" Zero false)) Accepted)
!(answers "a proposition next to an empty one that gives everything" (collapse (one-and-none "F" "G" Zero true)) No)
!(answers "two types of different size" (collapse (pair-of "F" "G" (Succ (Succ Zero)) (Succ Zero) true)) No)
!(answers "a type and a proposition" (collapse (pair-of "F" "G" (Succ Zero) Zero true)) No)

; ---- T : Sort S -> Type, a type with a parameter, and a constructor of type K without fields.
; D and E are the type of the parameter as the recursor and its rule write it.
(= (holder $t $s $k $d $e)
   (let* (($T (c $t)) ($mk (k $t "mk")) ($m (Pi (App $T 0) (end true))) ($h (App 0 (App $mk 1))) ($i (line (Pi (Sort $s) (type)))))
     (decided ((Ty ($t) (Pi (Sort $s) (type)) (($t "mk")) 1 0 false false)) ((Co ($t "mk") $k ($t) 0 1 0))
              ((Re ($t "rec") 1 (Pi $d (Pi $m (Pi $h (Pi (App $T 2) (App 2 0))))) 1 1 1 0 false
                   ((Ru ($t "mk") 0 (Lam $e (Lam $m (Lam $h 0)))))))
              ($i) ((Fields () () ())))))
(= (small-holder $t $head $a $d $e) (holder $t (Succ Zero) ($head $a (App (c $t) 0)) $d $e))
!(answers "a type with a parameter" (collapse (small-holder "H1" Pi (type) (type) (type))) Accepted)
!(answers "a constructor whose type is written as a function" (collapse (small-holder "F" Lam (type) (type) (type))) No)
!(answers "a recursor with another type of the parameter" (collapse (small-holder "F" Pi (type) (c "Kind") (type))) No)
!(answers "a rule with another type of the parameter" (collapse (small-holder "F" Pi (type) (type) (c "Kind"))) No)
!(answers "a wrong let in the type of the parameter" (collapse (small-holder "F" Pi (Let (A) (P) (type)) (type) (type))) No)
(= (large-holder $t $s) (holder $t $s (Pi (Sort $s) (App (c $t) 0)) (Sort $s) (Sort $s)))
!(answers "a type with a large parameter" (collapse (large-holder "H2" (Succ (Succ Zero)))) Accepted)

; ---- N : Sort S with mk : C N -> N, nested in a type C of this form, which is in Type. All
; types that belong to a block have to be in one sort.
(= (nested $t $s $cell)
   (let* (($N (c $t)) ($C (App (c $cell) $N)) ($m (Pi $N (end true))) ($n (Pi $C (end true))) ($mk (k $t "mk")) ($one (App (k $cell "mk") $N))
          ($h (Pi $C (Pi (App 1 0) (App 3 (App $mk 1))))) ($g (App 1 $one)) ($i (line (Sort $s))) ($j (line (type)))
          ($H (step (Var 0 $i))) ($x (step (Var 1 $j))) ($at (Const ($t "rec_1") ((Param 0))))
          ($call (App (App (App (App (App $at 4) 3) 2) 1) 0)))
     (nested-decided ((Ty ($t) (Sort $s) (($t "mk")) 0 0 true false)) ((Co ($t "mk") (Pi $C $N) ($t) 0 0 1))
              ((Re ($t "rec") 1 (Pi $m (Pi $n (Pi $h (Pi $g (Pi $N (App 4 0)))))) 0 2 2 0 false
                   ((Ru ($t "mk") 1 (Lam $m (Lam $n (Lam $h (Lam $g (Lam $C (App (App 2 0) $call)))))))))
               (Re ($t "rec_1") 1 (Pi $m (Pi $n (Pi $h (Pi $g (Pi $C (App 3 0)))))) 0 2 2 0 false
                   ((Ru ($cell "mk") 0 (Lam $m (Lam $n (Lam $h (Lam $g 0))))))))
              ($i) ((Fields () ((Field $x $x (At 1 0 ()))) ()) (Fields () () ())) ((Typed ($H) $j)))))
(= (nested-decided $types $ctors $recs $is $fields $containers)
   (let $found (collapse (let* (($_goal (block-record 1 $types $ctors $recs)) ($_block (kernel:hear (Types $is)))
                                ($_g (kernel:hear (Fields $fields $containers)))) (kernel:hear (Proof () () ()))))
     (case $found ((() (let $_ (change-state! &kernel:asked Nothing) No)) ((cons $x ()) $x)))))
!(answers "a type nested in another one" (collapse (nested "V1" (Succ Zero) "H1")) Accepted)
!(answers "a type nested in a smaller one" (collapse (nested "F" (Succ (Succ Zero)) "H2")) No)

; ---- A refused block leaves nothing behind, and the records of the constructors may stand in
; another order than the type lists them.
!(answers "the name of the refused blocks" (collapse (collapse (kernel:constant (kernel:name ("F"))))) ())
!(answers "their constructor" (collapse (collapse (kernel:constant (kernel:name ("F" "mk"))))) ())
(= (swapped $t)
   (let* (($T (c $t)) ($m (Pi $T (end true))) ($h (App 0 (k $t "l"))) ($g (App 1 (k $t "r"))) ($i (line (type))))
     (decided ((Ty ($t) (type) (($t "l") ($t "r")) 0 0 false false))
              ((Co ($t "r") $T ($t) 1 0 0) (Co ($t "l") $T ($t) 0 0 0))
              ((Re ($t "rec") 1 (Pi $m (Pi $h (Pi $g (Pi $T (App 3 0))))) 0 1 2 0 false
                   ((Ru ($t "l") 0 (Lam $m (Lam $h (Lam $g 1)))) (Ru ($t "r") 0 (Lam $m (Lam $h (Lam $g 0)))))))
              ($i) ((Fields () () ()) (Fields () () ())))))
!(answers "records of constructors in another order" (collapse (swapped "W1")) Accepted)
!(summary forged)
