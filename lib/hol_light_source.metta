; Reads a record of theorems of HOL Light with their proofs, line by line.
;
;   (hol-record:line LINE)      what the line says, one of the forms below. Terms and proofs are texts for a
;                               session of the calculus, with the table hol for types and terms and the label
;                               (l ID) for a theorem. A line that has no such form is found wrong with
;                               checker:is-wrong
;   (hol-record:inferences)     the judgments and the inferences that these texts mention, in the order of the
;                               module langdef/hol_light/HOLLogic.module, since they are called by their places
;
; Types and terms are numbered from 1, in one row, and theorems from 1 in another. The fields of a line stand
; between |, the elements of a list between ; and the parts of an element between , and numbers between spaces.
; A NAME is the last field and may have a | in it.
;
;   a|N|NAME               (TypeVariable N)                 the type variable NAME
;   b|N|T T..|NAME         (Type N HEAD (T ...))            the type NAME of these types
;   v|N|T|NAME             (Variable N T)                   a variable of type T
;   c|N|T|NAME             (Constant N T HEAD)              the constant NAME at type T
;   t|N|ITEM;ITEM..        (Terms TEXT)                     terms: e,F X  F applied to X    f,T B  an abstraction
;                                                           over type T    i,K T  the variable of type T that the
;                                                           abstraction binds which has K others inside of it
;   y|ARITY|NAME           (NewType ARITY HEAD)             a type
;   k|T|NAME               (NewConstant T HEAD)             a constant of type T
;   d|ID|T B|NAME          (Definition ID T B HEAD)         a constant of type T that is defined as B, and the
;                                                           theorem ID that it equals B
;   w|ID|TH|TYPE|ABS|REP   (TypeDefinition ID TH HEAD HEAD HEAD)   the type that the theorem TH, P x, defines, with its
;                                                           two functions, and the theorems ID and ID + 1 about them
;   x|ID|T..|F             (Axiom ID (T ...) F)             the axiom F for all types T..
;   p|ID|T..|X T;..|H..|C|SCOPE;..|STEP;..|LAST   (Theorem ID TEXT)   C holds for all types T.. and all variables X
;                                                           of type T, under the hypotheses H.., and its proof
;   n|ID|NAME              (Named ID NAME)                  the theorem ID is called NAME
;   g|ID..                 (Part (ID ...))                  types and terms are numbered anew from here on, and of
;                                                           the theorems before it only these are used
;   z|LINES                (End LINES)                      the record ends, and so many lines stand before
;
; What a proof shows is a formula F or an equation T L R between two terms of type T. The logic has a judgment for
; each of them. The first scope has the types, the variables and the hypotheses of the theorem, if there are any.
; Each SCOPE is a further one: x,S X T has one variable more than the scope S, and h,S,F one hypothesis more. The
; scope 0 has nothing. A STEP ends with the number of its scope and with what it shows there, and names earlier
; steps by their numbers. The steps F and N name the variable of a scope by its place among the type variables and
; the variables of this part of the record: it is behind those of the outer scopes. LAST is the last step without
; its scope and what it shows, which is C in the first scope. So nothing is left out of a proof.
!(import! &self "checker_session.metta")

(= (hol-record:inferences)
   ((theorem equal) (MK_EQ DEST_EQ NONEMPTY REFL TRANS MK_COMB ABS BETA EQ_MP DEDUCT_ANTISYM_RULE)))
; This text has none of the forms that FORMS stands for. It can be long, and its beginning says what it is.
(= (hol-record:none-of $forms $text)
   (let $beginning (str:codepoint-slice $text 0 40) (checker:is-wrong (cons $forms ($beginning)))))
(= (hol-record:step $step)
   (case $step
     ((("I" $id $values $premises $s $f)     ; the theorem ID at these values, a formula
       (str:join "" ("(inference (sequent 0 (arguments " $f ") " $s ") (line (l " $id ") " $values ") (parents "
                     $premises "))")))
      (("J" $id $values $premises $s $e)     ; the same for an equation
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") (line (l " $id ") " $values ") (parents "
                     $premises "))")))
      (("U" $place $s $f)                    ; ASSUME: the entry of the scope at this place, a hypothesis
       (str:join "" ("(assumption (sequent 0 (arguments " $f ") " $s ") " $place ")")))
      (("P" $premises $s $f)                 ; EQ_MP
       (str:join "" ("(inference (sequent 0 (arguments " $f ") " $s ") 8 (parents " $premises "))")))
      (("R" $s $e)                           ; REFL
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 3)")))
      (("Z" $premises $s $e)                 ; DEDUCT_ANTISYM_RULE
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 9 (parents " $premises "))")))
      (("M" $premise $s $f)                  ; MK_EQ: an equation is a formula, too
       (str:join "" ("(inference (sequent 0 (arguments " $f ") " $s ") 0 (parents " $premise "))")))
      (("Q" $premise $s $e)                  ; DEST_EQ: the formula is an equation
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 1 (parents " $premise "))")))
      (("E" $premises $s $e)                 ; MK_COMB
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 5 (parents " $premises "))")))
      (("V" $premises $s $e)                 ; TRANS
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 4 (parents " $premises "))")))
      (("B" $s $e)                           ; BETA
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 7)")))
      (("F" $x $premise $s $e)               ; ABS for the variable X of the premise's scope
       (str:join "" ("(inference (sequent 1 (arguments " $e ") " $s ") 6 (fresh " $x " 1) (parents " $premise "))")))
      (("N" $x $type $premise $s $f)         ; NONEMPTY: X is in the proof only, and every type has a value
       (str:join "" ("(inference (sequent 0 (arguments " $f ") " $s ") (instance 2 (0 " $type ")) (fresh " $x
                     " 1) (parents " $premise "))")))
      ($_ (hol-record:none-of NoStep (str:join "," $step))))))
(= (hol-record:scope $scope)
   (case $scope
     ((("x" $s $x) (str:join "" ("(context " $s " (binding " $x "))")))
      (("h" $s $f) (str:join "" ("(context " $s " (hypothesis 0 0 (arguments " $f ")))")))
      ($_ (hol-record:none-of NoScope (str:join "," $scope))))))
(= (hol-record:term $item)
   (case $item
     ((("e" $parts) (str:join "" ("(construct \"Comb\" " $parts ")")))
      (("f" $parts) (str:join "" ("(construct \"Abs\" (lam " $parts "))")))
      (("i" $parts) (str:join "" ("(bound " $parts ")")))
      ($_ (hol-record:none-of NoTerm (str:join "," $item))))))

(= (hol-record:line $line)
   (case (str:split "|" $line)
     ((("p" $id $types $variables $hypotheses $says $scopes $steps $last)
       (if (hol-record:has-only "0123456789 |,;pxhIJUPRZMQEVBFN" $line)
           (let* (($first (hol-record:first-scope $types $variables $hypotheses))
                  ($others (hol-record:each $scopes hol-record:scope))
                  ($contexts (str:join " " (append $first $others)))
                  ($before (hol-record:each $steps hol-record:step))
                  ($how (str:split "," $last)) ($at (if (== $first ()) "0" "1"))
                  ($end (hol-record:step (append $how ($at $says))))
                  ($proof (str:join " " (append $before ($end)))) ($n (hol-record:number $id))
                  ($text (str:join "" ("(lemma (l " $id ") (derivation (terms hol) (contexts " $contexts ") " $proof
                                       "))"))))
             (Theorem $n $text)) wrong))
      (("t" $n $items)
       (if (hol-record:has-only "0123456789 |,;tefi" $line)
           (let* (($_k (hol-record:number $n)) ($terms (str:join " " (hol-record:each $items hol-record:term)))
                  ($text (str:join "" ("(terms hol " $n " " $terms ")"))))
             (Terms $text)) wrong))
      ((cons "v" (cons $n (cons $type $_name)))
       (let* (($k (hol-record:number $n)) ($t (hol-record:number $type))) (Variable $k $t)))
      ((cons "b" (cons $n (cons $types $name)))
       (let* (($k (hol-record:number $n)) ($ts (hol-record:numbers $types)) ($head (hol-record:type-head $name)))
         (Type $k $head $ts)))
      ((cons "c" (cons $n (cons $type $name)))
       (let* (($k (hol-record:number $n)) ($t (hol-record:number $type)) ($head (hol-record:constant-head $name)))
         (Constant $k $t $head)))
      ((cons "a" (cons $n $_name)) (let $k (hol-record:number $n) (TypeVariable $k)))
      ((cons "n" (cons $id $name))
       (let* (($k (hol-record:number $id)) ($called (str:join "|" $name))) (Named $k $called)))
      ((cons "d" (cons $id (cons $value $name)))
       (case (hol-record:numbers $value)
         ((($t $body)
           (let* (($k (hol-record:number $id)) ($head (hol-record:constant-head $name)))
             (Definition $k $t $body $head)))
          ($_ (hol-record:none-of NoLine $line)))))
      ((cons "k" (cons $type $name))
       (let* (($t (hol-record:number $type)) ($head (hol-record:constant-head $name))) (NewConstant $t $head)))
      ((cons "y" (cons $arity $name))
       (let* (($n (hol-record:number $arity)) ($head (hol-record:type-head $name))) (NewType $n $head)))
      (("w" $id $theorem $type $abs $rep)
       (let* (($k (hol-record:number $id)) ($th (hol-record:number $theorem)) ($new (hol-record:type-head ($type)))
              ($to (hol-record:constant-head ($abs))) ($from (hol-record:constant-head ($rep))))
         (TypeDefinition $k $th $new $to $from)))
      (("x" $id $types $formula)
       (let* (($k (hol-record:number $id)) ($ts (hol-record:numbers $types)) ($f (hol-record:number $formula)))
         (Axiom $k $ts $f)))
      (("g" $ids) (let $theorems (hol-record:numbers $ids) (Part $theorems)))
      (("z" $lines) (let $n (hol-record:number $lines) (End $n)))
      ($_ (hol-record:none-of NoLine $line)))))
(= (hol-record:has-only $characters $line)
   (if (== (str:trim-chars $characters "both" $line) "") true
       (let $_wrong (hol-record:none-of NoLine $line) false)))
; What DO makes of the parts of each element.
(= (hol-record:each $list $do)
   (if (== $list "") () (let $elements (str:split ";" $list) (hol-record:each-of $elements $do))))
(= (hol-record:each-of () $_do) ())
(= (hol-record:each-of (cons $element $more) $do)
   (let* (($parts (str:split "," $element)) ($first ($do $parts)) ($rest (hol-record:each-of $more $do)))
     (cons $first $rest)))
(= (hol-record:first-scope $types $variables $hypotheses)
   (let* (($a (hol-record:enclosed " (binding " $types " " " \"Sort\")"))
          ($x (hol-record:enclosed " (binding " $variables ";" ")"))
          ($h (hol-record:enclosed " (hypothesis 0 0 (arguments " $hypotheses " " "))"))
          ($all (str:join "" ($a $x $h))))
     (if (== $all "") () (let $first (str:join "" ("(context 0" $all ")")) ($first)))))
; The parts of LIST, which SEPARATOR separates, each between BEFORE and AFTER.
(= (hol-record:enclosed $before $list $separator $after)
   (if (== $list "") ""
       (let* (($parts (str:split $separator $list)) ($between (str:concat $after $before))
              ($inside (str:join $between $parts)))
         (str:join "" ($before $inside $after)))))
(= (hol-record:number $text)
   (if (and (not (== $text "")) (== (str:trim-chars "0123456789" "both" $text) "")) (str:string->number $text)
       (hol-record:none-of NoNumber $text)))
(= (hol-record:numbers $list)
   (if (== $list "") () (map-atom (str:split " " $list) $n (hol-record:number $n))))
; What a type and a constant are called in the session. The logic has three of them itself.
(= (hol-record:type-head $name)
   (let $all (str:join "|" $name) (case $all (("bool" "Bool") ("fun" "Fun") ($_ (str:concat "type " $all))))))
(= (hol-record:constant-head $name)
   (let $all (str:join "|" $name) (case $all (("=" "Equal") ($_ (str:concat "constant " $all))))))
