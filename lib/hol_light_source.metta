; Reads a record of theorems of HOL Light with their proofs, line by line. The grammar of a line is
; langdef/hol_light/HolSyntax.module, which says what its parts mean.
;
;   (hol-record:source-parser)        what reads the lines by the grammar (checker:source-parser)
;   (hol-record:read PARSER LINE N)   what this line, the line N of its record, says: one of the forms below, or why it
;                                     has no tree (checker:read)
;   (hol-record:line LINE)            the same form, found by cutting the line at its signs. This is made for records
;                                     of some hundred megabytes. A line that has no such form is found wrong with
;                                     checker:is-wrong
;   (hol-record:inferences)           the judgments and the inferences that the texts below mention, in the order of
;                                     the module langdef/hol_light/HOLLogic.module, since they are called by their
;                                     places
;
; Terms and proofs are texts for a session of the calculus, with the table hol for types and terms and the label (l ID)
; for a theorem. A HEAD is what a type or a constant is called in the session.
;
;   (TypeVariable N)                 (Type N HEAD (T ...))       (Variable N T)       (Constant N T HEAD)
;   (Terms TEXT)                     (NewType ARITY HEAD)        (NewConstant T HEAD)
;   (Definition ID T VALUE HEAD)     (TypeDefinition ID THEOREM TYPE-HEAD ABS-HEAD REP-HEAD)
;   (Axiom ID (T ...) FORMULA)       (Theorem ID TEXT)           (Named ID NAME)
;   (Part (ID ...))                  (End LINES)
;
; What a proof shows is a formula or an equation between two terms of a type, and the logic has a judgment for each of
; them. Every step says in which scope it stands and what it shows there. So nothing is left out of a proof.
!(import! &self "checker_session.metta")

(= (hol-record:inferences)
   ((theorem equal) (MK_EQ DEST_EQ NONEMPTY REFL TRANS MK_COMB ABS BETA EQ_MP DEDUCT_ANTISYM_RULE)))
; What a type and a constant are called in the session. The logic has three of them itself.
(= (hol-record:type-head $name) (case $name (("bool" "Bool") ("fun" "Fun") ($_ (str:concat "type " $name)))))
(= (hol-record:constant-head $name) (case $name (("=" "Equal") ($_ (str:concat "constant " $name)))))

; ---- By the grammar.
(= (hol-record:source-parser) (checker:source-parser "hol_light/HolSyntax.module" "Records" "HolRecord"))
(= (hol-record:read $parser $line $n)
   (case (checker:read $parser $line $n) (((Tree $tree) (hol-record:said $tree)) ($why $why))))
(= (hol-record:said $tree)
   (case $tree
     (((HolTheorem $id $types $variables $hypotheses $says $scopes $steps $last)
       (let* (($own (hol-record:own-scope $types $variables $hypotheses))
              ($more (map-atom $scopes $s (hol-record:entry $s)))
              ($contexts (cons contexts (append $own $more))) ($at (if (== $own ()) 0 1))
              ($all (append $steps ((HolInference $last $at $says))))
              ($proof (map-atom $all $step (hol-record:shown $step)))
              ($derivation (append (derivation (terms hol) $contexts) $proof))
              ($text (repr (lemma (l $id) $derivation))))
         (Theorem $id $text)))
      ((HolTerms $n $terms)
       (let* (($entries (map-atom $terms $t (hol-record:entry $t)))
              ($text (repr (cons terms (cons hol (cons $n $entries))))))
         (Terms $text)))
      ((HolTypeVariable $n $_name) (TypeVariable $n))
      ((HolVariable $n $type $_name) (Variable $n $type))
      ((HolType $n $types $name) (let $head (hol-record:type-head $name) (Type $n $head $types)))
      ((HolConstant $n $type $name) (let $head (hol-record:constant-head $name) (Constant $n $type $head)))
      ((HolNamed $id $name) (Named $id $name))
      ((HolDefinition $id $type $value $name)
       (let $head (hol-record:constant-head $name) (Definition $id $type $value $head)))
      ((HolNewConstant $type $name) (let $head (hol-record:constant-head $name) (NewConstant $type $head)))
      ((HolNewType $arity $name) (let $head (hol-record:type-head $name) (NewType $arity $head)))
      ((HolTypeDefinition $id $theorem $type $abs $rep)
       (let* (($new (hol-record:type-head $type)) ($to (hol-record:constant-head $abs))
              ($from (hol-record:constant-head $rep)))
         (TypeDefinition $id $theorem $new $to $from)))
      ((HolAxiom $id $types $formula) (Axiom $id $types $formula))
      ((HolPart $theorems) (Part $theorems))
      ((HolEnd $lines) (End $lines)))))
; What a scope has that the theorem itself declares, and what the parts of a line are to the calculus.
(= (hol-record:own-scope $types $variables $hypotheses)
   (let* (($of-types (map-atom $types $t (binding $t "Sort")))
          ($of-variables (map-atom $variables $v (hol-record:entry $v)))
          ($assumed (map-atom $hypotheses $f (hypothesis 0 0 (arguments $f))))
          ($all (append $of-types (append $of-variables $assumed))))
     (if (== $all ()) () (let $scope (cons context (cons 0 $all)) ($scope)))))
(= (hol-record:entry $part)
   (case $part
     (((HolBinding $x $type) (binding $x $type))
      ((HolWithVariable $s $v) (let $binding (hol-record:entry $v) (context $s $binding)))
      ((HolWithHypothesis $s $f) (context $s (hypothesis 0 0 (arguments $f))))
      ((HolApplied $f $x) (construct "Comb" $f $x))
      ((HolAbstraction $type $body) (construct "Abs" (lam $type $body)))
      ((HolBound $k $type) (bound $k $type))
      ((HolFormula $f) (arguments $f))
      ((HolEquation $type $l $r) (arguments $type $l $r)))))
(= (hol-record:shown (HolInference $rule $s $says))
   (let $what (hol-record:entry $says)
     (case $rule
       (((HolAssume $place) (assumption (sequent 0 $what $s) $place))
        ($_ (let (cons $judgment $how) (hol-record:how $rule)
              (cons inference (cons (sequent $judgment $what $s) $how))))))))
; The judgment that a rule shows, and how: by an inference with its number, or by the line of a theorem.
(= (hol-record:how $rule)
   (case $rule
     (((HolFormulaOf $id $values $steps)
       (let* (($line (cons line (cons (l $id) $values))) ($parents (cons parents $steps))) (0 $line $parents)))
      ((HolEquationOf $id $values $steps)
       (let* (($line (cons line (cons (l $id) $values))) ($parents (cons parents $steps))) (1 $line $parents)))
      ((HolMkEq $a) (0 0 (parents $a)))
      ((HolDestEq $a) (1 1 (parents $a)))
      ((HolNonempty $x $type $a) (0 (instance 2 (0 $type)) (fresh $x 1) (parents $a)))
      ((HolRefl) (1 3))
      ((HolTrans $a $b) (1 4 (parents $a $b)))
      ((HolMkComb $a $b) (1 5 (parents $a $b)))
      ((HolAbs $x $a) (1 6 (fresh $x 1) (parents $a)))
      ((HolBeta) (1 7))
      ((HolEqMp $a $b) (0 8 (parents $a $b)))
      ((HolDeductAntisym $a $b) (1 9 (parents $a $b))))))

; ---- By the lines.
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

(= (hol-record:line $line) (hol-record:line-at $line 1))
; Line records contain names as well as numbers. Check the original bytes
; before splitting them, including bytes in names that the proof ignores.
(= (hol-record:line-at $line $n)
   (let* (($start (str:utf8-new strict)) ($decoded (str:utf8-feed $start $line True)))
     (case $decoded
       (((Utf8DecodedV1 $_text $_end) (hol-record:fields $line))
        ((StrRefusedV1 $_call (StrMalformedUtf8V1 $byte)) (checker:no-text $line $n $byte))
        ($_ (NotRead $decoded))))))

(= (hol-record:fields $line)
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
      ((cons "v" (cons $n (cons $type $name)))
       (let* (($k (hol-record:number $n)) ($t (hol-record:number $type)) ($_called (hol-record:name $name)))
         (Variable $k $t)))
      ((cons "b" (cons $n (cons $types $name)))
       (let* (($k (hol-record:number $n)) ($ts (hol-record:numbers $types))
              ($head (hol-record:type-head (hol-record:name $name))))
         (Type $k $head $ts)))
      ((cons "c" (cons $n (cons $type $name)))
       (let* (($k (hol-record:number $n)) ($t (hol-record:number $type))
              ($head (hol-record:constant-head (hol-record:name $name))))
         (Constant $k $t $head)))
      ((cons "a" (cons $n $name))
       (let* (($k (hol-record:number $n)) ($_called (hol-record:name $name))) (TypeVariable $k)))
      ((cons "n" (cons $id $name))
       (let* (($k (hol-record:number $id)) ($called (hol-record:name $name))) (Named $k $called)))
      ((cons "d" (cons $id (cons $value $name)))
       (case (hol-record:numbers $value)
         ((($t $body)
           (let* (($k (hol-record:number $id)) ($head (hol-record:constant-head (hol-record:name $name))))
             (Definition $k $t $body $head)))
          ($_ (hol-record:none-of NoLine $line)))))
      ((cons "k" (cons $type $name))
       (let* (($t (hol-record:number $type)) ($head (hol-record:constant-head (hol-record:name $name))))
         (NewConstant $t $head)))
      ((cons "y" (cons $arity $name))
       (let* (($n (hol-record:number $arity)) ($head (hol-record:type-head (hol-record:name $name))))
         (NewType $n $head)))
      ((cons "w" (cons $id (cons $theorem $pieces)))
       (case (hol-record:names $pieces () ())
         ((($type $abs $rep)
           (let* (($k (hol-record:number $id)) ($th (hol-record:number $theorem))
                  ($new (hol-record:type-head (hol-record:name $type)))
                  ($to (hol-record:constant-head (hol-record:name $abs)))
                  ($from (hol-record:constant-head (hol-record:name $rep))))
             (TypeDefinition $k $th $new $to $from)))
          ($_ (hol-record:none-of NoLine $line)))))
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
; A type definition has three quoted fields. A bar ends a field only
; after its closing quote. Each pair of backslashes escapes itself.
(= (hol-record:names $pieces $open $done)
   (case $pieces
     ((() (if (== $open ()) (reverse $done) ()))
      ((cons $piece $more)
       (let* (($next (cons $piece $open)) ($tail (str:join "" (str:split "\\\\" $piece)))
              ($ends (and (str:ends-with $tail "\"") (not (str:ends-with $tail "\\\"")))))
         (if (and $ends (not (and (== $open ()) (== $piece "\""))))
             (let $name (reverse $next) (hol-record:names $more () (cons $name $done)))
             (hol-record:names $more $next $done)))))))
; A name is a string, and a | in it has cut it. In a string a backslash stands before n, t, r, f, a quotation mark or
; another one, and there is no other quotation mark.
(= (hol-record:name $pieces)
   (let* (($written (str:join "|" $pieces)) ($end (- (str:byte-length $written) 1)))
     (if (and (< 0 $end) (and (str:starts-with $written "\"") (str:ends-with $written "\"")))
         (let* (($inside (str:byte-slice $written 1 $end)) ($signs (< -1 (str:find-index "\\" $inside)))
                ($plain (if $signs (hol-record:without $inside ("\\\\" "\\\"" "\\n" "\\t" "\\r" "\\f")) $inside)))
           (if (and (< (str:find-index "\\" $plain) 0) (< (str:find-index "\"" $plain) 0))
               (if $signs (checker:string-value $written) $inside)
               (hol-record:none-of NoName $written)))
         (hol-record:none-of NoName $written))))
(= (hol-record:without $text $parts)
   (case $parts
     ((() $text)
      ((cons $part $more) (let $less (str:join "" (str:split $part $text)) (hol-record:without $less $more))))))
