; PeTTa programs as programs of a small language.
;
; The language is put together from the modules in langdef/basis/. A program is
; read as further inferences of it: (= (f PATTERN ...) BODY) is one for the
; judgment call, and says that the value of BODY is an answer of f. The words
; of PeTTa stand for the constructors If, Bind, Superpose and so on, and every
; other expression for Expr. Whether it is a call, the definition decides.
;
; What a function gets for an argument is up to the language. program:passed
; asks its definition: in PeTTa a value v arrives as (Quote v), in HE as v.

; ---- a text as forms ----
; (Read FORMS) with forms and tokens, or (gslt:bad REASON DETAIL). The reader of
; the host takes the text apart. Names and literals stay as they are written. What is
; read already stays as it is.

(= (program:read $text)
   (case $text (((Read $forms) $text) ($_ (program:read-text $text)))))
(= (program:read-text $text)
   (case (syntax:read $text)
     (((Syntax:Document $version $reader $forms)
       (Read (program:each-new "0" (program:read-each (Reader $version $reader) (gslt:tuple-list $forms)))))
      ($fault (gslt:bad "this text cannot be read as a program" $fault)))))
(= (program:read-each $reader LNil) LNil)
(= (program:read-each $reader (LCons (Syntax:Form $names $term) $forms))
   (LCons (program:read-term $reader (program:read-names (gslt:tuple-list $names)) $term) (program:read-each $reader $forms)))
; Every $_ is a variable of its own, "$_ PLACE".
(= (program:new-each $at $form)
   (case $form
     (((token "$_") (token (gslt:format "$_ {}_" $at)))
      ((form $fields) (form (program:each-new $at $fields)))
      ($_1 $form))))
(= (program:each-new $at $forms) (program:each-new-from $at 1 $forms))
(= (program:each-new-from $at $n LNil) LNil)
(= (program:each-new-from $at $n (LCons $form $forms))
   (LCons (program:new-each (gslt:format "{}.{}" $at $n) $form) (program:each-new-from $at (+ $n 1) $forms)))
(= (program:read-names LNil) LNil)
(= (program:read-names (LCons $name $names))
   (LCons (case $name (((Syntax:PlainName $text) (gslt:format "${}" $text)) ($other (gslt:bad "a name of a kind of its own" $other))))
     (program:read-names $names)))
(= (program:read-term $reader $names $term)
   (case $term
     (((Syntax:Expr ((Syntax:Literal ListTag $_))) (token "[]"))
      ((Syntax:Expr $children) (form (program:read-terms $reader $names (gslt:tuple-list $children))))
      ((Syntax:Literal ListTag $_1) (gslt:bad "a list in brackets is no expression of this language" "[...]"))
      ((Syntax:Variable $i) (case (gslt:nth $names $i) (((some $name) (token $name)) ($_2 (gslt:bad "a variable without a name" $i)))))
      ($literal (program:written $reader $literal)))))
(= (program:read-terms $reader $names LNil) LNil)
(= (program:read-terms $reader $names (LCons $term $terms))
   (LCons (program:read-term $reader $names $term) (program:read-terms $reader $names $terms)))
(= (program:written (Reader $version $reader) $literal)
   ; In an expression, because a file of PeTTa has no word by itself.
   (case (syntax:write (Syntax:Document $version $reader ((Syntax:Form () (Syntax:Expr ($literal))))))
     (((Syntax:Fault $why) (gslt:bad "a word that cannot be written as it is read" (case $literal (((Syntax:Literal $kind $_) $kind) ($_1 $literal)))))
      ($text (let* (($written (str:trim $text)) ($end (- (str:char-length $written) 1))) (token (str:char-slice $written 1 $end)))))))


; ---- a form as a term ----
; (Words FUNCTIONS LABELS HOST) says what a program can use: its own functions
; as (Function NAME COUNT), and (Takes NAME KINDS) for each declaration of one with
; Written or Evaluated for each operand, (Answers NAME COUNT) if it answers its
; body as it is written, the constructors of the language, and (Host WORDS
; OWN SAME). WORDS are pairs (WORD CONSTRUCTOR) for its constants, by their notation,
; OWN the functions that it has itself, (Function WORD COUNT), and SAME what CeTTa
; does the same way. VALUES give each variable of the program
; that has a value the term that stands for it, and BOUND holds the variables of
; the let around, nearest first. What has no term here is (gslt:bad REASON
; DETAIL) in its place.

(= (program:made $constructor $fields) (form (LCons (token (repr $constructor)) $fields)))
(= (program:made1 $constructor $a) (program:made $constructor (LCons $a LNil)))
(= (program:made2 $constructor $a $b) (program:made $constructor (LCons $a (LCons $b LNil))))
(= (program:list LNil) (program:made "Nil" LNil))
(= (program:list (LCons $term $terms)) (program:made2 "Cons" $term (program:list $terms)))

; The constructor of a word whose operands are its fields.
(= (program:word $word $count)
   (case ($word $count)
     ((("if" 3) "If") (("if" 2) "IfOnly") (("empty" 0) "Empty") (("once" 1) "Once") (("collapse" 1) "Collapse")
      (("foldall" 3) "Foldall") (("forall" 2) "Forall") (("catch" 1) "Catch") (("transaction" 1) "Transaction") (("alpha-unique" 1) "AlphaUniqueStream") (("trace!" 2) "TraceForm")
      (("test" 2) "TestForm") (("unique" 1) "UniqueStream") ($_ none))))
; union, intersection and subtraction of all answers of two forms. PeTTa has them only
; for two that are written as superpose. (some TERM), or none.
(= (program:two-streams $words $values $bound $word $operands)
   (case (Said $word $operands)
     (((Said "union" (LCons $a (LCons $b LNil))) (program:both-streams $words $values $bound "UnionStream" "UnionSup" $a $b))
      ((Said "intersection" (LCons $a2 (LCons $b2 LNil))) (program:both-streams $words $values $bound "IntersectionStream" "IntersectionSup" $a2 $b2))
      ((Said "subtraction" (LCons $a3 (LCons $b3 LNil))) (program:both-streams $words $values $bound "SubtractionStream" "SubtractionSup" $a3 $b3))
      ($_ none))))
(= (program:both-streams $words $values $bound $all $written $a $b)
   (if (program:has-word? $words $all) (some (program:made2 $all (program:term $words $values $bound $a) (program:term $words $values $bound $b)))
       (if (program:has-word? $words $written)
           (case ((program:written-members $words $values $bound $a) (program:written-members $words $values $bound $b))
             ((((some $x) (some $y)) (some (program:made2 $written $x $y))) ($_ none)))
           none)))
(= (program:written-members $words $values $bound $form)
   (case $form
     (((form (LCons (token "superpose") (LCons (form $all) LNil))) (some (program:made1 "SupLit" (program:list (program:terms $words $values $bound $all)))))
      ((form (LCons (token "superpose") (LCons (token $x) LNil))) (some (program:made1 "SupVar" (program:term $words $values $bound (token $x)))))
      ($_ none))))

; PeTTa reads true and True as one value.
(= (program:constant $host $text)
   (case $text
     (("True" (program:made "True" LNil)) ("true" (program:made "True" LNil))
      ("False" (program:made "False" LNil)) ("false" (program:made "False" LNil))
      ($_ (program:made1 "Lit" (program:literal $host $text))))))
; A name of the program, whatever the language has for such a word.
(= (program:symbol $name) (program:made1 "Lit" (program:made1 "Symbol" (token (repr $name)))))
; A constant in a program that uses it.
(= (program:used-constant (Words $functions $labels $host) $text)
   (if (if (program:other-number? $text) (not (gslt:member "Float" $labels)) False) (gslt:bad "this language has only integers" $text)
       (if (and (program:integer? $text) (not (gslt:member "Int" $labels))) (gslt:bad "this language has no integers" $text)
           ; In a language without strings a text is a word like any other.
           (if (and (str:starts-with $text "\"") (gslt:member "Str" $labels)) (program:made1 "Lit" (program:made1 "Str" (token $text))) (program:constant $host $text)))))
; 1.5, but neither 2 nor the word 2nd.
(= (program:other-number? $text)
   (if (program:integer? $text) False
       (if (or (str:is-all-in digit (str:char-slice $text 0 1)) (program:digit-second? $text)) (let $value (parse $text) (== (get-type $value) Number)) False)))
(= (program:digit-second? $text)
   (if (if (str:starts-with $text "-") (> (str:char-length $text) 1) False) (let $second (str:char-slice $text 1 2) (str:is-all-in digit $second)) False))
(= (program:literal (Host $words $own $same) $text)
   (if (program:integer? $text) (program:made1 "Int" (program:integer (str:string->number $text)))
   (if (program:other-number? $text) (program:made1 "Float" (program:float (str:string->number $text)))
       (case (gslt:lookup-type $words $text)
         (((some $constructor) (program:made $constructor LNil))
          (none (program:made1 "Symbol" (token (repr $text)))))))))
; A number with a point as langdef/basis/Floats.module has it: its sign, 53
; binary digits and an exponent. To double or halve it is exact.
(= (program:float $number)
   (let $text (repr $number)
     (if (== $number 0) (program:made (if (str:starts-with $text "-") "fNegZero" "fZero") LNil)
         (let* (($size (if (< $number 0) (- 0 $number) $number)) ((Scaled $whole $exponent) (program:scaled $size 0)))
           (program:made "fFinite"
             (LCons (program:made (if (< $number 0) "fMinus" "fPlus") LNil)
               (LCons (let (form (LCons $_ (LCons $digits LNil))) (program:integer (trunc-math $whole)) $digits) (LCons (program:integer $exponent) LNil))))))))
(= (program:scaled $size $exponent)
   (if (>= $size 9007199254740992) (program:scaled (/ $size 2.0) (+ $exponent 1))
       (if (< $size 4503599627370496) (if (> $exponent -1074) (program:scaled (* $size 2.0) (- $exponent 1)) (Scaled $size $exponent)) (Scaled $size $exponent))))
(= (program:integer? $text)
   (let $digits (if (str:starts-with $text "-") (str:char-slice $text 1 (str:char-length $text)) $text)
     (if (== $digits "") False (str:is-all-in digit $digits))))
(= (program:integer $n)
   (if (== $n 0) (program:made "zZero" LNil)
       (if (> $n 0) (program:made1 "zPos" (program:digits $n)) (program:made1 "zNeg" (program:digits (- 0 $n))))))
(= (program:digits $n)
   (if (== $n 0) (program:made "Zero" LNil)
       (let $last (% $n 2) (program:made1 (if (== $last 0) "Even" "Odd") (program:digits (/ (- $n $last) 2))))))

(= (program:term $words $values $bound $form)
   (case $form
     (((token $text)
       (case (gslt:index-of $text $bound 0)
         (((some $i) (petta:form1 "idx" (petta:number $i)))
          (none
           (if (petta:formal? $text)
               (case (gslt:lookup-type $values $text) (((some $term) $term) (none (gslt:bad "a variable that has no value here" $text))))
               (program:used-constant $words $text))))))
      ((form (LCons (token $word) $operands)) (program:expression $words $values $bound $word $operands))
      ((form $fields) (program:made1 "Expr" (program:list (program:given $words $values $bound $fields))))
      ($_ $form))))
(= (program:terms $words $values $bound LNil) LNil)
(= (program:terms $words $values $bound (LCons $form $forms))
   (LCons (program:term $words $values $bound $form) (program:terms $words $values $bound $forms)))
; The body of an equation. A name that has no value from outside is the variable of
; one binder, or an unknown of the form that has all its places, (@some $x FORM).
; See variables.metta.
(= (program:body $words $values $form)
   (program:term $words $values LNil (variable:settled $words (program:names-of $values) $form)))
(= (program:names-of LNil) LNil)
(= (program:names-of (LCons ($name $term) $rest)) (LCons $name (program:names-of $rest)))
; What program:data-heads has to know: the functions that apply an operand, and
; those that take one as it is written.
(= (program:applying (Words $functions $labels (Host $words $own $same))) (gslt:append $functions $same))
(= (program:has-word? (Words $functions $labels $host) $constructor) (gslt:member $constructor $labels))
; A form that is not evaluated: every word in it is a name.
(= (program:data $words $values $bound $form)
   (case $form
     (((form $fields) (program:made1 "Expr" (program:list (program:each-data $words $values $bound $fields))))
      ($token (program:term $words $values $bound $token)))))
(= (program:each-data $words $values $bound LNil) LNil)
(= (program:each-data $words $values $bound (LCons $form $forms))
   (LCons (program:data $words $values $bound $form) (program:each-data $words $values $bound $forms)))
; A term with a constructor that stands for WORD.
(= (program:said (Words $functions $labels $host) $word $constructor $fields)
   (if (gslt:member $constructor $labels) (program:made $constructor $fields)
       (gslt:bad "this language does not have the word" $word)))
(= (program:expression $words $values $bound $word $operands)
   (case (if (program:plain-word? $words $word) Plain (Said $word $operands))
     (((Said "let" (LCons (token $x) (LCons $value (LCons $body LNil))))
       (if (program:new? $values $bound $x)
           (program:said $words "let" "Bind"
             (LCons (program:term $words $values $bound $value) (LCons (program:scope $words $values $bound $x $body) LNil)))
           (program:matched $words $values $bound (token $x) $value $body)))
      ((Said "let" (LCons $pattern (LCons $value3 (LCons $body3 LNil))))
       (program:matched $words $values $bound $pattern $value3 $body3))
      ((Said "|->" (LCons (form $parameters) (LCons $body6 LNil))) (program:lambda $words $values $bound $parameters $body6))
      ; (map-atom LIST $x BODY) has its variable and its body as a lambda, and so
      ; have the two others. They are words of their own where the language says so.
      ((Said "map-atom" (LCons $list1 (LCons (token $x1) (LCons $body7 LNil)))) (program:with-lambda $words $values $bound (program:with-body $words "map-atom") (LCons $list1 LNil) (LCons (token $x1) LNil) $body7))
      ((Said "filter-atom" (LCons $list2 (LCons (token $x2) (LCons $body8 LNil)))) (program:with-lambda $words $values $bound (program:with-body $words "filter-atom") (LCons $list2 LNil) (LCons (token $x2) LNil) $body8))
      ((Said "foldl-atom" (LCons $list3 (LCons $first3 (LCons (token $a3) (LCons (token $x3) (LCons $body9 LNil))))))
       (program:with-lambda $words $values $bound (program:with-body $words "foldl-atom") (LCons $list3 (LCons $first3 LNil)) (LCons (token $a3) (LCons (token $x3) LNil)) $body9))
      ((Said "chain" (LCons $value5 (LCons $pattern5 (LCons $body5 LNil))))
       (program:expression $words $values $bound "let" (LCons $pattern5 (LCons $value5 (LCons $body5 LNil)))))
      ((Said "let*" (LCons (form $pairs) (LCons $body2 LNil)))
       (if (program:plain-pairs? $values $bound $pairs)
           (program:said $words "let*" "LetStar" (LCons (program:bindings $words $values $bound $pairs $body2) LNil))
           (program:term $words $values $bound (program:nested-lets $pairs $body2))))
      ((Said "case" (LCons $value4 (LCons (form $arms) LNil)))
       (program:said $words "case" "Case" (LCons (program:term $words $values $bound $value4) (LCons (program:arms $words $values $bound $arms) LNil))))
      ((Said "superpose" (LCons (token $list) LNil))
       (program:said $words "superpose of a value" "Members" (LCons (program:term $words $values $bound (token $list)) LNil)))
      ; What eval runs is a term itself where the text says all of it. The host that
      ; runs the whole language has its own eval.
      ((Said "eval" (LCons $written LNil))
       (if (or (program:whole? $words) (not (== (petta:formals $written) LNil)))
           (program:said $words "eval" "Eval" (LCons (program:data $words $values $bound $written) LNil))
           (program:term $words $values $bound $written)))
      ((Said "with_mutex" (LCons $lock (LCons $body10 LNil)))
       (program:said $words "with_mutex" "WithMutex" (LCons (program:data $words $values $bound $lock) (LCons (program:term $words $values $bound $body10) LNil))))
      ((Said "quote" (LCons $quoted LNil)) (program:said $words "quote" "Data" (LCons (program:data $words $values $bound $quoted) LNil)))
      ((Said "match" (LCons $space (LCons $atom (LCons $body4 LNil)))) (program:atoms-asked $words $values $bound $space $atom $body4))
      ((Said "add-atom" (LCons $space2 (LCons $atom2 LNil)))
       (program:said $words "add-atom" "AddAtom" (LCons (program:term $words $values $bound $space2) (LCons (program:data $words $values $bound $atom2) LNil))))
      ((Said "add-atoms" (LCons $space5 (LCons $atoms5 LNil)))
       (program:said $words "add-atoms" "AddAtoms" (LCons (program:term $words $values $bound $space5) (LCons (program:data $words $values $bound $atoms5) LNil))))
      ((Said "add-atom-nodup" (LCons $space6 (LCons $atom6 LNil)))
       (program:said $words "add-atom-nodup" "AddAtomNodup" (LCons (program:term $words $values $bound $space6) (LCons (program:data $words $values $bound $atom6) LNil))))
      ((Said "unify" (LCons $left (LCons $pattern6 (LCons $yes (LCons $no LNil)))))
       (case (program:taken-apart $words $values $bound LNil $pattern6)
         (((Pattern $taken6 $names6)
           (program:said $words "unify" "UnifyForm"
             (LCons (program:data $words $values $bound $left) (LCons $taken6 (LCons (program:under $words $values $bound $names6 $yes) (LCons (program:term $words $values $bound $no) LNil))))))
          ($bad6 $bad6))))
      ((Said "remove-atom" (LCons $space3 (LCons $atom3 LNil)))
       (program:said $words "remove-atom" "RemoveAtom" (LCons (program:term $words $values $bound $space3) (LCons (program:data $words $values $bound $atom3) LNil))))
      ((Said "@some" (LCons (token $unknown) (LCons $inside LNil)))
       (program:said $words "a variable without a value" "Some" (LCons (program:scope $words $values $bound $unknown $inside) LNil)))
      ((Said "forall" (LCons $generator2 (LCons $holds LNil))) (program:gone-over $words $values $bound $generator2 $holds))
      ((Said "foldall" (LCons $step (LCons $generator (LCons $first LNil)))) (program:folded $words $values $bound $step $generator $first))
      ((Said "progn" $series) (program:said $words "progn" "Progn" (LCons (program:list (program:terms $words $values $bound $series)) LNil)))
      ((Said "prog1" $series2) (program:said $words "prog1" "Prog1" (LCons (program:list (program:terms $words $values $bound $series2)) LNil)))
      ((Said "hyperpose" (LCons (token $list4) LNil))
       (program:said $words "hyperpose of a value" "HyperposeList" (LCons (program:term $words $values $bound (token $list4)) LNil)))
      ((Said "hyperpose" (LCons (form $all4) LNil))
       (program:said $words "hyperpose" "Hyperpose" (LCons (program:list (program:terms $words $values $bound $all4)) LNil)))
      ((Said "superpose" (LCons (form $all) LNil))
       (program:said $words "superpose" "Superpose" (LCons (program:list (program:terms $words $values $bound $all)) LNil)))
      ($_
       (case (if (program:plain-word? $words $word) none (program:word $word (gslt:length $operands)))
         ((none
           (case (program:two-streams $words $values $bound $word $operands)
             (((some $streams) $streams)
              ($_0
               (case (if (petta:formal? $word) fine (program:usable $words $word (gslt:length $operands)))
                 (((gslt:bad $why $what) (gslt:bad $why $what))
                  (excess (program:made2 "Excess" (program:symbol $word) (program:list (program:terms $words $values $bound $operands))))
                  ($_1 (program:made1 "Expr" (program:list (LCons (program:term $words $values $bound (token $word)) (program:given $words $values $bound $operands)))))))))))
          ($constructor (program:said $words $word $constructor (program:terms $words $values $bound $operands)))))))))
; PeTTa folds over a let or a match as a whole. The operands of a call have their
; values before: (foldall F (g X) I) is (let $given X (foldall F (g $given) I)).
(= (program:folded $words $values $bound $step $generator $first)
   (let $whole (program:said $words "foldall" "Foldall" (program:terms $words $values $bound (LCons $step (LCons $generator (LCons $first LNil)))))
     (case $generator
       (((form (LCons $head $fields))
         (if (case $head (((token $word) (gslt:member $word (LCons "let" (LCons "let*" (LCons "match" LNil))))) ($_ False))) $whole
             (if (case $head (((token $word2) (program:folds-nothing? $word2)) ($_1 False))) (gslt:bad "PeTTa folds over a call, a let or a match" (gslt:transform-text $generator))
                 (let (Taken $pairs $call) (program:taken-first $words 1 $generator)
                   (if (== $pairs LNil) $whole
                       (program:term $words $values $bound
                         (program:nested-lets $pairs (form (LCons (token "foldall") (LCons $step (LCons (form $call) (LCons $first LNil))))))))))))
        ($_2 (gslt:bad "PeTTa folds over a call, a let or a match" (gslt:transform-text $generator)))))))
; forall goes over the answers of a call. superpose takes its operand by its value
; there, in contrast to everywhere else.
(= (program:gone-over $words $values $bound $generator $holds)
   (case $generator
     (((form (LCons $head $fields))
       (if (case $head (((token $word) (or (gslt:member $word (LCons "let" (LCons "let*" (LCons "match" LNil)))) (program:folds-nothing? $word))) ($_ False)))
           (gslt:bad "PeTTa goes over the answers of a call" (gslt:transform-text $generator))
           (let $now (if (== $head (token "superpose"))
                         (let (Taken $pairs $call) (program:taken-first $words 1 $generator) (program:nested-lets $pairs (form $call))) $generator)
             (program:said $words "forall" "Forall" (program:terms $words $values $bound (LCons $now (LCons $holds LNil)))))))
      ($_1 (gslt:bad "PeTTa goes over the answers of a call" (gslt:transform-text $generator))))))
(= (program:folds-nothing? $word)
   (gslt:member $word
     (gslt:tuple-list (quote ("if" "case" "chain" "progn" "prog1" "once" "collapse" "quote" "|->" "catch" "foldall" "forall" "hyperpose" "with_mutex" "transaction" "eval" "cut" "sealed" "switch")))))
(= (program:taken-first $words $n (form LNil)) (Taken LNil LNil))
(= (program:taken-first $words $n (form (LCons $field $fields)))
   (let (Taken $pairs $call) (program:taken-first $words (+ $n 1) (form $fields))
     (if (program:quiet? $words $field) (Taken $pairs (LCons $field $call))
         (let $given (token (gslt:format "$given {}" $n)) (Taken (LCons (form (LCons $given (LCons $field LNil))) $pairs) (LCons $given $call))))))
; Whether this form calls nothing.
(= (program:quiet? $words $form)
   (case $form
     (((token $_) True)
      ((form (LCons (token $word) $fields))
       (if (or (or (== $word "quote") (== $word "|->")) (== $word "@written")) True
           (if (or (or (petta:formal? $word) (program:host-word? $word)) (or (program:defined-in? $words $word) (not (== (program:operands-of $words $word) LNil)))) False
               (program:all-quiet? $words $fields))))
      ((form $fields2) (program:all-quiet? $words $fields2)))))
(= (program:all-quiet? $words LNil) True)
(= (program:all-quiet? $words (LCons $form $forms)) (if (program:quiet? $words $form) (program:all-quiet? $words $forms) False))
; The operands of a call.
(= (program:given $words $values $bound LNil) LNil)
(= (program:given $words $values $bound (LCons $form $forms))
   (LCons (case $form (((form (LCons (token "@written") (LCons $written LNil))) (program:data $words $values $bound $written)) ($_ (program:term $words $values $bound $form))))
     (program:given $words $values $bound $forms)))
; How a function takes COUNT operands, by the declaration for as many. With fewer
; than the function takes it is the beginning of a longer one.
(= (program:kinds-for (Words $functions $labels (Host $words $own $same)) $word $count) (program:kinds-among (gslt:append $functions $own) $word $count))
; What the definition says of its own words, as (Takes WORD KINDS).
(= (program:own-kinds $words LNil) LNil)
(= (program:own-kinds $words (LCons (Clause $inputs $tree) $rest))
   (let $more (program:own-kinds $words $rest)
     (case ($inputs $tree)
       ((((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) LNil)) LNil))) $_) (Leaf $kinds))
         (case (program:word-for $constructor $words) (((some $word) (LCons (Takes $word (program:kinds-in $kinds)) $more)) ($_1 $more))))
        ($_2 $more)))))
(= (program:kinds-in $kinds)
   (case $kinds
     (((form (LCons (token "\"Written\"") (LCons $more LNil))) (LCons Written (program:kinds-in $more)))
      ((form (LCons (token "\"Evaluated\"") (LCons $more2 LNil))) (LCons Evaluated (program:kinds-in $more2)))
      ($_ LNil))))
; Whether a word that PeTTa has a form for is a function of this language, as if and
; quote in HE.
(= (program:plain-word? (Words $functions $labels (Host $words $own $same)) $word)
   (if (if (== $word "if") (not (gslt:member "If" $labels)) (== $word "quote")) (not (== (gslt:lookup-type $words $word) none))
       (case (program:form-of $word) ((none False) ($form (not (gslt:member $form $labels)))))))
; Others that only some languages have as a form.
(= (program:form-of $word) (case $word (("unify" "UnifyForm") ("test" "TestForm") ("unique" "UniqueStream") ($_ none))))
(= (program:kinds-among $functions $word $count)
   (case (program:taken-by $functions $word $count True)
     (((some $kinds) $kinds)
      ($_ (if (gslt:member $count (program:counts-of $word $functions)) LNil
              (case (program:taken-by $functions $word $count False) (((some $longer) (program:first-kinds $count $longer)) ($_1 LNil))))))))
; How ((f a) b) takes b.
(= (program:kinds-after $words $head $count)
   (case $head
     (((form (LCons (token $word) $operands))
       (if (petta:formal? $word) LNil (let $size (gslt:length $operands) (program:without-first $size (program:kinds-for $words $word (+ $size $count))))))
      ((form (LCons $inner $operands2)) (let $size2 (gslt:length $operands2) (program:without-first $size2 (program:kinds-after $words $inner (+ $size2 $count)))))
      ($_ LNil))))
(= (program:without-first $count $kinds) (if (== $count 0) $kinds (case $kinds (((LCons $kind $more) (program:without-first (- $count 1) $more)) ($_ LNil)))))
(= (program:taken-by LNil $word $count $exact) none)
(= (program:taken-by (LCons $entry $rest) $word $count $exact)
   (case $entry
     (((Takes $name $kinds)
       (if (if (== $name $word) (let $size (gslt:length $kinds) (if $exact (== $size $count) (> $size $count))) False) (some $kinds) (program:taken-by $rest $word $count $exact)))
      ($_ (program:taken-by $rest $word $count $exact)))))
(= (program:first-kinds $count $kinds) (if (== $count 0) LNil (let (LCons $kind $more) $kinds (LCons $kind (program:first-kinds (- $count 1) $more)))))
(= (program:with-body (Words $functions $labels (Host $words $own $same)) $word)
   (let $its-own (str:concat "@" $word) (case (gslt:lookup-type $words $its-own) (((some $_) $its-own) (none $word)))))
(= (program:with-lambda $words $values $bound $word $operands $parameters $body)
   (let (Parameters $names $inside) (program:compared $values $bound 1 $parameters $body)
     (program:expression $words $values $bound $word (gslt:append $operands (LCons (petta:form2 "|->" (form $names) $inside) LNil)))))
; Each member is compared with a name that has a value here.
(= (program:compared $values $bound $n LNil $body) (Parameters LNil $body))
(= (program:compared $values $bound $n (LCons (token $x) $rest) $body)
   (let (Parameters $names $inside) (program:compared $values $bound (+ $n 1) $rest $body)
     (if (program:new? $values $bound $x) (Parameters (LCons (token $x) $names) $inside)
         (let $given (token (gslt:format "$given {}_" $n)) (Parameters (LCons $given $names) (petta:form3 "let" (token $x) $given $inside))))))
; (|-> ($x ($a $b)) BODY): each parameter is a new variable, and a let takes one
; apart that is a pattern. Its variables are new too, whatever is around it.
(= (program:lambda $words $values $bound $parameters $body)
   (let (Parameters $names $inside) (program:parameters 1 $parameters $body)
     (program:said $words "|->" "Lambda"
       (LCons (program:arity (gslt:length $names)) (LCons (program:lambda-body $words $values $bound $names $inside) LNil)))))
(= (program:parameters $n LNil $body) (Parameters LNil $body))
(= (program:parameters $n (LCons $parameter $rest) $body)
   (let (Parameters $names $inside) (program:parameters (+ $n 1) $rest $body)
     (if (case $parameter (((token $x) (if (petta:formal? $x) (not (gslt:member $x $names)) False)) ($_ False)))
         (let (token $x) $parameter (Parameters (LCons $x $names) $inside))
         (let* (($given (gslt:format "$given {}_" $n)) ($new (program:own-variables $n (gslt:filter-out (gslt:dedup (petta:formals $parameter)) $names))))
           (Parameters (LCons $given $names) (petta:form3 "let" (code:put $new $parameter) (token $given) (code:put $new $inside)))))))
(= (program:own-variables $n LNil) LNil)
(= (program:own-variables $n (LCons $x $xs)) (LCons ($x (token (gslt:format "{} {}_" (unfold:own-name $x) $n))) (program:own-variables $n $xs)))
(= (program:lambda-body $words $values $bound LNil $body) (program:made1 "LamNow" (program:term $words $values $bound $body)))
(= (program:lambda-body $words $values $bound (LCons $x $names) $body)
   (program:made1 "LamBind" (petta:form2 "binding:scope" (program:lambda-body $words $values (LCons $x $bound) $names $body) (token (unfold:own-name $x)))))
; (match SPACE (, P Q) BODY) is one match inside of the other. The space is
; evaluated once.
(= (program:atoms-asked $words $values $bound $space $pattern $body)
   (case ($space $pattern)
     ((($_ (form (LCons (token ",") (LCons $only LNil)))) (program:atoms-asked $words $values $bound $space $only $body))
      (((form $fields) (form (LCons (token ",") $_1)))
       (program:said $words "let" "Bind"
         (LCons (program:term $words $values $bound $space)
           (LCons (petta:form1 "binding:scope" (program:atoms-asked $words $values (LCons "$(space)" $bound) (token "$(space)") $pattern $body)) LNil))))
      (($_2 (form (LCons (token ",") (LCons $first $more))))
       (program:atoms-asked $words $values $bound $space $first (petta:form3 "match" $space (form (LCons (token ",") $more)) $body)))
      ($_3
       (case (program:taken-apart (Atom $words) $values $bound LNil $pattern)
         (((Pattern $taken $names)
           (program:said $words "match" "MatchSpace"
             (LCons (program:term $words $values $bound $space) (LCons $taken (LCons (program:under $words $values $bound $names $body) LNil)))))
          ($bad $bad)))))))
; A let gives its variable a value, so it has to be a new one.
(= (program:scope $words $values $bound $x $body)
   (if (not (petta:formal? $x)) (gslt:bad "a let over no variable" $x)
       (if (or (gslt:member $x $bound) (not (== (gslt:lookup-type $values $x) none))) (gslt:bad "a let over a variable that has a value" $x)
           (petta:form2 "binding:scope" (program:term $words $values (LCons $x $bound) $body) (token (unfold:own-name $x))))))
(= (program:bindings $words $values $bound LNil $body)
   (program:made1 "BindDone" (program:term $words $values $bound $body)))
(= (program:bindings $words $values $bound (LCons $pair $pairs) $body)
   (case $pair
     (((form (LCons (token $x) (LCons $value LNil)))
       (if (or (not (petta:formal? $x)) (or (gslt:member $x $bound) (not (== (gslt:lookup-type $values $x) none))))
           (gslt:bad (if (petta:formal? $x) "a let over a variable that has a value" "no term yet for a let with a pattern") $x)
           (program:made2 "BindNext" (program:term $words $values $bound $value)
             (petta:form2 "binding:scope" (program:bindings $words $values (LCons $x $bound) $pairs $body) (token (unfold:own-name $x))))))
      ($_ (gslt:bad "no term yet for a let with a pattern" $pair)))))
(= (program:new? $values $bound $x)
   (if (petta:formal? $x) (if (gslt:member $x $bound) False (== (gslt:lookup-type $values $x) none)) False))

; ---- patterns ----
; (Pattern TERM NAMES) with the new variables of a pattern in the order in which
; they stand there. A variable that has a value already is compared. One that
; stands there again is (again NAME): another variable that has to have the same
; value. In a pattern for the atoms of a space, with (Atom WORDS), every word is
; a name.
(= (program:taken-apart $words $values $bound $names $form)
   (case $form
     (((token $text)
       (if (petta:formal? $text)
           (if (gslt:member $text $names) (Pattern (program:made "New" LNil) (gslt:append $names (LCons (again $text) LNil)))
               (if (or (gslt:member $text $bound) (not (== (gslt:lookup-type $values $text) none)))
                   (Pattern (program:made1 "Is" (program:term (program:plain-words $words) $values $bound (token $text))) $names)
                   (Pattern (program:made "New" LNil) (gslt:append $names (LCons $text LNil)))))
           (Pattern (program:made1 "Is" (program:used-constant (program:plain-words $words) $text)) $names)))
      ((form (LCons (token "@data") (LCons $quoted LNil))) (program:taken-apart (Atom (program:plain-words $words)) $values $bound $names $quoted))
      ((form $fields)
       (case (program:parts-of $words $values $bound $names $fields)
         (((Pattern $parts $now) (Pattern (program:made1 "Parts" $parts) $now)) ($bad $bad))))
      ($_ $form))))
(= (program:all-taken-apart $words $values $bound $names LNil) (Pattern (program:made "NoPatterns" LNil) $names))
; (cons FIRST REST) is an expression with these first and other elements.
; PeTTa calls a function also in a pattern, and the definition does not.
(= (program:plain-words $words) (case $words (((Atom $inner) $inner) ($_ $words))))
(= (program:parts-of $words $values $bound $names $fields)
   (case ($words $fields)
     ((((Atom $_1) $_2) (program:all-taken-apart $words $values $bound $names $fields))
      (($_3 (LCons (token "cons") (LCons $head (LCons $tail LNil)))) (program:head-and-tail $words $values $bound $names $head $tail))
      ($_ (if (program:call? $words $fields) (gslt:bad "a call in a pattern" (gslt:transform-text (form $fields)))
              (program:all-taken-apart $words $values $bound $names $fields))))))
; Under quote is data. A language that keeps calls takes no pattern for one.
(= (program:keeps? $words) (case $words (((Atom $inner) (program:keeps? $inner)) ((Words $functions $labels (Host $w $own $same)) (gslt:member Keeps $same)))))
(= (program:call? $words $fields)
   (case (if (program:keeps? $words) LNil $fields)
     (((LCons (token $word) $_) (if (or (petta:formal? $word) (== $word "quote")) False (if (program:host-word? $word) True (or (not (== (program:operands-of $words $word) LNil)) (program:defined-in? $words $word)))))
      ($_1 False))))
(= (program:head-and-tail $words $values $bound $names $head $tail)
   (case (program:taken-apart $words $values $bound $names $head)
     (((Pattern $first $now)
       (case (program:taken-apart $words $values $bound $now $tail)
         (((Pattern $rest $last) (Pattern (program:made2 "MorePatterns" $first (program:made1 "Rest" $rest)) $last)) ($bad $bad))))
      ($bad2 $bad2))))
(= (program:all-taken-apart $words $values $bound $names (LCons $form $forms))
   (case (program:taken-apart $words $values $bound $names $form)
     (((Pattern $first $now)
       (case (program:all-taken-apart $words $values $bound $now $forms)
         (((Pattern $more $last) (Pattern (program:made2 "MorePatterns" $first $more) $last)) ($bad $bad))))
      ($bad2 $bad2))))
; BODY under the new variables, With ^x.With ^y.Now BODY, or When x x1 before it
; for each variable that stands there again.
(= (program:under $words $values $bound $names $body) (program:under-names $words $values $bound LNil 1 $names $body))
(= (program:under-names $words $values $bound $twice $n $names $body)
   (case $names
     ((LNil (program:when $words $values $bound $twice $body))
      ((LCons (again $x) $more)
       (let $other (gslt:format "{} again{}" $x $n)
         (program:made1 "With" (petta:form2 "binding:scope" (program:under-names $words $values (LCons $other $bound) (LCons ($x $other) $twice) (+ $n 1) $more $body) (token (unfold:own-name $x))))))
      ((LCons $x $more) (program:made1 "With" (petta:form2 "binding:scope" (program:under-names $words $values (LCons $x $bound) $twice $n $more $body) (token (unfold:own-name $x))))))))
(= (program:when $words $values $bound LNil $body) (program:made1 "Now" (program:term $words $values $bound $body)))
(= (program:when $words $values $bound (LCons ($x $other) $twice) $body)
   (program:made "When"
     (LCons (program:term $words $values $bound (token $x)) (LCons (program:term $words $values $bound (token $other)) (LCons (program:when $words $values $bound $twice $body) LNil)))))
(= (program:matched $words $values $bound $pattern $value $body)
   (case (program:taken-apart $words $values $bound LNil $pattern)
     (((Pattern $taken $names)
       (program:said $words "let with a pattern" "Match"
         (LCons $taken (LCons (program:term $words $values $bound $value) (LCons (program:under $words $values $bound $names $body) LNil)))))
      ($bad $bad))))
; PeTTa calls a function also in a pattern, (undo (sound $k)): what is matched is
; a value of this call, for some $k. So a variable takes it, and a let compares
; it with the call. (Lifted PATTERN LETS). FROM is (Let KNOWN) with the names that
; have a value, or Head for the head of an equation.
(= (program:lifted $words $from $at $form)
   (case $form
     (((form (LCons (token "quote") (LCons $quoted LNil)))
       (case (if (program:plain-word? $words "quote") plain $from)
         (; quote is a word like others in HE.
          (plain (let (Lifted $inside $found) (program:lifted $words $from (code:into $at 2) $quoted) (Lifted (petta:form1 "quote" $inside) $found)))
          ((Let $_) (Lifted (petta:form1 "@data" $quoted) LNil))
          ; PeTTa calls what stands there, and CeTTa does not.
          ($_1 (Lifted (if (program:has-call? $words $quoted) (gslt:bad "a call under quote in the head of an equation" (gslt:transform-text $form)) $form) LNil)))))
      ((form $fields)
       (if (program:own-form-there? $words $from $fields) (Lifted (gslt:bad "a form of PeTTa's own in the head of an equation" (gslt:transform-text $form)) LNil)
       (if (program:called-there? $words $from $fields)
           (let $name (token (gslt:format "$call {}_" $at)) (Lifted $name (LCons (form (LCons $name (LCons $form LNil))) LNil)))
           (let (Lifted $plain $calls) (program:each-lifted $words $from $at 1 $fields) (Lifted (form $plain) $calls)))))
      ($_2 (Lifted $form LNil)))))
; (if A B) and the like are data in the head of an equation.
(= (program:own-form-there? $words $from $fields)
   (case (if (program:keeps? $words) none ($from $fields))
     (((Head (LCons (token $word) $_))
       (gslt:member $word
         (gslt:tuple-list (quote ("if" "case" "once" "collapse" "let" "let*" "chain" "progn" "prog1" "superpose" "|->" "foldall" "forall" "hyperpose" "with_mutex" "catch" "transaction" "eval" "match" "switch" "sealed")))))
      ($_1 False))))
; A let applies a variable that has a value.
(= (program:called-there? $words $from $fields)
   (if (or (program:keeps? $words) (program:rest-pattern? $fields)) False
       (case ($from $fields)
         ((((Let $known) (LCons (token $head) $_)) (if (petta:formal? $head) (gslt:member $head $known) (program:call? $words $fields)))
          ($_1 (program:call? $words $fields))))))
(= (program:has-call? $words $form)
   (case $form (((form $fields) (if (program:call? $words $fields) True (program:any-call? $words $fields))) ($_ False))))
(= (program:any-call? $words LNil) False)
(= (program:any-call? $words (LCons $form $forms)) (if (program:has-call? $words $form) True (program:any-call? $words $forms)))
(= (program:each-lifted $words $from $at $n LNil) (Lifted LNil LNil))
(= (program:each-lifted $words $from $at $n (LCons $form $forms))
   (let* (((Lifted $first $calls) (program:lifted $words $from (code:into $at $n) $form)) ((Lifted $rest $more) (program:each-lifted $words $from $at (+ $n 1) $forms)))
     (Lifted (LCons $first $rest) (gslt:append $calls $more))))
(= (program:rest-pattern? $fields) (case $fields (((LCons (token "cons") (LCons $_ (LCons $_1 LNil))) True) ($_2 False))))
(= (program:heads-lifted $words LNil) LNil)
(= (program:heads-lifted $words (LCons (Written $name $patterns $body) $rest))
   (LCons
     (let (Lifted $plain $calls) (program:each-lifted $words Head "0" 1 $patterns) (Written $name $plain (program:nested-lets $calls $body)))
     (program:heads-lifted $words $rest)))
(= (program:arms $words $values $bound LNil) (program:made "NoArms" LNil))
(= (program:arms $words $values $bound (LCons $arm $arms))
   (let $rest (program:arms $words $values $bound $arms)
     (case $arm
       (((form (LCons (token "Empty") (LCons $body LNil))) (program:made2 "EmptyArm" (program:term $words $values $bound $body) $rest))
        ((form (LCons $pattern (LCons $body2 LNil)))
         (case (program:taken-apart $words $values $bound LNil $pattern)
           (((Pattern $taken $names)
             (program:said $words "case with patterns" "PatternArm" (LCons $taken (LCons (program:under $words $values $bound $names $body2) (LCons $rest LNil)))))
            ($bad $bad))))
        ($_ (gslt:bad "an arm of case has a pattern and a body" $arm))))))
; let* is one let after the other.
(= (program:plain-pairs? $values $bound LNil) True)
(= (program:plain-pairs? $values $bound (LCons $pair $pairs))
   (case $pair
     (((form (LCons (token $x) (LCons $_ LNil))) (if (program:new? $values $bound $x) (program:plain-pairs? $values (LCons $x $bound) $pairs) False))
      ($_1 False))))
(= (program:nested-lets LNil $body) $body)
(= (program:nested-lets (LCons $pair $pairs) $body)
   (case $pair
     (((form (LCons $pattern (LCons $value LNil))) (petta:form3 "let" $pattern $value (program:nested-lets $pairs $body)))
      ($_ (petta:form1 "let*" $pair)))))

; Whether an expression can begin with this word. A function that only the host
; has would do something that the definition does not know of. A function of the
; program with more operands than it takes stops the run, excess. One of the
; definition cannot have more, because CeTTa takes other numbers for some of them.
(= (program:usable $words $word $count)
   (case (if (program:keeps? $words) kept (program:operands-of $words $word))
     ((kept fine)
      (LNil (if (program:host-word? $word) (gslt:bad "the definition does not say what this word of the host does" $word) fine))
      ($counts
       ; The equations of the program are for their number of operands alone.
       (if (if (gslt:member $word (program:free-words)) (if (program:defined-in? $words $word) (not (gslt:member $count $counts)) False) False)
           (gslt:bad "the definition does not say what this word of the host does" $word)
       (if (program:any-from? $count $counts) fine
           (if (program:defined-in? $words $word) (let (Words $functions $labels $host) $words (if (gslt:member (Changes $word) $functions) fine (if (gslt:member "Excess" $labels) excess fine)))
               (gslt:bad "a function with more operands than it takes" $word))))))))
(= (program:defined-in? (Words $functions $labels $host) $word) (program:named-function? $word $functions))
(= (program:operands-of (Words $functions $labels (Host $words $own $same)) $word)
   (gslt:append (program:counts-of $word $functions) (program:counts-of $word $own)))
(= (program:counts-of $word LNil) LNil)
(= (program:counts-of $word (LCons $entry $rest))
   (let $more (program:counts-of $word $rest)
     (case $entry (((Function $name $count) (if (== $name $word) (LCons $count $more) $more)) ($_ $more)))))
(= (program:named-function? $word $functions) (or (not (== (program:counts-of $word $functions) LNil)) (gslt:member (Changes $word) $functions)))
(= (program:any-from? $count LNil) False)
(= (program:any-from? $count (LCons $n $more)) (if (>= $n $count) True (program:any-from? $count $more)))
; (: a b) and (-> a b) are data in an expression, and so is (new-state a) outside of bind!.
(= (program:host-word? $word)
   (if (gslt:member $word (LCons ":" (LCons "->" (LCons "new-state" LNil)))) False (if (gslt:member $word (program:transform-words)) True (let $symbol (str:string->symbol $word) (syntax:intrinsic-head? $symbol)))))
; The words of the language that runs the program that comes out.
(= (program:word-of? $runs $word)
   (if (== $runs petta) (program:host-word? $word)
       (if (gslt:member $word (LCons "=" (LCons ":" (LCons "->" LNil)))) True (let $symbol (str:string->symbol $word) (syntax:intrinsic-head? $runs $symbol)))))
(= (program:runs $same) (if (gslt:member (Runs relay) $same) relay petta))
; Transform belongs to CeTTa too, with or without its library, and capture evaluates
; its operand twice. syntax:intrinsic-head? does not count these.
(= (program:transform-words)
   (gslt:tuple-list (quote
     ("transform" "tf:split" "tf:propose" "tf:fire" "tf:fire-into" "tf:run" "tf:saturate" "saturate" "tf:prepare-view" "support:open" "support:assert"
      "support:retract" "support:why" "view:assert" "view:retract" "view:why" "capture"))))

; A pattern stands for a value: what it holds is data, also where a function
; has the same name. In (cons FIRST REST) the variable REST stands for a list
; of terms, and its value is the expression of them.
; RESTS are these variables of the equation.
(= (program:pattern $words $rests $form)
   (case $form
     (((token $text)
       (if (petta:formal? $text) (if (gslt:member $text $rests) (program:made1 "Expr" (token $text)) (token $text)) (program:used-constant $words $text)))
      ((form $fields) (program:made1 "Expr" (program:pattern-list $words $rests $fields)))
      ($_ $form))))
(= (program:pattern-list $words $rests $fields)
   (case $fields
     (((LCons (token "cons") (LCons $first (LCons $rest LNil)))
       (program:made2 "Cons" (program:pattern $words $rests $first) (program:pattern-rest $words $rests $rest)))
      ($_ (if (program:call? $words $fields) (gslt:bad "a call in a pattern" (gslt:transform-text (form $fields)))
              (program:list (program:patterns $words $rests $fields)))))))
(= (program:pattern-rest $words $rests $rest)
   (case $rest
     (((token $text) (if (petta:formal? $text) (token $text) (gslt:bad "the rest of an expression is an expression" $text)))
      ((form $fields) (program:pattern-list $words $rests $fields))
      ($_ $rest))))
(= (program:patterns $words $rests LNil) LNil)
(= (program:patterns $words $rests (LCons $form $forms)) (LCons (program:pattern $words $rests $form) (program:patterns $words $rests $forms)))
; The variables that stand for a list.
(= (program:rests $form)
   (case $form
     (((form (LCons (token "cons") (LCons $first (LCons (token $rest) LNil))))
       (if (petta:formal? $rest) (LCons $rest (program:rests $first)) (program:rests $first)))
      ((form $fields) (gslt:collect-fields program:rests $fields))
      ($_ LNil))))

; ---- the program ----
; (Written NAME PATTERNS BODY) for each of its equations.

; The words that a program may not define are those of PeTTa, or of the language if
; it keeps calls: append is a name in HE. In Relay its own words are taken as well,
; see file:with-own-names.
(= (program:taken-word? (Host $words $own $same) $name)
   (if (program:said-word? (Host $words $own $same) $name) True (if (== (program:runs $same) relay) (relay:word? $name) False)))
(= (program:said-word? (Host $words $own $same) $name)
   (if (gslt:member Keeps $same) (not (== (gslt:lookup-type $words $name) none)) (if (gslt:member $name (program:free-words)) False (program:host-word? $name))))
; PeTTa has these words too, but a program that has an equation for one has it for
; itself, and nothing of PeTTa's is left. The last ones are functions of a library in
; PeTTa, and CeTTa has them without it.
(= (program:free-words)
   (gslt:tuple-list (quote ("run" "max" "first" "data" "captured" "decons" "decons-atom" "fold" "the" "metta" "collect" "new-space"
     "unify" "assertEqual" "assertAlphaEqual" "assertEqualToResult" "assertAlphaEqualToResult" "if-equal" "evalc" "unquote"))))
; The language without the words that the program has for itself.
(= (program:without-own (Host $words $own $same) $functions)
   (let $taken (program:freed $words (host:function-names $functions))
     (if (== $taken LNil) (Host $words $own $same) (Host (program:other-words $taken $words) (program:other-functions-than $taken $own) $same))))
(= (program:freed $words LNil) LNil)
(= (program:freed $words (LCons $name $names))
   (let $more (program:freed $words $names)
     (if (if (gslt:member $name (program:free-words)) True (if (program:host-word? $name) False (not (== (gslt:lookup-type $words $name) none)))) (LCons $name $more) $more)))
(= (program:other-words $taken LNil) LNil)
(= (program:other-words $taken (LCons ($word $constructor) $rest))
   (let $more (program:other-words $taken $rest) (if (gslt:member $word $taken) $more (LCons ($word $constructor) $more))))
(= (program:other-functions-than $taken LNil) LNil)
(= (program:other-functions-than $taken (LCons (Function $name $count) $rest))
   (let $more (program:other-functions-than $taken $rest) (if (gslt:member $name $taken) $more (LCons (Function $name $count) $more))))
(= (program:equations $host LNil) LNil)
(= (program:equations $host (LCons $form $forms))
   (LCons
     (case $form
       (((form (LCons (token "=") (LCons (form (LCons (token $name) $patterns)) (LCons $body LNil))))
         (if (petta:formal? $name) (gslt:bad "an equation for no function" $name)
             (if (program:taken-word? $host $name) (gslt:bad "an equation for a word of the host" $name)
                 (Written $name $patterns $body))))
        ($_ (gslt:bad "a program consists of equations" $form))))
     (program:equations $host $forms)))
; The declarations of a program, (Declared NAME KINDS FORM): (: f (-> Atom Number))
; says for a function f how it takes its operands. KINDS is none for another name.
(= (program:is-declaration? $form) (case $form (((form (LCons (token ":") (LCons $_ (LCons $_1 LNil)))) True) ($_2 False))))
(= (program:without-declarations LNil) LNil)
(= (program:without-declarations (LCons $form $forms))
   (let $more (program:without-declarations $forms) (if (program:is-declaration? $form) $more (LCons $form $more))))
(= (program:declarations $functions LNil) LNil)
(= (program:declarations $functions (LCons $form $forms))
   (let $more (program:declarations $functions $forms)
     (case $form
       (((form (LCons (token ":") (LCons (token $name) (LCons $type LNil))))
         (LCons (program:declared $functions $name $type $form $more) $more))
        ($_ (if (program:is-declaration? $form) (LCons (gslt:bad "a type for something else than a name" $form) $more) $more))))))
(= (program:declared $functions $name $type $form $others)
   (let $counts (program:counts-of $name $functions)
     (if (== $counts LNil) (Declared $name (program:constructor-kinds $type) $form)
         (case $type
           (((form (LCons (token "->") $types))
             (let $kinds (program:kinds-of-types $types)
               (if (not (gslt:member (gslt:length $kinds) $counts)) (gslt:bad "a type for another number of operands" $name)
                   (if (program:other-kinds? $name (Kinds $kinds (program:answers-body? $form)) $others) (gslt:bad "two types that make a call in two ways" $name)
                       (Declared $name $kinds $form)))))
            ($_1 (gslt:bad "a function with a type that is no arrow" $name)))))))
; A name without equations makes data. With (-> Atom B) it takes its operand as it is
; written.
(= (program:constructor-kinds $type)
   (case $type
     (((form (LCons (token "->") $types)) (let $kinds (program:kinds-of-types $types) (if (gslt:member Written $kinds) $kinds none))) ($_ none))))
; Whether another declaration for as many operands takes them in another way.
(= (program:other-kinds? $name $kinds LNil) False)
(= (program:other-kinds? $name $kinds (LCons $entry $rest))
   (if (case $entry
         (((Declared $here $these $form)
           (let (Kinds $own $answers) $kinds
             (if (== $here $name) (if (== (gslt:length $these) (gslt:length $own)) (not (and (== $these $own) (== $answers (program:answers-body? $form)))) False) False)))
          ($_1 False)))
       True (program:other-kinds? $name $kinds $rest)))
; The last one is the type of the result.
(= (program:kinds-of-types $types)
   (case $types
     (((LCons $result LNil) LNil)
      ((LCons $type $more) (LCons (case $type (((token "Atom") Written) ($_ Evaluated))) (program:kinds-of-types $more))))))
; A function with other types than these is checked. TYPES are those of each
; declaration for so many operands.
(= (program:checked? $name $count $declared) (program:any-types-checked? (program:types-for $name $count $declared)))
(= (program:any-types-checked? LNil) False)
(= (program:any-types-checked? (LCons $types $rest)) (if (program:any-checked? $types) True (program:any-types-checked? $rest)))
(= (program:types-for $name $count LNil) LNil)
(= (program:types-for $name $count (LCons (Declared $here $kinds $form) $rest))
   (let $more (program:types-for $name $count $rest)
     (if (if (or (not (== $here $name)) (== $kinds none)) False (== (gslt:length $kinds) $count))
         (let (form (LCons $_ (LCons $_1 (LCons (form (LCons $_2 $types)) LNil)))) $form (LCons $types $more)) $more)))
(= (program:any-checked? LNil) False)
(= (program:any-checked? (LCons $type $types)) (if (program:unchecked? $type) (program:any-checked? $types) True))
(= (program:unchecked? $type) (case $type (((token $text) (gslt:member $text (LCons "Atom" (LCons "%Undefined%" (LCons "_" LNil))))) ($_ False))))
; The call of a checked function, one equation for each.
(= (program:checked-equations $env $words $declared LNil) LNil)
(= (program:checked-equations $env $words $declared (LCons (Function $name $count) $rest))
   (let* (($more (program:checked-equations $env $words $declared $rest)) ($all (program:types-for $name $count $declared)))
     (if (program:any-types-checked? $all)
         (let* (((token $call) (petta:function $env "call")) ((token $checked) (petta:function $env "checked")) ($operands (program:list (program:unknown $count 1))))
           (LCons (petta:form2 "=" (petta:form2 $call (program:symbol $name) $operands) (petta:form3 $checked (program:symbol $name) (program:signatures $words $all) $operands)) $more))
         $more)))
(= (program:signatures $words $all)
   (case $all
     (((LCons $only LNil) (program:signature $words $only))
      ((LCons $types $more) (program:made2 "Either" (program:signature $words $types) (program:signatures $words $more))))))
(= (program:signature $words $types)
   (case $types
     (((LCons $result LNil) (if (program:unchecked? $result) (program:made "GivesAny" LNil) (program:made1 "Gives" (program:type $words $result))))
      ((LCons $type $more)
       (let $rest (program:signature $words $more)
         (if (program:unchecked? $type) (program:made1 "Skips" $rest) (program:made2 "Needs" (program:type $words $type) $rest)))))))
; A variable of a type is some type.
(= (program:type $words $form)
   (case $form
     (((token $text) (if (petta:formal? $text) $form (program:data $words LNil LNil $form)))
      ((form $fields) (program:made1 "Expr" (program:list (program:each-type $words $fields)))))))
(= (program:each-type $words LNil) LNil)
(= (program:each-type $words (LCons $form $forms)) (LCons (program:type $words $form) (program:each-type $words $forms)))
(= (program:taking LNil) LNil)
(= (program:taking (LCons (Known $entry) $rest)) (LCons $entry (program:taking $rest)))
(= (program:taking (LCons (Declared $name $kinds $form) $rest))
   (let $more (program:taking $rest)
     (if (== $kinds none) $more
         (gslt:append (if (gslt:member Written $kinds) (LCons (Takes $name $kinds) LNil) LNil)
           (gslt:append (if (program:answers-body? $form) (LCons (Answers $name (gslt:length $kinds)) LNil) LNil) $more)))))
; What Words says of the functions that THERE names. An application of one is asked
; of the space, like that of a word whose equations change.
(= (program:there $host LNil) LNil)
(= (program:there $host (LCons (Unsaid $word) $rest)) (program:there $host $rest))
(= (program:there $host (LCons (There $name $types) $rest))
   (let (Host $words $own $same) $host
     (if (gslt:member Whole $same) (LCons (Known (Changes $name)) (gslt:append (program:types-there $name $types) (program:there $host $rest)))
         (LCons (gslt:bad "this space has a function where the program has data" $name) LNil))))
(= (program:types-there $name LNil) LNil)
(= (program:types-there $name (LCons $text $rest))
   (let $more (program:types-there $name $rest)
     (case (program:read $text)
       (((Read (LCons (form (LCons (token "->") $types)) LNil)) (LCons (Declared $name (program:kinds-of-types $types) (petta:form2 ":" (token $name) (form (LCons (token "->") $types)))) $more))
        ($_ $more)))))
(= (program:answers-body? $form)
   (let (form (LCons $_ (LCons $_1 (LCons (form (LCons $_2 $types)) LNil)))) $form (let (LCons $result $_3) (gslt:reverse $types) (== $result (token "Atom")))))
; An equation with its body as data, if its function answers it so.
(= (program:each-as-answered $functions LNil) LNil)
(= (program:each-as-answered $functions (LCons (Written $name $patterns $body) $rest))
   (LCons (Written $name $patterns (if (gslt:member (Answers $name (gslt:length $patterns)) $functions) (petta:form1 "quote" $body) $body))
     (program:each-as-answered $functions $rest)))
; The facts for the judgment kinds, as program:arities has them for arity.
(= (program:kind-facts $env $all) (program:kind-facts-of $env $all $all))
(= (program:kind-facts-of $env $all LNil) LNil)
(= (program:kind-facts-of $env $all (LCons $entry $rest))
   (let $more (program:kind-facts-of $env $all $rest)
     (case $entry
       (((Takes $name $kinds)
         (let (token $function) (petta:function $env "kinds") (gslt:append (program:kind-facts-for $function $all $name (gslt:length $kinds)) $more)))
        ($_ $more)))))
; One for each number of operands up to COUNT, unless a shorter declaration has it.
(= (program:kind-facts-for $function $all $name $count)
   (if (== $count 0) LNil
       (let* (($more (if (or (gslt:member (- $count 1) (program:counts-of $name $all)) (not (== (program:taken-by $all $name (- $count 1) True) none))) LNil
                         (program:kind-facts-for $function $all $name (- $count 1))))
              ($kinds (program:kinds-among $all $name $count)))
         (if (gslt:member Written $kinds)
             (LCons ($function (Clause (LCons (program:symbol $name) (LCons (program:list (program:unknown $count 1)) LNil)) (Leaf (program:kinds $kinds)))) $more)
             $more))))
(= (program:kinds LNil) (program:made "NoKinds" LNil))
(= (program:kinds (LCons $kind $kinds)) (program:made1 (repr $kind) (program:kinds $kinds)))
; What a program says of its functions, for Words.
(= (program:functions-of $host $forms)
   (let* (($items (file:items $forms)) ($said (file:said $items)) ($functions (gslt:dedup (program:functions (program:equations $host (program:without-declarations $said))))))
     (gslt:append $functions (gslt:append (program:taking (program:declarations $functions $said)) (file:named (file:changes $items))))))
(= (program:only-functions LNil) LNil)
(= (program:only-functions (LCons $entry $rest))
   (let $more (program:only-functions $rest) (case $entry (((Function $name $count) (LCons $entry $more)) ($_ $more)))))
; The words that a form uses, without those that it only changes.
(= (program:mentions $form)
   (case $form
     (((form (LCons (token $change) (LCons $_ (LCons (form (LCons (token $relation) $_1)) LNil))))
       (if (and (gslt:member $change (file:changing-words)) (or (== $relation "=") (== $relation ":"))) LNil
           (let (form $fields) $form (gslt:collect-fields program:mentions $fields))))
      ((form $fields2) (gslt:collect-fields program:mentions $fields2))
      ((token $text) (if (petta:formal? $text) LNil (LCons $text LNil)))
      ($_2 LNil))))
(= (program:functions LNil) LNil)
; What is refused is reported where the program is taken.
(= (program:functions (LCons (gslt:bad $why $what) $rest)) (program:functions $rest))
(= (program:functions (LCons (Written $name $patterns $body) $rest)) (LCons (Function $name (gslt:length $patterns)) (program:functions $rest)))

; (Passed NAME FORMALS ITEMS): how the definition hands on the arguments of a
; function. Its judgment value is asked for a call with unknown arguments and
; leads to its judgment call with ITEMS. Each item has one of FORMALS for a
; value, in the order of the items, which the definition is free to choose.
(= (program:passed $env $world (Function $name $count))
   (let* (($unknown (program:unknown $count 1)) ((token $value) (petta:function $env "value")) ((token $call) (petta:function $env "call"))
          ($asked (petta:form1 $value (program:made1 "Expr" (program:list (LCons (program:symbol $name) $unknown)))))
          ((Parts $steps $core) (code:parts (unfold:call $world LNil "0" $asked))))
     (case $core
       (((Call (form (LCons (token $reached) (LCons $function (LCons $items LNil)))))
         (let* (((token $unevaluated) (petta:function $env "unevaluated")) ($values (program:values (LCons $value (LCons $unevaluated LNil)) $steps $unknown)) ($list (program:items $items)) ($formals (program:formals-of $values $list)))
           (if (and (== $reached $call) (== (gslt:length $formals) $count))
               (case (program:wrong $formals) (((some $bad) (gslt:bad "the definition hands on arguments as no function takes them" $name)) ($_ (Passed $name $formals $list))))
               (gslt:bad "the definition does not say how a function is called" $name))))
        ($_ (gslt:bad "the definition does not say how a function is called" $name))))))
(= (program:unknown $count $n) (if (> $n $count) LNil (LCons (token (gslt:format "$arg{}" $n)) (program:unknown $count (+ $n 1)))))
; The formal that a step gives the value of a term, or the term itself.
(= (program:values $value $steps LNil) LNil)
(= (program:values $value $steps (LCons $term $terms))
   (LCons (program:value-of $value $steps $term) (program:values $value $steps $terms)))
(= (program:value-of $value LNil $term) $term)
(= (program:value-of $value (LCons ($kind $pattern $tree) $steps) $term)
   ; By its value or as it is written.
   (let $asked (case $tree (((Call (form (LCons (token $how) (LCons $here LNil)))) (and (gslt:member $how $value) (== (Key $here) (Key $term)))) ($_ False)))
     (if $asked $pattern (program:value-of $value $steps $term))))
; The one value that each item has.
(= (program:formals-of $values LNil) LNil)
(= (program:formals-of $values (LCons $item $items))
   (LCons (case (program:values-in $values (petta:formals $item))
            (((LCons $only LNil) (token $only)) ($_ (gslt:bad "an item with no value, or with more than one" $item))))
     (program:formals-of $values $items)))
(= (program:values-in $values $formals)
   (gslt:filter-out $formals (gslt:filter-out $formals (gslt:collect-fields petta:formals $values))))
(= (program:items $list)
   (case $list
     (((form (LCons (token $cons) (LCons $item (LCons $rest LNil)))) (LCons $item (program:items $rest)))
      ($_ LNil))))

; ---- definition and program together ----
; Each equation of the program becomes one of the host. Its patterns stay, and
; its body is what the definition says about the value of BODY.

; (Unfolded RESIDUALS DECLARED FILE), see files.metta for FILE.
(= (program:unfolded $env $table $labels $host $text $there)
   (case (program:read $text)
     (((Read $forms0)
       (let* (($forms (if (program:runs-in? $env relay) (file:with-own-names $host (file:expanded $forms0)) $forms0)) ((WithWritten $all $written) (let $read (file:items $forms) (if (program:runs-in? $env relay) (file:with-written $read) (WithWritten $read LNil)))) ($items (file:for-host $host $all)) ($said (file:said $items)) ($equations (program:equations $host (program:without-declarations $said))))
         (case (gslt:bad-in $equations)
           (((some $bad) (gslt:diagnostic $bad))
            (none
             (let* (($functions (gslt:dedup (program:functions $equations))) ($left (program:without-own $host $functions)) ($types (program:declarations $functions $said))
                    ($changes (gslt:append $written (gslt:append (file:settled (program:runs-in? $env relay) (file:changes $items)) (gslt:append (file:overridden $host $all) (gslt:append (file:unsaid $there) (file:other-types $host $types))))))
                    ($declared (gslt:append (file:types-for $host $types) (program:there $host $there))))
               (case (gslt:bad-in (LCons (case (file:refused $host $functions $items $changes) (((some $bad2) $bad2) ($_ (program:types-kept $host $declared)))) $declared))
                 (((some $bad3) (gslt:diagnostic $bad3))
                  (none
                   (case (program:with-functions $env $table $equations $declared (file:asked $changes $items) (Words (gslt:append $functions (gslt:append (program:taking $declared) (file:named $changes))) $labels $left))
                     (((Unfolded $residuals $questions $made) (Unfolded $residuals $declared (File $items $changes $questions $made))) ($bad4 $bad4))))))))))))
      ($bad5 (gslt:diagnostic $bad5)))))
; The constructors of the inner sorts, as Kinds or Signature, and the answers of a
; judgment with several outputs, and the terms that no law of value or call answers with,
; as (Quote a) with value((Quote a), a). No program has one as a value, so a host can write
; them in any form that keeps them apart, see host:term.
(= (program:inner (Env $prefix $ports $deep $runs $types $laws) $terms $table)
   (let $env (Env $prefix $ports $deep $runs $types $laws)
     (gslt:append (program:inner-labels $terms (gslt:append (program:answers-of $env $table "value") (program:answers-of $env $table "call"))) (program:port-names $ports))))
(= (program:inner-labels LNil $values) LNil)
(= (program:inner-labels (LCons (grule $label $category $fields $law $notation) $rest) $values)
   (let $more (program:inner-labels $rest $values)
     (if (or (gslt:member $category (LCons "Val" (LCons "TermList" LNil))) (if (== $category "Term") (gslt:member $label $values) False)) $more (LCons $label $more))))
(= (program:answers-of $env $table $port) (let (token $name) (petta:function $env $port) (program:answered-with (unfold:table-get $table $name))))
(= (program:answered-with LNil) LNil)
(= (program:answered-with (LCons (Clause $patterns $tree) $rest)) (gslt:append (program:answer-labels $tree) (program:answered-with $rest)))
(= (program:answer-labels $tree)
   (case $tree
     (((Leaf (form (LCons (token $head) $_))) (if (str:starts-with $head "\"") (LCons (parse $head) LNil) LNil))
      ((Do $step $rest) (program:answer-labels $rest))
      ((Choose $value $arms) (program:answer-labels-of-arms $arms))
      ((Test $c $yes $no) (gslt:append (program:answer-labels $yes) (program:answer-labels $no)))
      ((Each $trees) (gslt:collect-fields program:answer-labels $trees))
      ((Once $one) (program:answer-labels $one))
      ($_1 LNil))))
(= (program:answer-labels-of-arms LNil) LNil)
(= (program:answer-labels-of-arms (LCons (Arm $pattern $tree) $arms)) (gslt:append (program:answer-labels $tree) (program:answer-labels-of-arms $arms)))
(= (program:labels LNil) LNil)
(= (program:labels (LCons (grule $label $category $fields $law $notation) $rest)) (LCons $label (program:labels $rest)))
(= (program:with-functions $env $table $equations $declared $asked $words)
   (case (program:known $env $table $words)
     (((Known $known0 $passed)
       (let* (($checked (program:to-check $env $words $declared)) ($known (program:with-bodies $env $known0 $passed $checked))
              ($world (program:with-heads $env $known $words $passed $equations))
              ($more (gslt:append (program:each-inherited $env $table $world $passed) (if (if (program:keeps? $words) (not (program:runs-in? $env relay)) False) (program:each-kept $env $world $words $passed) LNil)))
              ($unfolded (program:as-bodies $env $checked (program:each-unfolded $env $world $passed $words $equations)))
              ($done (file:or-as-written $words $equations (program:answered-here $env $words (gslt:append $unfolded (gslt:append $more (program:each-checked $env $world $words $declared $passed $checked)))))))
         (case (gslt:bad-in $done)
           (((some $bad) (gslt:diagnostic $bad))
            (none
             (let $questions (program:each-question $env $world $words $asked)
               (case (gslt:bad-in $questions)
                 (((some $bad3) (gslt:diagnostic $bad3))
                  (none
                   (if (program:whole? $words) (Unfolded $done $questions LNil)
                       (case (asked:closed $env $world $words $done $questions)
                         (((Closed $now $asking $made) (Unfolded $now $asking $made)) ($bad4 (gslt:diagnostic $bad4))))))))))))))
      ($bad2 (gslt:diagnostic $bad2)))))
; A host without such checks has them from the definition: the equations of a function
; whose declared types say something are for its body, f-body, and its call is
; checked(f, SIGNATURE, OPERANDS), see langdef/basis/Types.module.
(= (program:to-check $env $words $declared)
   (let (Words $functions $labels (Host $constants $own $same)) $words
     (if (if (program:runs-in? $env relay) (not (== (petta:ports-of $env "checked") none)) False) (program:those-to-check (program:only-functions $functions) $declared) LNil)))
(= (petta:ports-of (Env $prefix $ports $deep $runs $types $laws) $judgment) (petta:ports $judgment $ports))
(= (program:those-to-check LNil $declared) LNil)
(= (program:those-to-check (LCons (Function $name $count) $rest) $declared)
   (let $more (program:those-to-check $rest $declared) (if (program:checked? $name $count $declared) (LCons (Function $name $count) $more) $more)))
(= (program:body-name $env $name) (str:concat (program:own-name $env $name) "-body"))
(= (program:with-bodies $env (World $table $more $names $normal) $passed $checked) (World $table $more (gslt:append (program:named-bodies $env $passed $checked) $names) $normal))
(= (program:named-bodies $env $passed LNil) LNil)
(= (program:named-bodies $env $passed (LCons (Function $name $count) $rest))
   (let* (((some (Passing $formals $items)) (program:passing $name $count $passed)) ((token $body) (petta:function $env "body")))
     (LCons (Named (program:body-name $env $name) $formals $body (LCons (program:symbol $name) (LCons (program:list $items) LNil))) (program:named-bodies $env $passed $rest))))
(= (program:as-bodies $env $checked LNil) LNil)
(= (program:as-bodies $env $checked (LCons $residual $rest))
   (LCons
     (case $residual
       (((Residual $name $patterns $tree $origin)
         (if (program:is-checked? $env $name (gslt:length $patterns) $checked) (Residual (str:concat $name "-body") $patterns $tree $origin) $residual))
        ($_ $residual)))
     (program:as-bodies $env $checked $rest)))
(= (program:is-checked? $env $name $count LNil) False)
(= (program:is-checked? $env $name $count (LCons (Function $here $n) $rest)) (if (if (== $n $count) (== (program:own-name $env $here) $name) False) True (program:is-checked? $env $name $count $rest)))
(= (program:each-checked $env $world $words $declared $passed LNil) LNil)
(= (program:each-checked $env $world $words $declared $passed (LCons (Function $name $count) $rest))
   (let* (((some (Passing $formals $items)) (program:passing $name $count $passed)) ((token $checked) (petta:function $env "checked")) ($types (program:types-for $name $count $declared))
          ($signature (program:signatures $words $types)) ($more (program:each-checked $env $world $words $declared $passed $rest)))
     (LCons
       (if (not (== (petta:formals $signature) LNil)) (program:checked-by-instance $env $world $words $name $types $formals $items)
           (program:finished $env
             (Residual (program:own-name $env $name) $formals
               (match:simplified (gslt:collect-fields petta:formals $formals) (unfold:call $world LNil "0" (petta:form3 $checked (program:symbol $name) $signature (program:list $items))))
               (Origin LNil none))))
       $more)))
; A declared type with variables stands for all its instances: (: same (-> $a $a Bool))
; takes two operands of one type, whatever it is. Which instance it is, the operands say
; from the left: the first type of an operand that fits gives the variables in it their
; values, and what comes later is asked for this type. That is what Checked in
; Types.module says for a signature whose variables have no value yet.
(= (program:checked-by-instance $env $world $words $name $types $formals $items)
   (case $types
     (((LCons $only LNil)
       (if (program:share-one? (gslt:collect-fields petta:formals $only) (gslt:collect-fields petta:formals $formals)) (gslt:bad "a declared type with a variable" $name)
           (let* (((Instance $accepts $bound) (program:instance $env $world $words $only $items LNil)) ((token $body) (petta:function $env "body")) ($value (token "$answer")))
             (program:finished $env
               (Residual (program:own-name $env $name) $formals
                 (match:simplified (gslt:collect-fields petta:formals $formals)
                   (Do (Let (program:tokens $bound) (Once $accepts))
                     (Do (Bind $value (unfold:call $world LNil "0" (petta:form2 $body (program:symbol $name) (program:list $items))))
                       (program:of-type $env $world $words (program:last $only) $value $bound (Leaf $value)))))
                 (Origin LNil none))))))
      ($_ (gslt:bad "a declared type with a variable" $name)))))
(= (program:share-one? LNil $others) False)
(= (program:share-one? (LCons $one $more) $others) (if (gslt:member $one $others) True (program:share-one? $more $others)))
(= (program:last (LCons $one $more)) (if (== $more LNil) $one (program:last $more)))
(= (program:tokens $names) (program:made1 "Expr" (program:list (program:each-token $names))))
(= (program:each-token LNil) LNil)
(= (program:each-token (LCons $name $names)) (LCons (token $name) (program:each-token $names)))
; (Instance TREE NAMES): TREE answers with the values of the variables NAMES.
(= (program:instance $env $world $words $types $items $bound)
   (case ($types $items)
     ((((LCons $type $more) (LCons (form (LCons $quote (LCons $operand LNil))) $others))
       (let* ((($now $then) (program:names-after $words $type $bound)) ((Instance $rest $all) (program:instance $env $world $words $more $others $then)))
         (Instance (program:of-type $env $world $words $type $operand $bound $rest) $all)))
      ($_ (Instance (Leaf (program:tokens $bound)) $bound)))))
(= (program:names-after $words $type $bound)
   (if (program:unchecked? $type) (LNil $bound)
       (let $new (gslt:filter-out (gslt:dedup (petta:formals (program:type $words $type))) $bound) ($new (gslt:append $bound $new)))))
; THEN, if TERM has this type, where BOUND are the variables that have a value.
(= (program:of-type $env $world $words $type $term $bound $then)
   (if (program:unchecked? $type) $then
       (let* (($wanted (program:type $words $type)) (($new $_) (program:names-after $words $type $bound)) ((token $has) (petta:function $env "hasType")) ((token $of) (petta:function $env "typeOf")))
         (if (== $new LNil) (Do (Bind (token "True") (unfold:call $world LNil "0" (petta:form2 $has $term $wanted))) $then)
             (Do (Let (program:tokens $new) (Once (Do (Let $wanted (unfold:call $world LNil "0" (petta:form1 $of $term))) (Leaf (program:tokens $new))))) $then)))))
; The heads of the equations as facts for the judgment applies.
(= (program:with-heads $env $known $words $passed $equations)
   (if (not (program:keeps? $words)) $known
       (let (World $table $more $names $normal) $known
         (let (token $applies) (petta:function $env "applies")
           (World $table (gslt:append (program:head-clauses $env $words $passed $equations) $more) (LCons (Heads $applies) $names) $normal)))))
(= (program:head-clauses $env $words $passed LNil) LNil)
(= (program:head-clauses $env $words $passed (LCons (Written $name $patterns $body) $rest))
   (let* (((some (Passing $formals $items)) (program:passing $name (gslt:length $patterns) $passed)) ($rests (gslt:collect-fields program:rests $patterns))
          ($given (program:list (program:each-given $formals $items (program:patterns $words $rests $patterns)))) ((token $applies) (petta:function $env "applies")))
     (LCons ($applies (Clause (LCons (program:symbol $name) (LCons $given LNil)) (Leaf (token "True")))) (program:head-clauses $env $words $passed $rest))))
; What the unfolding of a program knows: its functions have names.
(= (program:known $env $table (Words $all $labels (Host $words $own $same)))
   (let* (($functions (program:only-functions $all)) ((token $call) (petta:function $env "call"))
          ($arities (gslt:append (program:kind-facts $env $all) (program:arities $env $functions))) ($normal (program:lawful $env))
          ($open (World $table $arities (LCons (Named "" LNil $call LNil) LNil) $normal))
          ($passed (gslt:append (program:taken-names $words $functions) (program:each-passed $env $open $functions))))
     (case (gslt:bad-in $passed)
       (((some $bad) $bad)
        (none
         (Known (World $table $arities (gslt:append (gslt:append (gslt:append (program:changing-names $env $all) (program:asked-of-run $env $table (program:answers-of-run $env))) (gslt:append (program:by-host $env $same) (program:open-questions $env $table))) (LCons (Calls $call (gslt:append (program:names $env $call $passed) (unfold:table-get $table "|names"))) (if (gslt:member Whole $same) LNil (LCons (Worded $call) LNil)))) $normal)
           $passed))))))
(= (program:taken-names $words LNil) LNil)
(= (program:taken-names $words (LCons (Function $name $count) $rest))
   (if (== (gslt:lookup-type $words $name) none) (program:taken-names $words $rest)
       (LCons (gslt:bad "an equation for a function of the definition" $name) LNil)))
; An application of a word whose equations change, see files.metta.
(= (program:changing-names $env $all)
   (let $words (program:changing $all) (if (== $words LNil) LNil (let (token $apply) (petta:function $env "apply") (LCons (Changing $apply $words) LNil)))))
(= (program:changing LNil) LNil)
(= (program:changing (LCons $entry $rest)) (let $more (program:changing $rest) (case $entry (((Changes $word) (LCons $word $more)) ($_ $more)))))
; A judgment without inferences is a question to the run: what a space holds.
; (JUDGMENT WORD), where PeTTa has WORD for it.
(= (program:run-answers)
   (LCons ("holds" "@atoms") (LCons ("added" "@add-atom") (LCons ("removed" "@remove-atom")
     (LCons ("stateRead" "@get-state") (LCons ("stateChanged" "@change-state!") (LCons ("unknown" "@unknown") (LCons ("made" "@made") (LCons ("excess" "@excess") LNil)))))))))
(= (program:answers-of-run (Env $prefix $ports $deep $runs $types $laws)) (if (== $runs relay) (gslt:append (relay:run-answers) (relay:others (program:run-answers))) (program:run-answers)))
; Another one without inferences stays a question, and a program that comes to it is
; refused. These are for the modules and for the program to extend.
(= (program:extended) (LCons "arity" (LCons "call" (LCons "kinds" (LCons "applies" (LCons "mistaken" (LCons "wrongArity" (LCons "wrong" (LCons "quiet" LNil)))))))))
(= (program:open-questions (Env $prefix $ports $deep $dialect $types $laws) $table)
   (program:open-among (Env $prefix $ports $deep $dialect $types $laws) $table (gslt:filter-out (program:port-names $ports) (program:extended))))
(= (program:port-names LNil) LNil)
(= (program:port-names (LCons (JudgmentPorts $judgment $telescope $inputs $outputs $_) $rest)) (LCons $judgment (program:port-names $rest)))
(= (program:open-among $env $table LNil) LNil)
(= (program:open-among $env $table (LCons $judgment $rest))
   (let* (($more (program:open-among $env $table $rest)) ((token $function) (petta:function $env $judgment)))
     (case (unfold:table-get $table $function) (((LCons (Clause $_ (Each LNil)) LNil) (LCons (Outside $function) $more)) ($_1 $more)))))
(= (program:asked-of-run $env $table LNil) LNil)
(= (program:asked-of-run $env $table (LCons ($judgment $word) $rest))
   (let $more (program:asked-of-run $env $table $rest)
     (case (petta:function $env $judgment)
       (((token $function)
         (case (unfold:table-get $table $function)
           (((LCons (Clause $_ (Each LNil)) LNil) (LCons (Asked $function $word) $more)) ($_1 $more))))
        ($_2 $more)))))
; The questions that CeTTa answers itself, see langdef/basis/Host.module.
(= (program:by-host $env $same)
   (let* (((token $apply) (petta:function $env "apply")) ((token $listed) (petta:function $env "listed")) ((token $member) (petta:function $env "member")))
     (gslt:append (if (gslt:member "apply" $same) (LCons (Applied $apply) (program:quietly $env $apply)) LNil)
       (gslt:append (program:evaluated $env $same (program:host-terms))
       (gslt:append (program:evaluated-data $env $same)
       (gslt:append (program:truth-only $same)
       (gslt:append (if (gslt:member "isNumber" $same) (let (token $number) (petta:function $env "isNumber") (LCons (Tests $number "@number?") LNil)) LNil)
       (gslt:append (if (program:runs-in? $env relay) (program:unknowns $env (LCons "isUnknown" (LCons "clpIsUnknown" LNil))) LNil)
       ; The host stops itself at a wrong call of a function of its own.
       (gslt:append (let (token $wrong) (petta:function $env "wrong") (LCons (Stops $wrong $same) LNil))
       (gslt:append (if (gslt:member "listed" $same) (LCons (Lists $listed) LNil) LNil)
         (if (gslt:member "member" $same) (LCons (Members $member) LNil) LNil)))))))))))
(= (program:unknowns $env LNil) LNil)
(= (program:unknowns $env (LCons $judgment $rest))
   (let $more (program:unknowns $env $rest) (case (petta:function $env $judgment) (((token $function) (LCons (Unknowns $function "petta-variable?") $more)) ($_ $more)))))
; A call through a value, see QuietCallsOf in langdef/basis/Errors.module.
(= (program:quietly $env $apply) (case (petta:function $env "quietly") (((token $quietly) (LCons (Quietly $quietly $apply) LNil)) ($_ LNil))))
; What the program has as it is written: the operand of eval, and a lock.
(= (program:evaluated-data $env $same)
   (let* (((token $value) (petta:function $env "value")) ((token $program) (petta:function $env "program")))
     (LCons (Reads $program $value (gslt:member Whole $same)) LNil)))
; What CeTTa evaluates itself, (CONSTRUCTOR WORD KINDS). Each part becomes a program,
; or it is one of the parts that CeTTa takes as they are written, by KINDS.
(= (program:host-terms)
   (gslt:tuple-list (quote
     (("Excess" "excess" LNil) ("Catch" "catch" LNil) ("Foldall" "foldall" LNil) ("Forall" "forall" LNil) ("Hyperpose" "hyperpose" LNil) ("HyperposeList" "hyperpose of a value" LNil)
      ("Transaction" "transaction" LNil) ("AlphaUniqueStream" "alpha-unique" LNil) ("UniqueStream" "unique" LNil) ("TestForm" "test" LNil) ("TraceForm" "trace!" LNil) ("WithMutex" "with_mutex" (LCons Written LNil)) ("AddAtoms" "add-atoms" (LCons Evaluated (LCons Written LNil))) ("AddAtomNodup" "add-atom-nodup" (LCons Evaluated (LCons Written LNil)))))))
(= (program:evaluated $env $same LNil) LNil)
(= (program:evaluated $env $same (LCons ($constructor $word $kinds) $rest))
   (let* (($more (program:evaluated $env $same $rest)) ((token $value) (petta:function $env "value")) ((token $unevaluated) (petta:function $env "unevaluated")))
     (if (gslt:member (Term $constructor) $same) (LCons (Evaluates $value $unevaluated (repr $constructor) $word $kinds) $more) $more)))
; An expression that is asked beside a program of the language is a term too.
(= (program:unfolded-expression $env $table $words $form)
   (case (program:known $env $table $words)
     (((Known $world $passed) (program:answered $env (program:unfolded-question $env $world $words $form))) ($bad $bad))))
(= (program:unfolded-question $env $world $words $form)
   (let $term (program:body $words LNil $form)
     (case (program:wrong (LCons $term LNil))
       (((some $bad) $bad)
        (none (let (token $value) (petta:function $env "value")
                (program:finished $env
                  (Residual "" LNil (program:with-lambdas $env $world (program:asks-together? $form) (match:simplified LNil (unfold:call $world LNil "0" (petta:form1 $value $term))))
                    (Origin (program:data-heads (program:applying $words) $term) $form)))))))))
; Whether CeTTa runs the whole language, so that anything can stay as it is written.
(= (program:whole? (Words $functions $labels (Host $words $own $same))) (gslt:member Whole $same))
; Where it does, a question that stays is a reason to leave the form alone, and
; nothing becomes a function, see asked.metta.
(= (program:answered-here $env $words $residuals) (if (program:whole? $words) (program:each-answered $env $residuals) $residuals))
(= (program:each-answered $env LNil) LNil)
(= (program:each-answered $env (LCons $residual $rest)) (LCons (program:answered $env $residual) (program:each-answered $env $rest)))
; The questions of a file. If the host runs the whole language, one that the
; definition cannot answer stays as it is written, (Remains WHY WHAT).
(= (program:each-question $env $world $words LNil) LNil)
(= (program:each-question $env $world $words (LCons $form $forms))
   (LCons
     (case $form
       (((Held $_ $why $word) (Remains $why $word))
        ($_1 (program:question-or-as-written $words
               (case (program:unfolded-question $env $world $words $form)
                 ((Empty (gslt:bad "a step of this compiler has no answer for this question" (gslt:transform-text $form)))
                  ($done (if (program:whole? $words) (program:answered $env $done) $done))))))))
     (program:each-question $env $world $words $forms)))
(= (program:question-or-as-written (Words $functions $labels (Host $words $own $same)) $done)
   (case $done (((gslt:bad $why $what) (if (gslt:member Whole $same) (Remains $why $what) $done)) ($_ $done))))
(= (program:lawful (Env $prefix $ports $deep $dialect $types (Laws $carriers $reductions)))
   (Normal (petta:normal-form $prefix) (gslt:append (petta:carrier-names $carriers) (petta:reduced-labels $reductions))))
; A function of the host answers the question that langdef/basis/Host.module has
; for it: call with its arguments, each as (Quote v). The table of a definition
; has these names as well, under "|names".
(= (program:own-names $call $words LNil) LNil)
(= (program:own-names $call $words (LCons $what $rest))
   (let $more (program:own-names $call $words $rest)
     (case $what
       (((Function $word $count)
         (let* (((some $constructor) (gslt:lookup-type $words $word)) ($arguments (program:unknown $count 1)))
           (LCons (Named $word $arguments $call
                    (LCons (program:made1 "Lit" (program:made $constructor LNil)) (LCons (program:list (program:each-quoted $arguments)) LNil)))
             $more)))
        ($_ $more)))))
(= (program:each-quoted LNil) LNil)
(= (program:each-quoted (LCons $term $terms)) (LCons (program:made1 "Quote" $term) (program:each-quoted $terms)))
; What the program adds to the judgment arity: how many operands its functions
; take.
(= (program:arities $env LNil) LNil)
(= (program:arities $env (LCons (Function $name $count) $rest))
   (let (token $arity) (petta:function $env "arity")
     (LCons ($arity (Clause (LCons (program:symbol $name) LNil) (Leaf (program:arity $count)))) (program:arities $env $rest))))
(= (program:arity $count) (if (== $count 0) (program:made "NoMore" LNil) (program:made1 "Operand" (program:arity (- $count 1)))))
(= (program:count-of $arity)
   (case $arity
     (((form (LCons (token "\"NoMore\"") LNil)) 0)
      ((form (LCons (token "\"Operand\"") (LCons $n LNil))) (+ 1 (program:count-of $n))))))
(= (program:clauses $env LNil) LNil)
(= (program:clauses $env (LCons (Joined $judgment $inputs $tree) $rest))
   (let (token $function) (petta:function $env $judgment)
     (LCons ($function (Clause $inputs (code:of "c" (petta:body $tree)))) (program:clauses $env $rest))))
(= (program:each-passed $env $world LNil) LNil)
(= (program:each-passed $env $world (LCons $function $rest)) (LCons (program:passed $env $world $function) (program:each-passed $env $world $rest)))
(= (program:names $env $call LNil) LNil)
(= (program:names $env $call (LCons (Passed $name $formals $items) $rest))
   (let $own (program:own-name $env $name)
     (LCons (Named $own $formals $call (LCons (program:symbol $name) (LCons (program:list $items) LNil))) (program:names $env $call $rest))))
; A function of the program that has the name of a function of the host, as append
; in HE, gets another one. As data the word stays what it is.
(= (program:own-name (Env $prefix $ports $deep $runs $types $laws) $name)
   (if (if (program:word-of? $runs $name) (if (== $runs petta) (not (gslt:member $name (program:free-words))) True) False) (gslt:format "own:{}" $name) $name))

(= (program:each-unfolded $env $world $passed $words LNil) LNil)
(= (program:each-unfolded $env $world $passed $words (LCons $equation $rest))
   (let* (((Written $name $given $written) $equation) ((Words $functions $labels $host) $words)
          ((LCons (Written $_ $patterns $body) $_1) (program:heads-lifted $words (program:each-as-answered $functions (LCons $equation LNil))))
          ($taken (program:patterns $words (gslt:collect-fields program:rests $patterns) $patterns)))
     (LCons
       (case (program:one-unfolded $env $world $passed $words $name $patterns $taken $body)
         (((Residual $n $p $tree (Origin $data $_2)) (Residual $n $p $tree (Origin $data (petta:form2 "=" (form (LCons (token $name) $given)) $written))))
          ($bad $bad)))
       (program:each-unfolded $env $world $passed $words $rest))))
(= (program:one-unfolded $env $world $passed $words $name $patterns $taken $body)
   (case (program:wrong $taken)
     (((some (gslt:bad $why $what)) (gslt:bad $why ($name $what)))
      (none
       (let* (((some (Passing $formals $items)) (program:passing $name (gslt:length $patterns) $passed)) ($rests (gslt:collect-fields program:rests $patterns))
              ($term (program:body $words (program:variable-terms $rests $formals $items $taken) $body)))
         (case (program:wrong (LCons $term LNil))
           (((some (gslt:bad $why2 $what2)) (gslt:bad $why2 ($name $what2)))
            (none (let (token $value) (petta:function $env "value")
                    (program:finished $env
                      (Residual (program:own-name $env $name) $taken
                        (program:with-lambdas $env $world (program:asks-together? $body) (match:simplified (gslt:collect-fields petta:formals $taken) (unfold:call $world LNil "0" (petta:form1 $value $term))))
                        (Origin (program:data-heads (program:applying $words) $term) $body))))))))))))
; What the program takes for data although the host may have a function of that
; name: (Data NAME COUNT) for a word at the head of an expression. The unfolding
; can leave out data that nothing uses, and with it that PeTTa would call it. A
; word that is only handed on, (Handed NAME), can be called if something applies
; what only a run knows, (Applies COUNT). APPLYING are the functions of the
; language that apply an operand.
(= (program:data-heads $applying $term)
   (case $term
     (((form (LCons (token "\"Expr\"") (LCons $list LNil)))
       (case (program:items $list)
         (((LCons $head $others)
           (let $more (program:data-heads-by $applying (case (host:name-of $head) (((some $word) (program:kinds-among $applying $word (gslt:length $others))) ($_9 LNil))) $others)
             (case (host:name-of $head)
               (((some $name) (LCons (Data $name (gslt:length $others)) $more))
                ($_ (gslt:append (program:applied $applying $head (gslt:length $others)) (gslt:append (program:data-heads $applying $head) $more)))))))
          ($_1 LNil))))
      ((form (LCons (token "\"Lit\"") $_7)) (case (host:name-of $term) (((some $handed) (LCons (Handed $handed) LNil)) ($_8 LNil))))
      ((form (LCons (token "\"Data\"") $_2)) (program:handed-in (LCons $term LNil)))
      ((form (LCons (token "\"AddAtom\"") (LCons $space $_3))) (gslt:append (program:data-heads $applying $space) (program:handed-in $_3)))
      ((form (LCons (token "\"RemoveAtom\"") (LCons $space2 $_4))) (program:data-heads $applying $space2))
      ((form (LCons (token "\"MatchSpace\"") (LCons $space3 (LCons $pattern (LCons $body LNil)))))
       (gslt:append (program:data-heads $applying $space3) (program:data-heads $applying $body)))
      ((form (LCons (token "\"Parts\"") (LCons $parts LNil))) (program:pattern-heads $parts))
      ((form (LCons (token "\"Is\"") $_9)) LNil)
      ((form (LCons (token "\"Foldall\"") $fields2)) (LCons (Applies 2) (program:data-heads-in $applying $fields2)))
      ((form (LCons (token "\"Forall\"") $fields3)) (LCons (Applies 1) (program:data-heads-in $applying $fields3)))
      ((form (LCons (token "\"Eval\"") $fields4)) (LCons (Applies 1) (program:data-heads-in $applying $fields4)))
      ((form $fields) (program:data-heads-in $applying $fields))
      ($_5 LNil))))
(= (program:data-heads-in $applying LNil) LNil)
(= (program:data-heads-in $applying (LCons $term $terms)) (gslt:append (program:data-heads $applying $term) (program:data-heads-in $applying $terms)))
(= (program:data-heads-by $applying $kinds $terms)
   (case ($kinds $terms)
     ((((LCons $kind $kinds1) (LCons $term $more))
       (gslt:append (if (== $kind Written) (program:handed-in (LCons $term LNil)) (program:data-heads $applying $term)) (program:data-heads-by $applying $kinds1 $more)))
      ($_ (program:data-heads-in $applying $terms)))))
(= (program:handed-in $terms) (program:each-handed (host:names-in $terms)))
(= (program:each-handed LNil) LNil)
(= (program:each-handed (LCons $name $names)) (LCons (Handed $name) (program:each-handed $names)))
; A constant of the language applies nothing, unless it is a function that does.
(= (program:applied $applying $head $count)
   (case $head
     (((form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) $_)) LNil)))
       (if (gslt:member (Applying $constructor) $applying) (LCons (Applies 1) (LCons (Applies 2) LNil)) LNil))
      ($_1 (LCons (Applies $count) LNil)))))
; (word P Q) as a pattern has more parts after the word.
(= (program:pattern-heads $parts)
   (case $parts
     (((form (LCons (token "\"MorePatterns\"") (LCons $first (LCons $more LNil))))
       (let* (($each (program:each-pattern $parts)) ($inside (program:data-heads-in LNil $each)))
         (case $first
           (((form (LCons (token "\"Is\"") (LCons $head LNil)))
             (case (host:name-of $head) (((some $name) (LCons (Data $name (- (gslt:length $each) 1)) $inside)) ($_ $inside))))
            ($_1 $inside)))))
      ($_2 LNil))))
(= (program:each-pattern $parts)
   (case $parts
     (((form (LCons (token "\"MorePatterns\"") (LCons $first (LCons $more LNil)))) (LCons $first (program:each-pattern $more)))
      ($_ LNil))))
; |-> makes a new closure, and only a run knows which: made has no inferences.
; Where a closure is left as a value, the lambda is written at the place where it
; is made, (@lambda PLACE PARAMETERS (Run TREE)) with its body unfolded for any
; operands, and its name everywhere else. If all calls of it are unfolded, nothing
; is made.
(= (program:with-lambdas $env $world $together $tree) (program:made-in (Lambdas $env $world "l" $together) $tree))
(= (program:made-in $lambdas $tree)
   (case $tree
     (((Do ($kind (token $name) (Call (form (LCons (token "@made") $_)))) $rest)
       (case (program:closure-named $name (host:terms-of $rest))
         (((some (Closure $arity $body))
           (let* (($lambda (program:lambda-written $lambdas $arity $body)) ($then (program:made-in (program:next-lambda $lambdas) (code:map-with program:by-name (Naming $name) (Naming $name) $rest))))
             (Do (Bind (token $name) (Leaf $lambda)) $then)))
          ($_1 (program:made-in $lambdas $rest)))))
      ((Do ($kind2 $pattern $value) $rest2) (Do ($kind2 $pattern (program:made-in (program:next-lambda $lambdas) $value)) (program:made-in $lambdas $rest2)))
      ((Choose $value2 $arms) (Choose (program:made-in (program:next-lambda $lambdas) $value2) (program:made-in-arms $lambdas $arms)))
      ((Test $condition $yes $no) (Test (program:made-in (program:next-lambda $lambdas) $condition) (program:made-in $lambdas $yes) (program:made-in $lambdas $no)))
      ((Each $trees) (Each (program:made-in-each $lambdas $trees)))
      ((Native $word $operands) (Native $word (program:made-in-each (program:next-lambda $lambdas) $operands)))
      ((Once $one) (Once (program:made-in $lambdas $one)))
      ((Collapse $all) (Collapse (program:made-in $lambdas $all)))
      ($_2 $tree))))
(= (program:made-in-each $lambdas LNil) LNil)
(= (program:made-in-each $lambdas (LCons $tree $trees)) (LCons (program:made-in $lambdas $tree) (program:made-in-each (program:next-lambda $lambdas) $trees)))
(= (program:made-in-arms $lambdas LNil) LNil)
(= (program:made-in-arms $lambdas (LCons (Arm $pattern $tree) $arms)) (LCons (Arm $pattern (program:made-in $lambdas $tree)) (program:made-in-arms $lambdas $arms)))
; No two lambdas of an equation use the same places.
(= (program:next-lambda (Lambdas $env $world $at $together)) (Lambdas $env $world (gslt:format "{}l" $at) $together))
; The closure with this name, if a term has it.
(= (program:closure-named $name LNil) none)
(= (program:closure-named $name (LCons $term $terms))
   (case (case $term
           (((form (LCons (token "\"Closure\"") (LCons (token $here) (LCons $arity (LCons $body LNil)))))
             (if (== $here $name) (some (Closure $arity $body)) (program:closure-named $name (LCons $body LNil))))
            ((form $fields) (program:closure-named $name $fields))
            ((Run $tree) (program:closure-named $name (host:terms-of $tree)))
            ($_ none)))
     (((some $closure) (some $closure)) ($_1 (program:closure-named $name $terms)))))
(= (program:by-name (Naming $name) $term)
   (case $term
     (((form (LCons (token "\"Closure\"") (LCons (token $here) $more)))
       (if (== $here $name) (token $name) (form (LCons (token "\"Closure\"") (LCons (token $here) (program:each-by-name $name $more))))))
      ((form $fields) (form (program:each-by-name $name $fields)))
      ((Run $tree) (Run (code:map program:by-name (Naming $name) $tree)))
      ($_ $term))))
(= (program:each-by-name $name LNil) LNil)
(= (program:each-by-name $name (LCons $term $terms)) (LCons (program:by-name (Naming $name) $term) (program:each-by-name $name $terms)))
(= (program:lambda-written (Lambdas $env $world $at $together) $arity $body)
   (let* (($names (program:lambda-names $at 1 $body)) ((token $call) (petta:function $env "applyLam")) ($operands (program:list (program:each-quoted $names)))
          ($known (gslt:collect-fields petta:formals (LCons $body $names)))
          ($tree (match:simplified $known (unfold:call $world LNil $at (petta:form2 $call $body $operands)))))
     (case (host:looked-at LNil $tree)
       (((some $x) (gslt:bad "PeTTa decides here before anything has determined this variable" (unfold:own-name $x)))
        ($_ (petta:form3 "@lambda" (token $at) (form $names)
              (Run (host:atoms-marked $together (program:made-in (program:next-lambda (Lambdas $env $world $at $together)) $tree)))))))))
(= (program:lambda-names $at $n $body)
   (case $body
     (((form (LCons (token "\"LamBind\"") (LCons (form (LCons (token "binding:scope") (LCons $inner $name))) LNil)))
       (let $own (case $name (((LCons (token $text) LNil) $text) ($_ "$x")))
         (LCons (token (gslt:format "{} {}.p{}" $own $at $n)) (program:lambda-names $at (+ $n 1) $inner))))
      ($_1 LNil))))
; What the definition itself says about a call of the program's functions, if it
; does, is one more equation of them.
(= (program:each-inherited $env $table $world LNil) LNil)
(= (program:each-inherited $env $table $world (LCons (Passed $name $formals $items) $rest))
   (let* (((token $call) (petta:function $env "call")) ($arguments (program:unknown (gslt:length $formals) 1)) ($pairs (program:paired $formals $arguments))
          ($asked (LCons (program:symbol $name) (LCons (program:list (code:put-all $pairs $items)) LNil))))
     (gslt:append (program:inherited $env $world $name $arguments (unfold:fitting (unfold:table-get $table $call) $asked))
       (program:each-inherited $env $table $world $rest))))
(= (program:paired LNil $arguments) LNil)
(= (program:paired (LCons (token $formal) $formals) (LCons $argument $arguments)) (LCons ($formal $argument) (program:paired $formals $arguments)))
(= (program:inherited $env $world $name $arguments LNil) LNil)
(= (program:inherited $env $world $name $arguments (LCons (From $values $steps $tree) $rest))
   (gslt:append (program:one-more $env $name $arguments (unfold:tree $world LNil "0" $values (code:after $steps $tree)))
     (program:inherited $env $world $name $arguments $rest)))
; An equation more for a function, unless it says nothing.
(= (program:one-more $env $name $arguments $tree)
   (if (== $tree (code:none)) LNil
       (LCons (program:finished $env
                (Residual (program:own-name $env $name) $arguments (match:simplified (gslt:collect-fields petta:formals $arguments) $tree) (Origin LNil none)))
         LNil)))
; What a language that keeps calls has for each function: the call stays if no
; equation applies. Relay does that itself.
(= (program:runs-in? (Env $prefix $ports $deep $runs $types $laws) $asked) (== $runs $asked))
(= (program:each-kept $env $world $words LNil) LNil)
(= (program:each-kept $env $world $words (LCons (Passed $name $formals $items) $rest))
   (let* (((token $kept) (petta:function $env "kept")) ($arguments (program:unknown (gslt:length $formals) 1))
          ($given (program:list (code:put-all (program:paired $formals $arguments) $items))))
     (gslt:append (program:one-more $env $name $arguments (unfold:call $world LNil "0" (petta:form2 $kept (program:symbol $name) $given)))
       (program:each-kept $env $world $words $rest))))
(= (program:passing $name $count LNil) none)
(= (program:passing $name $count (LCons (Passed $here $formals $items) $rest))
   (if (and (== $here $name) (== (gslt:length $formals) $count)) (some (Passing $formals $items)) (program:passing $name $count $rest)))
; The term that stands for each variable of a pattern: what the function gets
; for that argument, with the variable for the value.
(= (program:variable-terms $rests LNil $items $patterns) LNil)
(= (program:variable-terms $rests (LCons (token $formal) $formals) (LCons $item $items) (LCons $pattern $patterns))
   (gslt:append (program:terms-for $rests $formal $item (petta:formals $pattern)) (program:variable-terms $rests $formals $items $patterns)))
(= (program:terms-for $rests $formal $item LNil) LNil)
(= (program:terms-for $rests $formal $item (LCons $variable $variables))
   (let $value (if (gslt:member $variable $rests) (program:made1 "Expr" (token $variable)) (token $variable))
     (LCons ($variable (code:put (LCons ($formal $value) LNil) $item)) (program:terms-for $rests $formal $item $variables))))
; The first thing without a term, also inside of others.
(= (program:wrong LNil) none)
(= (program:wrong (LCons $term $terms))
   (case (case $term (((gslt:bad $why $what) (some (gslt:bad $why $what))) ((form $fields) (program:wrong $fields)) ($_ none)))
     (((some $bad) (some $bad)) (none (program:wrong $terms)))))
(= (program:finished (Env $prefix $ports $deep $dialect $types $laws) (Residual $name $patterns $tree $origin))
   (case (program:asking (LCons "collection:" (LCons "binding:" LNil)) (host:terms-of $tree))
     ((none
       (case (host:looked-at LNil $tree)
         (((some $x) (gslt:bad "PeTTa decides here before anything has determined this variable" ($name (unfold:own-name $x))))
          ($_ (Residual $name $patterns (host:atoms-marked (let (Origin $data $source) $origin (program:asks-together? $source)) $tree) $origin)))))
      ((some $call) (gslt:bad "only a run can tell what this asks of the definition" ($name (gslt:transform-text $call)))))))
; What still asks the definition waits for a value that is code, or goes on for
; ever.
(= (program:answered (Env $prefix $ports $deep $dialect $types $laws) $residual)
   (case $residual
     (((Residual $name $patterns $tree $origin)
       (case (program:asking (LCons (gslt:format "{}:" $prefix) LNil) (host:terms-of $tree))
         ((none $residual) ((some $call) (gslt:bad "only a run can tell what this asks of the definition" ($name (gslt:transform-text $call)))))))
      ($bad $bad))))
; Whether a program has (match SPACE (, P Q) BODY).
(= (program:asks-together? $form)
   (case $form
     (((form (LCons (token "match") (LCons $space (LCons (form (LCons (token ",") (LCons $_ (LCons $_1 $_2)))) $_3)))) True)
      ((form $fields) (program:any-together? $fields))
      ($_4 False))))
(= (program:any-together? LNil) False)
(= (program:any-together? (LCons $form $forms)) (if (program:asks-together? $form) True (program:any-together? $forms)))
(= (program:asking $prefixes LNil) none)
(= (program:asking $prefixes (LCons $term $terms))
   (case (case $term
           (((form (LCons (token $head) $fields)) (if (program:begins-with-any $head $prefixes) (some $term) (program:asking $prefixes $fields)))
            ((form $fields2) (program:asking $prefixes $fields2))
            ((Run $tree) (program:asking $prefixes (host:terms-of $tree)))
            ($_ none)))
     (((some $call) (some $call)) (none (program:asking $prefixes $terms)))))
(= (program:begins-with-any $text LNil) False)
(= (program:begins-with-any $text (LCons $prefix $prefixes)) (if (str:starts-with $text $prefix) True (program:begins-with-any $text $prefixes)))

; ---- without unfolding ----
; The program as further equations of the definition, whose judgments then do
; every step: one for the judgment call from each equation of the program, and
; how many operands its functions take.
; HE does something else with a declared type than PeTTa, and the declaration stays
; where the unfolded program can see it.
(= (program:types-kept (Host $words $own $same) $declared) (if (gslt:member Keeps $same) (program:first-typed $declared) fine))
(= (program:first-typed LNil) fine)
(= (program:first-typed (LCons $entry $rest))
   (case $entry
     (((Declared $name $kinds $form) (if (== $kinds none) (program:first-typed $rest) (gslt:bad "this language takes a declared type in another way than PeTTa" $name)))
      ($_ (program:first-typed $rest)))))
; Functions with types that a language without the judgment checked cannot check.
(= (program:unchecked-types (Env $prefix $ports $deep $dialect $types $laws) $functions $declared)
   (if (== (petta:ports "checked" $ports) none) (program:each-unchecked $functions $declared) LNil))
(= (program:each-unchecked LNil $declared) LNil)
(= (program:each-unchecked (LCons (Function $name $count) $rest) $declared)
   (let $more (program:each-unchecked $rest $declared)
     (if (program:checked? $name $count $declared) (LCons (gslt:bad "this language does not check types" $name) $more) $more)))
; Without a space of its own to change, and without questions.
(= (program:only-said $host $read)
   (case $read
     (((Read $forms)
       (let* (($items (file:items $forms)) ((Host $words $own $same) $host) ($equations (program:equations $host (program:without-declarations (file:said $items)))))
         (case (Said (gslt:bad-in $equations) (file:others $items))
           (((Said (some $bad0) $_0) $bad0)
            ((Said $_3 (LCons $other $_)) (gslt:bad "a program consists of equations" $other))
            ($_1 (case (file:refused (Host $words $own LNil) (gslt:dedup (program:functions $equations)) $items (file:changes $items)) (((some $bad) $bad) ($_2 $read))))))))
      ($bad2 $bad2))))
(= (program:asked $env $table $labels $host $text)
   (case (program:only-said $host (program:read $text))
     (((Read $forms)
       (case (gslt:bad-in (program:equations $host (program:without-declarations $forms)))
         (((some $bad) (LCons $bad LNil))
          (none
       (let* (($equations (program:equations $host (program:without-declarations $forms))) ($functions (gslt:dedup (program:functions $equations)))
              ($declared (program:declarations $functions $forms)) ($takes (program:taking (file:without-bad $declared))) ($words (Words (gslt:append $functions $takes) $labels $host))
              ($arities (gslt:append (program:kind-facts $env (gslt:append $functions $takes)) (program:arities $env $functions))) ((token $call) (petta:function $env "call"))
              ($open (World $table $arities (LCons (Named "" LNil $call LNil) LNil) (program:lawful $env)))
              ($passed (program:each-passed $env $open $functions)))
         (case (gslt:bad-in (gslt:append (program:unchecked-types $env $functions $declared) $passed))
           (((some $bad2) (LCons $bad2 LNil))
            (none
             (gslt:append (program:kept-equations $env $words $passed (program:not-checked $declared $passed) (program:heads-lifted $words $equations))
             (gslt:append (program:checked-equations $env $words $declared $functions)
               (gslt:append (program:arity-equations $arities) (program:asked-equations $env $words $declared $passed (program:heads-lifted $words (program:each-as-answered $takes $equations))))))))))))))
      ($bad3 (LCons $bad3 LNil)))))
; In a language that keeps a call without a fitting equation, the heads of the
; equations as facts, and one inference for the call of each function. See
; langdef/basis/Keeping.module.
; A checked call keeps itself, see langdef/basis/HETypes.module.
(= (program:not-checked $declared LNil) LNil)
(= (program:not-checked $declared (LCons (Passed $name $formals $items) $rest))
   (let $more (program:not-checked $declared $rest) (if (program:checked? $name (gslt:length $formals) $declared) $more (LCons (Passed $name $formals $items) $more))))
(= (program:kept-equations $env $words $passed $unchecked $equations)
   (if (program:keeps? $words) (gslt:append (program:head-facts $env $words $passed $equations) (program:keeping $env $unchecked)) LNil))
(= (program:head-facts $env $words $passed LNil) LNil)
(= (program:head-facts $env $words $passed (LCons (Written $name $patterns $body) $rest))
   (let* (((some (Passing $formals $items)) (program:passing $name (gslt:length $patterns) $passed)) ($rests (gslt:collect-fields program:rests $patterns))
          ($given (program:list (program:each-given $formals $items (program:patterns $words $rests $patterns)))) ((token $applies) (petta:function $env "applies")))
     (LCons (program:in-one-word (petta:form2 "=" (petta:form2 $applies (program:symbol $name) $given) (token "True"))) (program:head-facts $env $words $passed $rest))))
(= (program:keeping $env LNil) LNil)
(= (program:keeping $env (LCons (Passed $name $formals $items) $rest))
   (let* (((token $call) (petta:function $env "call")) ((token $kept) (petta:function $env "kept"))
          ($given (program:list (code:put-all (program:paired $formals (program:unknown (gslt:length $formals) 1)) $items))))
     (LCons (petta:form2 "=" (petta:form2 $call (program:symbol $name) $given) (petta:form2 $kept (program:symbol $name) $given)) (program:keeping $env $rest))))
(= (program:arity-equations LNil) LNil)
(= (program:arity-equations (LCons ($function (Clause $inputs (Leaf $arity))) $rest))
   (LCons (petta:form2 "=" (form (LCons (token $function) $inputs)) $arity) (program:arity-equations $rest)))
(= (program:asked-equations $env $words $declared $passed LNil) LNil)
(= (program:asked-equations $env $words $declared $passed (LCons (Written $name $patterns $body) $rest))
   (let* (((some (Passing $formals $items)) (program:passing $name (gslt:length $patterns) $passed)) ($rests (gslt:collect-fields program:rests $patterns))
          ($taken (program:patterns $words $rests $patterns))
          ($term (if (== (program:wrong $taken) none) (program:body $words (program:variable-terms $rests $formals $items $taken) $body) $taken))
          ($given (program:list (program:each-given $formals $items $taken))) ((token $value) (petta:function $env "value"))
          ; The equations of a checked function are for the judgment body.
          ($call (petta:function $env (if (program:checked? $name (gslt:length $patterns) $declared) "body" "call"))))
     (LCons (program:in-one-word (petta:form2 "=" (form (LCons $call (LCons (program:symbol $name) (LCons $given LNil)))) (petta:form1 $value (program:nameless $term))))
       (program:asked-equations $env $words $declared $passed $rest))))
; "$_ PLACE" as a text would be two words.
(= (program:in-one-word $form)
   (case $form
     (((token $text) (if (== (code:place $text) "") $form (token (str:join "." (str:split " " $text)))))
      ((form $fields) (form (program:all-in-one-word $fields)))
      ($_ $form))))
(= (program:all-in-one-word LNil) LNil)
(= (program:all-in-one-word (LCons $form $forms)) (LCons (program:in-one-word $form) (program:all-in-one-word $forms)))
(= (program:each-given LNil $items $patterns) LNil)
(= (program:each-given (LCons (token $formal) $formals) (LCons $item $items) (LCons $pattern $patterns))
   (LCons (code:put (LCons ($formal $pattern) LNil) $item) (program:each-given $formals $items $patterns)))
(= (program:nameless $term)
   (case $term
     (((form (LCons (token "binding:scope") (LCons $body $_))) (petta:form1 "binding:scope" (program:nameless $body)))
      ((form $fields) (form (program:all-nameless $fields)))
      ($token $token))))
(= (program:all-nameless LNil) LNil)
(= (program:all-nameless (LCons $term $terms)) (LCons (program:nameless $term) (program:all-nameless $terms)))

; ---- what the language has in common with the host ----
; Two definitions of a judgment are the same if its equations are, and those of
; the judgments that it asks. Both come from modules through one translation,
; so the texts tell. call and arity are left open for every program, so a
; judgment that asks them asks for whatever functions there are. What value says
; is unfolded before the host sees it, also in the body of a lambda.

; The constants of the sort Val with a word for their notation, (WORD CONSTRUCTOR).
(= (program:notated $terms LNil) LNil)
(= (program:notated $terms (LCons $entry $entries))
   (let $more (program:notated $terms $entries)
     (case $entry
       ((((origin $_ term $label) (LCons (note:word $word) LNil)) (if (program:constant-of-val? $label $terms) (LCons ($word $label) $more) $more))
        ($_1 $more)))))
(= (program:constant-of-val? $label LNil) False)
(= (program:constant-of-val? $label (LCons (grule $name $category $fields $law $notation) $rest))
   (if (== $name $label) (and (== $category "Val") (== $fields LNil)) (program:constant-of-val? $label $rest)))
; The functions among them, by their facts for arity.
(= (program:owned $words LNil) LNil)
(= (program:owned $words (LCons $clause $rest))
   (let* (($more (program:owned $words $rest)) ((Clause $inputs $tree) $clause))
     (case ($inputs $tree)
       ((((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) LNil)) LNil))) LNil) (Leaf $arity))
         (case (program:word-for $constructor $words) (((some $word) (LCons (Function $word (program:count-of $arity)) $more)) ($_ $more))))
        ($_1 $more)))))
; What else has an arity or can be called, as closures, by its texts and those of
; what it asks. If the host has the same, it can apply them.
(= (program:other-functions $env $table)
   (let* (((token $arity) (petta:function $env "arity")) ((token $call) (petta:function $env "call"))
          ($arities (program:without-word (unfold:table-get $table $arity))) ($calls (program:without-word (unfold:table-get $table $call))))
     (if (and (== $arities LNil) (== $calls LNil)) LNil
         (LCons (program:clause-texts $arities) (LCons (program:clause-texts $calls) (program:closure $env $table (program:asked-in $env $calls) LNil))))))
(= (program:without-word LNil) LNil)
(= (program:without-word (LCons $clause $rest))
   (let* (($more (program:without-word $rest)) ((Clause $inputs $tree) $clause))
     (if (program:no-fact? $clause) $more
         (case $inputs (((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) LNil)) LNil))) $_) $more) ($_1 (LCons $clause $more)))))))
; What stands for a judgment without inferences.
(= (program:no-fact? (Clause $inputs $tree)) (case $tree (((Each LNil) True) ($_ False))))
(= (program:word-for $constructor LNil) none)
(= (program:word-for $constructor (LCons ($word $label) $rest)) (if (== (repr $label) $constructor) (some $word) (program:word-for $constructor $rest)))

(= (program:in-common $env $table $words $own $host-env $host-table $host-words)
   (gslt:append (program:same-functions $env $table $words $own $host-env $host-table $host-words)
     (gslt:append (program:same-judgments $env $table $host-env $host-table
       (if (let $others (program:other-functions $env $table) (if (== $others LNil) True (program:same-texts? $others (program:other-functions $host-env $host-table))))
           (LCons "apply" (LCons "isNumber" (LCons "listed" (LCons "member" LNil)))) (LCons "isNumber" (LCons "listed" (LCons "member" LNil)))))
       (gslt:append (program:same-terms $env $table $host-env $host-table (program:host-terms)) (program:all-applying $env $table $words $own)))))
; The functions that apply an operand, as (Applying CONSTRUCTOR).
(= (program:all-applying $env $table $words LNil) LNil)
(= (program:all-applying $env $table $words (LCons (Function $word $count) $rest))
   (let* (($more (program:all-applying $env $table $words $rest)) ((token $apply) (petta:function $env "apply")) ((token $call) (petta:function $env "call"))
          ((some $constructor) (gslt:lookup-type $words $word))
          ($clauses (program:about (program:made1 "Lit" (program:made $constructor LNil)) (unfold:table-get $table $call))))
     (if (gslt:member $apply (program:reached $env $table (program:asked-in $env $clauses) LNil)) (LCons (Applying (repr $constructor)) $more) $more)))
(= (program:reached $env $table LNil $seen) $seen)
(= (program:reached $env $table (LCons $function $more) $seen)
   (if (gslt:member $function $seen) (program:reached $env $table $more $seen)
       (program:reached $env $table (gslt:append $more (program:asked-in $env (unfold:table-get $table $function))) (LCons $function $seen))))
; A term is the same if value has the same equations for it.
(= (program:same-terms $env $table $host-env $host-table LNil) LNil)
(= (program:same-terms $env $table $host-env $host-table (LCons ($constructor $word $kinds) $rest))
   (let* (($more (program:same-terms $env $table $host-env $host-table $rest)) ($ours (program:term-texts $env $table $constructor)))
     (if (and (not (== $ours none)) (program:same-texts? $ours (program:term-texts $host-env $host-table $constructor))) (LCons (Term $constructor) $more) $more)))
(= (program:term-texts $env $table $constructor)
   (let* (((token $value) (petta:function $env "value")) ($clauses (program:with-head (repr $constructor) (unfold:table-get $table $value))))
     (if (== $clauses LNil) none (LCons (program:clause-texts $clauses) (program:closure $env $table (program:asked-in $env $clauses) LNil)))))
(= (program:with-head $head LNil) LNil)
(= (program:with-head $head (LCons (Clause $inputs $tree) $rest))
   (let $more (program:with-head $head $rest)
     (case $inputs
       (((LCons (form (LCons (token $here) $_)) $_1) (if (== $here $head) (LCons (Clause $inputs $tree) $more) $more)) ($_2 $more)))))
(= (program:same-functions $env $table $words LNil $host-env $host-table $host-words) LNil)
(= (program:same-functions $env $table $words (LCons (Function $word $count) $rest) $host-env $host-table $host-words)
   (let $more (program:same-functions $env $table $words $rest $host-env $host-table $host-words)
     (if (program:same-texts? (program:function-texts $env $table $words $word) (program:function-texts $host-env $host-table $host-words $word))
         (let (some $constructor) (gslt:lookup-type $words $word)
           (LCons (Function $word $count)
             (LCons (Constant (repr $constructor))
               (if (program:only-truths? $env $table $constructor) (LCons (TruthOnly $word) $more) $more))))
         $more)))
; Whether all answers of a function are True or False.
(= (program:only-truths? $env $table $constructor)
   (let (token $call) (petta:function $env "call")
     (program:truths? (program:about (program:made1 "Lit" (program:made $constructor LNil)) (unfold:table-get $table $call)))))
(= (program:truths? LNil) True)
(= (program:truths? (LCons (Clause $inputs $tree) $rest)) (if (program:truth-tree? $tree) (program:truths? $rest) False))
(= (program:truth-tree? $tree)
   (case $tree
     (((Leaf $term) (or (== $term (program:made "True" LNil)) (== $term (program:made "False" LNil))))
      ((Do $step $rest) (program:truth-tree? $rest))
      ((Test $condition $yes $no) (if (program:truth-tree? $yes) (program:truth-tree? $no) False))
      ((Choose $value $arms) (program:truth-arms? $arms))
      ((Each $trees) (program:truth-trees? $trees))
      ($_ False))))
(= (program:truth-trees? LNil) True)
(= (program:truth-trees? (LCons $tree $trees)) (if (program:truth-tree? $tree) (program:truth-trees? $trees) False))
(= (program:truth-arms? LNil) True)
(= (program:truth-arms? (LCons (Arm $pattern $tree) $arms)) (if (program:truth-tree? $tree) (program:truth-arms? $arms) False))
(= (program:truth-only LNil) LNil)
(= (program:truth-only (LCons $entry $rest)) (let $more (program:truth-only $rest) (case $entry (((TruthOnly $word) (LCons $entry $more)) ($_ $more)))))
(= (program:function-texts $env $table $words $word)
   (case (gslt:lookup-type $words $word)
     (((some $constructor)
       (let* (((token $call) (petta:function $env "call")) ((token $arity) (petta:function $env "arity")) ($function (program:made1 "Lit" (program:made $constructor LNil)))
              ($clauses (program:about $function (unfold:table-get $table $call))) ($arities (program:about $function (unfold:table-get $table $arity)))
              ((token $wrong) (petta:function $env "wrong")) ($mistakes (program:about $function (unfold:table-get $table $wrong))))
         (LCons (program:clause-texts $mistakes) (LCons (program:clause-texts $arities) (LCons (program:clause-texts $clauses)
           (program:closure $env $table (gslt:append (program:asked-in $env $clauses) (program:asked-in $env $mistakes)) LNil))))))
      ($_ (missing $word)))))
(= (program:about $function LNil) LNil)
(= (program:about $function (LCons (Clause $inputs $tree) $rest))
   (let $more (program:about $function $rest)
     (case $inputs (((LCons $first $_) (if (== (unfold:same $first $function) False) $more (LCons (Clause $inputs $tree) $more))) ($_1 $more)))))
(= (program:same-judgments $env $table $host-env $host-table LNil) LNil)
(= (program:same-judgments $env $table $host-env $host-table (LCons $judgment $rest))
   (let* (($more (program:same-judgments $env $table $host-env $host-table $rest)) ((token $here) (petta:function $env $judgment)) ((token $there) (petta:function $host-env $judgment))
          ($ours (program:closure $env $table (LCons $here LNil) LNil)))
     (if (and (not (== (unfold:table-get $table $here) LNil)) (program:same-texts? $ours (program:closure $host-env $host-table (LCons $there LNil) LNil))) (LCons $judgment $more) $more)))
; The texts of the equations that are reached from these functions.
(= (program:closure $env $table LNil $seen) LNil)
(= (program:closure $env $table (LCons $function $more) $seen)
   (if (gslt:member $function $seen) (program:closure $env $table $more $seen)
       (let $clauses (unfold:table-get $table $function)
         (LCons (program:clause-texts $clauses)
           (program:closure $env $table (gslt:append $more (program:asked-in $env $clauses)) (LCons $function $seen))))))
; In which order a theory has its inferences says nothing.
(= (program:same-texts? $a $b) (== (Key (program:in-order $a)) (Key (program:in-order $b))))
(= (program:in-order $texts) (let $all (gslt:list-to-tuple (program:every-text $texts)) (sort-atom $all)))
(= (program:every-text $texts)
   (case $texts
     ((LNil LNil)
      ((LCons $first $rest) (gslt:append (program:every-text $first) (program:every-text $rest)))
      ($text (LCons $text LNil)))))
(= (program:clause-texts LNil) LNil)
(= (program:clause-texts (LCons (Clause $inputs $tree) $rest))
   (let* (($text (gslt:transform-text (petta:form2 "=" (form $inputs) (code:form $tree)))) ($plain (str:join "" (str:split "-normal" $text))))
     (LCons $plain (program:clause-texts $rest))))
(= (program:asked-in $env $clauses)
   (let* (((Env $prefix $ports $deep $dialect $types $laws) $env) ((token $call) (petta:function $env "call")) ((token $arity) (petta:function $env "arity")) ((token $value) (petta:function $env "value"))
          ($all (gslt:dedup (program:asked-in-each (gslt:format "{}:" $prefix) $clauses))))
     (gslt:filter-out $all (LCons $call (LCons $arity (LCons $value LNil))))))
(= (program:asked-in-each $prefix LNil) LNil)
(= (program:asked-in-each $prefix (LCons (Clause $inputs $tree) $rest))
   (gslt:append (program:heads-with $prefix (host:terms-of $tree)) (program:asked-in-each $prefix $rest)))
(= (program:heads-with $prefix LNil) LNil)
(= (program:heads-with $prefix (LCons $term $terms))
   (gslt:append
     (case $term
       (((form (LCons (token $head) $fields))
         (let $inside (program:heads-with $prefix $fields) (if (str:starts-with $head $prefix) (LCons $head $inside) $inside)))
        ((form $fields2) (program:heads-with $prefix $fields2))
        ($_ LNil)))
     (program:heads-with $prefix $terms)))
