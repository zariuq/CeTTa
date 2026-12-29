; Compares a specification file of Metamath Zero (.mm0) with a proof file (.mmu), and checks the proofs by a compiled
; definition of MM0's logic.
;
;   (mm0-spec:check PROGRAM SPECIFICATION PROOFS)
;   (mm0-spec:check-by TEXT SPECIFICATION PROOFS)   the same with the text of the program, and with (File FILE) or
;                                        (Lines LINES) for the two files
;
; PROGRAM is the compiled definition of MM0's logic (langdef/mm0/MM0Logic.module, theory MM0). The proof file has to
; declare what the specification declares, in the same order, and beside it only what it marks as local. The sorts,
; terms, definitions, axioms and theorems of both are compared as they are without the names of their variables and
; hypotheses, and without a dummy variable that is not used. If the specification has a definition without its value,
; then the proof file may have any value there. All declarations of the proof file, also the local ones, are checked
; by mm0_session.metta.
;
; The answer is
;   (Checked VERDICT (asked N) (specified S) (theorems T) (axioms A) (defs D))
; where the specification has S declarations. Accepted files with output also
; have (output-bytes ((BYTE ...) ...)) in declaration order. The verdict is
;   (Accepted N)                   all N declarations of the proof file are right, and it proves the specification
;   (Invalid (specification LINE) WHY)   what begins at this line of the specification is wrong, or in the imported
;                                  FILE at (specification FILE LINE). WHY is one of the reasons below, or it says
;                                  where the text is no statement
;   (Invalid LINE NAME WHY)        the declaration NAME at this line of the proof file is wrong: it is not the one
;                                  that the specification has at PLACE, for one of these reasons, or it is wrong as
;                                  mm0_session.metta says:
;     (Expected KIND OTHER PLACE)    the specification has this next
;     (Differs PART PLACE)           this part is another one: Flags, Binders, Type, Value, Hypotheses, Conclusion
;     NotSpecified                   the specification has nothing more
;   (Invalid (specification LINE) (Missing KIND NAME))   the proof file ends without this
;   (NotRead PLACE... WHAT)        something that is not read here. WHAT is a reason of mm0_math.metta or below, or
;                                  InvisibleCharacter, for a character other than a space that nobody sees, or
;                                  (ImportsItself FILE), for an import of a file that is not read to its end yet
;   (Undecided ..), (Limit ..), (NoProgram ..), (NoFile ..)   nothing is known, as in mm0_session.metta
; What is wrong in a specification:
;   (DeclaredTwice NAME)    two sorts, or two terms or definitions, with this name
;   (UnknownSort S), (UnknownTerm T), (Unknown X)    X is no variable that is declared before, and no term
;   (AnotherType T)        a notation for T with other arguments or another sort than T has
;   (NotBinary T)          an infix notation for a term that does not have two arguments
;   (NotHere KIND)         a hypothesis where only variables may be, or a dummy variable outside of a definition
;   VariableAfterHypothesis
;   (Depends X)            a bound variable or a dummy variable that depends on others
;   (NoDummyOfSort S)      S is strict or free
;   (EndsWith Formula)     a term or a definition that ends with a formula, or (EndsWith Sort), an axiom or a theorem
;                          that ends with a sort
;   FormulaEnds, (Expected TOKEN), (NotExpected TOKEN)    a formula is none, seen from its beginning
;   (NotOfSort S GOAL)     something of the sort S stands where the sort GOAL is asked
;   (NotOneToken TEXT)     a notation for this
;   (NoMax C)              the constant C cannot have the level max, because it stands behind an argument
; What is not read in one: a text that MM0's own programs read in different ways, and what mm0.md does not have
;   Binder                 a binder without a variable, as in ( : s), a bound variable or a dummy variable without a
;                          name, as in {_: s} and (._: s), or a hypothesis in braces, as in {h: $ a $}
;   (DeclaredTwice NAME)   an axiom or a theorem with the name of another one, or of a term
;   (Sided T)              a notation with an associativity
;   (Comment TEXT)         a value that begins with --, which mm0-c takes for a comment
;   (Coercion T)           a coercion between other sorts than those of the term T
;   (Io input), (Io output)   a kind other than string, or no strict free string sort
!(import! &self "checker_session.metta")
!(import! &self "mm0_source.metta")
!(import! &self "mm0_session.metta")
!(import! &self "mm0_strings.metta")
!(import! &self "mm0_spec_source.metta")
!(import! &self "mm0_math.metta")
!(import! &self str)

; The specification: (Asked I KIND NAME PARTS PLACE) is its declaration number I, from 0 on, without the names of the
; variables. (Named CLASS NAME) says that a sort, a term or a statement has this name, (Flags S STRICT FREE) is a sort,
; and (Type T PARTS) the type of a term.
!(bind! &mm0-spec:declared (new-space))
!(bind! &mm0-spec:asked (new-state 0))
; How many of them the proof file has.
!(bind! &mm0-spec:proved (new-state 0))

(= (mm0-spec:check $program $specification $proofs)
   (let $definition (checker:definition $program)
     (mm0-spec:check-by $definition (File $specification) (File $proofs))))
(= (mm0-spec:check-by $definition $specification $proofs)
   (let* (($_begun (mm0-spec:begin)) ($verdict (mm0-spec:verdict $definition $specification $proofs))
          ($s (get-state &mm0-spec:asked)) ($t (get-state &mm0-session:theorems))
          ($a (get-state &mm0-session:axioms)) ($d (get-state &mm0-session:defs)))
     (checker:checked $verdict (mm0-string:report $verdict ((specified $s) (theorems $t) (axioms $a) (defs $d))))))
(= (mm0-spec:begin)
   (let* (($_session (mm0-session:begin)) ($_math (mm0-math:begin)) ($_declared (mm0-math:forget &mm0-spec:declared))
          ($_output (change-state! &mm0-string:outputs ()))
          ($_asked (change-state! &mm0-spec:asked 0)) ($_proved (change-state! &mm0-spec:proved 0))) true))

(= (mm0-spec:verdict $definition $specification $proofs)
   (let $open (checker:open $definition ("(family theorem theorem)"))
     (if (== $open true)
         (let $read (mm0-spec:each-statement $specification mm0-spec:statement)
           (if (== $read done)
               (let $compared (mm0-spec:compare $proofs)
                 (if (== $compared done) (mm0-session:open-and-replay $definition) (mm0-spec:stopped $compared)))
               (mm0-spec:stopped $read)))
         $open)))
(= (mm0-spec:stopped $why)
   (case $why (((Stopped $place $reason) (checker:verdict $place $reason)) ($_ $why))))

; ---- The proof file beside the specification.
(= (mm0-spec:compare $proofs)
   (let* (($parser (mm0-session:source-parser)) ($end (mm0:each-parsed $parser $proofs mm0-spec:declaration)))
     (if (== $end done)
         (case (mm0-spec:next)
           ((none done) ((Asked $kind $name $_parts $place) (Stopped ($place) (Missing $kind $name)))))
         $end)))
(= (mm0-spec:next)
   (let $i (get-state &mm0-spec:proved)
     (case (collapse (match &mm0-spec:declared (Asked $i $kind $name $parts $place) (Asked $kind $name $parts $place)))
       (((cons $asked $_none) $asked) (() none)))))
(= (mm0-spec:declaration $line $parsed)
   (case (mm0:norm-decl $line $parsed)
     (((Io $_line $kind) (mm0-spec:check-string $line $kind))
      ($declared
       (let $right (mm0-session:collect $declared)
         (if (== $right true)
             (case $parsed (((MmuLocal $_local) true) ($_ (mm0-spec:same $declared))))
             $right))))))

; A marker in the proof file has no expression of its own. It must
; match the next public declaration before any output can be collected.
(= (mm0-spec:check-string $line $kind)
   (case (mm0-spec:next)
     ((none (Stopped ($line) NotSpecified))
      ((Asked Io $kind ((Expression $e)) $_at)
       (let* (($_clear (checker:begin-entry))
              ($ok (mm0-string:check $kind $e (get-state &mm0-spec:source))))
         (if (== $ok true)
             (let* (($_n (mm0-session:bump &mm0-session:decls))
                    ($_i (mm0-session:bump &mm0-spec:proved))) true)
             (Stopped ($line) (checker:wrong)))))
      ((Asked $other $name $_parts $at) (Stopped ($line) (Expected $other $name $at))))))
(= (mm0-spec:same $declared)
   (let* (($place (mm0-session:decl-place $declared)) (($kind $name $parts) (mm0-spec:nameless $declared)))
     (case (mm0-spec:next)
       ((none (Stopped $place NotSpecified))
        ((Asked $kind $name $asked $at)
         (let $part (mm0-spec:other-part $asked $parts)
           (if (== $part none)
               (let $_proved (change-state! &mm0-spec:proved (+ (get-state &mm0-spec:proved) 1)) true)
               (Stopped $place (Differs $part $at)))))
        ((Asked $other $named $_asked $at) (Stopped $place (Expected $other $named $at)))))))
; The label of the first part that is another one.
(= (mm0-spec:other-part $asked $parts)
   (case ($asked $parts)
     ((((cons ($label $a) $more) (cons ($label $b) $others))
       (if (or (== $a $b) (== $a none)) (mm0-spec:other-part $more $others) $label))
      ($_ none))))

; A declaration without the names of its variables: a variable is its number among the variables, from 0 on. The dummy
; variables of a value follow in the order in which it mentions them.
(= (mm0-spec:nameless $declared)
   (case $declared
     (((Io $_at $kind $e) (Io $kind ((Expression $e))))
      ((Sort $_at $name $pure $strict $provable $free) (Sort $name ((Flags ($pure $strict $provable $free)))))
      ((Term $_at $name $variables $s $xs) (Term $name (mm0-spec:type $variables $s $xs)))
      ((Def $_at $name $variables $s $xs $dummies $body)
       (let* (($type (mm0-spec:type $variables $s $xs)) ($value (mm0-spec:value $variables $dummies $body)))
         (Def $name (append $type ((Value $value))))))
      ((Axiom $_at $name $variables $hypotheses $c) (Axiom $name (mm0-spec:says $variables $hypotheses $c)))
      ((Theorem $_at $name $variables $hypotheses $c $_dummies $_proof)
       (Theorem $name (mm0-spec:says $variables $hypotheses $c))))))
(= (mm0-spec:type $variables $s $xs)
   (let* (($names (mm0-session:binder-names $variables)) ($binders (mm0-spec:binders $variables $names))
          ($numbers (mm0-spec:numbers $xs $names)))
     ((Binders $binders) (Type ($s $numbers)))))
(= (mm0-spec:says $variables $hypotheses $c)
   (let* (($names (mm0-session:binder-names $variables)) ($binders (mm0-spec:binders $variables $names))
          ($hs (map-atom $hypotheses $h (let ($_name $e) $h (mm0-spec:numbered $e $names))))
          ($conclusion (mm0-spec:numbered $c $names)))
     ((Binders $binders) (Hypotheses $hs) (Conclusion $conclusion))))
(= (mm0-spec:value $variables $dummies $body)
   (if (== $body none) none
       (let* (($names (mm0-session:binder-names $variables)) ($all (unique-atom (collapse (mm0-spec:mentions $body))))
              ($used (subtraction-atom $all $names))
              ($sorts (map-atom $used $x (let (Some $d) (mm0-session:find-var $x $dummies) (mm0-session:binder-sort $d))))
              ($e (mm0-spec:numbered $body (append $names $used))))
         ($sorts $e))))
(= (mm0-spec:mentions (Var $x)) $x)
(= (mm0-spec:mentions (App $_f $es)) (let $e (superpose $es) (mm0-spec:mentions $e)))
(= (mm0-spec:binders $variables $names)
   (map-atom $variables $v
     (case $v (((Bound $_x $s) (Bound $s)) ((Reg $_x $s $xs) (let $on (mm0-spec:numbers $xs $names) (Reg $s $on)))))))
(= (mm0-spec:numbers $xs $names)
   (let $numbers (map-atom $xs $x (mm0-spec:number $x $names 0)) (unique-atom (msort $numbers))))
(= (mm0-spec:numbered $e $names)
   (case $e
     (((Var $x) (let $i (mm0-spec:number $x $names 0) (Var $i)))
      ((App $f $es) (let $args (map-atom $es $a (mm0-spec:numbered $a $names)) (App $f $args))))))
(= (mm0-spec:number $x $names $i)
   (case $names
     (((cons $x $_more) $i) ((cons $_other $more) (mm0-spec:number $x $more (+ $i 1)))
      (() (checker:is-wrong (Unknown $x))))))

; ---- The specification.
(= (mm0-spec:statement $place $statement)
   (let* (($_right (checker:begin-entry)) ($declared (mm0-spec:elaborated $place $statement))
          ($_asked (if (== (checker:wrong) none) (mm0-spec:ask $place $declared) true)) ($wrong (checker:wrong)))
     (if (== $wrong none) true (Stopped ($place) $wrong))))
(= (mm0-spec:ask $place $declared)
   (if (== $declared true) true
       (let* ((($kind $name $parts) (mm0-spec:nameless $declared)) ($i (get-state &mm0-spec:asked))
              ($_asked (change-state! &mm0-spec:asked (+ $i 1))))
         (mm0-spec:declare (Asked $i $kind $name $parts $place)))))
(= (mm0-spec:declare $fact) (let $_added (add-atom &mm0-spec:declared $fact) true))

; The declaration of a statement, in the form that mm0_source.metta gives to those of a proof file: the place stands for
; the line, and the value none for no value. It is true if the statement is about how formulas are read.
(= (mm0-spec:elaborated $place $statement)
   (case $statement
     (((Mm0Sort $pure $strict $provable $free $x)
       (let* (($s (mm0-spec:new Sort $x)) ($st (== $strict (Mm0IsStrict))) ($pr (== $provable (Mm0IsProvable)))
              ($fr (== $free (Mm0IsFree))) ($_sort (mm0-math:sort $s $pr)) ($_flags (mm0-spec:declare (Flags $s $st $fr))))
         (Sort $place $s (== $pure (Mm0IsPure)) $st $pr $fr)))
      ((Mm0Term $x $binders $types)
       (let* (($t (mm0-spec:new Term $x)) (($variables $_none $s $xs) (mm0-spec:signature (Dummy Hypothesis) $binders $types))
              ($_type (mm0-spec:term $t $variables $s $xs)))
         (Term $place $t $variables $s $xs)))
      ((Mm0Def $x $binders $types $value)
       (let* (($t (mm0-spec:new Term $x))
              (($variables $dummies $s $xs) (mm0-spec:signature (Hypothesis) $binders $types))
              ($body (case $value (((Mm0IsValue $text) (mm0-spec:body $text $s)) ($_ none))))
              ($_type (mm0-spec:term $t $variables $s $xs)))
         (Def $place $t $variables $s $xs $dummies $body)))
      ((Mm0Axiom $x $binders $types)
       (let* (($name (mm0-spec:new Statement $x)) (($variables $hypotheses $c) (mm0-spec:assertion $binders $types)))
         (Axiom $place $name $variables $hypotheses $c)))
      ((Mm0Theorem $x $binders $types)
       (let* (($name (mm0-spec:new Statement $x)) (($variables $hypotheses $c) (mm0-spec:assertion $binders $types)))
         (Theorem $place $name $variables $hypotheses $c () Sorry)))
      ((Mm0Delimiter $left $right)
       (let $_left (mm0-math:delimiter Left $left)
         (mm0-math:delimiter Right (case $right (((Mm0IsRight $text) $text) ($_ $left))))))
      ((Mm0Prefix $t $text $level) (mm0-math:prefix (mm0-spec:name $t) $text $level))
      ((Mm0Infixl $t $text $level) (mm0-math:infix Left (mm0-spec:name $t) $text $level))
      ((Mm0Infixr $t $text $level) (mm0-math:infix Right (mm0-spec:name $t) $text $level))
      ((Mm0Notation $x $binders $types $literals $side)
       (let* (($t (mm0-spec:name $x)) (($variables $_none $s $xs) (mm0-spec:signature (Dummy Hypothesis) $binders $types))
              ($_same (mm0-spec:has-type $t (mm0-spec:type $variables $s $xs) (AnotherType $t)))
              ($_side (if (== $side (Mm0NoSide)) true (checker:is-wrong (NotRead (Sided $t))))))
         (mm0-math:notation $t (mm0-session:binder-names $variables) $literals)))
      ((Mm0Coercion $x $from $to)
       (let* (($t (mm0-spec:name $x)) ($s1 (mm0-spec:name $from)) ($s2 (mm0-spec:name $to))
              ($_same (mm0-spec:has-type $t ((Binders ((Reg $s1 ()))) (Type ($s2 ()))) (NotRead (Coercion $t)))))
         (mm0-math:coercion $t $s1 $s2)))
      ((Mm0Input $kind $what) (mm0-spec:string $place input $kind $what))
      ((Mm0Output $kind $what) (mm0-spec:string $place output $kind $what)))))

(= (mm0-spec:string $place $direction $kind $what)
   (if (and (== (mm0-spec:name $kind) "string")
            (== (collapse (match &mm0-spec:declared (Flags "string" true true) true)) (true)))
       (let $_scope (mm0-math:scope ())
         (case $what
           ((((Mm0PartName $x))
             (let* (($t (mm0-spec:name $x))
                    ($_type (mm0-spec:has-type $t ((Binders ()) (Type ("string" ()))) ExpectedString)))
               (Io $place $direction (App $t ()))))
            (((Mm0PartSays $text)) (Io $place $direction (mm0-spec:body $text "string")))
            ($_ (checker:is-wrong ExpectedString)))))
       (checker:is-wrong (NotRead (Io $direction)))))

(= (mm0-spec:body $text $s)
   (let $_comment (if (str:starts-with (str:trim (mm0-spec:inside $text)) "--") (checker:is-wrong (NotRead (Comment $text))) true)
     (mm0-math:formula $text $s)))

; A new name. A sort can have the name of a term or of a statement.
(= (mm0-spec:new $class $x)
   (let* (($name (mm0-spec:name $x)) ($others (collapse (match &mm0-spec:declared (Named $other $name) $other)))
          ($_new (mm0-spec:declare (Named $class $name)))
          ($clashes (subtraction-atom $others (if (== $class Sort) (Term Statement) (Sort)))))
     (if (== $clashes ()) $name
         (let $why (DeclaredTwice $name)
           (checker:is-wrong (if (mm0-math:in Statement (cons $class $clashes)) (NotRead $why) $why))))))
(= (mm0-spec:term $t $variables $s $xs)
   (let* (($type (mm0-spec:type $variables $s $xs)) ($_type (mm0-spec:declare (Type $t $type)))
          ($sorts (map-atom $variables $v (mm0-session:binder-sort $v))))
     (mm0-math:term $t $sorts $s)))
(= (mm0-spec:has-type $t $type $why)
   (case (collapse (match &mm0-spec:declared (Type $t $known) $known))
     ((() (checker:is-wrong (UnknownTerm $t))) (($type) true) ($_ (checker:is-wrong $why)))))

; (VARIABLES DUMMIES S XS): the binders of a term or a definition, and its sort S, which depends on XS.
(= (mm0-spec:signature $without $binders $types)
   (let ($variables $dummies $_none $result) (mm0-spec:header $without $binders $types)
     (case $result
       (((Mm0OfSort $s $xs) ($variables $dummies (mm0-spec:name $s) (mm0-spec:names $xs)))
        ($_ (let $_no (checker:is-wrong (EndsWith Formula)) ($variables $dummies none ())))))))
; (VARIABLES HYPOTHESES CONCLUSION) of an axiom or a theorem.
(= (mm0-spec:assertion $binders $types)
   (let* ((($variables $_none $texts $result) (mm0-spec:header (Dummy) $binders $types))
          ($hypotheses (map-atom $texts $h (let (Hypothesis $text) $h ("_" (mm0-math:formula $text provable))))))
     (case $result
       (((Mm0Says $text) ($variables $hypotheses (mm0-math:formula $text provable)))
        ($_ (let $_no (checker:is-wrong (EndsWith Sort)) ($variables $hypotheses none)))))))
; The variables, dummy variables and hypotheses of a statement, which may be WITHOUT some of these kinds, and what stands
; behind the last arrow. Each part before an arrow is a binder without a name. Formulas have all variables from here on.
(= (mm0-spec:header $without $binders $types)
   (let* (((cons $result $before) (reverse $types))
          ($arrows (map-atom (reverse $before) $type (Mm0Round ((Mm0Unnamed)) $type)))
          ($all (collapse (mm0-spec:binder (append $binders $arrows))))
          ($first (mm0-spec:of-kind (Bound Reg Dummy) $all)) ($texts (mm0-spec:of-kind (Hypothesis) $all))
          ($_order (if (== $all (append $first $texts)) true (checker:is-wrong VariableAfterHypothesis)))
          ($_kinds (case (mm0-spec:of-kind $without $all)
                     ((() true) ((cons (cons $kind $_parts) $_others) (checker:is-wrong (NotHere $kind))))))
          ($_scope (mm0-math:scope (collapse (mm0-spec:in-scope $first))))
          ($dummies (map-atom (mm0-spec:of-kind (Dummy) $all) $b (let (Dummy $x $s) $b (mm0-spec:dummy $x $s)))))
     ((mm0-spec:of-kind (Bound Reg) $all) $dummies $texts $result)))
(= (mm0-spec:of-kind $kinds $all)
   (collapse (let* (($b (superpose $all)) ((cons $kind $_parts) $b)) (if (mm0-math:in $kind $kinds) $b (empty)))))
(= (mm0-spec:in-scope $first)
   (case (superpose $first)
     (((Reg "_" $_s $_xs) (empty)) ((Reg $x $s $_xs) ($x $s)) (($_kind $x $s) ($x $s)))))
(= (mm0-spec:dummy $x $s)
   (let $_sort (case (collapse (match &mm0-spec:declared (Flags $s $strict $free) (or $strict $free)))
                 (((false) true) (() (checker:is-wrong (UnknownSort $s))) ($_ (checker:is-wrong (NoDummyOfSort $s)))))
     (Bound $x $s)))
; Each variable or hypothesis: (Bound X S), (Reg X S XS), (Dummy X S) or (Hypothesis TEXT).
(= (mm0-spec:binder $binders)
   (let* ((($how $variables $type) (superpose $binders)) ($each (if (== $variables ()) (none) $variables))
          ($variable (superpose $each)))
     (case ($how $variable $type)
       (((Mm0Round (Mm0Named $x) (Mm0OfSort $s $xs)) (Reg (mm0-spec:name $x) (mm0-spec:name $s) (mm0-spec:names $xs)))
        ((Mm0Round (Mm0Unnamed) (Mm0OfSort $s $xs)) (Reg "_" (mm0-spec:name $s) (mm0-spec:names $xs)))
        ((Mm0Round (Mm0Named $_x) (Mm0Says $text)) (Hypothesis $text))
        ((Mm0Round (Mm0Unnamed) (Mm0Says $text)) (Hypothesis $text))
        ((Mm0Curly (Mm0Named $x) (Mm0OfSort $s $xs)) (Bound (mm0-spec:alone $x $xs) (mm0-spec:name $s)))
        (($_how (Mm0Dummy (Mm0Named $x)) (Mm0OfSort $s $xs)) (Dummy (mm0-spec:alone $x $xs) (mm0-spec:name $s)))
        (($_how (Mm0Dummy $_x) (Mm0Says $_text)) (let $_no (checker:is-wrong (NotHere Dummy)) (Hypothesis $_text)))
        ($_ (let $_no (checker:is-wrong (NotRead Binder)) (None)))))))
(= (mm0-spec:names $names) (map-atom $names $x (mm0-spec:name $x)))
(= (mm0-spec:alone $x $xs)
   (let* (($name (mm0-spec:name $x)) ($_alone (if (== $xs ()) true (checker:is-wrong (Depends $name))))) $name))
