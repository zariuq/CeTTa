; Checks a record of theorems of HOL Light by a compiled definition of HOL Light's logic.
;
;   (hol-session:check PROGRAM FILE)
;   (hol-session:check-by TEXT SOURCE)   the same with the text of the program, and with (File FILE) or
;                                        (Lines LINES)
;   (hol-session:use-reader NAME)        what reads the lines from now on. transform is a session of the calculus
;                                        with the program that derives the trees of lines, and parser is a parser of
;                                        this cetta, both made from the grammar langdef/hol_light/HolSyntax.module.
;                                        lines cuts the lines at their signs (hol_light_source), between which there
;                                        may be no more spaces than hol_light_proofs.py writes. It is true, or false
;                                        for another NAME, and a directive of its own, since it loads a library
;
; PROGRAM is the compiled definition, langdef/hol_light/HOLLogic.module (theory HOL) as a program of the
; calculus. FILE is a record: its grammar says what stands in its lines. They are put to a session of
; the calculus one after the other. A theorem with its proof is a question for the program. The rest is told to
; the session, as HOL Light's kernel does it, and under the same conditions:
;   a type, a constant   is new.
;   a definition         is a new constant c and the theorem c = B. B has no free variable, has the type of c, and
;                        does not mention c. All its type variables stand in the type of c.
;   a type definition    starts from a theorem P x without hypotheses, where P has no free variable. It is a new
;                        type, which takes the type variables of P, and two new functions with the theorems
;                        ABS (REP a) = a and P r = (REP (ABS r) = r).
;   an axiom             is one of HOL Light's three, and what it mentions is defined as HOL Light defines it.
; The answer is
;   (Checked VERDICT (asked N) (theorems T) (axioms NAMES) (definitions D) (type-definitions W) (declared NAMES))
; where T theorems have a name, and NAMES are the axioms, and the types and the constants that nothing defines.
; The verdict is
;   (Accepted N)           all N lines are right, and the last one says that this is all
;   (Invalid LINE WHY)     the line is wrong. WHY is (NotAdmitted (ProofOf ID)), where this is no proof, or
;                          (NotFormed TEXT) or (NotInOrder TEXT), where something is no term, no step or no
;                          declaration. TEXT is the calculus' reason. Or it is one of these reasons of this file
;                          and of the reader:
;     (NoParse LINE COLUMN (expected ...)), (NoToken LINE COLUMN)     here the line goes wrong, as the grammar says
;     (NoLine TEXT), (NoNumber TEXT), (NoName TEXT), (NoTerm TEXT), (NoScope TEXT), (NoStep TEXT)     this has none of
;                              the forms, as the reader of lines says. TEXT is its beginning, at most 40 characters
;     (AnotherNumber ID)       the theorems are not numbered one after the other
;     (NoType N)               this is the number of no type
;     (NoTypeVariable N)       an axiom is for all types, and this is the number of no type variable
;     (NoTheorem ID)           this theorem is not there
;     (NamedTwice NAME)        another theorem has this name
;     (NotOfTheForm ID)        the theorem for a type definition is not P x
;     (HasHypotheses ID)       it has a hypothesis
;     (NoAxiom N)              HOL Light has no axiom for N types, or it says something else:
;     (NotAdmitted (Axiom NAME))
;     (NotHolLights HEAD)      the axiom mentions this, which is not defined as in HOL Light
;     NoEnd, (NotTheEnd N)     the record does not end with its last line, or it does not have so many lines
;   (Limit LINE NAME)      a question met a limit: budget, with which a larger budget may help, or memory,
;                          depth or size
;   (Undecided LINE WHY)   nothing is known of the line
;   (NotRead LINE (Arity N))   a type of more than 1000 arguments is declared, which is not read here
;   (NoProgram WHY)        PROGRAM is no program for this logic
;   (NoFile FILE WHY)      FILE cannot be read
;   (NoAnswer LINE)        this file has no answer for the line
; Only the first two of them say something about the record.
!(import! &self "checker_session.metta")
!(import! &self "hol_light_source.metta")
!(bind! &hol-session:program (new-state none))
; What reads a line: a function of the text and the number of the line. The parser is made from the grammar, or read,
; when the first line comes, and is kept for the next file.
!(bind! &hol-session:reads (new-state hol-session:by-signs))
!(bind! &hol-session:parser (new-state none))
(= (hol-session:use-reader $name)
   (if (== $name "lines") (let $_reads (change-state! &hol-session:reads hol-session:by-signs) true)
       (let* (($_reads (change-state! &hol-session:reads hol-session:by-grammar))
              ($_parser (change-state! &hol-session:parser none)))
         (checker:use-reader $name))))
(= (hol-session:by-signs $text $line) (hol-record:line-at $text $line))
(= (hol-session:by-grammar $text $line)
   (let* (($kept (get-state &hol-session:parser)) ($parser (if (== $kept none) (hol-record:source-parser) $kept))
          ($_kept (change-state! &hol-session:parser $parser)))
     (hol-record:read $parser $text $line)))

(= (hol-session:check $program $file)
   (let $definition (checker:definition $program) (hol-session:check-by $definition (File $file))))
(= (hol-session:check-by $definition $source)
   (let* (($_begun (hol-session:begin $definition)) ($open (hol-session:open $definition))
          ($verdict (if (== $open true) (hol-session:record $source) $open))
          ($names (collapse (match &hol-session:said (Name $_name) x))) ($t (size-atom $names))
          ($axioms (collapse (match &hol-session:said (Axiom $a) $a)))
          ($definitions (collapse (match &hol-session:said (Defined $_c) x))) ($d (size-atom $definitions))
          ($types (collapse (match &hol-session:said (DefinedType $_y) x))) ($w (size-atom $types))
          ($declared (collapse (match &hol-session:said (Declared $p) $p))))
     (checker:checked $verdict
        ((theorems $t) (axioms $axioms) (definitions $d) (type-definitions $w) (declared $declared)))))
(= (hol-session:begin $definition)
   (let* (($_begun (checker:begin)) ($_program (change-state! &hol-session:program $definition))
          ($_line (change-state! &hol-session:line 0)) ($_theorems (change-state! &hol-session:theorems 0))
          ($_variables (change-state! &hol-session:variables 0))
          ($_first (change-state! &hol-session:first 1)) ($_end (change-state! &hol-session:end none))
          ($_declared (change-state! &hol-session:declared ()))
          ($_types (checker:empty &hol-session:said (Entry $_n $_t)))
          ($_names (checker:empty &hol-session:said (Name $_name)))
          ($_axioms (checker:empty &hol-session:said (Axiom $_a)))
          ($_defined (checker:empty &hol-session:said (Defined $_c)))
          ($_new (checker:empty &hol-session:said (DefinedType $_y)))
          ($_primitive (checker:empty &hol-session:said (Declared $_p)))
          ($_own (checker:empty &hol-session:said (HolLights $_h))))
     true))
; A session, if the program has the judgments and the inferences that the reader mentions, in the same order.
(= (hol-session:open $definition)
   (case $definition
     (((typed $body $table)
       (let* (($signature (parse (str:join "" ("(" $table "\n)"))))
              ($judgments (hol-session:names-of ports $signature))
              ($inferences (hol-session:names-of clause $signature)))
         (if (== ($judgments $inferences) (hol-record:inferences))
             (checker:open $definition ())
             (NoProgram "this is not the logic of HOL Light"))))
      ((NoProgram $why) $definition)
      ($other (NoProgram "the logic needs a typed signature")))))
(= (hol-session:names-of $word $forms)
   (collapse (let $form (superpose $forms) (case $form (((cons $word (cons $name $_parts)) $name) ($_ (empty)))))))
(= (hol-session:is-said $what) (not (== (collapse (match &hol-session:said $what true)) ())))

(= (hol-session:record $source)
   (case (checker:each-line $source hol-session:line)
     ((done (hol-session:whole)) ((Stopped $why) (hol-session:stopped $why))
      (NoAnswer (let $line (get-state &hol-session:line) (NoAnswer $line))) ($verdict $verdict))))
(= (hol-session:whole)
   (let* (($lines (get-state &hol-session:line)) ($end (get-state &hol-session:end)))
     (if (== $end none) (hol-session:stopped NoEnd)
         (if (== $lines (+ $end 1)) (Accepted $lines) (hol-session:stopped (NotTheEnd $end))))))
(= (hol-session:line $text)
   (let* (($line (+ (get-state &hol-session:line) 1)) ($_line (change-state! &hol-session:line $line))
          ($_right (checker:begin-entry)) ($reads (get-state &hol-session:reads)) ($record ($reads $text $line))
          ($said (if (== (checker:wrong) none) (hol-session:say $record) wrong)) ($wrong (checker:wrong)))
     (if (== $wrong none) (if (== $said true) true (Stopped $said)) (Stopped $wrong))))
(= (hol-session:stopped $why)
   (let* (($line (get-state &hol-session:line)) ($reason (hol-session:reason $why))) (checker:verdict ($line) $reason)))
; What the calculus says of a declaration or of a step that is none.
(= (hol-session:reason $why)
   (case $why
     (((NotTaken $text)
       (if (== (checker:among $text (hol-session:not-in-order)) none) $why (NotInOrder $text)))
      ($_ $why))))
(= (hol-session:not-in-order)
   (("the next entry of this table has another number" number) ("expected a term made of earlier entries" entry)
    ("a variable has a sort, and this is a term" entry)
    ("expected (of TABLE NUMBER) for an entry that was read before" entry)
    ("the sort of part " entry) ("this list is never closed" text)
    ("invalid context or forward reference in derivation" scope) ("unused context in derivation" scope)
    ("invalid derivation node" step) ("no line has this label" theorem)
    ("a line is cited with a value for each of its names" values) ("this constructor has a declaration" declared)))

; ---- The lines.
(= (hol-session:say $record)
   (case $record
     (((Theorem $id $text) (if (hol-session:numbered $id 1) (hol-session:submit (ProofOf $id) $text) wrong))
      ((Terms $text) (hol-session:submit terms $text))
      ((Variable $n $t) (let $k (hol-session:next-variable) (checker:enter hol $n ((name $k $t)))))
      ((Type $n $head $types)
       (let* (($all (cons $head $types)) ($_entry (add-atom &hol-session:said (Entry $n $all)))
              ($type (cons construct $all)))
         (checker:enter hol $n ($type))))
      ((Constant $n $t $head) (checker:enter hol $n ((construct-at $t $head))))
      ((TypeVariable $n)
       (let* (($k (hol-session:next-variable)) ($name (hol-session:name $k))
              ($_entry (add-atom &hol-session:said (Entry $n (Variable $name)))))
         (checker:enter hol $n ((name $k "Sort")))))
      ((Named $id $name) (hol-session:named $id $name))
      ((Definition $id $t $value $head)
       (if (hol-session:numbered $id 1) (hol-session:definition $id $t $value $head) wrong))
      ((NewConstant $t $head)
       (let* (($sort (hol-session:type $t)) ($variables (hol-session:variables $sort ()))
              ($_declared (add-atom &hol-session:said (Declared $head))))
         (if (== $head "constant @") (let $_own (hol-session:is-own $head) (hol-session:declare $head $variables $sort))
             (hol-session:declare $head $variables $sort))))
      ((NewType $arity $head)
       (if (> $arity 1000) (NotRead (Arity $arity))
           (let* (($variables (hol-session:first-names $arity))
                  ($_declared (add-atom &hol-session:said (Declared $head))))
             (if (and (== $head "type ind") (== $arity 0))
                 (let $_own (hol-session:is-own $head) (hol-session:declare $head $variables "Sort"))
                 (hol-session:declare $head $variables "Sort")))))
      ((TypeDefinition $id $theorem $type $abs $rep)
       (if (hol-session:numbered $id 2) (hol-session:type-definition $id $theorem $type $abs $rep) wrong))
      ((Axiom $id $types $formula) (if (hol-session:numbered $id 1) (hol-session:axiom $id $types $formula) wrong))
      ((Part $theorems) (hol-session:part $theorems))
      ((End $n)
       (let $before (- (get-state &hol-session:line) 1)
         (if (and (== $n $before) (== (get-state &hol-session:end) none))
             (let $_end (change-state! &hol-session:end $n) true)
             (checker:is-wrong (NotTheEnd $n)))))
      ; why a line has no tree
      ($why $why))))
; The next COUNT theorems begin with the number ID.
(= (hol-session:numbered $id $count)
   (let $last (get-state &hol-session:theorems)
     (if (== $id (+ $last 1)) (let $_last (change-state! &hol-session:theorems (+ $last $count)) true)
         (let $_wrong (checker:is-wrong (AnotherNumber $id)) false))))
(= (hol-session:submit $what $text)
   (let* (($_n (if (== $what terms) true (checker:count))) ($s (get-state &checker:session)))
     (case (tcalc:submit $s hol () $text)
       (((lemma $_label checked) true) ((terms hol $_next) true) ((lemma $_label $end) (checker:ended $what $end))
        ((Error $_call $why) (checker:stopped $why)) ($answer (NotTaken $answer))))))
(= (hol-session:named $id $name)
   (if (or (< $id (get-state &hol-session:first)) (> $id (get-state &hol-session:theorems)))
       (checker:is-wrong (NoTheorem $id))
       (if (hol-session:is-said (Name $name)) (checker:is-wrong (NamedTwice $name))
           (let $_said (add-atom &hol-session:said (Name $name)) true))))

; ---- Types. A type is a sort of the calculus, and the variable with the number K is the name @K there. A new constant
; takes the variables of its type, in the order in which they stand there.
(= (hol-session:next-variable)
   (let $k (+ (get-state &hol-session:variables) 1) (let $_k (change-state! &hol-session:variables $k) $k)))
(= (hol-session:type $n)
   (case (collapse (match &hol-session:said (Entry $n $type) $type))
     ((((Variable $name)) $name)
      (((cons $head $parts)) (let $types (map-atom $parts $part (hol-session:type $part)) (cons $head $types)))
      ($_ (checker:is-wrong (NoType $n))))))
(= (hol-session:type-variable $n)
   (case (collapse (match &hol-session:said (Entry $n (Variable $name)) $name))
     ((($name) $name) ($_ (checker:is-wrong (NoTypeVariable $n))))))
(= (hol-session:name $k) (str:string->symbol (str:concat "@" (str:number->string $k))))
(= (hol-session:first-names $n)
   (if (== $n 0) ()
       (let* (($name (hol-session:name $n)) ($more (hol-session:first-names (- $n 1)))) (cons $name $more))))
; The names in a sort or in a term, behind those that were found before.
(= (hol-session:variables $term $found)
   (if (== (get-metatype $term) Expression) (foldl-atom $term $found $names $part (hol-session:variables $part $names))
       (if (and (str:starts-with $term "@") (not (is-member $term $found))) (append $found ($term)) $found)))
; A new constructor for all types VARIABLES, which SORT mentions.
(= (hol-session:declare $head $variables $sort)
   (let* (($constructor (if (== $variables ()) (result-sort $head $sort)
                            (let* (($bound (hol-session:bound $sort)) ($type (hol-session:for-all $variables $bound)))
                              (telescope $head $type))))
          ($done (if (== (checker:wrong) none) (checker:extend $constructor ()) wrong))
          ($before (get-state &hol-session:declared))
          ($_declared (change-state! &hol-session:declared (cons $constructor $before))))
     $done))
(= (hol-session:for-all $variables $sort)
   (case $variables
     ((() (result $sort))
      ((cons $name $more)
       (let* (($binder (str:string->symbol (str:concat (hol-session:bound $name) ".")))
              ($inner (hol-session:for-all $more $sort)))
         (Pi "Sort" ($binder $inner)))))))
; The name @N is the bound variable tN below its binder tN.
(= (hol-session:bound $sort)
   (if (== (get-metatype $sort) Expression) (map-atom $sort $part (hol-session:bound $part))
       (if (str:starts-with $sort "@")
           (str:string->symbol (str:join "t" (str:split "@" (str:concat $sort "")))) $sort)))
(= (hol-session:for-types $variables) (map-atom $variables $name (binding $name "Sort")))

; ---- Definitions.
(= (hol-session:definition $id $t $value $head)
   (let* (($sort (hol-session:type $t)) ($variables (hol-session:variables $sort ()))
          ($declared (hol-session:declare $head $variables $sort)))
     (if (== $declared true)
         (let* (($_defined (add-atom &hol-session:said (Defined $head)))
                ($context (cons context (hol-session:for-types $variables))) ($constant (cons $head $variables))
                ($given (checker:given (l $id) (sequent $context (equal $sort $constant (of hol $value))))))
           (if (== $given true) (hol-session:maybe-own $id $variables $t $value $head) $given))
         $declared)))
; A type definition. What the theorem P x says is known from the session.
(= (hol-session:type-definition $id $from $type $abs $rep)
   (case (tcalc:line (get-state &checker:session) (l $from))
     (((line $_label none) (checker:is-wrong (NoTheorem $from)))
      ((line $_label (sequent (cons context $entries) (theorem ("Comb" $r $bool $p $_x))))
       (if (== (collapse (let (given $_h) (superpose $entries) x)) ())
           (let* (($free (hol-session:variables $p ()))
                  ($sorts (collapse (let (binding $name "Sort") (superpose $entries) $name)))
                  ($variables (collapse (let $v (superpose $sorts) (if (is-member $v $free) $v (empty)))))
                  ($new (cons $type $variables)) ($to (cons $abs $variables)) ($back (cons $rep $variables))
                  ($context (hol-session:for-types $variables))
                  ($context-a (cons context (append $context ((binding @0 $new)))))
                  ($context-r (cons context (append $context ((binding @0 $r)))))
                  ($rep-a ("Comb" $new $r $back @0)) ($abs-r ("Comb" $r $new $to @0))
                  ($rep-abs-r ("Comb" $new $r $back $abs-r))
                  ($same ("Comb" $r $bool ("Comb" $r ("Fun" $r $bool) ("Equal" $r) $rep-abs-r) @0)) ($second (+ $id 1))
                  ($_defined (add-atom &hol-session:said (DefinedType $type)))
                  ($first (hol-session:declare $type $variables "Sort"))
                  ($next (hol-session:declare $abs $variables ("Fun" $r $new)))
                  ($last (hol-session:declare $rep $variables ("Fun" $new $r)))
                  ($abs-rep (checker:given (l $id) (sequent $context-a (equal $new ("Comb" $r $new $to $rep-a) @0))))
                  ($rep-abs (checker:given (l $second)
                              (sequent $context-r (equal $bool ("Comb" $r $bool $p @0) $same)))))
             (hol-session:all ($first $next $last $abs-rep $rep-abs)))
           (checker:is-wrong (HasHypotheses $from))))
      ($_ (checker:is-wrong (NotOfTheForm $from))))))
; The first answer that is not true, or true.
(= (hol-session:all $answers) (foldl-atom $answers true $so-far $answer (if (== $so-far true) $answer $so-far)))

; ---- The next part. What the session has proved is given to a new one, as it was said there.
(= (hol-session:part $theorems)
   (let* (($s (get-state &checker:session)) ($lines (map-atom $theorems $id (tcalc:line $s (l $id))))
          ($program (get-state &hol-session:program)) ($_types (checker:empty &hol-session:said (Entry $_n $_t)))
          ($_variables (change-state! &hol-session:variables 0)) ($first (+ (get-state &hol-session:theorems) 1))
          ($_first (change-state! &hol-session:first $first)) ($opened (checker:open $program ()))
          ($declarations (foldl-atom (get-state &hol-session:declared) () $later $d (cons $d $later)))
          ($declared (map-atom $declarations $c (checker:extend $c ())))
          ($given (map-atom $lines $line (hol-session:again $line)))
          ($all (append (cons $opened $declared) $given)))
     (hol-session:all $all)))
(= (hol-session:again $line)
   (case $line
     (((line (l $id) none) (checker:is-wrong (NoTheorem $id)))
      ((line $label $statement) (checker:given $label $statement)) ($_ (NotTaken $line)))))

; ---- HOL Light's axioms, and its definitions of the constants that they mention. A binder is (each X TYPE BODY),
; an equation (equals TYPE S T), a constant (constant HEAD TYPE ...), and another list is an application.
(= (hol-session:axiom-for $count)
   (case $count
     ((2 ("ETA_AX" (A B) ("constant T" "constant !")
          ((constant "constant !" (to A B)) (each t (to A B) (equals (to A B) (each x A (t x)) t)))))
      (1 ("SELECT_AX" (A) ("constant T" "constant /\\" "constant ==>" "constant !" "constant @")
          ((constant "constant !" (to A bool)) (each P (to A bool)
            ((constant "constant !" A) (each x A
              ((constant "constant ==>") (P x) (P ((constant "constant @" A) P)))))))))
      (0 ("INFINITY_AX" () ("constant T" "constant /\\" "constant ==>" "constant !" "constant ?" "constant F"
                            "constant ~" "constant ONE_ONE" "constant ONTO" "type ind")
          ((constant "constant ?" (to ind ind)) (each f (to ind ind)
            ((constant "constant /\\") ((constant "constant ONE_ONE" ind ind) f)
              ((constant "constant ~") ((constant "constant ONTO" ind ind) f)))))))
      ($_ none))))
(= (hol-session:connective $head)
   (case $head
     (("constant T" (() (equals (to bool bool) (each p bool p) (each p bool p))))
      ("constant /\\" (() (each p bool (each q bool (equals (to (to bool (to bool bool)) bool)
         (each f (to bool (to bool bool)) (f p q))
         (each f (to bool (to bool bool)) (f (constant "constant T") (constant "constant T"))))))))
      ("constant ==>" (() (each p bool (each q bool (equals bool ((constant "constant /\\") p q) p)))))
      ("constant !" ((A) (each P (to A bool) (equals (to A bool) P (each x A (constant "constant T"))))))
      ("constant ?" ((A) (each P (to A bool) ((constant "constant !" bool) (each q bool
         ((constant "constant ==>") ((constant "constant !" A) (each x A ((constant "constant ==>") (P x) q))) q))))))
      ("constant F" (() ((constant "constant !" bool) (each p bool p))))
      ("constant ~" (() (each p bool ((constant "constant ==>") p (constant "constant F")))))
      ("constant ONE_ONE" ((A B) (each f (to A B)
         ((constant "constant !" A) (each x A ((constant "constant !" A) (each y A
            ((constant "constant ==>") (equals B (f x) (f y)) (equals A x y)))))))))
      ("constant ONTO" ((A B) (each f (to A B)
         ((constant "constant !" B) (each y B ((constant "constant ?" A) (each x A (equals B y (f x)))))))))
      ($_ none))))
(= (hol-session:is-own $head) (add-atom &hol-session:said (HolLights $head)))
; Notes a constant if HOL Light defines it in the same way.
(= (hol-session:maybe-own $id $variables $t $value $head)
   (case (hol-session:connective $head)
     ((none true)
      (($types $text)
       (if (== (size-atom $types) (size-atom $variables))
           (case (hol-session:compared (Meaning $head) $id $types $variables $t $value $text)
             ((true (let $_own (hol-session:is-own $head) true))
              ((NotAdmitted $_what) true) ((NotFormed $_what) true) ($why $why)))
           true)))))
(= (hol-session:number $name)
   (let $text (str:concat $name "") (str:string->number (str:byte-slice $text 1 (str:byte-length $text)))))
(= (hol-session:axiom $id $entries $formula)
   (let* (($count (size-atom $entries)) ($variables (map-atom $entries $n (hol-session:type-variable $n))))
     (case (if (== (checker:wrong) none) (hol-session:axiom-for $count) wrong)
       ((wrong wrong) (none (checker:is-wrong (NoAxiom $count)))
        (($name $types $needed $text)
         (case (collapse (let $head (superpose $needed) (if (hol-session:is-said (HolLights $head)) (empty) $head)))
           (((cons $head $_more) (checker:is-wrong (NotHolLights $head)))
            (() (case (hol-session:compared (Axiom $name) $id $types $variables (construct "Bool") $formula $text)
                  ((true (let* (($_said (if (hol-session:is-said (Axiom $name)) true
                                            (add-atom &hol-session:said (Axiom $name))))
                                ($context (cons context (hol-session:for-types $variables))))
                           (checker:given (l $id) (sequent $context (theorem (of hol $formula))))))
                   ($why $why)))))))))))
; Whether the entry TERM, of the type with the entry T, is what TEXT says for these type variables: both sides of REFL.
(= (hol-session:compared $what $id $types $variables $t $term $text)
   (let* (($names (map-atom $variables $name (let $k (hol-session:number $name) (name $k "Sort"))))
          ($sorts (hol-session:pairs $types $names)) ($own (hol-session:entry $text $sorts ()))
          ($bindings (map-atom $names $name (binding $name "Sort")))
          ($contexts (if (== $names ()) (contexts) (let $all (cons context (cons 0 $bindings)) (contexts $all))))
          ($scope (if (== $names ()) 0 1)))
     (checker:prove $what (same $id)
        (derivation (terms hol) $contexts (inference (sequent 1 (arguments $t $term $own) $scope) 3)))))
(= (hol-session:pairs $xs $ys)
   (case ($xs $ys)
     (((() ()) ())
      (((cons $x $more-xs) (cons $y $more-ys))
       (let $more (hol-session:pairs $more-xs $more-ys) (cons ($x $y) $more))))))
; A text as an entry. SORTS has the entry of each type variable, and AROUND the variables that are bound here, the
; nearest one first, each with the entry of its type.
(= (hol-session:entry $text $sorts $around)
   (case $text
     (((each $x $a $body)
       (let* (($sort (hol-session:sort $a $sorts)) ($b (hol-session:entry $body $sorts (cons ($x $sort) $around))))
         (construct "Abs" (lam $sort $b))))
      ((equals $a $s $t)
       (let* (($sort (hol-session:sort $a $sorts)) ($left (hol-session:entry $s $sorts $around))
              ($right (hol-session:entry $t $sorts $around)))
         (construct "Comb" (construct "Comb" (construct "Equal" $sort) $left) $right)))
      ((cons constant (cons $head $types))
       (let $at (map-atom $types $a (hol-session:sort $a $sorts)) (cons construct (cons $head $at))))
      ((cons $f $arguments)
       (let $function (hol-session:entry $f $sorts $around)
         (foldl-atom $arguments $function $so-far $x
            (let $value (hol-session:entry $x $sorts $around) (construct "Comb" $so-far $value)))))
      ($x (hol-session:variable $x $around 0)))))
(= (hol-session:variable $x $around $between)
   (case $around
     (((cons ($x $sort) $_more) (bound $between $sort))
      ((cons $_y $more) (hol-session:variable $x $more (+ $between 1))))))
(= (hol-session:sort $type $sorts)
   (case $type
     ((bool (construct "Bool")) (ind (construct "type ind"))
      ((to $a $b)
       (let* (($x (hol-session:sort $a $sorts)) ($y (hol-session:sort $b $sorts))) (construct "Fun" $x $y)))
      ($_ (case (collapse (let ($type $entry) (superpose $sorts) $entry)) ((($entry) $entry)))))))
