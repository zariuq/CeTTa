; The TPTP problems of given_clause_tptp.metta, by a procedure derived from
; the language definition of the resolution input.
;
; given_clause_tptp.metta writes one equation per constructor.  Here nothing
; is written per constructor: the definition's own rules give the fold.  Each
; rule (GrammarRule LABEL SORT FIELDS ...) of
; langdef/logic/first_order_resolution_input_v1.metta becomes a row of the
; constructor table, and one fold reads a term of a sort by its constructor's
; row: a field of a builtin carrier is checked as a string or an integer, a
; field of another sort is folded at that sort, and a term whose constructor,
; sort or number of fields the definition does not give is refused.  So the
; fold is the catamorphism of the definition, and it checks the whole term as
; it reads it.
;
; What the definition cannot give is the prover's form itself: it says how
; the input is built, not how the prover writes a clause.  That form is the
; algebra, given as data, one image per constructor of the definition:
; (gctd:image LABEL TEMPLATE).  A template builds the image from the folded
; fields (img:arg I) and the fields as written (img:raw I).  The image
; (img:scope I) makes the constructor the scope of its variables, and its
; image the folded field I: each distinct variable identity in field I gets
; one fresh MeTTa variable.  A name is made by this file's own
; (img:symbol KIND TEXT): the kind's prefix, then the exact text, through
; str:string->symbol and never a reader.  (img:literal SIGN ATOM WRITTEN)
; reads TPTP's $true and $false in the WRITTEN atom: a literal that is true
; makes its clause true, which the scope leaves out of the problem, and a
; false one is left out of its clause.  (img:literal ...) also reads
; $distinct(T...): a positive one splits its clause into one clause per pair,
; with Ti != Tj in its place, a negative one becomes the equations of every
; pair.  (img:number KIND TEXT) is an integer by its canonical value, and
; refuses a rational or real number.  (img:interpreted CLAUSES) adds the
; disequation of every pair of distinct objects and integers the problem holds,
; found by a fold of the same rows over the problem as written.
; A law checks that the images and the definition's constructors are the
; same set.
;
;   (gctd:clauses FILE)          the problem's clauses in the prover's form
;   (gctd:problem-clauses TERM)  the clauses of a resolution input term, or
;                                (Refused (NotOfSort SORT TERM))

!(import! &self ../../langdef/logic/first_order_resolution_input_v1.metta)
!(import! &self ../../lib/lib_tptp.metta)
!(import! &self str)

; ---------------------------------------------------- the definition --
(= (gctd:definition)
   (match &self (GSLTLanguageDefWireV1 "FirstOrderResolutionInput" $types $rules $equations $rewrites)
          (Definition $types $rules)))

(= (gctd:wire-list LNil) ())
(= (gctd:wire-list (LCons $first $rest))
   (let $tail (gctd:wire-list $rest) (cons-atom $first $tail)))

(= (gctd:field-sort (TermSimple $name (TBase $sort))) $sort)
(= (gctd:field-sorts $fields)
   (if (== $fields ()) ()
       (let ($first $rest) (decons-atom $fields)
         (let $sort (gctd:field-sort $first)
           (let $sorts (gctd:field-sorts $rest) (cons-atom $sort $sorts))))))

; One row per constructor and per declared carrier, added to the space once.
(= (gctd:install-rule (GrammarRule $label $sort $fields $syntax $eval))
   (let $sorts (gctd:field-sorts (gctd:wire-list $fields))
     (let $constructor (parse $label)
       (add-atom &self (gctd:constructor $constructor $sort $sorts)))))
(= (gctd:install-type (TypeDecl $sort $carrier))
   (add-atom &self (gctd:carrier $sort $carrier)))
(= (gctd:install-all $items $installer)
   (if (== $items ()) installed
       (let ($first $rest) (decons-atom $items)
         (let $u ($installer $first) (gctd:install-all $rest $installer)))))
(= (gctd:install)
   (let (Definition $types $rules) (gctd:definition)
     (let $t (gctd:install-all (gctd:wire-list $types) gctd:install-type)
       (gctd:install-all (gctd:wire-list $rules) gctd:install-rule))))
!(gctd:install)

; ---------------------------------------------------------- the fold --
(= (gctd:refused? $value)
   (if (== (get-metatype $value) Expression)
       (if (== $value ()) False
           (let ($head $rest) (decons-atom $value) (== $head Refused)))
       False))
(= (gctd:refuse $sort $term) (Refused (NotOfSort $sort $term)))

(= (gctd:fold $sort $term $env)
   (case (match &self (gctd:carrier $sort $carrier) $carrier)
     ((CarrierBuiltinString
        (if (== (get-type $term) String) $term (gctd:refuse $sort $term)))
      (CarrierBuiltinInt
        (if (== (get-type $term) Number) $term (gctd:refuse $sort $term)))
      (CarrierAst (gctd:fold-node $sort $term $env))
      ($other (gctd:refuse $sort $term)))))

(= (gctd:fold-node $sort $term $env)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) (gctd:refuse $sort $term)
           (let ($label $arguments) (decons-atom $term)
             (case (collapse (match &self (gctd:constructor $label $sort $sorts) $sorts))
               ((($sorts)
                  (if (== (size-atom $arguments) (size-atom $sorts))
                      (gctd:apply-image $label $arguments $sorts $env)
                      (gctd:refuse $sort $term)))
                ($none (gctd:refuse $sort $term))))))
       (gctd:refuse $sort $term)))

; The fields folded at their sorts; the first refusal is the result.
(= (gctd:fold-fields $arguments $sorts $env)
   (if (== $arguments ()) ()
       (let ($argument $more) (decons-atom $arguments)
         (let ($sort $sorts-more) (decons-atom $sorts)
           (let $value (gctd:fold $sort $argument $env)
             (if (gctd:refused? $value) $value
                 (let $values (gctd:fold-fields $more $sorts-more $env)
                   (if (gctd:refused? $values) $values (cons-atom $value $values)))))))))

(= (gctd:apply-image $label $arguments $sorts $env)
   (let $image (match &self (gctd:image $label $template) $template)
     (case $image
       (((img:scope $index)
          (let $scoped (gctd:scope-environment (gctd:nth $index $sorts) (gctd:nth $index $arguments))
            (let $folded (gctd:fold-fields $arguments $sorts $scoped)
              (if (gctd:refused? $folded) $folded
                  (gctd:clauses-of (gctd:nth $index $folded))))))
        ($template
          (let $folded (gctd:fold-fields $arguments $sorts $env)
            (if (gctd:refused? $folded) $folded
                (gctd:build $template $folded $arguments $env))))))))

(= (gctd:nth $index $items)
   (let ($first $rest) (decons-atom $items)
     (if (== $index 1) $first (gctd:nth (- $index 1) $rest))))

; ------------------------------------------------------- the images --
(= (gctd:build (img:arg $index) $folded $raw $env) (gctd:nth $index $folded))
(= (gctd:build (img:raw $index) $folded $raw $env) (gctd:nth $index $raw))
(= (gctd:build (img:nil) $folded $raw $env) ())
(= (gctd:build (img:checked) $folded $raw $env) checked)
(= (gctd:build (img:text $text) $folded $raw $env) $text)
(= (gctd:build (img:cons $head $tail) $folded $raw $env)
   (let $h (gctd:build $head $folded $raw $env)
     (let $t (gctd:build $tail $folded $raw $env)
       (gctd:prepend $h $t))))
(= (gctd:build (img:number $kind $text) $folded $raw $env)
   (let $k (gctd:build $kind $folded $raw $env)
     (let $t (gctd:build $text $folded $raw $env)
       (case $k
         (((fo-resolution:number-integer)
            (let $value (str:string->number $t)
              (let $canonical (str:number->string $value) (tptp-number $canonical))))
          ((fo-resolution:number-rational) (Refused (UninterpretedNumber rational $t)))
          ((fo-resolution:number-real) (Refused (UninterpretedNumber real $t))))))))
(= (gctd:build (img:interpreted $clauses) $folded $raw $env)
   (let $cs (gctd:build $clauses $folded $raw $env)
     (let $constants (gctd:interpreted-constants (gctd:nth 2 $raw))
       (if (gctd:refused? $constants) $constants
           (gctd:concatenate $cs (gctd:all-unequal $constants))))))
(= (gctd:build (img:literal $sign $atom $written) $folded $raw $env)
   (let $w (gctd:build $written $folded $raw $env)
     (case (gctd:truth-of $w)
       ((img:open
          (let $a (gctd:build $atom $folded $raw $env)
            (if (gctd:distinct-written? $w) (img:distinct $sign (gctd:arguments-of $a)) ($sign $a))))
        ($truth (gctd:signed-truth $sign $truth))))))
(= (gctd:build (img:node $name $a) $folded $raw $env)
   (let $x (gctd:build $a $folded $raw $env) ($name $x)))
(= (gctd:build (img:node $name $a $b) $folded $raw $env)
   (let $x (gctd:build $a $folded $raw $env)
     (let $y (gctd:build $b $folded $raw $env) ($name $x $y))))
(= (gctd:build (img:apply $function $arguments) $folded $raw $env)
   (let $f (gctd:build $function $folded $raw $env)
     (let $xs (gctd:build $arguments $folded $raw $env)
       (if (== $xs ()) $f (cons-atom $f $xs)))))
(= (gctd:build (img:symbol $kind $text) $folded $raw $env)
   (let $k (gctd:build $kind $folded $raw $env)
     (let $t (gctd:build $text $folded $raw $env)
       (let $spelling (str:concat $k $t) (str:string->symbol $spelling)))))
(= (gctd:build (img:variable $identity) $folded $raw $env)
   (let $id (gctd:build $identity $folded $raw $env) (gctd:variable $id $env)))

(gctd:image fo-resolution:source-digest (img:checked))
(gctd:image fo-resolution:occurrence (img:checked))
(gctd:image fo-resolution:included-occurrence (img:checked))
(gctd:image fo-resolution:clausal-occurrence (img:checked))
(gctd:image fo-resolution:formula-name-atomic (img:checked))
(gctd:image fo-resolution:formula-name-integer (img:checked))
(gctd:image fo-resolution:role (img:checked))
(gctd:image fo-resolution:symbol-lower (img:text "tptp-lower:"))
(gctd:image fo-resolution:symbol-quoted (img:text "tptp-quoted:"))
(gctd:image fo-resolution:symbol-defined (img:text "tptp-defined:"))
(gctd:image fo-resolution:symbol-system (img:text "tptp-system:"))
(gctd:image fo-resolution:symbol-skolem (img:text "tptp-skolem:"))
(gctd:image fo-resolution:symbol-definition (img:text "tptp-definition:"))
(gctd:image fo-resolution:symbol-name (img:symbol (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:variable-name (img:checked))
(gctd:image fo-resolution:variable-id (img:checked))
(gctd:image fo-resolution:number-integer (img:checked))
(gctd:image fo-resolution:number-rational (img:checked))
(gctd:image fo-resolution:number-real (img:checked))
(gctd:image fo-resolution:term-variable (img:variable (img:raw 1)))
(gctd:image fo-resolution:term-function (img:apply (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:term-number (img:number (img:raw 1) (img:arg 2)))
(gctd:image fo-resolution:term-distinct (img:node tptp-distinct (img:arg 1)))
(gctd:image fo-resolution:terms-nil (img:nil))
(gctd:image fo-resolution:terms-cons (img:cons (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:atom-predicate (img:apply (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:atom-equality (img:node eq (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:literal-positive (img:literal pos (img:arg 1) (img:raw 1)))
(gctd:image fo-resolution:literal-negative (img:literal neg (img:arg 1) (img:raw 1)))
(gctd:image fo-resolution:literals-nil (img:nil))
(gctd:image fo-resolution:literals-cons (img:cons (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:clause (img:scope 4))
(gctd:image fo-resolution:clauses-nil (img:nil))
(gctd:image fo-resolution:clauses-cons (img:cons (img:arg 1) (img:arg 2)))
(gctd:image fo-resolution:problem (img:interpreted (img:arg 2)))

; ---------------------------------------------------------- $true, $false --
; The written atom $true or $false, as TPTP reads it: (img:truth BOOL), or
; img:open for any other atom.
(= (gctd:truth-of $written)
   (case $written
     (((fo-resolution:atom-predicate
         (fo-resolution:symbol-name (fo-resolution:symbol-defined) "true") (fo-resolution:terms-nil))
        (img:truth True))
      ((fo-resolution:atom-predicate
         (fo-resolution:symbol-name (fo-resolution:symbol-defined) "false") (fo-resolution:terms-nil))
        (img:truth False))
      ($other img:open))))
(= (gctd:signed-truth pos (img:truth $value)) (img:truth $value))
(= (gctd:signed-truth neg (img:truth True)) (img:truth False))
(= (gctd:signed-truth neg (img:truth False)) (img:truth True))
; The clauses a clause's literals stand for, (img:clauses CLAUSE ...): none
; where a literal is true; otherwise the false literals left out and each
; $distinct literal read.
(= (gctd:clauses-of $literals)
   (if (gctd:member (img:truth True) $literals) (img:clauses)
       (cons-atom img:clauses (gctd:split (gctd:without (img:truth False) $literals)))))
; Clause lists: a positive $distinct literal gives one clause per pair of its
; arguments, a negative one all the equations in one.
(= (gctd:split $literals)
   (if (== $literals ()) (())
       (let ($first $rest) (decons-atom $literals)
         (let $tails (gctd:split $rest)
           (case $first
             (((img:distinct pos $arguments)
                (gctd:each-pair-prefix (gctd:pairs-of $arguments) $tails))
              ((img:distinct neg $arguments)
                (gctd:prefix-all (gctd:equations-of-pairs (gctd:pairs-of $arguments)) $tails))
              ($literal (gctd:prefix-all ($literal) $tails))))))))
(= (gctd:prefix-all $prefix $tails)
   (if (== $tails ()) ()
       (let ($tail $rest) (decons-atom $tails)
         (let $one (gctd:concatenate $prefix $tail)
           (let $more (gctd:prefix-all $prefix $rest) (cons-atom $one $more))))))
(= (gctd:each-pair-prefix $pairs $tails)
   (if (== $pairs ()) ()
       (let ((Pair $s $t) $rest) (decons-atom $pairs)
         (gctd:concatenate (gctd:prefix-all ((neg (eq $s $t))) $tails)
                           (gctd:each-pair-prefix $rest $tails)))))
(= (gctd:equations-of-pairs $pairs)
   (if (== $pairs ()) ()
       (let ((Pair $s $t) $rest) (decons-atom $pairs)
         (let $more (gctd:equations-of-pairs $rest) (cons-atom (pos (eq $s $t)) $more)))))
(= (gctd:pairs-of $items)
   (if (== $items ()) ()
       (let ($first $rest) (decons-atom $items)
         (gctd:concatenate (gctd:pairs-from $first $rest) (gctd:pairs-of $rest)))))
(= (gctd:pairs-from $item $others)
   (if (== $others ()) ()
       (let ($other $rest) (decons-atom $others)
         (let $more (gctd:pairs-from $item $rest) (cons-atom (Pair $item $other) $more)))))
(= (gctd:concatenate $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $rest) (decons-atom $xs) (let $zs (gctd:concatenate $rest $ys) (cons-atom $x $zs)))))
; A clause image, or the clauses one stands for, into a clause list.
(= (gctd:prepend $head $tail)
   (if (gctd:clause-group? $head)
       (let ($tag $clauses) (decons-atom $head) (gctd:concatenate $clauses $tail))
       (cons-atom $head $tail)))
(= (gctd:clause-group? $value)
   (if (== (get-metatype $value) Expression)
       (if (== $value ()) False (== (car-atom $value) img:clauses))
       False))
(= (gctd:distinct-written? $written)
   (case $written
     (((fo-resolution:atom-predicate
         (fo-resolution:symbol-name (fo-resolution:symbol-defined) "distinct") $arguments)
        True)
      ($other False))))
(= (gctd:arguments-of $atom)
   (if (== (get-metatype $atom) Expression) (cdr-atom $atom) ()))

; The distinct objects and integers of the problem as written, each folded to
; the prover's form once, as a list, or the refusal of a number.
(= (gctd:interpreted-constants $clauses)
   (let $written (gctd:collect-constants "Clauses" $clauses ())
     (gctd:fold-each $written ())))
(= (gctd:fold-each $terms $done)
   (if (== $terms ()) $done
       (let ($term $rest) (decons-atom $terms)
         (let $value (gctd:fold "Term" $term ())
           (if (gctd:refused? $value) $value
               (gctd:fold-each $rest (if (gctd:member $value $done) $done (gctd:append-one $done $value))))))))
(= (gctd:all-unequal $constants)
   (gctd:concatenate-map-pairs (gctd:pairs-of $constants)))
(= (gctd:concatenate-map-pairs $pairs)
   (if (== $pairs ()) ()
       (let ((Pair $s $t) $rest) (decons-atom $pairs)
         (let $more (gctd:concatenate-map-pairs $rest) (cons-atom ((neg (eq $s $t))) $more)))))
; The written terms whose constructor is term-distinct or term-number, by a
; fold of the definition's rows (as gctd:collect, with constructors chosen).
(= (gctd:collect-constants $sort $term $found)
   (case (match &self (gctd:carrier $sort $carrier) $carrier)
     ((CarrierAst
        (if (== (get-metatype $term) Expression)
            (if (== $term ()) $found
                (let ($label $arguments) (decons-atom $term)
                  (if (or (== $label fo-resolution:term-distinct) (== $label fo-resolution:term-number))
                      (gctd:append-one $found $term)
                      (case (collapse (match &self (gctd:constructor $label $sort $sorts) $sorts))
                        ((($sorts)
                           (if (== (size-atom $arguments) (size-atom $sorts))
                               (gctd:collect-constant-fields $arguments $sorts $found)
                               $found))
                         ($none $found))))))
            $found))
      ($other $found))))
(= (gctd:collect-constant-fields $arguments $sorts $found)
   (if (== $arguments ()) $found
       (let ($argument $more) (decons-atom $arguments)
         (let ($sort $sorts-more) (decons-atom $sorts)
           (let $after (gctd:collect-constants $sort $argument $found)
             (gctd:collect-constant-fields $more $sorts-more $after))))))
(= (gctd:without $item $items)
   (if (== $items ()) ()
       (let ($first $rest) (decons-atom $items)
         (let $tail (gctd:without $item $rest)
           (if (== $first $item) $tail (cons-atom $first $tail))))))

; ----------------------------------------------------- variable scopes --
; The distinct terms of sort VariableId within a term of SORT, in order of
; first occurrence: a second fold of the same rows.
(= (gctd:collect $target $sort $term $found)
   (if (== $sort $target)
       (if (gctd:member $term $found) $found (gctd:append-one $found $term))
       (case (match &self (gctd:carrier $sort $carrier) $carrier)
         ((CarrierAst
            (if (== (get-metatype $term) Expression)
                (if (== $term ()) $found
                    (let ($label $arguments) (decons-atom $term)
                      (case (collapse (match &self (gctd:constructor $label $sort $sorts) $sorts))
                        ((($sorts)
                           (if (== (size-atom $arguments) (size-atom $sorts))
                               (gctd:collect-fields $target $arguments $sorts $found)
                               $found))
                         ($none $found)))))
                $found))
          ($other $found)))))
(= (gctd:collect-fields $target $arguments $sorts $found)
   (if (== $arguments ()) $found
       (let ($argument $more) (decons-atom $arguments)
         (let ($sort $sorts-more) (decons-atom $sorts)
           (let $after (gctd:collect $target $sort $argument $found)
             (gctd:collect-fields $target $more $sorts-more $after))))))
(= (gctd:member $item $items)
   (if (== $items ()) False
       (let ($first $rest) (decons-atom $items)
         (if (== $first $item) True (gctd:member $item $rest)))))
(= (gctd:append-one $items $item)
   (if (== $items ()) ($item)
       (let ($first $rest) (decons-atom $items)
         (let $tail (gctd:append-one $rest $item) (cons-atom $first $tail)))))

(= (gctd:fresh $id) (Var $id $variable))
(= (gctd:fresh-all $ids)
   (if (== $ids ()) ()
       (let ($id $rest) (decons-atom $ids)
         (let $entry (gctd:fresh $id)
           (let $entries (gctd:fresh-all $rest) (cons-atom $entry $entries))))))
(= (gctd:scope-environment $sort $term)
   (gctd:fresh-all (gctd:collect "VariableId" $sort $term ())))
(= (gctd:variable $id $env)
   (let ($entry $rest) (decons-atom $env)
     (let (Var $entry-id $variable) $entry
       (if (== $entry-id $id) $variable (gctd:variable $id $rest)))))

; ---------------------------------------------------------- entries --
(= (gctd:problem-clauses $problem) (gctd:fold "Problem" $problem ()))

(= (gctd:problem $file $library)
   (let $environment
        (tptp:load-compact-include-environment-with-reader
          (tptp:open-reader strict) tagged $file $library)
     (case (tptp:include-environment->clausified-resolution-input $environment)
       (((TPTP:ClausifiedResolutionInputV1 $problem $record) $problem)
        ($other (NoProblem $other))))))
(= (gctd:clauses $file)
   (case (gctd:problem $file TPTP:NoLibraryRoot)
     (((NoProblem $why) (NoProblem $why))
      ($problem (gctd:problem-clauses $problem)))))
