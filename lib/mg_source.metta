; Reads what `megalodon -sexprinfo` prints about a document of Megalodon.
;
;   (mg:source-parser)        a parser compiled from the grammar langdef/megalodon/MgSyntax.module
;   (mg:record PARSER TEXT N) (Tree RECORD), or why this text of the line N is none. A record is called as in the
;                             grammar: (MgAxiom NAME LABEL COUNT FORMULA LINE)
;
; And it writes the parts of a record as entries for a session of the calculus, with the constructors of
; langdef/megalodon/MegalodonLogic.module:
;   (mg:type TYPE), (mg:term TERM), (mg:proof PROOF)
; A constant is known by its label, and so is a proposition. (mg:constant-name LABEL) and
; (mg:proposition-name LABEL) are the names of their constructors. A primitive can be mentioned by its number
; too, and (mg:primitive NUMBER LABEL) says which constant it is, one number for one constant. The choice
; operator is the primitive 0 at a type. It has no label, and (mg:choice-name) is the name of its constructor.
;
; Megalodon counts the variables outwards from where they stand, and the hypotheses too, each by itself. An
; entry has one count for both. This file decides nothing about a term or a proof. It only finds that a
; number has no binder or two constants, or that a form is not read here, and says so with checker:is-wrong.
!(import! &self "checker_session.metta")
; (Primitive NUMBER LABEL)
!(bind! &mg:primitives (new-space))

(= (mg:source-parser) (checker:source-parser "megalodon/MgSyntax.module" "Records" "MgRecord"))
(= (mg:record $parser $text $n) (checker:read $parser $text $n))

(= (mg:constant-name $label) (str:concat "constant " $label))
(= (mg:proposition-name $label) (str:concat "proposition " $label))
(= (mg:choice-name) "choice")
(= (mg:primitive $n $label)
   (if (and (== (mg:primitive-labels $n) ()) (not (mg:is-primitive $label)))
       (let $_kept (add-atom &mg:primitives (Primitive $n $label)) true) (checker:is-wrong (PrimitiveTwice $n))))
(= (mg:primitive-labels $n) (collapse (match &mg:primitives (Primitive $n $label) $label)))
(= (mg:is-primitive $label) (not (== (collapse (match &mg:primitives (Primitive $n $label) $n)) ())))

(= (mg:type $type)
   (case $type
     (((MgSet) (construct "Set")) ((MgProp) (construct "Prop")) ((MgTypeVariable $i) (name $i "Sort"))
      ((MgFunctions $a $b) (let* (($x (mg:type $a)) ($y (mg:type $b))) (construct "Fun" $x $y))))))

; TERMS and PROOFS have for each binder around this place that binds a term, or a proof, how many binders
; stand outside of it, and the sort of what it binds. The nearest one is first. DEPTH binders stand around
; this place.
(= (mg:term $term) (mg:term-in $term () 0))
(= (mg:term-in $term $terms $depth)
   (case $term
     (((MgVariable $i) (mg:bound $i $i $terms $depth))
      ((MgApplied $f $a) (let* (($x (mg:term-in $f $terms $depth)) ($y (mg:term-in $a $terms $depth))) (construct "Ap" $x $y)))
      ((MgImplies $p $q) (let* (($x (mg:term-in $p $terms $depth)) ($y (mg:term-in $q $terms $depth))) (construct "Imp" $x $y)))
      ((MgFunction $a $b) (let $body (mg:below $a $b $terms $depth) (construct "Lam" $body)))
      ((MgForAll $a $b) (let $body (mg:below $a $b $terms $depth) (construct "All" $body)))
      ($_ (mg:constant $term ())))))
(= (mg:below $type $body $terms $depth)
   (let* (($sort (mg:type $type)) ($inside (+ $depth 1)) ($b (mg:term-in $body (cons ($depth $sort) $terms) $inside)))
     (lam $sort $b)))
(= (mg:bound $i $n $around $depth)
   (case $around
     ((() (checker:is-wrong (NoBinder $n)))
      ((cons ($outside $sort) $more)
       (if (== $i 0) (let $between (- (- $depth $outside) 1) (bound $between $sort))
           (mg:bound (- $i 1) $n $more $depth))))))
; A constant at its types.
(= (mg:constant $term $types)
   (case $term
     (((MgConstant $label) (mg:at-types (mg:constant-name $label) $types))
      ((MgBuiltIn $n)
       (if (and (== $n 0) (not (== $types ()))) (mg:at-types (mg:choice-name) $types)
           (case (mg:primitive-labels $n)
             (((cons $label $_more) (mg:at-types (mg:constant-name $label) $types)) ($_ (checker:is-wrong (NoPrimitive $n)))))))
      ((MgAtType $constant $type) (let $sort (mg:type $type) (mg:constant $constant (cons $sort $types))))
      ($_ (checker:is-wrong (NotRead "a term that is no constant, at a type"))))))
(= (mg:at-types $name $types) (cons construct (cons $name $types)))

(= (mg:proof $proof) (mg:proof-in $proof () () 0))
(= (mg:proof-in $proof $terms $proofs $depth)
   (case $proof
     (((MgHypothesis $i) (mg:bound $i $i $proofs $depth))
      ((MgProofAtTerm $d $a)
       (let* (($x (mg:proof-in $d $terms $proofs $depth)) ($y (mg:term-in $a $terms $depth))) (construct "PTmAp" $x $y)))
      ((MgProofAtProof $d $e)
       (let* (($x (mg:proof-in $d $terms $proofs $depth)) ($y (mg:proof-in $e $terms $proofs $depth))) (construct "PPfAp" $x $y)))
      ((MgAssume $formula $d)
       (let* (($p (mg:term-in $formula $terms $depth)) ($sort (construct "Proof")) ($inside (+ $depth 1))
              ($body (mg:proof-in $d $terms (cons ($depth $sort) $proofs) $inside)))
         (construct "PLam" $p (lam $sort $body))))
      ((MgLet $type $d)
       (let* (($sort (mg:type $type)) ($inside (+ $depth 1))
              ($body (mg:proof-in $d (cons ($depth $sort) $terms) $proofs $inside)))
         (construct "TLam" (lam $sort $body))))
      ($_ (mg:cited $proof ())))))
; A proposition that was stated before, at its types.
(= (mg:cited $proof $types)
   (case $proof
     (((MgKnown $label) (mg:at-types (mg:proposition-name $label) $types))
      ((MgKnownAtType $cited $type) (let $sort (mg:type $type) (mg:cited $cited (cons $sort $types))))
      ($_ (checker:is-wrong (NotRead "a proof that is no proposition, at a type"))))))
