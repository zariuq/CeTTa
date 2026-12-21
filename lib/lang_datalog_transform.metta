; An opt-in lowering for the relational fragment of numeric Datalog.
; The inputs are a captured Space of signed integers and a D0 plan.
; Completion observes the declared relations as sets. A budget counts
; Transform rounds, including the final round without a new fact.
; Read the checked program from its owning language.
; Decode only constructor applications and vectors with no open tail.
!(import! &self lang)

(= (dlt:list LNil) ())
(= (dlt:list (LCons $a $more))
   (let* (($x (dlt:decode $a)) ($xs (dlt:list $more))) (cons-atom $x $xs)))
(= (dlt:decode (PApp $name $fields))
   (let $args (dlt:list $fields) (cons-atom $name $args)))
(= (dlt:decode (PCollection "Mettapedia.OSLF.MeTTaIL.Syntax.CollType.vec" $items RNone))
   (dlt:list $items))
; A live edit can invalidate a retained plan. Re-read its captured source
; once in the current language, leaving ordinary execution available.
(= (dlt:read $language (LangProgramV1 $plan))
   (case (__cetta_lib_module_program_data_v1 $language $plan)
     (((LangRecompileSourceV1 $source)
        (let (LangProgramV1 $next) (lang:compile $language $source)
          (__cetta_lib_module_program_data_v1 $language $next)))
      ($item $item))))
(= (dlt:program $language $plan)
   (let* (((LangStaticNativeV1 $_source $_forest $checked) (dlt:read $language $plan))
          ($wire (lang-internal:json-field $checked "program"))
          ($data (parse $wire))
          (("Program" $statements) (dlt:decode $data)))
     $statements))

; One environment per clause. Each use of a named variable within the
; clause denotes the same MeTTa variable. Anonymous fields are fresh.
(= (dlt:fresh $name $env) (Slot $var (cons-atom (Binding $name $var) $env)))
(= (dlt:find $name $rest $env)
   (if (== $rest ()) (dlt:fresh $name $env)
       (let ((Binding $key $var) $tail) (decons-atom $rest)
          (if (== $name $key) (Slot $var $env) (dlt:find $name $tail $env)))))
(= (dlt:field ("VariableArgument" ("Variable" ($name))) $env) (dlt:find $name $env $env))
(= (dlt:field ("AnonymousArgument") $env) (Slot $new $env))
(= (dlt:field ("ValueArgument" ("IntegerValue" ($s))) $env)
   (Slot (str:string->number $s) $env))
(= (dlt:fields $args $env)
   (if (== $args ()) (Fields () $env)
       (let* ((($a $more) (decons-atom $args))
              ((Slot $v $next) (dlt:field $a $env))
              ((Fields $tail $out) (dlt:fields $more $next)))
         (Fields (cons-atom $v $tail) $out))))

; The relation name stays a string in a data row. It cannot invoke a
; definition in the host, even if the spelling is a MeTTa operation.
(= (dlt:name ("Relation" ("QualifiedName" (($name))))) $name)
(= (dlt:term $sig $rel ("Tuple" $args) $env)
   (let* (($name (dlt:name $rel))
          ($arity (size-atom $args))
          ((Fields $vs $out) (dlt:fields $args $env)))
      (if (== (collapse (match $sig (Decl $name $arity) known)) (known))
          (AtomEnv (cons-atom D0 (cons-atom $name $vs)) $out)
          (empty))))
(= (dlt:body $sig $atoms $env)
   (if (== $atoms ()) (Body () $env)
       (let* (((("PositiveAtom" $rel $args) $more) (decons-atom $atoms))
              ((AtomEnv $term $next) (dlt:term $sig $rel $args $env))
              ((Body $rest $out) (dlt:body $sig $more $next)))
         (Body (cons-atom $term $rest) $out))))
(= (dlt:rule $sig $n ("Clause" $rel $args $atoms))
   (let* (((Body $reads $env) (dlt:body $sig $atoms ()))
          ((AtomEnv $head $out) (dlt:term $sig $rel $args $env)))
      (if (== (size-atom $out) (size-atom $env))
          (rule $n (cons-atom read $reads) (make $head))
          (empty))))

; Admit number columns, positive atoms and a single unqualified name.
; An unsupported statement fails the whole translation.
(= (dlt:numeric $attribute)
   (case $attribute ((("Attribute" $_name ("NumberType")) True) ($_other False))))
(= (dlt:declarations $sig $statements)
   (collapse (let ("Declaration" ("RelationDeclaration" $rel $attrs)) (superpose $statements)
     (let* (($name (dlt:name $rel)) ($arity (size-atom $attrs)))
       (add-atom $sig (Decl $name $arity))))))
(= (dlt:lower $sig $statements $n $rules $inputs $outputs)
   (if (== $statements ()) (DatalogRules $rules $inputs $outputs)
       (let ($s $tail) (decons-atom $statements)
          (case $s
            ((("Declaration" ("RelationDeclaration" $rel $attrs))
               (let $name (dlt:name $rel)
                 (if (foldl-atom $attrs True $prev $a (and $prev (dlt:numeric $a)))
                     (dlt:lower $sig $tail $n $rules $inputs $outputs) (empty))))
             (("InputRelation" $rel)
               (let* (($name (dlt:name $rel)) ($arity (match $sig (Decl $name $k) $k)))
                 (dlt:lower $sig $tail $n $rules (cons-atom ($name $arity) $inputs) $outputs)))
             (("OutputRelation" $rel)
               (let* (($name (dlt:name $rel)) ($arity (match $sig (Decl $name $k) $k)))
                 (dlt:lower $sig $tail $n $rules $inputs (cons-atom ($name $arity) $outputs))))
             (("PositiveRule" $clause)
               (let $rule (dlt:rule $sig $n $clause)
                 (dlt:lower $sig $tail (+ $n 1) (cons-atom $rule $rules) $inputs $outputs)))
             ($_other (empty)))))))
(= (dlt:translate $language $plan)
   (let* (($statements (dlt:program $language $plan))
          ($sig (new-space))
          ($_load (dlt:declarations $sig $statements)))
     (dlt:lower $sig $statements 0 () () ())))

; Accept a closed snapshot of numeric input relations. Reject the entire
; optimization on foreign rows or unsupported values. Duplicate inputs
; have a single representative in the private set used for saturation.
(= (dlt:integer $x)
   (if (== (get-type $x) Number)
       (if (< $x 0)
           (let $m (- 0 $x) (and (langdef:natural-budget? $m) (<= $m 9223372036854775808)))
           (and (langdef:natural-budget? $x) (<= $x 9223372036854775807)))
       False))
(= (dlt:copy $facts $inputs $row)
   (if (== (get-metatype $row) Expression)
       (if (== $row ()) False
           (if (== (get-metatype (car-atom $row)) Symbol)
               (dlt:copy-row $facts $inputs $row) False))
       False))
(= (dlt:copy-row $facts $inputs $row)
   (let* ((($head $args) (decons-atom $row))
          ($name (str:symbol->string $head))
          ($arity (size-atom $args)))
     (if (and (foldl-atom $inputs False $seen $spec (or $seen (== $spec ($name $arity))))
              (foldl-atom $args True $ok $v (and $ok (dlt:integer $v))))
         (let $fact (cons-atom D0 (cons-atom $name $args)) (add-atom $facts $fact))
         False)))
; A translation is a value built from the source at this point. It has
; no mutable input or closure state. Use run to acquire a fresh translation
; under live compiler assumptions, or apply a stored rule set explicitly.
(= (dlt:freeze $language $plan)
   (case (collapse (dlt:translate $language $plan))
     ((($program) $program) ($_other DltOutside))))
(= (dlt:run $language $plan $space $rounds)
   (let $program (dlt:freeze $language $plan) (dlt:apply $program $space $rounds)))
(= (dlt:apply DltOutside $space $rounds) DltOutside)
(= (dlt:apply (DatalogRules $rules $inputs $outputs) $space $rounds)
   (let* (($facts (new-space set))
          ($rows (collapse (get-atoms $space)))
          ($valid (foldl-atom $rows True $ok $row
                   (if $ok (dlt:copy $facts $inputs $row) False))))
      (if $valid
          (case (saturate $facts $rules $rounds)
            ((complete (DltComplete $facts $outputs))
             (fuel-exhausted DltFuelExhausted)
             ($other (DltFailure $other))))
          DltOutside)))
