; The glue of a rulec stage hosted in CeTTa, from the stage's signature: a C
; header that names each operator of the stage's GSLT presentations (the
; stage's rules first, then the presentations of the host relations they
; ask), with the argument positions of each constructor that the stage reads
; as constructors.
;   arguments: OUT ENTRY READS SOURCE...
; ENTRY is the stage's entry mode (RELATION:MODES).  READS names the host
; relations' arguments the host reads as constructors, RELATION/POSITION
; separated by commas ("none" for none).  The header defines
;   RC_STAGE_ENTRY            the entry mode, a string
;   RC_STAGE_SIGNATURE(X)     X(ID, "NAME", ARITY, READ) per operator, in the
;                             sources' order, each name once
; ID is the name with ':', '-' and '.' written '_' and any other character
; that is not a letter, a digit or '_' written _cN_ (N its code point), and,
; for a name declared at several arities, '_' and the arity after it.  READ has bit I set when
; position I of the constructor is read as a constructor: a rule of the first
; source matches a constructor or a literal there in its head, or binds a
; variable there that it passes on whole as the term of a premise, or at a
; position that is read itself (a host argument READS names among them); the
; least such set.  native/rule_components/rc_stage.h makes the header C: the
; symbols, the constructors, the stage's entry, and the lifting of a term
; into the constructors at the positions read.

!(import! &self fs)
!(import! &self str)
!(import! &self system)

(= (sig:string $x) (if (== (get-metatype $x) Symbol) (str:symbol->string $x) $x))

(= (sig:append () $ys) $ys)
(= (sig:append $xs $ys)
   (let* ((($x $rest) (decons-atom $xs)) ($tail (sig:append $rest $ys))) (cons-atom $x $tail)))

; ── reading ──

(= (sig:read $path)
   (let* (($space (new-space))
          ($file (fs:canonical-path $path))
          ($loaded (import! $space $file)))
     (match $space (gslt-presentation-v1 $name $signature $equations $rewrites)
       (presentation $signature $rewrites))))

(= (sig:read-all ()) ())
(= (sig:read-all $paths)
   (let* ((($p $rest) (decons-atom $paths)) ($x (sig:read $p)) ($more (sig:read-all $rest)))
     (cons-atom $x $more)))

(= (sig:operators ()) ())
(= (sig:operators $presentations)
   (let* ((($p $rest) (decons-atom $presentations))
          ((presentation $signature $rewrites) $p)
          (($head $ops) (decons-atom $signature))
          ($more (sig:operators $rest)))
     (sig:append $ops $more)))

; ── the positions read ──

(= (sig:variable $x)
   (if (== (get-metatype $x) Symbol) (str:starts-with (str:symbol->string $x) "?") False))

; A head pattern's part at (CTOR POSITION): a variable's occurrence, or a
; position read.
(= (sig:pattern-part $rule $ctor $i $x)
   (if (sig:variable $x)
       (add-atom &facts (occ $rule $x $ctor $i))
       (let $_ (add-atom &facts (read $ctor $i)) (sig:pattern $rule $x))))
(= (sig:pattern $rule $x)
   (if (== (get-metatype $x) Expression)
       (if (== $x ()) ok
           (let ($c $args) (decons-atom $x) (sig:pattern-parts $rule $c 0 $args)))
       ok))
(= (sig:pattern-parts $rule $c $i ()) ok)
(= (sig:pattern-parts $rule $c $i $args)
   (let* ((($a $rest) (decons-atom $args))
          ($_ (sig:pattern-part $rule $c $i $a))
          ($j (+ $i 1)))
     (sig:pattern-parts $rule $c $j $rest)))

; A premise's term: a variable passed whole, or at (CTOR POSITION), a host
; relation's argument counted as its position.
(= (sig:term $rule $x)
   (if (== (get-metatype $x) Expression)
       (if (== $x ()) ok
           (let ($c $args) (decons-atom $x) (sig:term-parts $rule $c 0 $args)))
       ok))
(= (sig:term-parts $rule $c $i ()) ok)
(= (sig:term-parts $rule $c $i $args)
   (let* ((($a $rest) (decons-atom $args))
          ($_ (if (sig:variable $a) (add-atom &facts (src $rule $a $c $i)) (sig:term $rule $a)))
          ($j (+ $i 1)))
     (sig:term-parts $rule $c $j $rest)))

(= (sig:goals $relation $rule ()) ok)
(= (sig:goals $relation $rule $goals)
   (let* ((($g $rest) (decons-atom $goals))
          ($_ (if (== (car-atom $g) $relation)
                  (let ($r $p $q) $g
                    (if (sig:variable $p) (add-atom &facts (whole $rule $p)) (sig:term $rule $p)))
                  (sig:term $rule $g))))
     (sig:goals $relation $rule $rest)))

(= (sig:rules ()) ok)
(= (sig:rules $rules)
   (let* ((($r $rest) (decons-atom $rules))
          ((rule $name (head ($relation $lhs $rhs)) $body) $r)
          ($_ (sig:pattern $name $lhs))
          (($b $goals) (decons-atom $body))
          ($_ (sig:goals $relation $name $goals)))
     (sig:rules $rest)))

; READS as facts: "py-store/0,py-delete/0" reads (py-store 0) and (py-delete 0).
(= (sig:reads $text)
   (if (== $text "none") ok (sig:read-list (str:split "," $text))))
(= (sig:read-list ()) ok)
(= (sig:read-list $items)
   (let* ((($item $rest) (decons-atom $items))
          (($name $position) (str:split "/" $item))
          ($relation (str:string->symbol $name))
          ($i (str:string->number $position))
          ($_ (add-atom &facts (read $relation $i))))
     (sig:read-list $rest)))

; One round: a position a head binds a variable at is read when the rule
; passes the variable on whole, or at a position read.
(= (sig:round)
   (let* (($whole (collapse (match &facts (, (occ $r $v $c $i) (whole $r $v)) (read $c $i))))
          ($passed (collapse (match &facts (, (occ $r $v $c $i) (src $r $v $d $j) (read $d $j)) (read $c $i))))
          ($found (unique-atom (sig:append $whole $passed))))
     (sig:add-new $found 0)))
(= (sig:add-new () $n) $n)
(= (sig:add-new $found $n)
   (let* ((($f $rest) (decons-atom $found))
          ($known (collapse (match &facts $f $f)))
          ($m (if (== $known ()) (let $_ (add-atom &facts $f) (+ $n 1)) $n)))
     (sig:add-new $rest $m)))
(= (sig:fixpoint) (if (== (sig:round) 0) ok (sig:fixpoint)))

; ── the header ──

(= (sig:id $name) (str:join "" (sig:id-parts (str:codepoint-values $name))))
(= (sig:id-parts $cs)
   (if (== (size-atom $cs) 0) ()
       (let* ((($c $rest) (decons-atom $cs)) ($p (sig:id-part $c)) ($more (sig:id-parts $rest)))
         (cons-atom $p $more))))
(= (sig:id-part $c)
   (if (or (and (>= $c 48) (<= $c 57))
           (or (and (>= $c 65) (<= $c 90)) (or (and (>= $c 97) (<= $c 122)) (== $c 95))))
       (str:from-codepoints (cons-atom $c ()))
       (if (or (== $c 58) (or (== $c 45) (== $c 46)))
           "_"
           (str:join "" ("_c" (str:number->string $c) "_")))))

(= (sig:mask $ctor $i $arity)
   (if (>= $i $arity) 0
       (let* (($rest (sig:mask $ctor (+ $i 1) $arity))
              ($here (collapse (match &facts (read $ctor $i) yes))))
         (if (== $here ()) (* 2 $rest) (+ 1 (* 2 $rest))))))

; A name declared at several arities has each arity in its ID.
(= (sig:line (operator $name $arity))
   (let* (($text (sig:string $name))
          ($mask (sig:mask $name 0 $arity))
          ($arities (collapse (match &ops (operator $name $a) $a)))
          ($id (if (> (size-atom $arities) 1)
                   (str:join "_" ((sig:id $text) (str:number->string $arity)))
                   (sig:id $text))))
     (str:join "" ("    X(" $id ", \"" $text "\", " (str:number->string $arity) ", "
                   (str:number->string $mask) ")"))))
(= (sig:add-ops ()) ok)
(= (sig:add-ops $ops)
   (let* ((($op $rest) (decons-atom $ops)) ($_ (add-atom &ops $op))) (sig:add-ops $rest)))
(= (sig:lines ()) ())
(= (sig:lines $ops)
   (let* ((($op $rest) (decons-atom $ops)) ($l (sig:line $op)) ($more (sig:lines $rest)))
     (cons-atom $l $more)))

(= (sig:header $entry $reads $sources $ops)
   (let* (($lines (sig:lines $ops))
          ($body (str:join " \\\n" $lines)))
     (str:join "" ("/* Generated by tools/rulec/stage_signature.metta from "
                   (str:join ", " $sources)
                   " (the host reads " $reads "); do not edit.\n * The signature of the rulec stage "
                   $entry ": X(ID, NAME, ARITY, READ) per operator. */\n"
                   "#define RC_STAGE_ENTRY \"" $entry "\"\n"
                   "#define RC_STAGE_SIGNATURE(X) \\\n" $body "\n"))))

(= (sig:strings ()) ())
(= (sig:strings $xs)
   (let* ((($x $rest) (decons-atom $xs)) ($s (sig:string $x)) ($more (sig:strings $rest)))
     (cons-atom $s $more)))

!(bind! &facts (new-space))
!(bind! &ops (new-space))

!(let* (($args (sig:strings (system:args)))
        (($out $rest) (decons-atom $args))
        (($entry $rest2) (decons-atom $rest))
        (($reads $sources) (decons-atom $rest2))
        ($presentations (sig:read-all $sources))
        ((presentation $signature $rewrites) (car-atom $presentations))
        (($head $rules) (decons-atom $rewrites))
        ($given (sig:reads $reads))
        ($facts (sig:rules $rules))
        ($closed (sig:fixpoint))
        ($ops (unique-atom (sig:operators $presentations)))
        ($indexed (sig:add-ops $ops)))
   (fs:write $out (sig:header $entry $reads $sources $ops)))
