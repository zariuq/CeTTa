; What a file of Lean's declarations states, in the terms of the calculus.
;
; An export of Lean has one JSON object on each line. Names, levels and terms are numbered as
; they come, and a declaration gives its parts by these numbers. On the page LeanFiles a name,
; a level and a term is an entry of a table, and a declaration says something that has to be
; derived and that the declarations after it may cite. This file goes from the one to the
; other. It proves nothing, and nothing here depends on how a proof is found.
;
; Whoever reads a file is told these sentences, one after the other:
;   (begin)                       a file begins, and nothing stands before it
;   (terms TABLE FIRST ENTRIES)   TABLE goes on with these entries, the first has this number
;   (publish C S)                 the scheme S has to be admitted, and then it is issued as C
;   (also S)                      the scheme S has to be admitted
;   (signature S)                 S gives the exact type of a generated primitive
;   (header N S)                  recursor type and equation share their first N domains
;   (compare-body S)              ask for a typed mismatch before checking the whole proof
;   (challenge S)                 try to derive a contradiction from S before checking its proof
;   (hint J)                      J claims nothing, it says what may be tried first (Hints, below)
;   (assumes C S PS T)            the scheme S assumes type T under the levels PS. Check the policy
;                                 before publishing C or recording it as an assumption
;   (aside C)                     C is marked unsafe or partial, and nothing is published for it
; C, S, T and the parts of J are entries, each of them (of TABLE N). PS lists the first numbers
; of the parameter names, in binding order.
; So what is published and what is also asked for is the article that the file is on that page.
; The tables in, il and ie count entries in file order. The entry K of place is the place
; number K, the entry N of byte is the number N by its digits, and made has all else.
;
; Sometimes a type of the file does not show its form: it is a definition, or a function at an
; argument, and it has to be computed before its indices or its recursion can be seen. This file
; computes nothing. It asks the one that it tells, and refuses the declaration if there is no
; answer (statement:computed). In the same way it asks whether recursors could do more, where the
; format does not let the file say that they do less than they can (statement:weaker).
!(import! &self json)
!(import! &self str)
!(import! &self integer)
!(import! &self "checker_session.metta")
!(import! &self "lean_input_rows.metta")

; Edition of one export. Format 3.2 has explicit permissions. A 3.1 file
; can use those records too, but cannot change logic after a declaration.
!(bind! &statement:release (new-state Unset))
!(bind! &statement:portable-core (new-state false))
(= (statement:metadata $key $pairs)
   (case $pairs
     ((() ())
      ((cons (JsonPair $k $x) $more)
       (let $rest (statement:metadata $key $more) (if (== $k $key) (cons $x $rest) $rest))))))
(= (statement:header $pairs)
   (let* (((cons (JsonObject $format) ()) (statement:metadata "format" $pairs))
          ; Like lean4export's reader, use the first format version.
          ((cons $version $_later) (statement:metadata "version" $format))
          ($release (case $version
                      (("3.2.0" Lean438)
                       ("3.1.0" (statement:builds (statement:metadata "lean" $pairs) Unset))
                       ($_ (if (statement:version $version)
                               (if (get-state &statement:portable-core) PortableCore (statement:stop ExportVersion))
                               (statement:stop MalformedVersion))))))
          ($_release (change-state! &statement:release $release)))
     true))
; Distinguish an unknown format from a broken envelope. Check the
; spelling without converting the version to machine integers. Numeric
; identifiers in the optional build suffix permit leading zeroes.
(= (statement:version $v)
   (if (statement:string $v)
       (case (str:split "+" $v)
         ((($core) (statement:release-version $core))
          (($core $build) (and (statement:release-version $core)
                               (statement:identifiers (str:split "." $build) true)))
          ($_ false)))
       false))
(= (statement:release-version $s)
   (case (str:split "-" $s)
     ((($core) (statement:triplet $core))
      ((cons $core $suffix)
       (and (statement:triplet $core)
            (statement:identifiers (str:split "." (str:join "-" $suffix)) false))))))
(= (statement:triplet $s)
   (case (str:split "." $s)
     ((($a $b $c) (and (statement:component $a) (and (statement:component $b) (statement:component $c))))
      ($_ false))))
(= (statement:component $s)
   (and (statement:decimal $s) (or (== $s "0") (not (str:starts-with $s "0")))))
(= (statement:identifiers $parts $build)
   (case $parts
     ((() true)
      ((cons $s $more)
       (and (not (== $s ""))
            (and (== (str:trim-chars "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-" "both" $s) "")
                 (and (or $build (or (not (statement:decimal $s)) (statement:component $s)))
                      (statement:identifiers $more $build))))))))
(= (statement:builds $builds $edition)
   (case $builds
     ((() (if (== $edition Unset) Lean436 $edition))
      ((cons (JsonObject $fields) $more)
       (let $next (statement:labels (statement:metadata "version" $fields) $edition)
         (statement:builds $more $next)))
      ((cons $_other $more) (statement:builds $more $edition)))))
(= (statement:labels $labels $edition)
   (case $labels
     ((() $edition)
      ((cons $s $more)
       (let* (($next (statement:release $s))
              (true (statement:hold (or (== $edition Unset) (== $edition $next)) ConflictingEditions)))
         (statement:labels $more $next))))))
(= (statement:release $s)
   (if (statement:string $s)
       (if (str:starts-with $s "4.37.")
           (statement:release-tag $s ("4.37.0" "4.37.0-rc1" "4.37.1") Lean437)
           (if (str:starts-with $s "4.38.")
               (statement:release-tag $s ("4.38.0" "4.38.0-rc1" "4.38.0-rc2") Lean438)
               Lean436))
       Lean436))
(= (statement:release-tag $s $tags $release)
   (case (str:split ", commit " $s)
     (((cons $tag ()) (if (is-member $tag $tags) $release (statement:stop ExportVersion)))
      ((cons $tag (cons $id ()))
       (if (and (is-member $tag $tags)
                (and (== (str:byte-length $id) 40) (str:is-all-in xdigit $id)))
           $release (statement:stop ExportVersion)))
      ($_ (statement:stop ExportVersion)))))
(= (statement:edition-of-types $types)
   (case $types
     (((cons (NewType $_c $_t $_ps $_u $_all $_cs $_flags $structure $_counts) $more)
       (let* (($explicit (not (== $structure Unsaid))) ($current (get-state &statement:release))
              ($_switch (if (and $explicit (not (== $current Lean438)))
                            (let true (statement:hold (== 0 (get-state &statement:stated)) ChangedEdition)
                              (change-state! &statement:release Lean438)) true))
              (true (statement:hold (== $explicit (== (get-state &statement:release) Lean438))
                      MissingFeatures)))
         (statement:consistent-types $more $explicit)))
      ($_ (statement:stop EmptyBlock)))))
; The first declaration locks in the release. Only 4.36 inspects
; proofs by default. This is a strategy hint and supplies no evidence.
(= (statement:select-edition $declaration)
   (let true (case $declaration
               (((Types $types $_constructors $_recursors) (statement:edition-of-types $types))
                ($_ true)))
     (if (and (== (get-state &statement:stated) 0) (== (get-state &statement:release) Lean436))
         (statement:hint (eager (of il 0))) true)))
(= (statement:consistent-types $types $explicit)
   (case $types
     ((() true)
      ((cons (NewType $_c $_t $_ps $_u $_all $_cs $_flags $structure $_counts) $more)
       (let true (statement:hold (== $explicit (not (== $structure Unsaid))) MixedFeatures)
         (statement:consistent-types $more $explicit))))))

; ---- What was read so far.
;   &statement:names       (Name N P X)      the name N is the part X after the name P
;                          (Same N M)        the name N is written as M was before
;                          (Taken P X)       what is declared has the name with these two parts
;   &statement:terms       (Term N E), (Level N L)
;   &statement:constants   (Stands C WHAT)   what the constant C is of its declaration
;                          (Types D PS N)    D declares N types with the level parameters PS
;                          (Type D K C NP NI NC T)     its type number K is C, of type T, with
;                                            NP parameters, NI indices and NC constructors
;                          (Constructor D K I C T NF)  its constructor number I, with NF fields
;                          (Numbers C)       C is the type of the numbers
;                          (Literals KIND)   what the literals of this kind are is stated
;                          (Classes)         the names of the classes are taken
;                          (Digits N M)      the entry M of made is the number N by its digits
;                          (Chooses)         it is said what may choose by a test
;                          (Foreseen C WHAT) what C will be when it is declared
;   &statement:waiting     (Waits TABLE N C) the entry N of TABLE mentions the name C, for which
;                                            nothing was published when this was written
;   &statement:made        (Form E M)        the entry M of the table made is E
;   &statement:text        what is known while the text of a declaration of types is made
; A name is meant by the number that it has where it stands first in the file.
;
; A function that does not apply has no answer. If something in a file has none, then the file
; is invalid at that line.
(= (statement:start $to)
   (let* (($_names (statement:forget-names)) ($_constants (statement:forget-constants))
          ($_slots (statement:forget-slots))
          ($_made (remove-atom &statement:made (Form $_e $_m)))
          ($_thin (remove-atom &statement:made (Thinned $_e1 $_d1 $_gap1 $_r1)))
          ($_waiting (remove-atom &statement:waiting (Waits $_table $_n $_c)))
          ($_uses (remove-atom &statement:waiting (Uses $_decl $_op)))
          ($_some (change-state! &statement:some-wait false))
          ($_level (add-atom &statement:terms (Level 0 Zero)))
          ($_to (change-state! &statement:to $to))
          ($_line (change-state! &statement:line 0))
          ($_read (change-state! &statement:read (1 1 0)))
          ($_why (change-state! &statement:why Form))
          ($_stated (change-state! &statement:stated 0))
          ($_closing (change-state! &statement:closing false))
          ($_edition (change-state! &statement:release Unset))
          ($_pending (change-state! &statement:pending-classes ()))
          ($_doubled (change-state! &statement:doubled false))
          ($_entered (change-state! &statement:entered (1 1 0)))
          ($_next (change-state! &statement:next 0))
          ($_places (change-state! &statement:places 0))
          ($_begin (statement:say (begin)))
          ($_n0 (statement:say (terms in 0 ((app "@tuple" "lean:anonymous")))))
          ($_l0 (statement:say (terms il 0 ((app "@tuple" "lean:zero"))))))
     true))
(= (statement:forget-names)
   (let* (($_a (remove-atom &statement:names (Name $_a1 $_a2 $_a3)))
          ($_b (remove-atom &statement:names (Same $_b1 $_b2)))
          ($_c (remove-atom &statement:names (Taken $_c1 $_c2)))
          ($_d (remove-atom &statement:terms (Term $_d1 $_d2)))
          ($_e (remove-atom &statement:terms (Level $_e1 $_e2))))
     true))
(= (statement:forget-constants)
   (let* (($_a (remove-atom &statement:constants (Stands $_a1 $_a2)))
          ($_b (remove-atom &statement:constants (Types $_b1 $_b2 $_b3)))
          ($_c (remove-atom &statement:constants (Type $_c1 $_c2 $_c3 $_c4 $_c5 $_c6 $_c7)))
          ($_d (remove-atom &statement:constants (Constructor $_d1 $_d2 $_d3 $_d4 $_d5 $_d6)))
          ($_e (remove-atom &statement:constants (Numbers $_e1)))
          ($_f (remove-atom &statement:constants (Literals $_f1)))
          ($_g (remove-atom &statement:constants (Classes)))
          ($_h (remove-atom &statement:constants (Digits $_h1 $_h2)))
          ($_i (remove-atom &statement:constants (Chooses))))
     true))

; Who is told: Show prints each sentence and Nobody forgets it. A file that has equations for
; another receiver tells it with statement:tell.
(= (statement:say $sentence)
   (let $to (get-state &statement:to) (statement:tell $to $sentence)))
(= (statement:tell Show $sentence) (println! $sentence))
(= (statement:tell Nobody $sentence) true)

; What a type of the text is when its form is computed, and whether a declaration may be made:
;   (Telescope A)   the type A as (x : A1) -> .. -> W, where W begins with its head and is no such
;                   product. The answer is (Arity B N L): B is this type, and it has N variables and
;                   ends in the universe L.
;   (Applied M)     the type of the term M in the same way, with the same answer.
;   (Fields C)      the type C of a constructor with each of its fields in this form. The answer is
;                   (Type D).
;   (Candidate S)   (Ready) only after successful admission. Failure
;                   leaves the original spelling available.
;   (Admitted S)    whether the scheme S is admitted here. The answer is (Admitted) or
;                   (NotAdmitted), and there is none if that is not decided. It claims nothing and
;                   publishes nothing.
; LEVELS are the level parameters that may stand in a type, and VARIABLES are the other names, the
; first one first, each as (Variable V TYPE). Show and Nobody compute nothing, and admit nothing.
(= (statement:computes $question $levels $variables)
   (let $to (get-state &statement:to) (statement:computed $to $question $levels $variables)))
(= (statement:computed Show $question $_levels $_variables) (statement:without-answer $question))
(= (statement:computed Nobody $question $_levels $_variables) (statement:without-answer $question))
(= (statement:without-answer $question)
   (case $question (((Admitted $_scheme) (NotAdmitted)) ($_ (empty)))))

; What a file has to keep. If it does not, then WHY is the reason for which it is invalid.
(= (statement:hold $condition $why) (if $condition true (statement:stop $why)))
(= (statement:stop $why)
   (let $_why (change-state! &statement:why $why) (empty)))

; ---- The records. A line is one object, and a record has the fields of its form, each of them
; once and no others. They are read in the order of the alphabet. A record names only what
; stands before it.
; What gives the value of a line: json:parse, or another function of the line with the same values.
; Where the line has no value, this function has no answer, and it can say why (statement:stop).
!(bind! &statement:reads (new-state json:parse))
(= (statement:json $line)
   (let $reads (get-state &statement:reads)
     (if (== $reads json:parse) (json:parse $line) ($reads $line))))
(= (statement:pairs (JsonObject $pairs)) (msort $pairs))

; A reference names an earlier entry of its own table. The usual numbering
; needs no dictionary. At the first gap, keep the dense prefix and map
; subsequent labels to their positions, even if they arrive out of order.
!(bind! &statement:slots (new-space))
!(bind! &statement:sparse (new-state false))
(= (statement:forget-slots)
   (let* (($_dense (remove-atom &statement:slots (Prefix $_a $_b)))
          ($_kept (remove-atom &statement:slots (Slot $_i $_j $_k)))
          ($_sparse (change-state! &statement:sparse false)))
     true))
(= (statement:prefix $table)
   (collapse (match &statement:slots (Prefix $table $n) $n)))
(= (statement:slot $table $label $next)
   (let true (statement:hold (statement:natural $label) Number)
     (if (and (== $label $next) (not (get-state &statement:sparse))) $next
         (case (statement:prefix $table)
           ((() (if (== $label $next) $next
                    (let* ((true (statement:hold (< $next $label) Number))
                           ($_sparse (change-state! &statement:sparse true))
                           ($_prefix (add-atom &statement:slots (Prefix $table $next)))
                           ($_put (add-atom &statement:slots (Slot $table $label $next))))
                      $next)))
            ((cons $prefix ())
             (let* ((true (statement:hold (<= $prefix $label) Number))
                    ($known (collapse (match &statement:slots (Slot $table $label $_x) true)))
                    (true (statement:hold (== $known ()) Number))
                    ($_put (add-atom &statement:slots (Slot $table $label $next))))
               $next)))))))
(= (statement:reference $table $id)
   (case (statement:prefix $table)
     ((() $id)
      ((cons $prefix ())
       (let true (statement:hold (statement:natural $id) Number)
         (if (< $id $prefix) $id (match &statement:slots (Slot $table $id $index) $index)))))))
; Only reference fields are renumbered. A scalar payload (e.g. a bound
; variable), an annotation and an object key remain exactly as written.
(= (statement:references $key $value)
   (if (statement:among $key ("meta" "data" "hints")) $value
       (case $value
         (((JsonObject $pairs) (let $body (statement:reference-fields $pairs) (JsonObject $body)))
          ((JsonArray $items) (let $body (statement:reference-list $key $items) (JsonArray $body)))
          ($_ (if (statement:among $key ("name" "pre" "all" "ctors" "induct" "levelParams" "typeName" "param" "ctor"))
                  (statement:reference in $value)
                  (if (statement:among $key ("sort" "us" "succ" "max" "imax"))
                      (statement:reference il $value)
                      (if (statement:among $key ("type" "value" "body" "expr" "struct" "fn" "arg" "rhs"))
                          (statement:reference ie $value) $value))))))))
(= (statement:reference-list $key $items)
   (case $items
     ((() ())
      ((cons $x $more)
       (let* (($y (statement:references $key $x)) ($rest (statement:reference-list $key $more)))
         (cons $y $rest))))))
(= (statement:reference-fields $pairs)
   (case $pairs
     ((() ())
      ((cons (JsonPair $key $x) $more)
       (let* (($y (statement:references $key $x)) ($rest (statement:reference-fields $more)))
         (cons (JsonPair $key $y) $rest))))))

; Resolve arguments before entering their result. A reference to the
; record being read is never a reference to a preceding entry.
(= (statement:record $line $names $levels $terms)
   (let* (($raw (statement:pairs (statement:json $line)))
          ($pairs (if (get-state &statement:sparse) (statement:reference-fields $raw) $raw)))
     (case $pairs
       ((((JsonPair "ie" $n) (JsonPair $form $x))
         (statement:term-record $n $form $x $names $levels $terms))
        (((JsonPair $form $x) (JsonPair "ie" $n))
         (statement:term-record $n $form $x $names $levels $terms))
        (((JsonPair "in" $n) (JsonPair $form $x))
         (let $i (statement:slot in $n $names) (statement:name $i $form (statement:pairs $x))))
        (((JsonPair "il" $n) (JsonPair $form $x))
         (let* (($l (statement:level $form $x $names $levels)) ($i (statement:slot il $n $levels)))
           (Level $i $l)))
        (((JsonPair $form $x))
         (statement:declaration $form (statement:pairs $x) $names $terms))))))
(= (statement:term-record $n $form $x $names $levels $terms)
   (let* (($e (statement:term $form $x $names $levels $terms)) ($i (statement:slot ie $n $terms)))
     (Term $i $e)))

; Reading fails at a number that is no integer.
(= (statement:natural $n) (let 0 (% $n 1) (<= 0 $n)))
(= (statement:below $n $count) (if (statement:natural $n) (< $n $count) false))
(= (statement:both-below $m $n $count)
   (if (statement:below $m $count) (statement:below $n $count) false))
(= (statement:truth $x) (case $x ((true true) (false true))))
(= (statement:string $x) (== (get-type $x) String))
; Whether this holds of all members of a list.
(= (statement:all-below $ns $count)
   (case $ns
     ((() true)
      ((cons $n $more)
       (if (statement:below $n $count) (statement:all-below $more $count) false)))))
(= (statement:all-natural $ns)
   (case $ns
     ((() true)
      ((cons $n $more) (if (statement:below $n 4294967295) (statement:all-natural $more) false)))))
(= (statement:all-truths $xs)
   (case $xs
     ((() true)
      ((cons $x $more) (if (statement:truth $x) (statement:all-truths $more) false)))))

(= (statement:name $n $form $pairs)
   (case ($form $pairs)
     ((("str" ((JsonPair "pre" $p) (JsonPair "str" $x)))
       (let true (statement:string $x) (Name $n $p $x)))
      (("num" ((JsonPair "i" $x) (JsonPair "pre" $p)))
       (let true (statement:natural $x) (Name $n $p $x))))))

(= (statement:level $form $x $names $levels)
   (case ($form $x)
     ((("succ" $l) (let true (statement:below $l $levels) (Succ $l)))
      (("max" (JsonArray ($l $m)))
       (let true (statement:both-below $l $m $levels) (Max $l $m)))
      (("imax" (JsonArray ($l $m)))
       (let true (statement:both-below $l $m $levels) (IMax $l $m)))
      (("param" $n) (let true (statement:below $n $names) (Param $n))))))

; The name of a bound variable and its kind say nothing, but they tell nested types apart. No
; bound-variable index may use the reserved 32-bit sentinel or overflow it.
(= (statement:term $form $x $names $levels $terms)
   (case $form
     (("app" (statement:call (statement:pairs $x) $terms))
      ("bvar" (let true (statement:below $x 4294967295) (Bound $x)))
      ("const" (statement:constant (statement:pairs $x) $names $levels))
      ("lam" (statement:binder Lambda (statement:pairs $x) $names $terms))
      ("forallE" (statement:binder Product (statement:pairs $x) $names $terms))
      ("sort" (let true (statement:below $x $levels) (Sort $x)))
      ("letE" (statement:local (statement:pairs $x) $names $terms))
      ("proj" (statement:projection (statement:pairs $x) $names $terms))
      ("natVal"
       (let* ((true (statement:string $x)) (true (statement:decimal $x))
              ($n (str:string->number $x)))
         (Number $n)))
      ("strVal"
       (let* ((true (statement:string $x)) ($bytes (union-atom () (str:byte-values $x))))
         (Text $bytes)))
      ("byteArrayVal"
       (let* ((true (statement:string $x)) ($codes (union-atom () (str:byte-values $x)))
              ($bytes (statement:from-hexadecimal $codes ())))
         (Bytes $bytes)))
      ("mdata" (statement:marked (statement:pairs $x) $terms)))))
(= (statement:call ((JsonPair "arg" $a) (JsonPair "fn" $f)) $terms)
   (let true (statement:both-below $f $a $terms) (App $f $a)))
(= (statement:constant ((JsonPair "name" $c) (JsonPair "us" (JsonArray $us))) $names $levels)
   (let* ((true (statement:below $c $names)) (true (statement:all-below $us $levels)))
     (Constant $c $us)))
(= (statement:marked ((JsonPair "data" (JsonObject $_any)) (JsonPair "expr" $e)) $terms)
   (let true (statement:below $e $terms) (Marked $e)))
(= (statement:binder $form ((JsonPair "binderInfo" $kind) (JsonPair "body" $b)
                            (JsonPair "name" $x) (JsonPair "type" $t)) $names $terms)
   (let* ((true (statement:below $x $names)) (true (statement:binder-kind $kind))
          (true (statement:both-below $t $b $terms)))
     ($form $x $kind $t $b)))
(= (statement:binder-kind $kind)
   (case $kind
     (("default" true) ("implicit" true) ("strictImplicit" true) ("instImplicit" true))))
(= (statement:local ((JsonPair "body" $b) (JsonPair "name" $x) (JsonPair "nondep" $d)
                     (JsonPair "type" $t) (JsonPair "value" $v)) $names $terms)
   (let* ((true (statement:below $x $names)) (true (statement:truth $d))
          (true (statement:below $t $terms)) (true (statement:both-below $v $b $terms)))
     (Let $x $d $t $v $b)))
; A field with a number from 2^20 on is taken for none.
(= (statement:projection ((JsonPair "idx" $i) (JsonPair "struct" $e) (JsonPair "typeName" $c))
                         $names $terms)
   (let* ((true (statement:below $c $names)) (true (statement:below $i 1048576))
          (true (statement:below $e $terms)))
     (Field $c $i $e)))

(= (statement:decimal $text) (if (str:is-all-in digit $text) (not (== $text "")) false))
; Two of the digits 0-9 and a-f for each byte.
(= (statement:from-hexadecimal $codes $bytes)
   (case $codes
     ((() (reverse $bytes))
      ((cons $a (cons $b $more))
       (let* (($x (statement:digit $a)) ($y (statement:digit $b)) ($byte (+ (* 16 $x) $y)))
         (statement:from-hexadecimal $more (cons $byte $bytes)))))))
(= (statement:digit $code)
   (if (<= 97 $code) (if (<= $code 102) (- $code 87) (empty))
       (if (<= 48 $code) (if (<= $code 57) (- $code 48) (empty)) (empty))))

; A declaration:
;   (Header FIELDS)
;   (Value KIND C PS T V HEIGHT COUNTS)  V is () for an axiom, and only a definition has a HEIGHT,
;                                        a number; without one it is none
;   (Quotient KIND C PS T)
;   (Types TYPES CONSTRUCTORS RECURSORS)
; COUNTS is false if it is marked unsafe or partial: then it is as if it were not there.
(= (statement:declaration $form $x $names $terms)
   (case ($form $x)
     ((("def" ((JsonPair "all" $all) (JsonPair "hints" $hints) (JsonPair "levelParams" $ps)
               (JsonPair "name" $c) (JsonPair "safety" $safety) (JsonPair "type" $t)
               (JsonPair "value" $v)))
       (let* (($height (statement:height $hints)) ($counts (statement:safe $safety)))
         (statement:with-value "Defined" $all $c $ps $t $v $height $counts $names $terms)))
      (("thm" ((JsonPair "all" $all) (JsonPair "levelParams" $ps) (JsonPair "name" $c)
               (JsonPair "type" $t) (JsonPair "value" $v)))
       (statement:with-value "Proved" $all $c $ps $t $v none true $names $terms))
      (("opaque" ((JsonPair "all" $all) (JsonPair "levelParams" $ps)
                  (JsonPair "name" $c) (JsonPair "type" $t) (JsonPair "value" $v)))
       (if (== (get-state &statement:release) Lean438) (statement:stop MissingSafety)
           (statement:with-value "Hidden" $all $c $ps $t $v none true $names $terms)))
      (("opaque" ((JsonPair "all" $all) (JsonPair "isUnsafe" $unsafe)
                  (JsonPair "levelParams" $ps) (JsonPair "name" $c) (JsonPair "type" $t)
                  (JsonPair "value" $v)))
       (let $counts (statement:no $unsafe)
         (statement:with-value "Hidden" $all $c $ps $t $v none $counts $names $terms)))
      (("axiom" ((JsonPair "isUnsafe" $unsafe) (JsonPair "levelParams" $ps) (JsonPair "name" $c)
                 (JsonPair "type" $t)))
       (let* (($counts (statement:no $unsafe)) ($d (statement:name-of $c $names))
              ($qs (statement:names-of $ps $names)) (true (statement:below $t $terms)))
         (Value "Assumed" $d $qs $t () none $counts)))
      (("quot" ((JsonPair "kind" $kind) (JsonPair "levelParams" $ps) (JsonPair "name" $c)
                (JsonPair "type" $t)))
       (let* (($d (statement:name-of $c $names)) ($qs (statement:names-of $ps $names))
              (true (statement:below $t $terms)))
         (Quotient $kind $d $qs $t)))
      (("inductive" ((JsonPair "ctors" (JsonArray $cs)) (JsonPair "recs" (JsonArray $rs))
                     (JsonPair "types" (JsonArray $ts))))
       (let* (($types (statement:new-types $ts $names $terms))
              ($constructors (statement:new-constructors $cs $names $terms))
              ($recursors (statement:new-recursors $rs $names $terms)))
         (Types $types $constructors $recursors)))
      (("meta" $fields) (Header $fields)))))
(= (statement:with-value $kind $all $c $ps $t $v $height $counts $names $terms)
   (let* (($_all (statement:names-of $all $names)) ($d (statement:name-of $c $names))
          ($qs (statement:names-of $ps $names)) (true (statement:all-below ($t $v) $terms)))
     (Value $kind $d $qs $t $v $height $counts)))
; An abbreviation is unfolded before all else, and what is opaque after all else.
(= (statement:height $x)
   (case $x
     (("opaque" none) ("abbrev" 65536)
      ((JsonObject ((JsonPair "regular" $n))) (let true (statement:natural $n) $n)))))
(= (statement:safe $x) (case $x (("safe" true) ("unsafe" false) ("partial" false))))
(= (statement:no $x) (case $x ((true false) (false true))))

; The members of a declaration of types. Each begins with its name, its type, its level
; parameters and whether it is marked unsafe:
;   (NewType C T PS UNSAFE ALL CTORS FLAGS STRUCTURE COUNTS)   FLAGS are K, impredicative, large
;        elimination and recursive, STRUCTURE is projections and eta, and COUNTS are the numbers
;        of parameters, indices and nested types. The export format 3.1 says only whether a type
;        is recursive and whether it is reflexive: then FLAGS is (Unsaid RECURSIVE REFLEXIVE) and STRUCTURE
;        is Unsaid, until the rest of the declaration tells what they are (statement:with-flags,
;        statement:with-structure)
;   (NewConstructor C T PS UNSAFE OF COUNTS)         COUNTS are parameters, its place and fields
;   (NewRecursor C T PS UNSAFE ALL K RULES COUNTS)   COUNTS are parameters, indices, motives and
;        minors, and RULES are (Computes CTOR FIELDS RHS)
(= (statement:new-types $xs $names $terms)
   (case $xs
     ((() ())
      ((cons $x $more)
       (let* (($y (statement:new-type (statement:pairs $x) $names $terms))
              ($ys (statement:new-types $more $names $terms)))
         (cons $y $ys))))))
(= (statement:new-type ((JsonPair "all" $all) (JsonPair "ctors" $cs) (JsonPair "hasEta" $eta)
                        (JsonPair "hasLargeElim" $large) (JsonPair "hasProjections" $fields)
                        (JsonPair "isImpredicative" $impredicative) (JsonPair "isK" $k)
                        (JsonPair "isRec" $recursive) (JsonPair "isUnsafe" $unsafe)
                        (JsonPair "levelParams" $ps) (JsonPair "name" $c)
                        (JsonPair "numIndices" $indices) (JsonPair "numNested" $nested)
                        (JsonPair "numParams" $count) (JsonPair "type" $t)) $names $terms)
   (let* (($d (statement:name-of $c $names)) ($qs (statement:names-of $ps $names))
          ($every (statement:names-of $all $names)) ($own (statement:names-of $cs $names))
          (true (statement:below $t $terms))
          (true (statement:all-truths ($k $impredicative $large $recursive $fields $eta $unsafe)))
          (true (statement:all-natural ($count $indices $nested))))
     (NewType $d $t $qs $unsafe $every $own ($k $impredicative $large $recursive)
              ($fields $eta) ($count $indices $nested))))
(= (statement:new-type ((JsonPair "all" $all) (JsonPair "ctors" $cs) (JsonPair "isRec" $recursive)
                        (JsonPair "isReflexive" $reflexive) (JsonPair "isUnsafe" $unsafe)
                        (JsonPair "levelParams" $ps) (JsonPair "name" $c)
                        (JsonPair "numIndices" $indices) (JsonPair "numNested" $nested)
                        (JsonPair "numParams" $count) (JsonPair "type" $t)) $names $terms)
   (let* (($d (statement:name-of $c $names)) ($qs (statement:names-of $ps $names))
          ($every (statement:names-of $all $names)) ($own (statement:names-of $cs $names))
          (true (statement:below $t $terms))
          (true (statement:all-truths ($recursive $reflexive $unsafe)))
          (true (statement:all-natural ($count $indices $nested))))
     (NewType $d $t $qs $unsafe $every $own (Unsaid $recursive $reflexive) Unsaid ($count $indices $nested))))
(= (statement:new-constructors $xs $names $terms)
   (case $xs
     ((() ())
      ((cons $x $more)
       (let* (($y (statement:new-constructor (statement:pairs $x) $names $terms))
              ($ys (statement:new-constructors $more $names $terms)))
         (cons $y $ys))))))
(= (statement:new-constructor ((JsonPair "cidx" $place) (JsonPair "induct" $of)
                               (JsonPair "isUnsafe" $unsafe) (JsonPair "levelParams" $ps)
                               (JsonPair "name" $c) (JsonPair "numFields" $fields)
                               (JsonPair "numParams" $count) (JsonPair "type" $t)) $names $terms)
   (let* (($d (statement:name-of $c $names)) ($qs (statement:names-of $ps $names))
          ($type (statement:name-of $of $names)) (true (statement:below $t $terms))
          (true (statement:truth $unsafe)) (true (statement:all-natural ($count $place $fields))))
     (NewConstructor $d $t $qs $unsafe $type ($count $place $fields))))
(= (statement:new-recursors $xs $names $terms)
   (case $xs
     ((() ())
      ((cons $x $more)
       (let* (($y (statement:new-recursor (statement:pairs $x) $names $terms))
              ($ys (statement:new-recursors $more $names $terms)))
         (cons $y $ys))))))
(= (statement:new-recursor ((JsonPair "all" $all) (JsonPair "isUnsafe" $unsafe) (JsonPair "k" $k)
                            (JsonPair "levelParams" $ps) (JsonPair "name" $c)
                            (JsonPair "numIndices" $indices) (JsonPair "numMinors" $minors)
                            (JsonPair "numMotives" $motives) (JsonPair "numParams" $count)
                            (JsonPair "rules" (JsonArray $rules)) (JsonPair "type" $t))
                           $names $terms)
   (let* (($d (statement:name-of $c $names)) ($qs (statement:names-of $ps $names))
          ($every (statement:names-of $all $names)) (true (statement:below $t $terms))
          (true (statement:all-truths ($unsafe $k)))
          (true (statement:all-natural ($count $indices $motives $minors)))
          ($computes (statement:rules $rules $names $terms)))
     (NewRecursor $d $t $qs $unsafe $every $k $computes ($count $indices $motives $minors))))
(= (statement:rules $xs $names $terms)
   (case $xs
     ((() ())
      ((cons $x $more)
       (let* (($y (statement:rule (statement:pairs $x) $names $terms))
              ($ys (statement:rules $more $names $terms)))
         (cons $y $ys))))))
(= (statement:rule ((JsonPair "ctor" $c) (JsonPair "nfields" $fields) (JsonPair "rhs" $e))
                   $names $terms)
   (let* (($d (statement:name-of $c $names)) (true (statement:below $fields 4294967295))
          (true (statement:below $e $terms)))
     (Computes $d $fields $e)))

; ---- Names. The number that a name has where it stands first in the file.
(= (statement:name-of $n $names)
   (let true (statement:below $n $names) (statement:first-name $n)))
(= (statement:names-of (JsonArray $ns) $names)
   (let true (statement:all-below $ns $names) (statement:first-names $ns)))
(= (statement:first-name $n)
   (if (get-state &statement:doubled)
       (case (collapse (match &statement:names (Same $n $m) $m)) ((() $n) ((cons $m ()) $m)))
       $n))
(= (statement:first-names $ns)
   (if (get-state &statement:doubled)
       (case $ns
         ((() ())
          ((cons $n $more)
           (let* (($m (statement:first-name $n)) ($ms (statement:first-names $more)))
             (cons $m $ms)))))
       $ns))
; The name with some parts below the name P, or none if the file does not have it.
(= (statement:called $p $parts)
   (let $n (statement:named $p $parts)
     (if (== $n none) (statement:stop (NoName $parts)) $n)))
(= (statement:named $p $parts)
   (case $parts
     ((() $p)
      ((cons $x $more)
       (case (collapse (match &statement:names (Name $n $p $x) $n))
         (((cons $n ()) (statement:named $n $more)) ($_ none)))))))
(= (statement:parts $c)
   (if (== $c 0) (() ()) (match &statement:names (Name $c $p $x) ($p $x))))
; A name as one writes it, its parts with dots between them. A text that could be taken for a
; number or for several parts stands between « and », and there » is written twice. So two names
; are never written alike. The name without parts is written as nothing.
(= (statement:spelled $c)
   (if (== $c 0) ""
       (let* ((($p $x) (statement:parts $c)) ($part (statement:spelled-part $x)))
         (if (== $p 0) $part
             (let $before (statement:spelled $p) (str:join "." ($before $part)))))))
(= (statement:spelled-part $x)
   (if (statement:string $x)
       (if (or (== $x "") (or (str:is-initial-in digit $x) (statement:has-one $x ("." "«" "»"))))
           (let $twice (str:join "»»" (str:split "»" $x)) (str:join $twice ("«" "»"))) $x)
       (str:number->string $x)))
(= (statement:has-one $x $marks)
   (case $marks
     ((() false)
      ((cons $m $more) (if (< (str:find-index $m $x) 0) (statement:has-one $x $more) true)))))

; ---- A file. Its first line is the header, and then come groups of lines, each of them up to
; and with the next declaration. The declaration says what the constants of its lines are.
; So the entries of a group are made when its declaration is read, and then follows what it
; states.
;   (Stated N)               all N declarations of the file are stated
;   (Invalid N LINE WHY)     N declarations were stated, and LINE is invalid
;   (Unread PATH WHY)        the file cannot be read to its end, and so nothing is said about it.
;                            WHY is (Unfinished LINE) if it ends within this line, (TooLong LINE)
;                            for a line with more bytes than &statement:longest, or a text of the
;                            system
(= (statement:file $path $to) (statement:source (File $path) $to))
; The same for a file whose lines are given.
(= (statement:read $lines $to) (statement:source (Lines $lines) $to))
!(bind! &statement:longest (new-state 67108864))
!(bind! &statement:closing (new-state false))
; A file may mention a constant, or have a number, before the declaration that says what it is.
; Then it is looked through once for all such declarations, and read again from the beginning.
(= (statement:source $source $to)
   (let* (($_foreseen (statement:forget-foreseen)) ($verdict (statement:verdict $source $to)))
     (case $verdict
       (((Invalid $_n $_line (Before $_c)) (statement:second-verdict $source $to))
        ((Invalid $_n $_line NoNumbers) (statement:second-verdict $source $to))
        ((Invalid $_n $_line ExportVersion) (statement:unknown-format $source $verdict))
        ($_ $verdict)))))
; An unknown version leaves the contents undecided. The envelope still has
; exactly one header. A later one cannot restart the file in another edition.
(= (statement:unknown-format $source $verdict)
   (let* (($_first (change-state! &statement:line 0))
          ($end (collapse (catch (statement:each $source statement:envelope)))))
     (if (== (get-state &statement:why) RepeatedHeader)
         (Invalid 0 (get-state &statement:line) RepeatedHeader)
         (case $end (((cons (Unread $path $why) ()) (Unread $path $why)) ($_ $verdict))))))
(= (statement:envelope $text)
   (let* (($n (+ 1 (get-state &statement:line))) ($_line (change-state! &statement:line $n)))
     (if (== $n 1) true
         (case (collapse (statement:json $text))
           (((cons (JsonObject ((JsonPair "meta" $_fields))) ()) (statement:stop RepeatedHeader))
            ($_ true))))))
(= (statement:second-verdict $source $to)
   (case (statement:foresee $source)
     (((Unread $path $why) (Unread $path $why)) ($_ (statement:verdict $source $to)))))
(= (statement:verdict $source $to)
   (let $finished (collapse (catch (statement:whole $source $to)))
     (case ($source (get-state &statement:row-error))
       ((((File $path) (InputRows $line)) (Unread $path (InputRows $line)))
        ($_ (statement:outcome $finished))))))
(= (statement:outcome $finished)
   (case $finished
     (((cons (Stated $n) ()) (Stated $n))
      ((cons (Unread $path $why) ()) (Unread $path $why))
      ($_ (let* (($n (get-state &statement:stated)) ($line (get-state &statement:line))
                 ($why (get-state &statement:why)))
            (Invalid $n $line $why))))))
(= (statement:whole $source $to)
   (let* (($_start (statement:start $to)) ($_rows (statement:prepare-rows $source $to))
          ($end (statement:each $source statement:line)))
     (if (== $end done) (statement:rest) $end)))
; What stands after the last declaration.
(= (statement:rest)
   (let* ((true (statement:hold (< 0 (get-state &statement:line)) Header))
          (true (statement:hold (or (!= (get-state &statement:release) PortableCore)
                                    (< 0 (get-state &statement:stated))) ExportVersion))
          (true (statement:hold (== (get-state &statement:pending-classes) ()) MissingQuotient))
          ($_closing (change-state! &statement:closing true))
          (($names $levels $terms) (get-state &statement:read))
          ($_entries (statement:enter $names $levels $terms)) ($n (get-state &statement:stated)))
     (Stated $n)))
; DO has one answer for each of the lines, one after the other, and it is true. Then this is
; done, and without an answer if that is not so for a line. A second answer for a line has to end
; the reading, too: what is read does not go back with it, and so it would go on behind a line
; that is invalid. The last line of a file is whole, or the file was cut off within it.
(= (statement:each $source $do)
   (case $source
     (((Lines $lines) (statement:each-given $do $lines))
      ((File $path)
       (case (checker:whole-lines $path (get-state &statement:longest) $do)
         (((Rest "") done)
          ((Rest $line)
           (if (statement:is-whole $line) (statement:each-given $do ($line))
               (statement:unread $path Unfinished)))
          ((Other $_answers) (empty))
          (TooLong (statement:unread $path TooLong))
          ((NoFile $_path $why) (Unread $path $why))))))))
(= (statement:each-given $do $lines)
   (case $lines
     ((() done)
      ((cons $line $more)
       (case (collapse ($do $line))
         (((true) (statement:each-given $do $more)) ($_ (empty))))))))
(= (statement:is-whole $line)
   (case (collapse (statement:json $line)) (((cons (JsonObject $_pairs) ()) true) ($_ false))))
(= (statement:unread $path $what)
   (let $line (+ (get-state &statement:line) 1) (Unread $path ($what $line))))

; What the types, their constructors and their recursors are in the whole file. If a line is
; wrong, then it is invalid when the file is read again.
(= (statement:foresee $source)
   (let* (($_start (statement:start Nobody))
          ($looked (collapse (catch (statement:each $source statement:look-at)))))
     (case $looked
       (((cons (Unread $path $why) ()) (Unread $path $why))
        ($_
         (let* (($known (collapse
                          (match &statement:constants (Stands $c $what) (Foreseen $c $what))))
                ($numbers (collapse
                            (match &statement:constants (Numbers $c) (Foreseen Numbers $c)))))
           (statement:keep-foreseen (union-atom $known $numbers))))))))
(= (statement:keep-foreseen $facts)
   (case $facts
     ((() true)
      ((cons $fact $more)
       (let $_kept (add-atom &statement:constants $fact) (statement:keep-foreseen $more))))))
(= (statement:look-at $text)
   (let* ((($names $levels $terms) (get-state &statement:read))
          ($record (statement:record $text $names $levels $terms)))
     (case $record
       (((Name $names $p $x)
         (let* (($_kept (statement:keep-name $names $p $x)) ($next (+ $names 1)))
           (statement:have-read $next $levels $terms)))
        ((Level $levels $_l) (statement:have-read $names (+ $levels 1) $terms))
        ((Term $terms $_e) (statement:have-read $names $levels (+ $terms 1)))
        ((Types $types $constructors $recursors)
         (let $_family (statement:family $types $constructors $recursors)
           (statement:look-for-numbers $types)))
        ((Quotient $kind $c $_ps $_t) (let $_stands (statement:class-constant $kind $c) true))
        ($_ true)))))
(= (statement:have-read $names $levels $terms)
   (let $_read (change-state! &statement:read ($names $levels $terms)) true))
(= (statement:look-for-numbers $types)
   (case $types
     ((() true)
      ((cons (NewType $c $_t $_ps $_u $_all $cs $_flags $_structure $_counts) $more)
       (let $_numbers (statement:type-of-numbers $c $cs) (statement:look-for-numbers $more))))))
(= (statement:forget-foreseen) (remove-atom &statement:constants (Foreseen $_c $_what)))

; The next line. So many names, levels and terms were read before it.
(= (statement:line $text)
   (let* (($line (+ (get-state &statement:line) 1)) ($_line (change-state! &statement:line $line))
          (($names $levels $terms) (get-state &statement:read))
          ($record (statement:record $text $names $levels $terms)))
     (if (== $line 1)
         (case $record (((Header $fields) (statement:header $fields)) ($_ (statement:stop Header))))
         (if (== (get-state &statement:release) PortableCore)
             (let true (statement:hold (statement:core-record $record) ExportVersion)
               (statement:take-in $record $names $levels $terms))
             (statement:take-in $record $names $levels $terms)))))
; Explicit portable input language. Only the syntax of pure dependent
; functions is shared here. No name can grant access to a primitive,
; a previous assumption or the eliminator permissions of an edition.
; Every definition and proof still goes to ordinary admission.
(= (statement:core-record $record)
   (case $record
     (((Name $_n $_p $_x) true)
      ((Level $_l $_u) true)
      ((Term $_i (Bound $_x)) true)
      ((Term $_i (Sort $_u)) true)
      ((Term $_i (Lambda $_x $_kind $_t $_b)) true)
      ((Term $_i (Product $_x $_kind $_t $_b)) true)
      ((Term $_i (App $_f $_a)) true)
      ((Value $kind $_c $_params $_t $_v $_height true)
       (or (== $kind "Proved") (== $kind "Defined")))
      ($_ false))))
(= (statement:take-in $record $names $levels $terms)
   (case $record
     (((Term $terms $e)
       (let* (($_kept (statement:keep-term $terms $e)) ($next (+ $terms 1)))
         (statement:have-read $names $levels $next)))
      ((Level $levels $l)
       (let* (($_kept (add-atom &statement:terms $record)) ($next (+ $levels 1)))
         (statement:have-read $names $next $terms)))
      ((Name $names $p $x)
       (let* (($_kept (statement:keep-name $names $p $x)) ($next (+ $names 1)))
         (statement:have-read $next $levels $terms)))
      ((Term $_n $_e) (statement:stop Number))
      ((Level $_n $_l) (statement:stop Number))
      ((Name $_n $_p $_x) (statement:stop Number))
      ((Header $_fields) (statement:stop Header))
      ($declaration
       (let* (($_format (statement:select-edition $declaration))
              ($_said (statement:group $declaration $names $levels $terms))
              ($_drop (statement:cut-rows $terms))
              ($n (+ (get-state &statement:stated) 1)) ($_n (change-state! &statement:stated $n)))
         true)))))

; What mdata carries says nothing.
(= (statement:keep-term $n $e)
   (case $e
     (((Marked $m)
       (let $marked (statement:term-at $m) (statement:store-row $n $marked)))
      ($_ (statement:store-row $n $e)))))
(= (statement:term-at $n) (statement:read-row $n))
(= (statement:level-at $n) (match &statement:terms (Level $n $l) $l))

(= (statement:keep-name $n $pre $x)
   (let $p (statement:name-of $pre $n)
     (case (collapse (match &statement:names (Name $m $p $x) $m))
       ((() (add-atom &statement:names (Name $n $p $x)))
        ((cons $m ())
         (let $_doubled (change-state! &statement:doubled true)
           (add-atom &statement:names (Same $n $m))))))))

(= (statement:group $declaration $names $levels $terms)
   (case $declaration
     (((Value $kind $c $ps $t $v $height $counts)
       (let* (($_name (statement:take $c)) ($_entries (statement:enter $names $levels $terms)))
         (if $counts
             (let* (($_said (statement:value $kind $c $ps $t $v))
                    ($_stands (statement:stands $c Itself)))
               (case $kind
                 (("Defined" (statement:hints $c $height))
                  ($_ true))))
             (let $_stands (statement:stands $c Aside) (statement:say (aside (of in $c)))))))
      ((Quotient $kind $c $ps $t)
       (let* (($_stands (statement:class-constant $kind $c))
              ($_entries (statement:enter $names $levels $terms)))
         (statement:quotient $c $ps $t)))
      ((Types $types $constructors $recursors)
       (let* (($family (statement:family $types $constructors $recursors))
              ($_entries (statement:enter $names $levels $terms))
              ($_said (statement:types $family)) ($_types (statement:asides $types))
              ($_constructors (statement:asides $constructors)))
         (statement:asides $recursors))))))
; The members of a declaration of types that are marked unsafe.
(= (statement:asides $members)
   (case $members
     ((() true)
      ((cons (cons $_form (cons $c (cons $_t (cons $_ps (cons $unsafe $_rest))))) $more)
       (let $_said (if $unsafe (statement:say (aside (of in $c))) true)
         (statement:asides $more))))))

; One name is declared once.
(= (statement:take $c)
   (let* ((($p $x) (statement:parts $c))
          (true (statement:hold (== (statement:class-role $p $x) none) (Reserved $c))))
     (statement:take-parts $p $x)))
; The four quotient heads belong to a single package. Their spelling has
; meaning even when an export omits the redundant secondary descriptors.
(= (statement:class-role $p $x)
   (if (== $p 0) (if (== $x "Quot") Root none)
       (if (statement:among $x ("mk" "lift" "ind"))
           (if (== (statement:parts $p) (0 "Quot"))
               (case $x (("mk" (Constructor $p 0 0)) ("lift" (Lift $p)) ("ind" (Induction $p)))) none)
           none)))
(= (statement:take-parts $p $x)
   (case (collapse (match &statement:names (Taken $p $x) true))
     ((() (add-atom &statement:names (Taken $p $x)))
      ($_ (statement:stop (Twice $p $x))))))
; What a constant is has to be known before an entry mentions it. One that is not declared yet
; is taken for what a definition is. One that is marked unsafe or partial is only Aside.
(= (statement:stands $c $what)
   (case (collapse (match &statement:constants (Stands $c $before) $before))
     ((()
       (let true (statement:hold (statement:foreseen $c $what) (Foreseen $c))
         (add-atom &statement:constants (Stands $c $what))))
      ((cons Unknown ())
       (let* ((true (statement:hold (statement:among $what (Itself Aside)) (Before $c)))
              ($_unknown (remove-atom &statement:constants (Stands $c Unknown))))
         (add-atom &statement:constants (Stands $c $what))))
      ($_ (statement:stop (Declared $c))))))
(= (statement:foreseen $c $what)
   (case (collapse (match &statement:constants (Foreseen $c $before) $before))
     ((() true) ((cons $before ()) (== $before $what)))))
(= (statement:standing $c)
   (case (collapse (match &statement:constants (Stands $c $what) $what))
     (((cons $what ()) (if (== $what Aside) (statement:unpublished $what) $what))
      (()
       (case (collapse (match &statement:constants (Foreseen $c $what) $what))
         (((cons $what ()) (statement:unpublished $what))
          (() (let $_unknown (add-atom &statement:constants (Stands $c Unknown))
                (statement:unpublished Unknown)))))))))

; ---- What is published or asked for mentions only names that are published before. A file may have
; an entry with a name that is declared further down, or only as an unsafe one, or nowhere. Then
; this entry waits for the name, and so does each entry that has it as a part, and nothing is said
; of them. The types of a declaration mention nothing else of it (statement:earlier).
(= (statement:is-published $c)
   (case (collapse (match &statement:constants (Stands $c $what) $what))
     ((() false) ((cons Unknown ()) false) ((cons Aside ()) false) ($_ true))))
; An entry is going to mention such a name. Before the first one there is nothing to look for.
(= (statement:unpublished $x) (let $_some (change-state! &statement:some-wait true) $x))
(= (statement:note $table $n $entries)
   (if (get-state &statement:some-wait) (statement:note-each $table $n $entries) true))
(= (statement:note-each $table $n $entries)
   (case $entries
     ((() true)
      ((cons $form $more)
       (let* (($all (collapse (statement:waits-for $table $form)))
              ($_kept (statement:keep-waiting $table $n (unique-atom $all))) ($next (+ $n 1)))
         (statement:note-each $table $next $more))))))
(= (statement:keep-waiting $table $n $names)
   (case $names
     ((() true)
      ((cons $c $more)
       (let $_kept (add-atom &statement:waiting (Waits $table $n $c))
         (statement:keep-waiting $table $n $more))))))
; An entry can also depend on a primitive whose defining equations the
; file does not provide. Carry its name through the same links as a forward
; reference. The declaration itself is available for typing.
(= (statement:dependency $c)
   (if (statement:is-published $c) (match &statement:waiting (Uses $c $op) $op) $c))
(= (statement:dependencies $table $n)
   (let $c (match &statement:waiting (Waits $table $n $c) $c)
     (statement:dependency $c)))
(= (statement:missing $entry)
   (if (get-state &statement:some-wait)
       (case $entry
         (((of $table $n)
           (case (collapse (let $c (match &statement:waiting (Waits $table $n $c) $c)
                             (match &statement:waiting (Uses $c $op) $op)))
             ((() none) ((cons $op $_more) $op))))
          ($_ none)))
       none))

; The names that this form of an entry of TABLE waits for. A number stands for an entry of TABLE.
(= (statement:waits-for $table $form)
   (case $form
     (((of in $c) (statement:dependency $c))
      ((of $other $n) (statement:dependencies $other $n))
      ((name $_v) (empty))
      ((bound $_i) (empty))
      ((integer $_x) (empty))
      ((cons $x $more)
       (superpose ((statement:waits-for $table $x) (statement:waits-for $table $more))))
      ($_ (if (== (get-type $form) Number) (statement:dependencies $table $form) (empty))))))
(= (statement:awaited $table $n)
   (let $c (match &statement:waiting (Waits $table $n $c) $c)
     (if (statement:is-published $c) (empty) $c)))
; The entry M of made may be said.
(= (statement:grounded $m)
   (if (get-state &statement:some-wait)
       (case (collapse (statement:awaited made $m))
         ((() true) ((cons $c $_more) (statement:stop (Undeclared $c)))))
       true))

; ---- Entries. An entry of the file is a form of the calculus whose parts are other entries.
; A name has parts that are names, and a level has levels. So of the records of a group first
; the names are told, then the levels, and then the terms. So many of each there are now, and
; those that are told already are counted in &statement:entered.
(= (statement:enter $names $levels $terms)
   (let* ((($n $l $e) (get-state &statement:entered)) ($_names (statement:go-on in $n $names))
          ($_levels (statement:go-on il $l $levels)) ($_terms (statement:go-on ie $e $terms)))
     (change-state! &statement:entered ($names $levels $terms))))
; At most 256 entries are told at once: a long list would have to be moved in memory often.
(= (statement:go-on $table $n $count)
   (if (== $n $count) true
       (let* (($end (min $count (+ $n 256))) ($entries (statement:entries $table $n $end))
              ($_said (statement:say (terms $table $n $entries)))
              ($_waiting (statement:note $table $n $entries)))
         (statement:go-on $table $end $count))))
(= (statement:entries $table $n $end)
   (if (== $n $end) ()
       (let* (($form (statement:form-at $table $n)) ($next (+ $n 1))
              ($more (statement:entries $table $next $end)))
         (cons $form $more))))
(= (statement:form-at $table $n)
   (case $table
     ((in
       (let* (($c (statement:first-name $n)) (($p $x) (statement:parts $c)))
         (statement:name-form $p $x)))
      (il (let $l (statement:level-at $n) (statement:level-form $l il)))
      (ie (let $e (statement:term-at $n) (statement:form $e ie il))))))
(= (statement:name-form $p $x)
   (if (statement:string $x) (app "@tuple" "lean:str" $p $x) (app "@tuple" "lean:num" $p (integer $x))))

; The parts of a term stand in the table TS, and its levels in LS.
(= (statement:form $e $ts $ls)
   (case $e
     (((App $f $a) (app "@tuple" "lean:app" (of $ts $f) (of $ts $a)))
      ((Bound $i) (bound $i))
      ((Constant $c $us) (let $head (statement:head $c $us $ls) (app "@tuple" "Const" $head)))
      ((Lambda $_x $_kind $t $b) (app "@tuple" "lean:lam" (of $ts $t) (lam (of $ts $b))))
      ((Product $_x $_kind $t $b) (app "@tuple" "lean:pi" (of $ts $t) (lam (of $ts $b))))
      ((Sort $l) (app "@tuple" "lean:sort" (of $ls $l)))
      ((Let $_x $_d $t $v $b) (app "@tuple" "lean:let" (of $ts $v) (of $ts $t) (lam (of $ts $b))))
      ((Field $s $i $x) (statement:field-form $s $i (of $ts $x)))
      ((Number $n) (statement:number $n))
      ((Text $bytes)
       (if (== (get-state &statement:release) Lean438)
           (statement:written "texts" $bytes) (statement:written "characters" $bytes)))
      ((Bytes $bytes) (statement:written "bytes" $bytes))
      ((Variable $i) (let $v (statement:variable $i) (name $v))))))
(= (statement:level-form $l $ls)
   (case $l
     ((Zero (app "@tuple" "lean:zero"))
      ((Succ $a) (app "@tuple" "lean:succ" (of $ls $a)))
      ((Max $a $b) (app "@tuple" "lean:max" (of $ls $a) (of $ls $b)))
      ((IMax $a $b) (app "@tuple" "lean:imax" (of $ls $a) (of $ls $b)))
      ((Param $n) (let $p (statement:first-name $n) (name $p))))))

; What stands for the constant with the name N at the levels US. A type, a constructor and a
; recursor are named by the declaration they belong to. A recursor that goes into every
; universe has a level of its own, the universe of its results: the first one, and the second
; one for classes.
(= (statement:head $n $us $ls)
   (let* (($c (statement:first-name $n)) ($what (statement:head-role $c)))
     (case $what
       (((Type $d $k) (statement:member $d $us $k $ls))
        ((Constructor $d $k $i)
         (let $m (statement:member $d $us $k $ls) (statement:constructor-head $m $i)))
        ((Recursor $d $k)
         (let $m (statement:member $d $us $k $ls) (app "@tuple" "Recursor" $m (app "@tuple" "lean:zero"))))
        ((RecursorInto $d $k)
         (case $us
           (((cons $own $others)
             (let* (($m (statement:member $d $others $k $ls)) ($l (statement:part $own $ls)))
               (app "@tuple" "Recursor" $m $l)))
            ($_ (statement:declared $c $us $ls)))))
        ((Lift $d)
         (case $us
           (((cons $u (cons $own $others))
             (let* (($m (statement:member $d (cons $u $others) 0 $ls))
                    ($l (statement:part $own $ls)))
               (app "@tuple" "Recursor" $m $l)))
            ($_ (statement:declared $c $us $ls)))))
        ((Induction $d) (let $m (statement:member $d $us 0 $ls) (app "@tuple" "Induction" $m)))
        ($_ (statement:declared $c $us $ls))))))
(= (statement:head-role $c)
   (let* ((($p $x) (statement:parts $c)) ($role (statement:class-role $p $x)))
     (case $role
       ((none (statement:standing $c))
        (Root (if (statement:is-published $c) (Type $c 0) (statement:unpublished (Type $c 0))))
        ($_ (if (statement:is-published $p) $role (statement:unpublished $role)))))))
(= (statement:member $d $us $k $ls)
   (let* (($head (statement:declared $d $us $ls)) ($place (statement:place $k)))
     (app "@tuple" "Member" $head $place)))
(= (statement:constructor-head $member $i)
   (let $place (statement:place $i) (app "@tuple" "ConstructorOf" $member $place)))
(= (statement:declared $c $us $ls) (statement:at-levels (app "@tuple" "Declared" (of in $c)) $us $ls))
(= (statement:at-levels $head $us $ls)
   (case $us
     ((() $head)
      ((cons $u $more)
       (let $l (statement:part $u $ls)
         (statement:at-levels (app "@tuple" "AtLevel" $head $l) $more $ls))))))
; A level is an entry of a table, a parameter of what is stated for all levels, or written in
; place.
(= (statement:part $u $ls)
   (case $ls ((parameters (name $u)) (written $u) ($_ (of $ls $u)))))

; A field is named by the declaration of the structure and its place there. Nothing is known of
; the fields of what is no type.
(= (statement:field-form $n $i $element)
   (let* (($s (statement:first-name $n)) ($field (statement:place $i))
          (($d $k) (statement:structure $s)) ($type (statement:place $k)))
     (app "@tuple" "Field" (of in $d) $type $field $element)))
(= (statement:structure $s)
   (let $what (statement:standing $s) (case $what (((Type $d $k) ($d $k)) ($_ ($s 0))))))

; ---- Entries that the file does not write itself. A chain is a list of entries that each stand
; in the next one: a link (HEAD PARTS) puts the entry before it behind these parts, and in
; (HEAD PARTS V) it is what depends on the name V.
(= (statement:made $entries)
   (let* (($first (get-state &statement:next)) ($next (+ $first (size-atom $entries)))
          ($_said (statement:say (terms made $first $entries)))
          ($_waiting (statement:note made $first $entries))
          ($_next (change-state! &statement:next $next)))
     (- $next 1)))
; What a sentence names is an entry.
(= (statement:as-entry $form)
   (case $form (((of $table $n) $form) ($_ (let $m (statement:made ($form)) (of made $m))))))
(= (statement:as-entries $forms)
   (case $forms
     ((() ())
      ((cons $form $more)
       (let* (($entry (statement:as-entry $form)) ($entries (statement:as-entries $more)))
         (cons $entry $entries))))))
(= (statement:chain $start $links)
   (let* (($first (get-state &statement:next))
          ($entries (statement:linked $links $first (cons $start ()))))
     (statement:made (reverse $entries))))
(= (statement:linked $links $n $entries)
   (case $links
     ((() $entries)
      ((cons $link $more)
       (let* (($entry (statement:link $link $n)) ($next (+ $n 1)))
         (statement:linked $more $next (cons $entry $entries)))))))
(= (statement:link $link $n)
   (case $link
     ((($head $parts) (union-atom (app "@tuple" $head) (union-atom $parts ($n))))
      (($head $parts $v)
       (union-atom (app "@tuple" $head) (union-atom $parts ((abstract (name $v) $n))))))))

; The place number K, from zero on.
(= (statement:place $k)
   (let $n (get-state &statement:places)
     (if (< $k $n) (of place $k)
         (let* (($entry (if (== $n 0) (app "@tuple" "First") (app "@tuple" "Next" (- $n 1))))
                ($_said (statement:say (terms place $n ($entry)))) ($after (+ $n 1))
                ($_places (change-state! &statement:places $after)))
           (statement:place $k)))))

; ---- Numbers and texts. A number is written by its binary digits, the last one outermost. It
; belongs to the type Nat, with the constructors zero and succ in this order.
(= (statement:number $n)
   (let* (($nat (statement:numbers)) ($digits (statement:digits $n)))
     (app "@tuple" "lean:lit"
       (app "@tuple" "Number" (app "@tuple" "Declared" (of in $nat)) (of made $digits)))))
; The entry of made with the digits of N; they are written once.
(= (statement:digits $n)
   (case (collapse (match &statement:constants (Digits $n $m) $m))
     (((cons $m ()) $m)
      (()
       (let* (($bits (if (== $n 0) () (union-atom () (str:byte-values (integer:digits $n 2)))))
              ($zero (app "@tuple" "Zero")) ($m (statement:chain $zero (statement:bits $bits ())))
              ($_kept (add-atom &statement:constants (Digits $n $m))))
         $m)))))
(= (statement:numbers)
   (case (collapse (match &statement:constants (Numbers $c) $c))
     (((cons $c ()) $c)
      (()
       (case (collapse (match &statement:constants (Foreseen Numbers $c) $c))
         (((cons $c ()) (statement:unpublished $c)) ($_ (statement:stop NoNumbers))))))))
(= (statement:bits $codes $links)
   (case $codes
     ((() (reverse $links))
      ((cons $code $more)
       (let $digit (if (== $code 49) "Odd" "Even")
         (statement:bits $more (cons ($digit ()) $links)))))))

; A text is a sequence of Unicode scalars through 4.37 and of UTF-8 bytes from 4.38. What
; they stand for is declared at the first of them, under names that no file can write.
; A trailing entry has no declaration to use it. Its syntax is checked
; and its bytes are written, but no auxiliary declaration may be needed
; or installed just because an unused literal is present.
(= (statement:written $kind $bytes)
   (let* (($closing (get-state &statement:closing))
          ($chars (== $kind "characters"))
          ($_table (if $chars true (statement:byte-table-once)))
          ($_bytes (if (or $closing (not (== $kind "texts"))) true (statement:literals "bytes")))
          ($_texts (if $closing true (statement:literals $kind)))
          ($links (if $chars (statement:scalar-links (statement:characters $bytes ()) ())
                      (statement:byte-links (reverse $bytes) ())))
          ($list (of made (statement:chain (app "@tuple" "Empty") $links)))
          ($declared (app "@tuple" "Declared" (statement:own-name $kind)))
          ($_payload (if (or $closing (not (== $kind "texts"))) true
                         (statement:hint-proof "bytes" (statement:byte-head) $list $bytes)))
          ($_proof (if $closing true (statement:hint-proof $kind $declared $list $bytes))))
     (app "@tuple" "lean:lit" (app "@tuple" "Written" $declared $list))))
; The last element is the first link. A scalar can require more than eight bits.
(= (statement:scalar-links $numbers $links)
   (case $numbers
     ((() (reverse $links))
      ((cons $n $more)
       (let $digits (statement:digits $n)
         (statement:scalar-links $more (cons ("Then" ((of made $digits))) $links)))))))
(= (statement:byte-links $bytes $links)
   (case $bytes
     ((() (reverse $links))
      ((cons $b $more) (statement:byte-links $more (cons ("Then" ((of byte $b))) $links))))))
(= (statement:own-name $kind)
   (app "@tuple" "lean:str" (app "@tuple" "lean:num" (app "@tuple" "lean:anonymous") (integer -1)) $kind))

(= (statement:literals $kind)
   (case (collapse (match &statement:constants (Literals $kind) true))
     (((cons true ()) true)
      (() (let* (($form (statement:literal-form $kind))
                 ($_element (statement:hint-element $kind $form)) ($m (statement:made ($form)))
                 ($name (statement:as-entry (statement:own-name $kind)))
                 ($_grounded (statement:grounded $m))
                 ($_said (statement:say (publish $name (of made $m)))))
            (add-atom &statement:constants (Literals $kind)))))))
(= (statement:byte-table-once)
   (case (collapse (match &statement:constants (Literals digits) true))
     (((cons true ()) true)
      (() (let $_stored (statement:byte-table) (add-atom &statement:constants (Literals digits)))))))
(= (statement:byte-table)
   (let* (($zero (app "@tuple" "Zero")) ($entries (statement:byte-entries 255 ())))
     (statement:say (terms byte 0 (cons $zero $entries)))))
(= (statement:byte-entries $n $entries)
   (if (== $n 0) $entries
       (let* (($half (integer:shift-right $n 1)) ($digit (if (== (% $n 2) 1) "Odd" "Even")))
         (statement:byte-entries (- $n 1) (cons (app "@tuple" $digit $half) $entries)))))

; An array of bytes is b (Array.mk UInt8 l), where l is the list of its bytes, each of them
; UInt8.ofNat at its number, and b is the only constructor of ByteArray. It asks for no proof,
; so what it asks for is true. A text is c (b (Array.mk UInt8 l)) q, where c is the only
; constructor of String and q the proof that c asks for.
(= (statement:byte-head) (app "@tuple" "Declared" (statement:own-name "bytes")))
(= (statement:literal-form $kind)
   (if (== $kind "texts") (statement:text-form)
       (let* (($chars (== $kind "characters")) ($name (if $chars "Char" "UInt8"))
              ($nat (statement:numbers)) ($zero (app "@tuple" "lean:zero"))
              ($item (statement:known ($name) ())) ($of-number (statement:known ($name "ofNat") ()))
              ($list (statement:known ("List") ($zero))) ($nil (statement:known ("List" "nil") ($zero)))
              ($cons (statement:known ("List" "cons") ($zero)))
              ($type (if $chars (statement:known ("String") ()) (statement:known ("ByteArray") ())))
              ($asks (statement:truth-type))
              ($made (if $chars (let $mk (statement:known ("String" "ofList") ())
                                  (app "@tuple" "lean:app" $mk (bound 1)))
                         (statement:array-of (bound 1)))))
         (app "@tuple" "Texts" (if $chars (app "@tuple" "FromShape") (app "@tuple" "FromFeatures"))
           (app "@tuple" "Declared" (of in $nat)) $type $of-number
           (app "@tuple" "lean:app" $nil $item) (app "@tuple" "lean:app" $cons $item) (lam $asks)
           (app "@tuple" "lean:lam" (app "@tuple" "lean:app" $list $item)
             (lam (app "@tuple" "lean:lam" $asks (lam $made))))))))
(= (statement:array-of $list)
   (let* (((Only $_type $of-array $_fields) (statement:only-constructor "ByteArray"))
          ($array (statement:known ("Array" "mk") ((app "@tuple" "lean:zero"))))
          ($byte (statement:known ("UInt8") ())))
     (app "@tuple" "lean:app" $of-array (app "@tuple" "lean:app" (app "@tuple" "lean:app" $array $byte) $list))))
(= (statement:truth-type)
   (app "@tuple" "lean:pi" (app "@tuple" "lean:sort" (app "@tuple" "lean:zero"))
     (lam (app "@tuple" "lean:pi" (bound 0) (lam (bound 1))))))
; A one-field string constructor has no validity argument. A
; two-field constructor must receive evidence at its own predicate.
(= (statement:text-form)
   (let* (((Only $type $of-bytes $fields) (statement:only-constructor "String"))
          ((Product $_x $_i $first $rest) (statement:term-at $fields))
          (($asks $pack) (statement:wrapper $first $rest $of-bytes)))
     (app "@tuple" "Encoded" (statement:byte-head) $type (lam $asks) $pack)))
(= (statement:wrapper $first $rest $ctor)
   (case (statement:term-at $rest)
     (((Product $_y $_j $asked $_end) ((of ie $asked) $ctor))
      ((Constant $_head ())
       (let* (($truth (statement:truth-type)) ($made (app "@tuple" "lean:app" $ctor (bound 1)))
              ($pack (app "@tuple" "lean:lam" (of ie $first)
                       (lam (app "@tuple" "lean:lam" $truth (lam $made))))))
         ($truth $pack))))))
; A primitive used by a literal's definition must already be published.
; Its name alone cannot supply an entry for the literal or its hints.
(= (statement:known $parts $levels)
   (let* (($c (statement:called 0 $parts)) (true (statement:hold (statement:is-published $c) (Undeclared $c)))
          ($head (statement:head $c $levels written)))
     (app "@tuple" "Const" $head)))
; The type with this name, its constructor, if it has only one, and the type of that one.
(= (statement:only-constructor $text)
   (let $s (statement:called 0 ($text))
     (case (collapse (match &statement:constants (Type $d $k $s $_np $_ni 1 $_t) ($d $k)))
       (((cons ($d $k) ())
         (let* ((($c $t) (match &statement:constants (Constructor $d $k 0 $c $t $_n) ($c $t)))
                ($type (statement:known ($text) ())) ($head (statement:head $c () written)))
           (Only $type (app "@tuple" "Const" $head) $t)))
        ($_ (statement:stop (NotOneConstructor $text)))))))

; ---- What is stated. A declaration says for all levels what the entry M is.
(= (statement:publish $c $m) (statement:issue $c $m (of made $m)))
(= (statement:issue $c $m $retained)
   (let* (($_grounded (statement:grounded $m))
          ($_said (statement:say (publish (of in $c) (of made $m)))))
     (statement:inherit $c $retained)))
(= (statement:inherit $c $entry)
   (case (statement:missing $entry)
     ((none true) ($op (add-atom &statement:waiting (Uses $c $op))))))
(= (statement:also $ps $form)
   (let* (($m (statement:chain $form (statement:level-links $ps ())))
          ($_grounded (statement:grounded $m)))
     (statement:say (also (of made $m)))))
(= (statement:level-links $ps $links)
   (case $ps
     ((() $links)
      ((cons $p $more) (statement:level-links $more (cons ("ForLevels" () $p) $links))))))
; What this head stands for has the type T of the file.
(= (statement:has-type $ps $head $t)
   (statement:also $ps
     (app "@tuple" "Says" (of ie $t) (app "@tuple" "Defined" (app "@tuple" "Const" $head)))))

; Equal consecutive let bodies can be written by repeated composition.
; Keep the first binding. Each remaining body is a closed endomorphism
; application, with the most recent binding as argument. A use of any
; omitted intermediate binding rules this presentation out.
(= (statement:short-value $kind $ps $t $v $m)
   (if (and (== $kind "Defined") (and (== $ps ()) (== (get-state &statement:to) Session)))
       (case (collapse (statement:let-plan $v ()))
         (((cons (Iteration $outer $a $step $n $body) ())
           (let* (($_closed (statement:grounded $m))
                  ($proposed (collapse (statement:iterate $outer $a $step $n $body $t))))
             (case $proposed (((cons $result ()) $result) ($_ $m)))))
          ; A later declaration can reuse an entire telescope without
          ; adding a single expression. Inspect the value itself.
          ($_ (case (collapse (assignment:propose $t $v $m))
                (((cons WrongAssignment ()) (statement:stop (TypeMismatch (Assignment $v))))
                 ((cons $result ()) (if (== (get-type $result) Number) $result $m))
                 ($_ $m))))))
       $m))
(= (statement:let-plan $e $outer)
   (let (Let $_x $_d $a $v $b) (statement:term-at $e)
     (case (statement:term-at $b)
       (((Let $_y $_dependency $a $v $c) (statement:run $outer $a $v 1 $c))
        ($_ (statement:let-plan $b (cons ($a $v) $outer)))))))
(= (statement:run $outer $a $v $n $b)
   (case (statement:term-at $b)
     (((Let $_x $_d $a $v $c) (statement:run $outer $a $v (+ $n 1) $c))
      ($_ (if (< 1 $n) (Iteration $outer $a $v $n $b) (empty))))))

; A question about a candidate publishes nothing. Both the common
; endomorphism and the compact definition must check in the same theory.
(= (statement:iterate $outer $a $step $n $body $t)
   (let* (($A (of ie $a))
          ($f (statement:as-entry (app "@tuple" "lean:lam" $A (lam (of ie $step)))))
          ($T (app "@tuple" "lean:pi" $A (lam $A)))
          ($open (app "@tuple" "lean:let" (of ie $step) $A (lam (bound 0))))
          ($fn (app "@tuple" "lean:lam" $A (lam $open)))
          ($law (statement:as-entry (app "@tuple" "Says" $T (app "@tuple" "Defined" $fn))))
          ((Ready) (statement:computes (Candidate $law) () ()))
          ($rest (statement:thin $body 0 (- $n 1)))
          ($power (statement:power-of $A $f $n))
          ($use (app "@tuple" "lean:app" $power (bound 0)))
          ($checked (app "@tuple" "lean:let" $rest (of ie $t) (lam (bound 0))))
          ($call (app "@tuple" "lean:app" (app "@tuple" "lean:lam" $A (lam $checked)) $use))
          ($start (statement:as-entry (app "@tuple" "lean:let" (of ie $step) $A (lam $call))))
          ($result (statement:surround $outer $start))
          ($m (statement:made ((app "@tuple" "Says" (of ie $t) (app "@tuple" "Defined" $result)))))
          ((Ready) (statement:computes (Candidate (of made $m)) () ())))
     $m))
(= (statement:power-of $a $f $n)
   (if (== $n 1) $f
       (let* (($half (statement:power-of $a $f (integer:shift-right $n 1)))
              ($pair (app "@tuple" "lean:app" $half (app "@tuple" "lean:app" $half (bound 0))))
              ($twice (statement:as-entry (app "@tuple" "lean:lam" $a (lam $pair)))))
         (if (== (% $n 2) 0) $twice
             (let $one (app "@tuple" "lean:app" $f (app "@tuple" "lean:app" $twice (bound 0)))
               (statement:as-entry (app "@tuple" "lean:lam" $a (lam $one))))))))
(= (statement:surround $outer $e)
   (case $outer
     ((() $e)
      ((cons ($a $v) $more)
       (let $body (statement:as-entry (app "@tuple" "lean:let" (of ie $v) (of ie $a) (lam $e)))
         (statement:surround $more $body))))))

; The inverse of weakening at depth D+1. A variable in the gap has
; no image. A binder introduced by the body increments D.
(= (statement:thin $e $d $gap)
   (case (collapse (match &statement:made (Thinned $e $d $gap $r) $r))
     (((cons $result ()) $result)
      (() (let* (($result (statement:thin-part $e $d $gap))
                 ($_kept (add-atom &statement:made (Thinned $e $d $gap $result))))
            $result)))))
(= (statement:thin-part $e $d $gap)
   (case (statement:term-at $e)
     (((Bound $i)
       (if (<= $i $d) (of ie $e)
           (if (< (+ $d $gap) $i) (statement:as-entry (bound (- $i $gap))) (empty))))
      ((App $f $a)
       (let* (($l (statement:thin $f $d $gap)) ($r (statement:thin $a $d $gap)))
         (statement:as-entry (app "@tuple" "lean:app" $l $r))))
      ((Lambda $_x $_b $t $b) (statement:thin-under "lean:lam" $t $b $d $gap))
      ((Product $_x $_b $t $b) (statement:thin-under "lean:pi" $t $b $d $gap))
      ((Let $_x $_b $t $v $b)
       (let* (($type (statement:thin $t $d $gap)) ($value (statement:thin $v $d $gap))
              ($tail (statement:thin $b (+ $d 1) $gap)))
         (statement:as-entry (app "@tuple" "lean:let" $value $type (lam $tail)))))
      ((Field $s $i $b)
       (let $value (statement:thin $b $d $gap)
         (statement:as-entry (statement:field-form $s $i $value))))
      ((Sort $_u) (of ie $e))
      ((Number $_n) (of ie $e))
      ((Text $_text) (of ie $e))
      ((Bytes $_bytes) (of ie $e))
      ((Constant $_head $_levels) (of ie $e))
      ($_ (empty)))))
(= (statement:thin-under $kind $t $b $d $gap)
   (let* (($type (statement:thin $t $d $gap)) ($body (statement:thin $b (+ $d 1) $gap)))
     (statement:as-entry (app "@tuple" $kind $type (lam $body)))))

; The stock kernel may compute these literal operations by name when
; an export declares them opaque or as axioms. The name grants no
; equation here. It only restricts what can be concluded from failure.
(= (statement:external-operation $c)
   (let ($p $x) (statement:parts $c)
     (if (or (== $c 0) (== $p 0)) false
         (case (statement:parts $p)
           (((0 "Nat") (statement:among $x ("add" "sub" "mul" "pow" "gcd" "mod" "div" "beq" "ble"
                                            "land" "lor" "xor" "shiftLeft" "shiftRight")))
            ((0 "ByteArray") (and (== (get-state &statement:release) Lean438)
                                  (statement:among $x ("size" "getAsNat!"))))
            ($_ false))))))
(= (statement:stock $kind $c)
   (if (or (== $kind "Hidden") (== $kind "Assumed"))
       (if (statement:external-operation $c)
           (let $_watch (change-state! &statement:some-wait true)
             (add-atom &statement:waiting (Uses $c $c)))
           true)
       true))
(= (statement:value $kind $c $ps $t $v)
   (let* ((true (statement:distinct $ps))
          ($value (if (== $v ()) (app "@tuple" $kind) (app "@tuple" $kind (of ie $v))))
          ($m (statement:chain (app "@tuple" "Says" (of ie $t) $value) (statement:level-links $ps ())))
          ($complete (== (statement:missing (of made $m)) none))
          ($_early (if (and $complete (== $kind "Proved")) (statement:try-first $t $v $m) true)))
     (let* (($chosen (if $complete (statement:short-value $kind $ps $t $v $m) $m))
            ($_pub (if (== $kind "Assumed")
                       (let* (($_closed (statement:grounded $chosen))
                              ($_said (statement:say (assumes (of in $c) (of made $chosen) $ps (of ie $t)))))
                         (statement:inherit $c (of ie $t)))
                       (if (== $kind "Hidden")
                           (statement:issue $c $chosen (of ie $t))
                           (statement:publish $c $chosen))))
            ($_stock (statement:stock $kind $c)))
       (let $_hint (if (and (== $kind "Proved") (not (== (get-state &statement:release) Lean438)))
                       (statement:hint (earlierProof (app "@tuple" "Declared" (of in $c)) (of made $m)))
                       true)
         (statement:forget-body $kind $m $ps)))))
; A direct power can take far more space than an induction on its
; exponent. This hint changes only which proof is requested first.
(= (statement:try-first $t $v $m)
   (case (collapse (statement:power-equation $t))
     (((cons true ()) (let $_closed (statement:grounded $m) (statement:say (challenge (of made $m)))))
      ($_ (case (collapse (statement:compare-first $t $v))
            (((cons true ()) (let $_closed (statement:grounded $m) (statement:say (compare-body (of made $m)))))
             ($_ true)))))))
; Two arguments can expose a mismatch at a small part of the judgment.
; The witness may refer to a third expression. Only its inferred type
; tells the session whether this comparison is justified.
(= (statement:compare-first $t $v)
   (case (statement:term-at $v)
     (((Lambda $_x $_i $_a $inner)
       (let (Lambda $_y $_j $_b $body) (statement:term-at $inner)
         (case (statement:term-at $body)
           (((Bound 0) true)
            ((App $_f $_arg)
             (let* (((Product $_p $_k $_d $next) (statement:term-at $t))
                    ((Product $_q $_l $_e $goal) (statement:term-at $next)))
               (statement:diagonal $goal $body)))
            ($_ false)))))
      ($_ (statement:diagonal $t $v)))))
(= (statement:diagonal $t $v)
   (case (statement:term-at $v)
     (((App $_proof $_value)
       (let* (((App $left $y) (statement:term-at $t))
              ((App $_relation $x) (statement:term-at $left)))
         (not (== $x $y))))
      ($_ false))))
(= (statement:power-equation $t)
   (let* (((App $left $z) (statement:term-at $t)) ((Number 0) (statement:term-at $z))
          ((App $_eq $power) (statement:term-at $left))
          ((App $part $_exponent) (statement:term-at $power))
          ((App $op $base) (statement:term-at $part))
          ((Number $n) (statement:term-at $base)) ((Constant $c ()) (statement:term-at $op)))
     (and (< 0 $n) (== (statement:first-name $c) (statement:if-declared ("Nat" "pow"))))))
(= (statement:distinct $xs)
   (case $xs
     ((() true)
      ((cons $x $more)
       (if (statement:among $x $more) (statement:stop (LevelTwice $x))
           (statement:distinct $more))))))
(= (statement:among $x $ys)
   (case $ys
     ((() false) ((cons $y $more) (if (== $x $y) true (statement:among $x $more))))))

; ---- Hints. Each says what may be tried first, so a wrong one only loses an answer. H is the
; declaration of the numbers.
;   (height C N)            of two definitions the one with the larger number is unfolded first,
;                           and C has the number N
;   (suggested C H O)       the function C may compute the operation O
;   (serves H O C)          where the operation O is needed, C may be used
;   (compares H C B T F)    C may be the test n <= m, with the results T and F of the type B
;   (equates H C B T F)     C may be the test n = m
;   (loops F C)             F may go on through the function C
;   (chooses H C)           C may choose by the result of a test
;   (sample K X)            X may be an element of the type K
;   (earlierProof H S)      in the earlier releases, S may supply a constructor at H
;   (witness D S Q)         Q may be the proof that the declaration D asks for the bytes S
; The functions are looked for under the names of the library.
(= (statement:hint (cons $family $parts))
   (let $entries (statement:as-entries $parts) (statement:say (hint (cons $family $entries)))))
(= (statement:hints $c $height)
   (let* (($_height (statement:hint-height $c $height)) (($p $x) (statement:parts $c)))
     (if (== $p (statement:if-declared ("Nat"))) (statement:hint-function $c $p $x) true)))
(= (statement:hint-height $c $height)
   (if (== $height none) true
       (let $n (statement:digits $height) (statement:hint (height (of in $c) (of made $n))))))
(= (statement:hint-function $c $nat $x)
   (let $operation (statement:operation $x)
     (if (== $operation none) true
         (let* (($name (of in $c)) ($numbers (statement:as-entry (app "@tuple" "Declared" (of in $nat))))
                ($does (statement:as-entry $operation))
                ($_suggested (statement:hint (suggested $name $numbers $does)))
                ($_serves (statement:hint (serves $numbers $does $name))))
           (case $operation
             (((app "@tuple" "AtMost" $b $t $f) (statement:hint (compares $numbers $name $b $t $f)))
              ((app "@tuple" "Equal" $b $t $f) (statement:hint (equates $numbers $name $b $t $f)))
              ($_ (statement:hint-loop $c $numbers (statement:loop-of $x)))))))))
; What a function with this name computes, and what it goes on through.
(= (statement:operation $x)
   (case $x
     (("pred" (app "@tuple" "Pred")) ("add" (app "@tuple" "Add")) ("sub" (app "@tuple" "Sub"))
      ("mul" (app "@tuple" "Mul")) ("pow" (app "@tuple" "Pow")) ("div" (app "@tuple" "Div"))
      ("modCore" (app "@tuple" "Mod")) ("mod" (app "@tuple" "Mod")) ("gcd" (app "@tuple" "Gcd"))
      ("log2" (app "@tuple" "Log")) ("shiftLeft" (app "@tuple" "ShiftLeft"))
      ("shiftRight" (app "@tuple" "ShiftRight"))
      ("land" (app "@tuple" "Digitwise" (app "@tuple" "Off") (app "@tuple" "Off") (app "@tuple" "On")))
      ("lor" (app "@tuple" "Digitwise" (app "@tuple" "On") (app "@tuple" "On") (app "@tuple" "On")))
      ("xor" (app "@tuple" "Digitwise" (app "@tuple" "On") (app "@tuple" "On") (app "@tuple" "Off")))
      ("ble" (statement:test "AtMost")) ("beq" (statement:test "Equal")) ($_ none))))
(= (statement:loop-of $x)
   (case $x
     (("div" ("Nat" "div" "go")) ("modCore" ("Nat" "modCore" "go"))
      ("gcd" ("WellFounded" "Nat" "fix" "go")) ("land" ("WellFounded" "Nat" "fix" "go"))
      ("lor" ("WellFounded" "Nat" "fix" "go")) ("xor" ("WellFounded" "Nat" "fix" "go"))
      ($_ none))))
(= (statement:test $kind)
   (let* (($type (statement:if-declared ("Bool"))) ($t (statement:if-declared ("Bool" "true")))
          ($f (statement:if-declared ("Bool" "false"))))
     (if (statement:among none ($type $t $f)) none
         (let* (($b (statement:head $type () written)) ($true (statement:head $t () written))
                ($false (statement:head $f () written)))
           (app "@tuple" $kind (app "@tuple" "Const" $b) (app "@tuple" "Const" $true) (app "@tuple" "Const" $false))))))
(= (statement:hint-loop $c $numbers $parts)
   (let $loop (if (== $parts none) none (statement:if-declared $parts))
     (if (== $loop none) true
         (let $_loop
           (statement:hint (loops (app "@tuple" "Const" (app "@tuple" "Declared" (of in $c))) (of in $loop)))
           (statement:hint-choice $numbers)))))
(= (statement:hint-choice $numbers)
   (case (collapse (match &statement:constants (Chooses) true))
     (((cons true ()) true)
      (()
       (let $c (statement:if-declared ("dite"))
         (if (== $c none) true
             (let $_said (statement:hint (chooses $numbers (of in $c)))
               (add-atom &statement:constants (Chooses)))))))))
; An element of the type of all arrays or texts: the one without bytes. It is known before the
; first of them, if the library can make a text from characters.
(= (statement:hint-element $kind $form)
   (case $form
     (((app "@tuple" "Texts" $_edition $_h $type $_f $nil $_cons $_asks $_made)
       (let $element (if (== $kind "characters") (statement:text-of ()) (statement:array-of $nil))
         (statement:hint (sample $type $element))))
      ((app "@tuple" "Encoded" $_b $type $_asks $_pack)
       (let $element (statement:text-of ())
         (if (== $element none) true (statement:hint (sample $type $element))))))))
; An array of bytes asks for no proof, and any proof of what is true is one. A text asks that its
; bytes encode characters. This is what the second field says of the text that the library
; makes from these characters.
(= (statement:needs-proof $kind)
   (if (not (== $kind "texts")) false
       (let* (((Only $_type $_of $fields) (statement:only-constructor "String"))
              ((Product $_x $_i $_first $rest) (statement:term-at $fields)))
         (case (statement:term-at $rest) (((Product $_a $_b $_c $_d) true) ($_ false))))))
(= (statement:hint-proof $kind $declared $list $bytes)
   (let $proof
     (if (not (statement:needs-proof $kind))
         (app "@tuple" "lean:lam" (app "@tuple" "lean:sort" (app "@tuple" "lean:zero"))
           (lam (app "@tuple" "lean:lam" (bound 0) (lam (bound 0)))))
         (let $text (statement:text-of (statement:characters $bytes ()))
           (if (== $text none) none
               (let $s (statement:called 0 ("String")) (statement:field-form $s 1 $text)))))
     (if (== $proof none) true (statement:hint (witness $declared $list $proof)))))
; String.ofList of the list of Char.ofNat at each of these numbers, the last one first, or none.
(= (statement:text-of $numbers)
   (let* (($of-list (statement:if-declared ("String" "ofList")))
          ($of-number (statement:if-declared ("Char" "ofNat"))))
     (if (statement:among none ($of-list $of-number)) none
         (let* (($zero (app "@tuple" "lean:zero")) ($character (statement:known ("Char") ()))
                ($nil (statement:known ("List" "nil") ($zero)))
                ($cons (statement:known ("List" "cons") ($zero)))
                ($make (statement:known ("String" "ofList") ()))
                ($at (statement:known ("Char" "ofNat") ()))
                ($before (statement:made ((app "@tuple" "lean:app" $cons $character) $at)))
                ($links (statement:character-links $numbers $before ()))
                ($list (statement:chain (app "@tuple" "lean:app" $nil $character) $links)))
           (app "@tuple" "lean:app" $make (of made $list))))))
(= (statement:character-links $numbers $at $links)
   (case $numbers
     ((() (reverse $links))
      ((cons $n $more)
       (let* (($number (statement:number $n)) ($cons (- $at 1))
              ($character (app "@tuple" "lean:app" (of made $at) $number))
              ($link ("lean:app" ((app "@tuple" "lean:app" (of made $cons) $character)))))
         (statement:character-links $more $at (cons $link $links)))))))
; The numbers of the characters that these bytes encode, the last one first.
(= (statement:characters $bytes $numbers)
   (case $bytes
     ((() $numbers)
      ((cons $b $more)
       (if (< $b 128) (statement:characters $more (cons $b $numbers))
           (if (< $b 224) (statement:character $more (- $b 192) 1 $numbers)
               (if (< $b 240) (statement:character $more (- $b 224) 2 $numbers)
                   (statement:character $more (- $b 240) 3 $numbers))))))))
(= (statement:character $bytes $n $left $numbers)
   (if (== $left 0) (statement:characters $bytes (cons $n $numbers))
       (let* (((cons $b $more) $bytes) ($m (+ (* $n 64) (- $b 128))) ($after (- $left 1)))
         (statement:character $more $m $after $numbers))))
; The constant with these parts of its name if it is published, or none.
(= (statement:if-declared $parts)
   (let $c (statement:named 0 $parts) (if (statement:is-published $c) $c none)))

; ---- Classes. Four constants with fixed names belong to one declaration, which is named after
; the type and speaks of the equality of the library. It is stated with the first of them.
(= (statement:class-constant $kind $c)
   (let* (($q (statement:called 0 ("Quot")))
          (($parts $what)
           (case $kind
             (("type" (() (Type $q 0))) ("ctor" (("mk") (Constructor $q 0 0)))
              ("lift" (("lift") (Lift $q))) ("ind" (("ind") (Induction $q))))))
          (true (statement:hold (== $c (statement:called $q $parts)) (NotOfTheClasses $c)))
          ($_first (statement:classes $q)))
     (statement:stands $c $what)))
(= (statement:classes $q)
   (case (collapse (match &statement:constants (Classes) true))
     (((cons true ()) true)
      (() (let* (($_type (statement:take-parts 0 "Quot")) ($_mk (statement:take-parts $q "mk"))
                 ($_lift (statement:take-parts $q "lift")) ($_ind (statement:take-parts $q "ind")))
            (add-atom &statement:constants (Classes)))))))
!(bind! &statement:pending-classes (new-state ()))
; A secondary descriptor is an assertion about a member of Quot. It may
; precede the package, but cannot introduce it or make its members usable.
(= (statement:quotient $c $ps $t)
   (let* (($q (statement:called 0 ("Quot"))) ($u (statement:called 0 ("u")))
          ($wanted (if (== $c (statement:named $q ("lift")))
                       (let $v (statement:called 0 ("v")) ($u $v)) ($u)))
          (true (statement:agree Levels $c $ps $wanted))
          ($head (statement:head $c $ps parameters))
          ($pending (get-state &statement:pending-classes)))
     (if (== $q $c)
         (let* (($_said (statement:class-scheme $q))
                ($_own (statement:signature $ps $head $t))
                ($_other (statement:secondary (reverse $pending))))
           (change-state! &statement:pending-classes ()))
         (if (statement:is-published $q) (statement:signature $ps $head $t)
             (change-state! &statement:pending-classes (cons ($ps $head $t) $pending))))))
(= (statement:secondary $pending)
   (case $pending
     ((() true)
      ((cons ($ps $head $t) $more)
       (let $_checked (statement:signature $ps $head $t) (statement:secondary $more))))))
; Compare the written signature to the one generated by the declaration.
; A definitionally equal replacement is insufficient for a primitive.
(= (statement:signature $ps $head $t)
   (let* (($form (app "@tuple" "Says" (of ie $t)
                  (app "@tuple" "Defined" (app "@tuple" "Const" $head))))
          ($m (statement:chain $form (statement:level-links $ps ())))
          ($_grounded (statement:grounded $m)))
     (statement:say (signature (of made $m)))))
(= (statement:class-scheme $q)
   (let* (($eq (statement:called 0 ("Eq")))
          ($ps (match &statement:constants (Types $eq $ps 1) $ps))
          ($type (match &statement:constants (Type $eq 0 $eq $_np $_ni 1 $type) $type))
          ($intro (match &statement:constants (Constructor $eq 0 0 $_c $intro $_nf) $intro))
          ($family (statement:member $eq $ps 0 parameters))
          ($_exact (statement:signature $ps $family $type))
          ($_refl (statement:signature $ps (statement:constructor-head $family 0) $intro))
          ($head (app "@tuple" "Declared" (of in $eq)))
          ($choice (if (== (get-state &statement:release) Lean438) "FromFeatures" "FromShape"))
          ($m (statement:chain (app "@tuple" "Quotient" $head (name 0) (app "@tuple" $choice))
                               (("ForLevels" () 0))))
          ($_said (statement:publish $q $m)))
     (add-atom &statement:constants (Types $q (0) 0))))

; ---- Declarations of types. The declaration is named after its first type. Its text gives the
; parameters, the types and the constructors once, and it has the flags of the record. What
; the file says of each constant has to follow from it, and so has each rule by which a
; recursor computes. The numbers of the record, and some of its flags, only count what stands
; in the types of the file: they are compared here.

; The types in the order in which each of them lists them all, each with its constructors in
; the order in which it lists them, and the recursors with the places of their types. Either
; all of it is marked unsafe, or at most some of the recursors.
(= (statement:family $said $constructors $recursors)
   (let* (($types (statement:with-flags $said $recursors))
          ((cons (NewType $_c $_t $ps $unsafe $all $_cs $flags $_structure $_counts) $_more) $types)
          (true (statement:hold (statement:all-marked $unsafe $types) Unsafe))
          (true (statement:hold (statement:all-marked $unsafe $constructors) Unsafe)))
     (if $unsafe
         (let* ((true (statement:hold (statement:all-marked $unsafe $recursors) Unsafe))
                ($_types (statement:set-aside $types))
                ($_constructors (statement:set-aside $constructors))
                ($_recursors (statement:set-aside $recursors)))
           (Unsafe))
         (let* ((($ordered $none) (statement:in-order $all $types))
                (true (statement:hold (== $none ()) (NotListed $none)))
                ((cons $d $_others) $all) (($_k $_impredicative $large $_recursive) $flags)
                ($members (statement:with-constructors $ordered $constructors))
                ($_stand (statement:members-stand $d 0 $members))
                ($places (statement:recursors-stand $d $all $large $recursors ())))
           (Family $d $all $ps $members $places)))))
; Where the file does not say it, a recursor tells whether it computes with K, and it goes into
; every universe if it has one more level parameter than the types. Without a recursor nothing is
; claimed.
(= (statement:with-flags $types $recursors)
   (case ($types $recursors)
     (((() $_none) ())
      (((cons (NewType $c $t $ps $u $all $cs (Unsaid $recursive $reflexive) $structure $counts) $more)
        (cons (NewRecursor $r $s $qs $v $every $k $rules $numbers) $others))
       (let* (($large (< (size-atom $ps) (size-atom $qs)))
              ($same (cons (NewRecursor $r $s $qs $v $every $k $rules $numbers) $others))
              ($rest (statement:with-flags $more $same))
              ($flags ($k (Unsaid $reflexive) $large $recursive))
              ($type (NewType $c $t $ps $u $all $cs $flags $structure $counts)))
         (cons $type $rest)))
      (((cons (NewType $c $t $ps $u $all $cs (Unsaid $recursive $reflexive) $structure $counts) $more) ())
       (let* (($rest (statement:with-flags $more ())) ($flags (false (Unsaid $reflexive) false $recursive))
              ($type (NewType $c $t $ps $u $all $cs $flags $structure $counts)))
         (cons $type $rest)))
      (((cons $type $more) $_same)
       (let $rest (statement:with-flags $more $recursors) (cons $type $rest))))))
; And with the universe LEVEL of the types, for recursors that compute with K or not, and that are
; LARGE or go only into Prop: what lies in Prop and has recursors only into Prop may have fields of
; every universe. That is so for all such types here, since the file does not say which of them have
; only proofs as fields. A type with one constructor and no index has projections, unless it is one
; of these, and it has eta if it does not recurse.
(= (statement:with-structure $members $level $k $large)
   (case $members
     ((() ())
      ((cons ((NewType $c $t $ps $u $all $cs $flags Unsaid $counts) $own) $more)
       (let* ((($_k (Unsaid $_reflexive) $_large $recursive) $flags) (($_np $indices $_nested) $counts)
              ($rest (statement:with-structure $more $level $k $large))
              ($impredicative (and (statement:is-zero $level) (not $large)))
              ($one (and (== (size-atom $cs) 1) (== $indices 0)))
              ($projections (and $one (not $impredicative)))
              ($eta (and $projections (not $recursive))) ($structure ($projections $eta))
              ($all-flags ($k $impredicative $large $recursive))
              ($type (NewType $c $t $ps $u $all $cs $all-flags $structure $counts)))
         (cons ($type $own) $rest)))
      ((cons $member $more)
       (let $rest (statement:with-structure $more $level $k $large) (cons $member $rest))))))
; Whether a level is 0 at all values of its parameters, and whether it is 0 at none.
(= (statement:is-zero $level)
   (case $level (((of il $n) (statement:zero (statement:level-at $n))) ($_ false))))
(= (statement:zero $l)
   (case $l
     ((Zero true)
      ((Max $a $b) (and (statement:is-zero (of il $a)) (statement:is-zero (of il $b))))
      ((IMax $_a $b) (statement:is-zero (of il $b)))
      ($_ false))))
(= (statement:nowhere-zero $level)
   (case $level (((of il $n) (statement:above-zero (statement:level-at $n))) ($_ false))))
(= (statement:above-zero $l)
   (case $l
     (((Succ $_a) true)
      ((Max $a $b) (or (statement:nowhere-zero (of il $a)) (statement:nowhere-zero (of il $b))))
      ((IMax $_a $b) (statement:nowhere-zero (of il $b)))
      ($_ false))))
(= (statement:all-marked $unsafe $members)
   (case $members
     ((() true)
      ((cons (cons $_form (cons $_c (cons $_t (cons $_ps (cons $u $_rest))))) $more)
       (if (== $u $unsafe) (statement:all-marked $unsafe $more) false)))))
(= (statement:set-aside $members)
   (case $members
     ((() true)
      ((cons (cons $_form (cons $c $_rest)) $more)
       (let* (($_name (statement:take $c)) ($_stands (statement:stands $c Aside)))
         (statement:set-aside $more))))))

; The members with these names, and those that are left.
(= (statement:in-order $names $members)
   (case $names
     ((() (() $members))
      ((cons $c $more)
       (let* ((($m $others) (statement:picked $c $members))
              (($ms $left) (statement:in-order $more $others)))
         ((cons $m $ms) $left))))))
(= (statement:picked $c $members)
   (case $members
     ((() (statement:stop (NoMember $c)))
      ((cons $m $more)
       (let (cons $_form (cons $d $_rest)) $m
         (if (== $c $d) ($m $more)
             (let ($found $left) (statement:picked $c $more) ($found (cons $m $left)))))))))
(= (statement:with-constructors $types $constructors)
   (case $types
     ((() (let true (statement:hold (== $constructors ()) (NotListed $constructors)) ()))
      ((cons $type $more)
       (let* (((NewType $_c $_t $_ps $_u $_all $cs $_flags $_structure $_counts) $type)
              (($own $others) (statement:in-order $cs $constructors))
              ($rest (statement:with-constructors $more $others)))
         (cons ($type $own) $rest))))))

(= (statement:members-stand $d $k $members)
   (case $members
     ((() true)
      ((cons ((cons $_form (cons $c $_rest)) $constructors) $more)
       (let* (($_name (statement:take $c)) ($_recursor (statement:take-parts $c "rec"))
              ($_stands (statement:stands $c (Type $d $k)))
              ($_own (statement:constructors-stand $d $k 0 $constructors)) ($next (+ $k 1)))
         (statement:members-stand $d $next $more))))))
(= (statement:constructors-stand $d $k $i $constructors)
   (case $constructors
     ((() true)
      ((cons (cons $_form (cons $c $_rest)) $more)
       (let* (($_name (statement:take $c)) ($_stands (statement:stands $c (Constructor $d $k $i)))
              ($next (+ $i 1)))
         (statement:constructors-stand $d $k $next $more))))))

; The recursor of the type T is T.rec. After the types come those that they are nested in, and
; the recursors of these are D.rec_1, D.rec_2, and so on. One that is marked unsafe is not there.
(= (statement:recursors-stand $d $all $large $recursors $places)
   (case $recursors
     ((() (reverse $places))
      ((cons $r $more)
       (let (NewRecursor $c $_t $_ps $unsafe $_all $_k $_rules $_counts) $r
         (if $unsafe
             (let $_stands (statement:stands $c Aside)
               (statement:recursors-stand $d $all $large $more $places))
             (let* (($k (statement:recursor-place $d $all $c))
                    ($what (if $large (RecursorInto $d $k) (Recursor $d $k)))
                    ($_stands (statement:stands $c $what)))
               (statement:recursors-stand $d $all $large $more (cons ($k $r) $places)))))))))
(= (statement:recursor-place $d $all $c)
   (let ($p $x) (statement:parts $c)
     (if (== $x "rec") (statement:place-among $p $all 0 $c)
         (let* ((true (statement:hold (== $p $d) (NoRecursor $c)))
                ($n (statement:recursor-number $x $c)))
           (+ (size-atom $all) (- $n 1))))))
(= (statement:place-among $p $all $k $c)
   (case $all
     ((() (statement:stop (NoRecursor $c)))
      ((cons $t $more)
       (if (== $p $t) $k (let $next (+ $k 1) (statement:place-among $p $more $next $c)))))))
(= (statement:recursor-number $x $c)
   (if (str:starts-with $x "rec_")
       (let* (($digits (str:byte-slice $x 4 (str:byte-length $x)))
              (true (statement:hold (statement:decimal $digits) (NoRecursor $c)))
              ($n (str:string->number $digits)) ($again (statement:recursor-part $n))
              (true (statement:hold (and (< 0 $n) (== $x $again)) (NoRecursor $c))))
         $n)
       (statement:stop (NoRecursor $c))))
(= (statement:recursor-part $n)
   (let $digits (str:number->string $n) (str:concat "rec_" $digits)))

; The declaration with its text, and then what the file says of its constants.
(= (statement:types $family)
   (case $family
     (((Unsafe) true)
      ((Family $d $all $ps $said $recursors)
       (let* ((true (statement:distinct $ps)) ((cons ($first $_own) $_more) $said)
              ((NewType $_c $t $_ps $_u $_all $_cs $flags $structure ($np $_ni $_nn)) $first)
              (($k $_impredicative $large $_recursive) $flags) ($older (== $structure Unsaid))
              ($n (size-atom $said)) ($_start (statement:start-text $d $ps $np $n))
              ($parameters (statement:parameters $t 0 $np ()))
              (($formers $level) (statement:formers $said 0 $np $parameters None))
              ($front ($ps $np $formers $level))
              ((Text $m $members $marks $others) (statement:types-text $said $front $k $large))
              ($nested (size-atom $others))
              ($motives (union-atom (statement:motives $members) (reverse $others)))
              (true (statement:members-agree $members $all $ps $marks $np $nested))
              ($_names (statement:take-recursors $d 1 $nested))
              (true (statement:recursors-agree $recursors $all $ps $k $large $older $np $motives))
              ($weaker (if (and $older (not (== $recursors ())))
                           (statement:weaker $said $front $k $large) false))
              (true (statement:hold (not $weaker) (WeakerRecursors $d)))
              ($_said (statement:publish $d $m))
              ($_members (statement:member-claims $d $ps $members 0))
              ($_recursors (statement:recursor-claims $d $ps $large $recursors)))
         (add-atom &statement:constants (Types $d $ps $n)))))))
; (Text M MEMBERS MARKS OTHERS): the declaration of the types SAID is the entry M, if their recursors
; compute with K or not, and are LARGE or go only into Prop. MEMBERS are the types with all their
; flags, MARKS the flags of the declaration, and OTHERS the motives of the types that the new ones are
; nested in. In front of the constructors stand the level parameters, the parameters and the types.
(= (statement:types-text $said ($ps $np $formers $level) $k $large)
   (let* (($members (statement:with-structure $said $level $k $large))
          ($own (statement:constructors $members $np () (Occurs false false)))
          ((($constructors (Occurs $recursive $reflects)) $front $others)
           (statement:nested-types 0 $own $formers ()))
          (true (statement:reflection $said $reflects))
          ($body (statement:in-sight $constructors $front))
          ((cons ($first $_own) $_more) $members)
          ((NewType $_c $_t $_ps $_u $_all $_cs $flags $_structure $_counts) $first)
          (($_k $impredicative $_large $_recursive) $flags)
          ($marks ($k $impredicative $large $recursive))
          ($says (statement:declaration-link $level $marks (not (== $others ()))))
          ($last (cons $says (statement:level-links $ps ())))
          ($links (union-atom $body (cons ("Where" ()) (union-atom $front $last))))
          ($m (statement:chain (app "@tuple" "Done") $links)))
     (Text $m $members $marks $others)))
; Whether recursors that do more are admitted for the same types: they compute with K, or they go
; into every universe, and those of the file do not. In the older format the file cannot say
; that it wants less, and Lean makes the recursors that do the most; so weaker ones are wrong. In
; the newer format it says it, and then they are right. Of types that lie in Prop at some levels and
; not at others nothing is known: if a field is no proof, then Lean lets their recursors go only into
; Prop in the older version, and into every universe in the newer one. If one of the questions is not
; decided, then the reading ends here, because nothing is known about the file.
(= (statement:weaker $said ($ps $np $formers $level) $k $large)
   (if (or (statement:is-zero $level) (statement:nowhere-zero $level))
       (let $front ($ps $np $formers $level)
         (if (if $k false (statement:may-be $said $front true $large)) true
             (if $large false (statement:may-be $said $front $k true))))
       false))
(= (statement:may-be $said $front $k $large)
   (let* (((Text $m $_members $_marks $_others) (statement:types-text $said $front $k $large))
          ((cons $answer ()) (statement:asked (Admitted (of made $m)) ())))
     (== $answer (Admitted))))

; The new types lie in the universe at the end of the first one. The recursors go into every
; universe, or only into Prop, and with K they compute on every proof.
; Before explicit features, a nested proposition with a small recursor
; may copy a structure such as And. EarlierField checks its fields in
; Prop and EarlierInto keeps the motive in Prop. Its own structure
; markers were fixed by with-structure above. Explicit impredicativity
; still forbids projections even in a copied group.
(= (statement:declaration-link $level ($k $impredicative $large $recursive) $nested)
   (let* ((true (statement:hold (not (and $impredicative $large)) ImpredicativeAndLarge))
          ($explicit (== (get-state &statement:release) Lean438))
          ($unbounded (and $impredicative (or $explicit (not $nested))))
          ($into (if $unbounded "Unbounded" (if $large "Large" "Small")))
          ($mode (if $explicit (app "@tuple" $into)
                     (app "@tuple" "Inferred" (app "@tuple" $into))))
          ($permits (if $k (app "@tuple" "WithK" $mode) $mode))
          ($recurses (if $recursive "Recursive" "NonRecursive"))
          ($parts (cons $level (cons $permits (cons (app "@tuple" $recurses) ())))))
     ("Inductive" $parts)))

(= (statement:member-claims $d $ps $members $k)
   (case $members
     ((() true)
      ((cons ((NewType $c $t $_ps $_u $_all $cs $_flags $_structure ($np $ni $_nn)) $own) $more)
       (let* (($head (statement:member $d $ps $k parameters)) ($nc (size-atom $own))
              ($_said (statement:has-type $ps $head $t))
              ($_root (statement:retain-row $t))
              ($_kept (add-atom &statement:constants (Type $d $k $c $np $ni $nc $t)))
              ($_own (statement:constructor-claims $d $ps $k $head 0 $own))
              ($_numbers (statement:type-of-numbers $c $cs)) ($next (+ $k 1)))
         (statement:member-claims $d $ps $more $next))))))
(= (statement:constructor-claims $d $ps $k $member $i $constructors)
   (case $constructors
     ((() true)
      ((cons (NewConstructor $c $t $_ps $_u $_of ($_np $_place $nf)) $more)
       (let* (($head (statement:constructor-head $member $i))
              ($_said (statement:has-type $ps $head $t))
              ($_root (statement:retain-row $t))
              ($_kept (add-atom &statement:constants (Constructor $d $k $i $c $t $nf)))
              ($next (+ $i 1)))
         (statement:constructor-claims $d $ps $k $member $next $more))))))
(= (statement:type-of-numbers $c $cs)
   (let ($p $x) (statement:parts $c)
     (if (and (== $p 0) (== $x "Nat"))
         (case (collapse (statement:constructors-of-numbers $c $cs))
           (((cons true ()) (add-atom &statement:constants (Numbers $c))) ($_ true)))
         true)))
(= (statement:constructors-of-numbers $c $cs)
   (let ($zero $succ) $cs
     (and (== (statement:parts $zero) ($c "zero")) (== (statement:parts $succ) ($c "succ")))))

; A recursor has a rule for each constructor of its type if it goes into every universe.
(= (statement:recursor-claims $d $ps $large $recursors)
   (case $recursors
     ((() true)
      ((cons ($k (NewRecursor $_c $t $qs $_u $_all $_k $rules ($np $_ni $nm $nc))) $more)
       (let* (($member (statement:member $d $ps $k parameters))
              ($level (if $large (let (cons $own $_ps) $qs (name $own)) (app "@tuple" "lean:zero")))
              ($_matched (statement:headers $qs $t (+ $np (+ $nm $nc)) $rules))
              ($_said (statement:has-type $qs (app "@tuple" "Recursor" $member $level) $t))
              ($_rules (statement:rule-claims $qs $member $level 0 $rules)))
         (statement:recursor-claims $d $ps $large $more))))))
; The type and every equation share the parameters, motives and minors.
; Open them together, even for an auxiliary recursor or a rule in Prop.
(= (statement:headers $ps $t $depth $rules)
   (case $rules
     ((() true)
      ((cons (Computes $_c $_nf $e) $more)
       (let $_checked (statement:header $ps $depth $t $e)
         (statement:headers $ps $t $depth $more))))))
(= (statement:header $ps $depth $t $e)
   (let* (($place (statement:place $depth))
          ($form (app "@tuple" "Says" (of ie $t) (app "@tuple" "Defined" (of ie $e))))
          ($m (statement:chain $form (statement:level-links $ps ())))
          ($_grounded (statement:grounded $m)))
     (statement:say (header $place (of made $m)))))
(= (statement:rule-claims $qs $member $level $i $rules)
   (case $rules
     ((() true)
      ((cons (Computes $_c $_nf $e) $more)
       (let* (($head (statement:constructor-head $member $i))
              ($_said (statement:also $qs (app "@tuple" "Rule" $head $level (of ie $e))))
              ($next (+ $i 1)))
         (statement:rule-claims $qs $member $level $next $more))))))

; ---- The numbers and flags that are compared. FOUND is what the file says of the constant C.
(= (statement:agree $what $c $found $is) (statement:hold (== $found $is) ($what $c $found $is)))
(= (statement:members-agree $members $all $ps $flags $np $nested)
   (case $members
     ((() true)
      ((cons ($type $own) $more)
       (let* (((NewType $c $_t $qs $_u $every $_cs $marks ($projections $eta) ($count $_ni $nn))
               $type)
              (true (statement:agree All $c $every $all)) (true (statement:agree Levels $c $qs $ps))
              (true (statement:agree Flags $c $marks $flags))
              (true (statement:agree Parameters $c $count $np))
              (true (statement:agree Nested $c $nn $nested))
              (true (statement:hold (or $projections (not $eta)) (EtaWithoutProjections $c)))
              (true (statement:constructors-agree $own $ps $np)))
         (statement:members-agree $more $all $ps $flags $np $nested))))))
(= (statement:constructors-agree $constructors $ps $np)
   (case $constructors
     ((() true)
      ((cons (NewConstructor $c $_t $qs $_u $_of ($count $_place $_nf)) $more)
       (let* ((true (statement:agree Levels $c $qs $ps))
              (true (statement:agree Parameters $c $count $np)))
         (statement:constructors-agree $more $ps $np))))))

; What the recursors have of each type, the new ones first: the number of its indices, and its
; constructors with their numbers of fields. A recursor has a motive for each type and a minor
; premise for each constructor.
(= (statement:motives $members)
   (case $members
     ((() ())
      ((cons ((NewType $_c $_t $_ps $_u $_all $_cs $_flags $_structure ($_np $ni $_nn)) $own) $more)
       (let* (($cs (statement:constructor-fields $own)) ($others (statement:motives $more)))
         (cons (Motive $ni $cs) $others))))))
(= (statement:constructor-fields $constructors)
   (case $constructors
     ((() ())
      ((cons (NewConstructor $c $_t $_ps $_u $_of ($_np $_place $nf)) $more)
       (let $others (statement:constructor-fields $more) (cons ($c $nf) $others))))))
(= (statement:minors $motives $n)
   (case $motives
     ((() $n)
      ((cons (Motive $_ni $cs) $more)
       (let $next (+ $n (size-atom $cs)) (statement:minors $more $next))))))
; A recursor into Prop has no rules, because all proofs are equal. In the older format it has them all.
(= (statement:recursors-agree $recursors $all $ps $k $large $older $np $motives)
   (case $recursors
     ((() true)
      ((cons ($place (NewRecursor $c $t $qs $_u $every $kc $rules ($count $ni $nm $nc))) $more)
       (let* ((true (statement:hold (< $place (size-atom $motives)) (NoRecursor $c)))
              ((Motive $indices $cs) (index-atom $motives $place))
              ($minors (statement:minors $motives 0)) ($computes (statement:rule-fields $rules))
              (true (statement:agree All $c $every $all)) (true (statement:agree K $c $kc $k))
              (true (statement:agree Parameters $c $count $np))
              (true (statement:agree Indices $c $ni $indices))
              (true (statement:agree Motives $c $nm (size-atom $motives)))
              (true (statement:agree Minors $c $nc $minors))
              ($none (and (not $large) (or (not $older) (== $computes ()))))
              (true (statement:agree Rules $c $computes (if $none () $cs)))
              (true (statement:minor-heads $motives $place $rules (+ $np (+ $nm $nc))))
              (true (statement:generated-slots Product $t $np (+ $nm $nc)))
              (true (statement:generated-rules $rules $np (+ $nm $nc)))
              (true (statement:recursor-levels $c $qs $ps $large)))
         (statement:recursors-agree $more $all $ps $k $large $older $np $motives))))))
; The export consumes the outer type annotations of each binder it
; generates. Inspect the domains of the motives and methods as well.
; A field can itself be a function with an annotated domain. Its
; internal binders still belong to the author.
(= (statement:generated-rules $rules $np $inner)
   (case $rules
     ((() true)
      ((cons (Computes $_c $_nf $rhs) $more)
       (let true (statement:generated-slots Lambda $rhs $np $inner)
         (statement:generated-rules $more $np $inner))))))
(= (statement:generated-slots $binder $t $before $inner)
   (case (statement:term-at $t)
     (((Marked $e) (statement:generated-slots $binder $e $before $inner))
      (($tag $_x $_kind $a $b)
       (if (== $tag $binder)
           (let* ((true (statement:generated-domain $a 0))
                  ($inspect (and (== $before 0) (> $inner 0)))
                  (true (if $inspect (statement:generated-slots Product $a 0 0) true)))
             (statement:generated-slots $binder $b (max 0 (- $before 1))
               (if $inspect (- $inner 1) $inner)))
           true))
      ($_ true))))
(= (statement:generated-domain $t $arity)
   (case (statement:term-at $t)
     (((Marked $e) (statement:generated-domain $e $arity))
      ((App $f $_argument) (if (< $arity 2) (statement:generated-domain $f (+ 1 $arity)) true))
      ((Constant $n $_us)
       (case (statement:parts (statement:first-name $n))
         (((0 $word)
           (statement:hold (not (or (and (== $arity 2) (is-member $word ("optParam" "autoParam")))
                                    (and (== $arity 1) (is-member $word ("outParam" "semiOutParam")))))
             (RecursorAnnotation $n)))
          ($_ true))))
      ($_ true))))
; All minors of a mutual or nested block are bound together. Each
; constructor record selects its own minor, offset by its field binders.
; The domains and arguments still have to pass the generated checker.
(= (statement:minor-heads $motives $place $rules $depth)
   (if (== $place 0)
       (statement:selected-minors $rules $depth (statement:minors $motives 0))
       (let (cons $_first $rest) $motives
         (statement:minor-heads $rest (- $place 1) $rules $depth))))
(= (statement:selected-minors $rules $depth $left)
   (case $rules
     ((() true)
      ((cons (Computes $c $nf $rhs) $more)
       (let* (($next (- $left 1)) ($actual (statement:selected $rhs (+ $depth $nf)))
              (true (statement:agree Minor $c $actual (+ $nf $next))))
         (statement:selected-minors $more $depth $next))))))
(= (statement:selected $t $depth)
   (if (== $depth 0)
       (case (statement:term-at $t)
         (((Bound $i) $i) ((App $f $_argument) (statement:selected $f 0)) ($_ none)))
       (case (statement:term-at $t)
         (((Lambda $_x $_kind $_domain $body) (statement:selected $body (- $depth 1))) ($_ none)))))
(= (statement:rule-fields $rules)
   (case $rules
     ((() ())
      ((cons (Computes $c $nf $_e) $more)
       (let $others (statement:rule-fields $more) (cons ($c $nf) $others))))))
; The level of its own is the first one of u, u_1, u_2 that the declaration does not have.
(= (statement:recursor-levels $c $qs $ps $large)
   (if $large
       (case $qs
         (((cons $own $others)
           (let* ((true (statement:agree Levels $c $others $ps)) ($u (statement:free-level $ps 0)))
             (statement:agree Level $c (statement:parts $own) (0 $u))))
          ($_ (statement:stop (Levels $c $qs)))))
       (statement:agree Levels $c $qs $ps)))
(= (statement:free-level $ps $i)
   (let $u (if (== $i 0) "u" (statement:level-part $i))
     (case (collapse (match &statement:names (Name $n 0 $u) $n))
       (((cons $n ())
         (if (statement:among $n $ps) (let $next (+ $i 1) (statement:free-level $ps $next)) $u))
        ($_ $u)))))
(= (statement:level-part $i) (let $digits (str:number->string $i) (str:concat "u_" $digits)))
(= (statement:take-recursors $d $i $n)
   (if (< $n $i) true
       (let* (($_taken (statement:take-parts $d (statement:recursor-part $i))) ($next (+ $i 1)))
         (statement:take-recursors $d $next $n))))

; ---- The text of a declaration of types. Its parameters and its types are variables of the
; text, and so is each type that the new ones are nested in: a type of an earlier declaration
; one of whose parameters mentions a new type. The variable number I is the parameter I, then
; come the new types, and then the nested ones in the order in which they are found.
;
; Nested types are looked for in the types of the constructors as they stand: from the outside
; inwards, in a function before its argument, and in the type of a variable before what stands
; under it. With one of them all types of its declaration are nested, in their order. The
; types of their constructors are looked through in the same way after those that were there
; before. One that is written in the same way, with the same names and kinds of
; bound variables, is the same one.
;
; In &statement:text is what is known of the declaration that is read:
;   (Instance N SCOPE AT MODE R)   the term N stands in the text as R
;   (LevelInstance L SCOPE R)      and so does the level L
;   (Group G I LS MS V)            the types of the declaration I at these levels and parameters
;                                  are the variables from V on
;   (Argument G J AT)              its parameter number J is the term at this place
;   (Universe G P M)               its level parameter P is the level M
(= (statement:start-text $d $ps $np $n)
   (let* ((($names $_levels $_terms) (get-state &statement:entered))
          (true (statement:hold (<= $names (statement:variable 0)) TooManyNames))
          ($_a (remove-atom &statement:text (Instance $_a1 $_a2 $_a3 $_a4 $_a5)))
          ($_b (remove-atom &statement:text (LevelInstance $_b1 $_b2 $_b3)))
          ($_c (remove-atom &statement:text (Group $_c1 $_c2 $_c3 $_c4 $_c5)))
          ($_d (remove-atom &statement:text (Argument $_d1 $_d2 $_d3)))
          ($_e (remove-atom &statement:text (Universe $_e1 $_e2 $_e3)))
          ($reserved (collapse (match &statement:names (Name $r 0 "_nested") $r)))
          ($_declaration (change-state! &statement:declaration ($d $ps $np $reserved)))
          ($_groups (change-state! &statement:groups 0)))
     (change-state! &statement:variables (+ $np $n))))
; The names of level parameters are names of the file. Those of variables come after all of them.
(= (statement:variable $i) (+ 2147483648 $i))

; What stands in front, the last one first: the parameters, whose types are those of the first
; type, and the new types behind their parameters. LEVEL is the universe of the first type.
(= (statement:parameters $t $i $np $links)
   (if (== $i $np) $links
       (let* ((($a $b) (statement:product $t)) ($m (statement:plain $a (Front $i)))
              ($v (statement:variable $i)) ($next (+ $i 1)))
         (statement:parameters $b $next $np (cons ("Parameter" ((of made $m)) $v) $links)))))
(= (statement:formers $members $k $np $links $level)
   (case $members
     ((() ($links $level))
      ((cons ((NewType $c $t $_ps $_u $_all $_cs $_flags $_structure ($_np $ni $_nn)) $_own) $more)
       (let* (((Arity $type $shown $l) (statement:former-arity $c $t $k $np $links))
              (true (statement:agree Indices $c $ni $shown)) ($first (if (== $k 0) $l $level))
              ($v (statement:variable (+ $np $k))) ($next (+ $k 1)))
         (statement:formers $more $next $np (cons ("Former" (cons $type ()) $v) $links) $first))))))
; The type T of the type number K at the parameters. The first type has to show them, as in Lean. A
; later one may hide them, for instance behind a definition. Then the text has what the type of a
; variable of the type T is when it is applied to them.
(= (statement:former-arity $c $t $k $np $links)
   (if (or (== $k 0) (statement:shows $t $np))
       (let* (($b (statement:behind-parameters $t 0 $np)) ($m (statement:plain $b (Front $np))))
         (statement:shown-arity $c $b $m $links))
       (let* (($i (+ $np $k)) ($f (statement:entry (Variable $i))) ($m (statement:at-front $f 0 $np))
              ($whole (statement:plain $t (Front 0)))
              ($link ("Former" ((of made $whole)) (statement:variable $i))))
         (statement:computed-arity $c (Applied (of made $m)) (cons $link $links)))))
(= (statement:shows $t $np)
   (if (== $np 0) true
       (case (statement:term-at $t)
         (((Product $_x $_kind $_a $b) (let $left (- $np 1) (statement:shows $b $left))) ($_ false)))))
; The entry F at the variables from I on that stand before the variable NP.
(= (statement:at-front $f $i $np)
   (if (== $i $np) $f
       (let* (($a (statement:entry (Variable $i))) ($m (statement:entry (App $f $a))) ($next (+ $i 1)))
         (statement:at-front $m $next $np))))
; In the earlier format every member reports the same second bit.
; Keep it distinct from the recursion bit. A recursive field can be
; direct or can itself be a function. Neither bit grants a permission.
(= (statement:reflection $members $reflects)
   (case $members
     ((() true)
      ((cons ((NewType $c $_t $_ps $_u $_all $_cs ($_k (Unsaid $flag) $_large $_rec) Unsaid $_counts) $_own)
             $more)
       (let true (statement:agree Flags $c $flag $reflects) (statement:reflection $more $reflects)))
      ((cons ((NewType $_c $_t $_ps $_u $_all $_cs $_flags ($_proj $_eta) $_counts) $_own) $more)
       (statement:reflection $more $reflects)))))

; The type of a constructor stands behind the parameters. A declaration recurses if a field
; mentions one of its types.
(= (statement:constructors $members $np $links $recursive)
   (case $members
     ((() ($links $recursive))
      ((cons ((NewType $c $_t $_ps $_u $_all $_cs $_flags $structure $_counts) $own) $more)
       (let* (($begun (statement:structure-links $structure $links))
              (($body $r) (statement:own-constructors $own $c 0 $np $begun $recursive)))
         (statement:constructors $more $np (cons ("Complete" ()) $body) $r))))))
(= (statement:structure-links $structure $links)
   (case $structure
     (((true true) (cons ("Structure" ((app "@tuple" "WithEta"))) $links))
      ((true false) (cons ("Structure" ((app "@tuple" "WithoutEta"))) $links))
      ($_ $links))))
(= (statement:own-constructors $constructors $of $i $np $links $recursive)
   (case $constructors
     ((() ($links $recursive))
      ((cons (NewConstructor $c $t $_ps $_u $in ($_np $place $nf)) $more)
       (let* (($b (statement:behind-parameters $t 0 $np)) ($scope (Front $np))
              ((Shown $type $shown $new) (statement:shown-constructor $c $b $scope))
              (true (statement:agree Fields $c $nf $shown))
              (true (statement:agree Place $c $place $i)) (true (statement:agree Type $c $in $of))
              ($link ("Constructor" (cons $type ()))) ($next (+ $i 1))
              ($r (statement:join-occurrences $recursive $new)))
         (statement:own-constructors $more $of $next $np (cons $link $links) $r))))))

(= (statement:join-occurrences (Occurs $a $b) (Occurs $c $d))
   (Occurs (or $a $c) (or $b $d)))

; Include the fields of the auxiliary types after substituting their parameters.
; A direct occurrence under a container can contribute a function field there.
; The nested types, group after group. Their constructors may bring new groups. The answer is
; what stands behind and in front of the constructors so far, and the motives, the last one
; first.
(= (statement:nested-types $g $body $front $motives)
   (if (== $g (get-state &statement:groups)) ($body $front $motives)
       (let* ((($i $ls $ms $v) (match &statement:text (Group $g $i $ls $ms $v) ($i $ls $ms $v)))
              ($n (match &statement:constants (Types $i $_ps $n) $n))
              (($links $seen) $body)
              ($begun (if (== $g 0) ((cons ("Repeats" ()) $links) $seen) $body))
              (($b $f $all) (statement:group-types $g $i $ls $ms $v 0 $n $begun $front $motives))
              ($next (+ $g 1)))
         (statement:nested-types $next $b $f $all))))
(= (statement:group-types $g $i $ls $ms $v $k $n $body $front $motives)
   (if (== $k $n) ($body $front $motives)
       (let* ((($c $np $ni $nc $t)
               (match &statement:constants (Type $i $k $c $np $ni $nc $t) ($c $np $ni $nc $t)))
              ($type (statement:at-parameters $c $ls $ms)) ($b (statement:behind $t $np))
              ((Made $own 0 $_new $_outer) (statement:instance $b 0 (Nested $g $np) false))
              ((Arity $of $_n $_l) (statement:shown-arity $c $b $own $front))
              ($link ("Nested" ((of made $type) $of) (statement:variable (+ $v $k))))
              (($after $cs) (statement:repeated $g $i $k $c $ls $ms $np 0 $nc $body ()))
              ($next (+ $k 1)))
         (statement:group-types $g $i $ls $ms $v $next $n $after (cons $link $front)
           (cons (Motive $ni $cs) $motives)))))
(= (statement:repeated $g $i $k $owner $ls $ms $np $j $nc ($body $seen) $cs)
   (if (== $j $nc) (((cons ("Complete" ()) $body) $seen) (reverse $cs))
       (let* ((($c $t $nf)
               (match &statement:constants (Constructor $i $k $j $c $t $nf) ($c $t $nf)))
              (true (statement:hold (statement:below-name $c $owner) (NestedConstructor $c)))
              ($constructor (statement:at-parameters $c $ls $ms)) ($b (statement:behind $t $np))
              ((Shown $type $_n $new) (statement:shown-constructor $c $b (Nested $g $np)))
              ($occurs (statement:join-occurrences $seen $new))
              ($link ("Repeated" ((of made $constructor) $type))) ($next (+ $j 1)))
         (statement:repeated $g $i $k $owner $ls $ms $np $next $nc ((cons $link $body) $occurs)
           (cons ($c $nf) $cs)))))
(= (statement:at-parameters $c $ls $ms)
   (let $m (statement:entry (Constant $c $ls)) (statement:called-with $m $ms)))
(= (statement:called-with $m $ms)
   (case $ms
     ((() $m)
      ((cons $a $more) (let $f (statement:entry (App $m $a)) (statement:called-with $f $more))))))

; The type of the first variable and what stands under it.
(= (statement:product $t)
   (case (statement:term-at $t)
     (((Product $_x $_kind $a $b) ($a $b)) ($_ (statement:stop (TooFewParameters $t))))))
(= (statement:behind $t $np)
   (if (== $np 0) $t
       (let* ((($_a $b) (statement:product $t)) ($left (- $np 1))) (statement:behind $b $left))))
; ... where the parameters do not mention a new type.
(= (statement:behind-parameters $t $i $np)
   (if (== $i $np) $t
       (let* ((($a $b) (statement:product $t)) ($_plain (statement:plain $a (Front $i)))
              ($next (+ $i 1)))
         (statement:behind-parameters $b $next $np))))

; ---- The forms that a text has to show. A type has indices, as many as it has variables, and ends
; in a universe. A field of a constructor that mentions a new type is a function into one, or else
; it is wrong. What stands in the file mostly shows this. If not, then it is computed.

; (Arity A N L): the text A for the type T of C, which stands there as the entry M; it has N
; variables and ends in the universe L. LINKS are what stands in front.
(= (statement:shown-arity $c $t $m $links)
   (case (statement:arity $t 0)
     (((Arity $n $l) (Arity (of made $m) $n (of il $l)))
      (Hidden (statement:computed-arity $c (Telescope (of made $m)) $links)))))
(= (statement:computed-arity $c $question $links)
   (case (statement:asked $question $links)
     (((cons (Arity $type $n $l) ()) (Arity $type $n $l))
      ($_ (statement:stop (HiddenUniverse $c))))))
(= (statement:arity $t $n)
   (case (statement:term-at $t)
     (((Product $_x $_kind $_a $b) (let $next (+ $n 1) (statement:arity $b $next)))
      ((Sort $l) (Arity $n $l))
      ($_ Hidden))))
(= (statement:asked $question $links)
   (let* ((($_d $ps $_np $_reserved) (get-state &statement:declaration))
          ($variables (statement:variables $links ())))
     (collapse (statement:computes $question $ps $variables))))
; The variables for which these links stand, the first one first, each with its type.
(= (statement:variables $links $variables)
   (case $links
     ((() $variables)
      ((cons ($_head (cons $type ()) $v) $more)
       (statement:variables $more (cons (Variable $v $type) $variables)))
      ((cons ($_head (cons $_nested (cons $type ())) $v) $more)
       (statement:variables $more (cons (Variable $v $type) $variables))))))

; Whether one has to compute the type M, an entry of made, to see into what it goes: at its end is
; a function or a constant that is no type.
(= (statement:hidden $m)
   (case (statement:made-at $m)
     (((Product $_x $_kind $_a $b) (statement:hidden $b))
      ((App $f $_a) (statement:hidden $f))
      ((Constant $c $_us) (case (statement:standing $c) (((Type $_d $_k) false) ($_ true))))
      ((Variable $_i) false)
      ((Bound $_i) false)
      ($_ true))))
; (Shown A N NEW): the type A of the constructor C in the text, where the file has T; it has N
; fields. NEW records occurrences in all domains and in product domains. If hidden, A
; is (Hidden C M): it has to be computed from the entry M, when all that stands in front is known.
(= (statement:shown-constructor $c $t $scope)
   (let* (((Made $m 0 $_new $_outer) (statement:instance $t 0 $scope true))
          ((Fields $n $new $hides) (statement:shown-fields $t 0 $scope (Occurs false false) false))
          ($type (if $hides (Hidden $c $m) (of made $m))))
     (Shown $type $n $new)))
(= (statement:shown-fields $t $n $scope $new $hides)
   (case (statement:term-at $t)
     (((Product $_x $_kind $a $b)
       (let* (((Made $m $_open $one $_outer) (statement:instance $a $n $scope true))
              ($next (+ $n 1)) ((Occurs $used $arrow) $new)
              ($product (if $one
                          (case (statement:made-at $m) (((Product $_z $_p $_d $_r) true) ($_ false)))
                          false))
              ($some (Occurs (or $used $one) (or $arrow $product)))
              ($h (if $one (or $hides (statement:hidden $m)) $hides)))
         (statement:shown-fields $b $next $scope $some $h)))
      ($_ (Fields $n $new $hides)))))
(= (statement:in-sight $constructors $front)
   (case $constructors
     ((() ())
      ((cons $link $more)
       (let* (($shown (statement:link-in-sight $link $front))
              ($others (statement:in-sight $more $front)))
         (cons $shown $others))))))
(= (statement:link-in-sight $link $front)
   (case $link
     ((("Constructor" (cons (Hidden $c $m) ()))
       (let $type (statement:computed-fields $c $m $front) ("Constructor" (cons $type ()))))
      (("Repeated" (cons $constructor (cons (Hidden $c $m) ())))
       (let $type (statement:computed-fields $c $m $front)
         ("Repeated" (cons $constructor (cons $type ())))))
      ($_ $link))))
(= (statement:computed-fields $c $m $front)
   (case (statement:asked (Fields (of made $m)) $front)
     (((cons (Type $type) ()) $type)
      ($_ (statement:stop (HiddenField $c))))))

; ---- A term of the file as it stands in the text. The term N is under D binders of its own,
; and SCOPE says what the other variables are:
;   (Front I)       the first I parameters of the declaration, the last one is the nearest
;   (Nested G I)    the I parameters of the types of the group G
; With DEEP the nested types are variables; without, they are written with the new types, as
; the parameters of a nested type are.
;
; The answer is (Made M OPEN NEW OUTER): the entry M of the table made; OPEN of the D binders are
; needed for its variables; NEW says whether it mentions a new type, and OUTER whether it depends
; on a variable of SCOPE. One that does not is the same under any number of binders, and
; one that mentions no new type is the same with and without DEEP.
(= (statement:instance $n $d $scope $deep)
   (let* (($known
           (collapse (match &statement:text (Instance $n $scope $at $mode $r) ($at $mode $r))))
          ($found (statement:applicable $known $d $deep)))
     (case $found
       ((None
         (let* (($r (statement:rewritten (statement:term-at $n) $n $d $scope $deep))
                ((Made $_m $_open $new $outer) $r)
                ($at (if $outer $d Any)) ($mode (if $new $deep Any))
                ($_kept (add-atom &statement:text (Instance $n $scope $at $mode $r))))
           $r))
        ($_ $found)))))
(= (statement:applicable $known $d $deep)
   (case $known
     ((() None)
      ((cons ($at $mode $r) $more)
       (if (statement:applies $at $mode $r $d $deep) $r (statement:applicable $more $d $deep))))))
(= (statement:applies $at $mode $r $d $deep)
   (let (Made $_m $open $_new $_outer) $r
     (and (or (== $mode Any) (== $mode $deep)) (if (== $at Any) (<= $open $d) (== $at $d)))))
; One that mentions no new type.
(= (statement:plain $n $scope)
   (let (Made $m $_open $new $_outer) (statement:instance $n 0 $scope false)
     (let true (statement:hold (not $new) (MentionsNewType $n)) $m)))

(= (statement:rewritten $e $n $d $scope $deep)
   (case $e
     (((Lambda $x $kind $t $b) (statement:under Lambda $x $kind $t $b $d $scope $deep))
      ((Product $x $kind $t $b) (statement:under Product $x $kind $t $b $d $scope $deep))
      ((Let $x $nondep $t $v $b)
       (let* (((Made $t1 $o1 $n1 $u1) (statement:instance $t $d $scope $deep))
              ((Made $v1 $o2 $n2 $u2) (statement:instance $v $d $scope $deep)) ($d1 (+ $d 1))
              ((Made $b1 $o3 $n3 $u3) (statement:instance $b $d1 $scope $deep))
              ($y (statement:first-name $x)) ($m (statement:entry (Let $y $nondep $t1 $v1 $b1)))
              ($open (max (max $o1 $o2) (- $o3 1))))
         (Made $m $open (or $n1 (or $n2 $n3)) (or $u1 (or $u2 $u3)))))
      ((Field $s $i $x)
       (let* (((Made $x1 $open $new $outer) (statement:instance $x $d $scope $deep))
              ($c (statement:first-name $s)) ($_earlier (statement:earlier $c))
              ($m (statement:entry (Field $c $i $x1))))
         (Made $m $open $new $outer)))
      ((Sort $l)
       (let* (($l1 (statement:level-in $l $scope)) ($m (statement:entry (Sort $l1))))
         (Made $m 0 false false)))
      ((Number $_) (statement:literal $e $n))
      ((Text $_) (statement:literal $e $n))
      ((Bytes $_) (statement:literal $e $n))
      ($_ (let* ((($head $args $through) (statement:spine $n $d $scope () false))
                 ((Made $m $open $new $outer) (statement:application $head $args $deep)))
            (Made $m $open $new (or $through $outer)))))))
(= (statement:under $form $x $kind $t $b $d $scope $deep)
   (let* (((Made $t1 $o1 $n1 $u1) (statement:instance $t $d $scope $deep)) ($d1 (+ $d 1))
          ((Made $b1 $o2 $n2 $u2) (statement:instance $b $d1 $scope $deep))
          ($y (statement:first-name $x)) ($m (statement:entry ($form $y $kind $t1 $b1)))
          ($open (max $o1 (- $o2 1))))
     (Made $m $open (or $n1 $n2) (or $u1 $u2))))

; The entry of made for this form with parts in made. What is written in the same way is the
; same entry, so the names and kinds of bound variables count.
(= (statement:entry $e)
   (case (collapse (match &statement:made (Form $e $m) $m))
     (((cons $m ()) $m)
      (() (let $form (statement:form $e made made) (statement:new-entry $e $form))))))
(= (statement:made-at $m) (match &statement:made (Form $e $m) $e))
(= (statement:new-entry $e $form)
   (let* (($m (statement:made ($form))) ($_kept (add-atom &statement:made (Form $e $m)))) $m))
(= (statement:literal $e $n)
   (let $m (case (collapse (match &statement:made (Form $e $m) $m))
             (((cons $m ()) $m) (() (statement:new-entry $e (of ie $n)))))
     (Made $m 0 false false)))

; The head of a call and the places of its arguments, the first one first. A place (At N D SCOPE)
; is the term N there. The head is (Local I), (Parameter I), (Constant C US SCOPE), or
; the place of another term. THROUGH is true if a variable of the scope led to it.
(= (statement:spine $n $d $scope $args $through)
   (case (statement:term-at $n)
     (((App $f $a) (statement:spine $f $d $scope (cons (At $a $d $scope) $args) $through))
      ((Constant $c $us) ((Constant $c $us $scope) $args $through))
      ((Bound $i)
       (if (< $i $d) ((Local $i) $args $through)
           (let $j (- $i $d) (statement:outer-spine $j $scope $args))))
      ($_ ((At $n $d $scope) $args $through)))))
(= (statement:outer-spine $j $scope $args)
   (case $scope
     (((Front $m)
       (let $i (- $m (+ $j 1))
         (if (< $i 0) (statement:stop LooseVariable) ((Parameter $i) $args true))))
      ((Nested $g $m)
       (let $i (- $m (+ $j 1))
         (if (< $i 0) (statement:stop LooseVariable)
             (let (At $n $d $s) (match &statement:text (Argument $g $i $at) $at)
               (statement:spine $n $d $s $args true))))))))

(= (statement:application $head $args $deep)
   (case $head
     (((Constant $c $us $scope) (statement:constant-call $c $us $scope $args $deep))
      ((Parameter $i)
       (let $m (statement:entry (Variable $i))
         (statement:applied (Made $m 0 false false) $args $deep)))
      ((Local $i)
       (let* (($m (statement:entry (Bound $i))) ($open (+ $i 1)))
         (statement:applied (Made $m $open false false) $args $deep)))
      ((At $n $d $scope)
       (let $f (statement:instance $n $d $scope $deep) (statement:applied $f $args $deep))))))
(= (statement:applied $f $args $deep)
   (case $args
     ((() $f)
      ((cons (At $n $d $scope) $more)
       (let* (((Made $m $o1 $n1 $u1) $f)
              ((Made $a $o2 $n2 $u2) (statement:instance $n $d $scope $deep))
              ($b (statement:entry (App $m $a)))
              ($g (Made $b (max $o1 $o2) (or $n1 $n2) (or $u1 $u2))))
         (statement:applied $g $more $deep))))))

(= (statement:constant-call $n $us $scope $args $deep)
   (let* (($c (statement:first-name $n)) (($d $ps $np $reserved) (get-state &statement:declaration))
          ($what (statement:standing $c)))
     (case $what
       (((Type $d $k) (statement:new-type-call $c $k $us $ps $np $scope $args $deep))
        ((Type $i $k)
         (let $_earlier (statement:earlier $c)
           (statement:earlier-type-call $c $i $k $us $scope $args $deep)))
        ($_ (let $_earlier (statement:earlier $c)
              (statement:earlier-call $c $us $scope $args $deep)))))))
; The types of a declaration mention nothing else of it, and nothing whose name begins with _nested.
(= (statement:earlier $c)
   (let* (($what (statement:standing $c))
          (($d $_ps $_np $_reserved) (get-state &statement:declaration))
          (true (statement:hold (not (== $d (statement:declaration-of $what))) (NotYet $c)))
          (true (if (get-state &statement:some-wait)
                    (statement:hold (statement:is-published $c) (Undeclared $c)) true)))
     (statement:not-reserved $c)))
(= (statement:not-reserved $c)
   (let ($_d $_ps $_np $reserved) (get-state &statement:declaration)
     (case $reserved
       ((() true)
        ((cons $r $_none) (statement:hold (not (statement:below-name $c $r)) (Reserved $c)))))))
(= (statement:declaration-of $what)
   (case $what
     (((Type $d $_k) $d) ((Constructor $d $_k $_i) $d) ((Recursor $d $_k) $d)
      ((RecursorInto $d $_k) $d) ($_ None))))
(= (statement:below-name $c $r)
   (if (== $c $r) true
       (if (== $c 0) false
           (let ($p $_x) (statement:parts $c) (statement:below-name $p $r)))))
(= (statement:earlier-call $c $us $scope $args $deep)
   (let* (($ls (statement:levels-in $us $scope)) ($m (statement:entry (Constant $c $ls))))
     (statement:applied (Made $m 0 false false) $args $deep)))

; A new type stands everywhere at the level parameters and the parameters of the declaration.
(= (statement:new-type-call $c $k $us $ps $np $scope $args $deep)
   (let* ((true (statement:not-reserved $c))
          (true (statement:hold (statement:are-parameters $us $ps $scope) (OtherLevels $c)))
          (($given $rest) (statement:split $args $np $c))
          (true (statement:hold (statement:in-front $given 0) (OtherParameters $c)))
          ($i (+ $np $k)) ($m (statement:entry (Variable $i))) ($outer (< 0 $np)))
     (statement:applied (Made $m 0 true $outer) $rest $deep)))
(= (statement:are-parameters $us $ps $scope)
   (case ($us $ps $scope)
     (((() () (Front $_m)) true)
      (((cons $u $more) (cons $p $others) (Front $_m))
       (case (statement:level-at $u)
         (((Param $n)
           (let $q (statement:first-name $n)
             (if (== $p $q) (statement:are-parameters $more $others $scope) false)))
          ($_ false))))
      ($_ false))))
(= (statement:in-front $args $i)
   (case $args
     ((() true)
      ((cons (At $n $d $scope) $more)
       (let $spine (statement:spine $n $d $scope () false)
         (case $spine
           ((((Parameter $i) () $_through) (let $next (+ $i 1) (statement:in-front $more $next)))
            ($_ false))))))))
(= (statement:split $args $n $c)
   (if (== $n 0) (() $args)
       (case $args
         ((() (statement:stop (OtherParameters $c)))
          ((cons $a $more)
           (let* (($left (- $n 1)) (($first $rest) (statement:split $more $left $c)))
             ((cons $a $first) $rest)))))))

; A type of an earlier declaration is nested if one of its parameters mentions a new type. Its
; parameters may then not depend on a variable that is bound in the constructor. In
; its indices nothing is looked for.
(= (statement:earlier-type-call $c $i $k $us $scope $args $deep)
   (case (collapse (match &statement:constants (Type $i $k $c $np $_ni $_nc $_t) $np))
     (((cons $np ())
       (if (and $deep (<= $np (size-atom $args)))
           (let* ((($given $rest) (statement:split $args $np $c))
                  ($plain (statement:instances $given)))
             (if (statement:some-new $plain)
                 (statement:nested-call $c $i $k $us $scope $given $plain $rest)
                 (statement:earlier-call $c $us $scope $args $deep)))
           (statement:earlier-call $c $us $scope $args $deep)))
      ($_ (statement:earlier-call $c $us $scope $args $deep)))))
(= (statement:nested-call $c $i $k $us $scope $given $plain $rest)
   (let* ((true (statement:hold (statement:all-closed $plain) (NestedAtLocal $c)))
          ($ls (statement:levels-in $us $scope)) ($ms (statement:numbers-of $plain))
          ($v (statement:group-at $i $ls $ms $given)) ($j (+ $v $k))
          ($m (statement:entry (Variable $j))) ($outer (statement:some-outer $plain)))
     (statement:applied (Made $m 0 true $outer) $rest false)))
(= (statement:instances $args)
   (case $args
     ((() ())
      ((cons (At $n $d $scope) $more)
       (let* (($r (statement:instance $n $d $scope false)) ($rs (statement:instances $more)))
         (cons $r $rs))))))
(= (statement:some-new $rs)
   (case $rs
     ((() false)
      ((cons (Made $_m $_open $new $_outer) $more) (if $new true (statement:some-new $more))))))
(= (statement:some-outer $rs)
   (case $rs
     ((() false)
      ((cons (Made $_m $_open $_new $outer) $more) (if $outer true (statement:some-outer $more))))))
(= (statement:all-closed $rs)
   (case $rs
     ((() true)
      ((cons (Made $_m $open $_new $_outer) $more)
       (if (== $open 0) (statement:all-closed $more) false)))))
(= (statement:numbers-of $rs)
   (case $rs
     ((() ())
      ((cons (Made $m $_open $_new $_outer) $more)
       (let $ms (statement:numbers-of $more) (cons $m $ms))))))

; The first variable for the types of the declaration I at these levels and parameters.
(= (statement:group-at $i $ls $ms $given)
   (case (collapse (match &statement:text (Group $_g $i $ls $ms $v) $v))
     (((cons $v ()) $v)
      (() (let* (($g (get-state &statement:groups)) ($v (get-state &statement:variables))
                 (($ps $n) (match &statement:constants (Types $i $ps $n) ($ps $n)))
                 ($_group (add-atom &statement:text (Group $g $i $ls $ms $v)))
                 ($_arguments (statement:keep-arguments $g 0 $given))
                 ($_levels (statement:keep-levels $g $ps $ls)) ($next (+ $g 1)) ($after (+ $v $n))
                 ($_groups (change-state! &statement:groups $next))
                 ($_variables (change-state! &statement:variables $after)))
            $v)))))
(= (statement:keep-arguments $g $j $given)
   (case $given
     ((() true)
      ((cons $at $more)
       (let* (($_kept (add-atom &statement:text (Argument $g $j $at))) ($next (+ $j 1)))
         (statement:keep-arguments $g $next $more))))))
(= (statement:keep-levels $g $ps $ls)
   (case ($ps $ls)
     (((() ()) true)
      (((cons $p $more) (cons $l $others))
       (let $_kept (add-atom &statement:text (Universe $g $p $l))
         (statement:keep-levels $g $more $others)))
      ($_ (statement:stop (OtherLevels $ls))))))

; ---- Levels in the text. In the constructors of nested types there are levels for the level
; parameters, and what this gives is simplified as Lean's kernel does it: nested types are the
; same only if their levels are written in the same way. The answer is (LevelMade M PUT): the
; entry of made, and whether something was put there for a parameter.
(= (statement:levels-in $us $scope)
   (case $us
     ((() ())
      ((cons $u $more)
       (let* (($l (statement:level-in $u $scope)) ($ls (statement:levels-in $more $scope)))
         (cons $l $ls))))))
(= (statement:level-in $l $scope)
   (let* (($s (case $scope (((Front $_m) Front) ($_ $scope))))
          ((LevelMade $m $_put) (statement:level-instance $l $s)))
     $m))
(= (statement:level-instance $l $scope)
   (case (collapse (match &statement:text (LevelInstance $l $scope $r) $r))
     (((cons $r ()) $r)
      (() (let* (($r (statement:level-written (statement:level-at $l) $scope))
                 ($_kept (add-atom &statement:text (LevelInstance $l $scope $r))))
            $r)))))
(= (statement:level-written $e $scope)
   (case $e
     ((Zero (let $m (statement:level-entry Zero) (LevelMade $m false)))
      ((Succ $a)
       (let* (((LevelMade $a1 $put) (statement:level-instance $a $scope))
              ($m (statement:level-entry (Succ $a1))))
         (LevelMade $m $put)))
      ((Max $a $b)
       (let* (((LevelMade $a1 $p1) (statement:level-instance $a $scope))
              ((LevelMade $b1 $p2) (statement:level-instance $b $scope)) ($put (or $p1 $p2))
              ($m (if $put (statement:maximum $a1 $b1) (statement:level-entry (Max $a1 $b1)))))
         (LevelMade $m $put)))
      ((IMax $a $b)
       (let* (((LevelMade $a1 $p1) (statement:level-instance $a $scope))
              ((LevelMade $b1 $p2) (statement:level-instance $b $scope)) ($put (or $p1 $p2))
              ($m (if $put (statement:impredicative-maximum $a1 $b1)
                      (statement:level-entry (IMax $a1 $b1)))))
         (LevelMade $m $put)))
      ((Param $n)
       (let $p (statement:first-name $n)
         (case $scope
           (((Nested $g $_np)
             (case (collapse (match &statement:text (Universe $g $p $m) $m))
               (((cons $m ()) (LevelMade $m true)) ($_ (statement:stop (UnknownLevel $p))))))
            ($_ (let $m (statement:level-entry (Param $p)) (LevelMade $m false))))))))))
(= (statement:level-entry $e)
   (case (collapse (match &statement:made (Form $e $m) $m))
     (((cons $m ()) $m)
      (() (let $form (statement:level-form $e made) (statement:new-entry $e $form))))))

; A level is a base and the number of successors that stand around it.
(= (statement:offset $m $k)
   (case (statement:made-at $m)
     (((Succ $a) (let $next (+ $k 1) (statement:offset $a $next))) ($_ ($m $k)))))
(= (statement:maximum $a $b)
   (let* ((($p $i) (statement:offset $a 0)) (($q $j) (statement:offset $b 0)))
     (if (== $p $q) (if (<= $j $i) $a $b)
         (if (== (statement:made-at $a) Zero) $b
             (if (== (statement:made-at $b) Zero) $a
                 (if (statement:has-half $b $a) $b
                     (if (statement:has-half $a $b) $a (statement:level-entry (Max $a $b)))))))))
(= (statement:has-half $m $a)
   (case (statement:made-at $m)
     (((Max $x $y) (or (== $a $x) (== $a $y))) ($_ false))))
(= (statement:impredicative-maximum $a $b)
   (if (statement:never-zero $b) (statement:maximum $a $b)
       (if (== (statement:made-at $b) Zero) $b
           (if (statement:at-most-one $a) $b
               (if (== $a $b) $a (statement:level-entry (IMax $a $b)))))))
(= (statement:never-zero $m)
   (case (statement:made-at $m)
     (((Succ $_a) true)
      ((Max $a $b) (if (statement:never-zero $a) true (statement:never-zero $b)))
      ((IMax $_a $b) (statement:never-zero $b))
      ($_ false))))
(= (statement:at-most-one $m)
   (let ($p $k) (statement:offset $m 0) (and (== (statement:made-at $p) Zero) (<= $k 1))))
