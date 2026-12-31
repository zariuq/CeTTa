; An exchange changes one representative of an equality class. Conversion
; closes exchanges by reflexivity and transitivity. A reduction takes one
; directed step, between conversions at the input and output sorts. Only
; the declared operational positions permit a directed step. Every
; constructor position permits an exchange, even under a binder.

(= (conversion:outside $prefix $op)
   (gslt:format "(take ({} $s $p $k)) (make ({} (e. ({})) $s $p $k))" $op $op (obligation:empty-name $prefix)))
(= (conversion:calling LNil) (Ambient "" "" LNil))
(= (conversion:calling (LCons (LocalContext $prefix $live) LNil))
   (let $methods (gslt:tuple-list (
           ("public" (conversion:outside $prefix "convert"))
           ("public.step" (conversion:outside $prefix "redex"))
           ("public.law" (conversion:outside $prefix "exchange"))))
     (Ambient "$facts " (gslt:format "(pair. (@apply $facts {})) " (frame:parent "pair")) $methods)))

; The copy of the endpoint tag keys the test for the two-sort form.
; A different simultaneous request cannot change which sort is chosen.
(= (conversion:steps $observed (Ambient $g $child $more))
   (gslt:append (gslt:tuple-list (
     ("enter" (gslt:format "(take (focus {}$s $p $k)) (make (endpoints {}$s $s $p $k))" $g $g))
     ("within" (gslt:format "(take (endpoints {}$s $s $p $k)) (absent (endpoints {}$s (sorts $a $b) $p $k)) (make (through {}$s $s $s $p $k))" $g $g $g))
     ("across" (gslt:format "(take (endpoints {}$s (sorts $a $b) $p $k)) (make (through {}$s $a $b $p $k))" $g $g))
     ("through" (gslt:format "(take (through {}$s $a $b $p $k)) (make (convert {}$a $p (r. (@ (redex {}$s r (q. (@ (convert {}$b q $k))))))))" $g $g $g $g))
   )) (conversion:closure $observed $g $more)))
(= (conversion:closure False $g $more)
   (gslt:append (gslt:tuple-list (
     ("stay" (gslt:format "(take (convert {}$s $p $k)) (make (* (@apply $k $p)))" $g))
     ("next" (gslt:format "(take (convert {}$s $p $k)) (make (exchange {}(e. $s) $p (q. (@ (convert {}$s q $k)))))" $g $g $g))
   )) $more))
(= (conversion:closure True $g $more)
   (let $next (service:advance "$p" "q" (gslt:format "representative {}$s q" $g))
     (gslt:append (gslt:tuple-list (
       ("class" (gslt:format "(take (convert {}$s $p $k)) (make (representative {}$s $p (x. (pass. pass)) $k))" $g $g))
       ("stay" (gslt:format "(take (representative {}$s $p $visited $k)) (make (* (@apply $k $p)))" $g))
       ("next" (gslt:format "(take (representative {}$s $p $visited $k)) (make (exchange {}(e. $s) $p (q. {})))" $g $g $next))
     )) $more)))

; Constructor traversal can lift an equality exchange or a compatible
; step. The two relations use different root rules and continuations.
(= (conversion:operator $call)
   (case $call
     (((Traversal $head) (str:concat $head " "))
      ($ambient (str:concat "exchange " $ambient)))))

; A declaration can name a nullary family directly, while the same
; family in an explicit parameter is a constructor application. Choose
; the application at an exchange. A one-way entry rule admits the direct
; spelling without generating both spellings of a polymorphic parameter.
(= (conversion:result $codes $s)
   (if (gslt:member $s $codes) (gslt:format "({})" $s) $s))
(= (conversion:sort $codes $tree)
   (case $tree
     (((token $key)
       (if (gslt:member $key $codes)
           (ScopeSort (form (LCons $tree LNil)))
           (if (and (str:starts-with $key "$") (not (== $codes LNil)))
               (SortParameter $tree $codes) (ScopeSort $tree))))
      ($other (ScopeSort $tree)))))
; Perform the check after matching the two inputs. The subject can
; determine a previously unknown result sort.
(= (conversion:exclude $value LNil) LNil)
(= (conversion:exclude $value (LCons $sort $more))
   (let $plain (gslt:binder-form "e" (token $sort))
     (LCons (gslt:unary-form "check" (gslt:binary-form "/=" $value $plain))
       (conversion:exclude $value $more))))
(= (conversion:typed-site $e $tree $codes)
   (let $value (gslt:binder-form $e (gslt:focus-term $e $tree))
     (TypedSite $value (conversion:exclude $value $codes))))
(= (conversion:alias $op $code)
   (gslt:format "(take ({}$s $v $k)) (check (= $s (e. {}))) (make ({}(e. ({})) $v $k))"
     $op $code $op $code))

; Scope extension uses the very same pair and projections as a focus.
; The dependent codomain is applied to the new local before descent.
(= (conversion:under $g $child $kind $result $codomain)
   (gslt:format "(take ({}(e. ({} (@apply $a e) {})) (e. (x. (@apply $body e x))) $k)) (make ({}(pair. {}) (pair. (@apply $body {} {})) (r. (@ (* (@apply $k (e. (x. (@apply r {})))))))))"
     (conversion:operator $g) $kind $result (conversion:operator $child) $codomain
     (frame:parent "pair") (frame:variable "pair") (frame:pair "e" "x")))
(= (conversion:binders (Ambient $g $child $more))
   (gslt:tuple-list (
     ("arrow" (conversion:under $g $child "Arrow" "(@apply $b e)"
               (gslt:format "(@apply $b {})" (frame:parent "pair"))))
     ("pi" (conversion:under $g $child "Pi" "(x. (@apply $b e x))"
            (gslt:format "(@apply $b {} {})" (frame:parent "pair") (frame:variable "pair"))))
   )))

; Fresh field slots serve both the constructor pattern and all indices
; mentioning that field, irrespective of how a telescope spells it.
(= (conversion:fields LNil) LNil)
(= (conversion:fields (LCons $param $rest))
   (let $key (gslt:transform-metavariable (gslt:param-name $param))
     (LCons (OpeningName $key (gslt:format "$arg{}" (gslt:length $rest)))
       (conversion:fields $rest))))
(= (conversion:type $fields $type)
   (gslt:transform-text (gslt:focus-term "e"
     (inhabitant:instantiate $fields (gslt:type-tree LNil $type)))))
(= (conversion:shell LNil $index $hole) "")
(= (conversion:shell (LCons $_ $tail) $index $hole)
   (let $n (gslt:length $tail)
     (gslt:format " {}{}" (if (== $index $n) $hole (gslt:format "(@apply $arg{} e)" $n))
       (conversion:shell $tail $index $hole))))
(= (conversion:ports $g $tag $head $result $fields $params LNil $rest) $rest)
(= (conversion:ports $g $tag $head $result $fields $params (LCons $param $ps) $rest)
   (let* (((some $type) (gslt:parameter-type $param))
          ($inside (conversion:type $fields $type))
          ($i (gslt:length $ps))
          ($j (- (gslt:length $params) (+ 1 $i)))
          ($source (conversion:shell $params -1 ""))
          ($target (conversion:shell $params $i "(@apply r e)"))
          ($body (gslt:format "(take ({}(e. {}) (e. ({}{})) $k)) (make ({}(e. {}) $arg{} (r. (@ (* (@apply $k (e. ({}{}))))))))"
                            (conversion:operator $g) $result $head $source (conversion:operator $g) $inside $i $head $target)))
     (LCons ((gslt:format "in.{}.{}" $tag $j) $body)
        (conversion:ports $g $tag $head $result $fields $params $ps $rest))))

; Carrier traversal keeps the residual collection in its structural
; sort. For a vector, later places occur inside that residual.
(= (conversion:members $g $tag $head $outside $inside $kind $rest)
   (let* (($body (gslt:format "(take ({}(e. {}) (e. ({} (@apply $part e) (@rest (@apply $tail e)))) $k)) (make ({}(e. {}) $part (r. (@ (* (@apply $k (e. ({} (@apply r e) (@rest (@apply $tail e))))))))))"
                       (conversion:operator $g) $outside $head (conversion:operator $g) $inside $head))
          ($more (if (== $kind vec)
                 (let $tail (gslt:format "(take ({}(e. {}) (e. ({} (@apply $part e) (@rest (@apply $tail e)))) $k)) (make ({}(e. (Vec {})) $tail (r. (@ (* (@apply $k (e. ({} (@apply $part e) (@rest (@apply r e))))))))))"
                        (conversion:operator $g) $outside $head (conversion:operator $g) $inside $head)
                   (LCons ((str:concat "tail." $tag) $tail) $rest)) $rest)))
     (LCons ((str:concat "member." $tag) $body) $more)))
(= (conversion:collections $g LNil $rest) $rest)
(= (conversion:collections $g (LCons $kind $others) $rest)
   (let* (($key (gslt:collection-type-name $kind))
          ($type (gslt:format "({} (@apply $t e))" $key)))
     (conversion:members $g $key $type $type "(@apply $t e)" $kind
        (conversion:collections $g $others $rest))))
; The same constructor can be requested at a convertible family index.
; Its telescope supplies the type of the result code. The comparison
; is made in that universe under the actual lexical environment.
(= (conversion:universe $index $algebra)
   (case $algebra
     (((indexed $names $types (apply $label $args))
       (let* (($rules (gslt:rules-at-rank $index $label $args))
              ($results (gslt:dedup (gslt:categories-at $label $args $rules))))
         (case $results (((LCons $kind LNil) (some $kind)) ($other none)))))
      ((indexed $names $types (fvar $name))
       (gslt:lookup-type (gslt:telescope-context $names $types) $name))
      ($other none))))

; The type witnesses are themselves ordinary exchanges. Start with
; one such step since the two tags already disagree. Bare spellings of
; nullary codes are handled by the dedicated spelling clause.
(= (conversion:compare-type $ambient $kind $actual $resume)
   (let* (($checked (gslt:format "(found. (@ (await (check (= found $wanted)) {})))" $resume))
          ($later (gslt:format "(first. (@ (convert {}{} first {})))" $ambient $kind $checked)))
     (gslt:format "(make (exchange {}(e. {}) {} {}))" $ambient $kind $actual $later)))

; A contraction still contracts only in the forward direction. Its
; result tag, like a field type, can be compared in either direction.
; Compatible directed movement alone provides no conversion service.
(= (conversion:protocol $mode)
   (case $mode
     (((Traversal "contract") (Protocol "contract " "contract " ""))
      ((Traversal $_) none)
      (Inspect (Protocol "well $context " "inspect $context " ""))
      ($facts (let $name (conversion:operator $facts) (Protocol $name $name $facts))))))

; After the comparison inspect the constructor at its declared result.
; The continuation still returns to the original requested type. Enter
; this clause only on a mismatch, so it cannot redispatch itself.
(= (conversion:transport $g $index $codes $rule $tag $source $actual $rest)
   (case ((conversion:protocol $g) (conversion:universe $index $rule))
     ((((Protocol $entry $next $ambient) (some (tbase $kind)))
       (if (== (get-type $kind) String)
           (let* (($resume (gslt:format "(make ({}{} {} $k))" $next $actual $source))
                  ($compare (conversion:compare-type $ambient (repr $kind) $actual $resume))
                  ($guards (gslt:transform-join (conversion:exclude (token "$wanted") $codes)))
                  ($body (gslt:format "(take ({}$wanted {} $k)) (check (/= $wanted {})) {} {}"
                           $entry $source $actual $guards $compare)))
             (LCons ((str:concat "transport." $tag) $body) $rest))
           $rest))
      ($other $rest))))

(= (conversion:contexts $g $codes $terms $rest)
   (conversion:operator-contexts $g $codes (gslt:index-terms $terms) $terms $rest))
(= (conversion:operator-contexts $g $codes $index LNil $rest) $rest)
(= (conversion:operator-contexts $g $codes $index (LCons (grule $label $cat $params $law $notation) $more) $rest)
   (let* (($later (conversion:operator-contexts $g $codes $index $more $rest))
          ($head (repr $label))
          ($tag (if (== (gslt:length (gslt:rules-of-label $label $index)) 1) $head
                    (gslt:format "{}.arity.{}" $head (gslt:length $params))))
          ($fields (conversion:fields $params))
          ($result (conversion:result $codes (conversion:type $fields (tbase (inhabitant:result $cat $law)))))
          ($carrier (gslt:bare-carrier (grule $label $cat $params $law $notation))))
     (case $carrier
       ((none
         (let* (($ports (if (== $g Inspect) $later
                         (conversion:ports $g $tag $head $result $fields $params $params $later)))
                ($actual (gslt:format "(e. {})" $result))
                ($source (gslt:format "(e. ({}{}))" $head (conversion:shell $params -1 ""))))
           (conversion:transport $g $index $codes $law $tag $source $actual $ports)))
        ((some ($kind $element))
         (if (== $g Inspect) $later
             (conversion:members $g $head $head $result (conversion:type $fields $element) $kind $later)))))))

; A backward use of a law may expose a term that is not a pattern.
; Keep a structural match when possible. Otherwise enumerate substitutions
; at the declared types and test the instantiated side. This avoids
; asking the pattern solver to invert an arbitrary application.
(= (conversion:arguments $scope LNil) True)
(= (conversion:arguments $scope (LCons (token $x) $rest))
   (and (gslt:member $x $scope) (conversion:arguments (gslt:drop-name $x $scope) $rest)))
(= (conversion:arguments $scope (LCons (form $_) $rest)) False)
(= (conversion:pattern $scope (token $_)) True)
(= (conversion:pattern $scope (form $fields))
   (case $fields
     (((LCons (token "@apply") (LCons (token $f) $args)) (conversion:arguments $scope $args))
      ((LCons (token $label) (LCons $body LNil))
       (if (str:ends-with $label ".")
           (let $name (str:char-slice $label 0 (- (str:char-length $label) 1))
              (conversion:pattern (LCons $name $scope) $body))
           (conversion:pattern $scope $body)))
      ($_ (conversion:patterns $scope $fields)))))
(= (conversion:patterns $scope LNil) True)
(= (conversion:patterns $scope (LCons $term $rest))
   (and (conversion:pattern $scope $term) (conversion:patterns $scope $rest)))

; A computed field need not hide the rest of the constructor. Match
; every independent pattern field and bind the other fields as wholes.
; Comparing the instantiated original side checks the omitted constraints,
; including repeated arguments below a binder. No binder is dismantled.
(= (conversion:rigid-fields $prefix LNil) LNil)
(= (conversion:rigid-fields $prefix (LCons $value $more))
   (let* (($slot (gslt:format "{}{}_" $prefix (gslt:length $more)))
          ($part (if (conversion:pattern LNil $value) $value (conversion:rigid $slot $value))))
     (LCons $part (conversion:rigid-fields $prefix $more))))
(= (conversion:rigid $prefix $term)
   (case $term
     (((form (LCons (token $head) $args))
       (if (str:starts-with $head "\"")
           (form (LCons (token $head) (conversion:rigid-fields $prefix $args)))
           (token $prefix)))
      ($opaque (token $prefix)))))

; Inverting a non-pattern application can require a term whose
; domain is itself missing. Close the requested fields backwards
; over the telescope. The forward pass then chooses each prerequisite
; before inspecting an inhabitant at the dependent type.
(= (conversion:requires $known $wanted LNil) $wanted)
(= (conversion:requires $known $wanted (LCons ($name $type) $more))
   (let* (($later (conversion:requires $known $wanted $more))
          ($var (gslt:transform-metavariable $name)))
     (if (and (gslt:member $var $later) (not (gslt:member $var $known)))
         (gslt:step-tokens (gslt:type-tree LNil $type) $later)
         $later)))
(= (conversion:supply $known $wanted $context $more)
   (conversion:fill $known (conversion:requires $known $wanted $context) $context $more))

(= (conversion:fill $known $wanted LNil $more) $more)
(= (conversion:fill $known $wanted (LCons ($name $type) $ctx) $more)
   (let* (($var (gslt:transform-metavariable $name))
          ($tail (conversion:fill $known $wanted $ctx $more)))
     (if (and (gslt:member $var $wanted) (not (gslt:member $var $known)))
         (LCons (gslt:binary-form "inhabited" (gslt:type-tree LNil $type) (token $var)) $tail)
         $tail)))

(= (conversion:orient $codes $sort $a $b $conditions (rewrite $label $ctx $ps $l $r $spec))
   (let* (($schema (rewrite $label $ctx $ps $l $r $spec))
          ($written (gslt:step-tokens $a LNil))
          ($output (gslt:step-tokens $b LNil))
          ($seen (gslt:step-tokens $sort LNil))
          ($fixed (gslt:step-tokens (form $conditions) $seen))
          ($vars (gslt:explicit-rule-context $spec $ctx)))
     (if (conversion:pattern LNil $a)
         (Instance (conversion:sort $codes $sort) $a $b
           (conversion:supply (gslt:append $written $fixed) $output $vars $conditions) $schema)
         (let* (($used (gslt:append $written (gslt:append $fixed $output)))
                ($input (conversion:rigid (gslt:local-prefix "$subject" $used) $a))
                ($known (gslt:step-tokens $input $seen))
                ($compare (gslt:binary-form "instance-of" $input $a))
                ($first (conversion:requires $known $written $vars))
                ($needs (conversion:fill $known $first $vars (LCons $compare
                           (conversion:supply (gslt:append $first $fixed) $output $vars $conditions)))))
           (Instance (conversion:sort $codes $sort) $input $b $needs $schema)))))

; All instances of one position share its source label. A direction and
; reading ordinal distinguish their executable addresses.
(= (conversion:emit $lang $services $label (Instance $sort $a $b $goals $schema) $more)
   (case $more
     (((Laws $lines $uses)
       (let $text (gslt:focus-root $lang $services $label (Instance $sort $a $b $goals $schema))
         (case $text
           (((gslt:bad $why $where) (gslt:bad $why $where))
            ($ok (Laws (LCons (token $ok) $lines) (obligation:conditions $goals $uses)))))))
      ($bad $bad))))
(= (conversion:instances $lang $services $codes $prefix LNil $more) $more)
(= (conversion:instances $lang $services $codes $prefix
      (LCons (EquationInstance $type $views $a $b $conditions $rule) $rest) $more)
   (let* (($sort (gslt:type-tree LNil $type))
          ((rewrite $name $_ $_1 $_2 $_3 $_4) $rule)
          ($i (gslt:length $rest))
          ($tail (conversion:instances $lang $services $codes $prefix $rest $more))
          ($back (conversion:emit $lang $services (gslt:format "{}reverse.{}.{}" $prefix $i $name)
                   (conversion:orient $codes $sort $b $a $conditions $rule) $tail)))
     (conversion:emit $lang $services (gslt:format "{}forward.{}.{}" $prefix $i $name)
        (conversion:orient $codes $sort $a $b $conditions $rule) $back)))
; A bare collection in a single equation can have a structural reading
; and several indexed readings. The latter already have diagonal
; formation premises. Re-expanding them as free exchanges would bypass
; those premises. This partition is the same in both proof projections.
(= (conversion:indices LNil) LNil)
(= (conversion:indices (LCons (dformation $sort $j) $more))
   (LCons ($sort $j) (conversion:indices $more)))
(= (conversion:partition $items)
   (conversion:indices (gslt:append (gslt:items-of-kind formation $items)
                                    (gslt:items-of-kind conversion-sort $items))))
(= (conversion:declarations $lang $services $codes $prefix $formed LNil) (Laws LNil LNil))
(= (conversion:declarations $lang $services $codes $prefix $formed (LCons $law $rest))
   (case (gslt:law-readings $lang $formed $law)
     (((Alternatives $cases $indexed)
       (conversion:instances $lang $services $codes $prefix $cases
         (conversion:declarations $lang $services $codes $prefix $formed $rest)))
      ($error $error))))

; All readings share one equation theory. Its premises may use earlier
; conversions, even when a rewrite must inspect its child literally.
(= (conversion:program $prefix $lang $terms $codes $equations $formed $scope (Requests $_mode $observed) $issuers $locals $carriers)
   (let* (($entry (obligation:entry "exchange" $locals))
          ($base (str:concat $prefix "equality."))
          ($services (Services $scope (Requests equational $observed) $issuers $base $entry)))
     (case (conversion:declarations $lang $services $codes $base $formed $equations)
       (((Laws $laws $needs)
         (let* (($ambient (conversion:calling $locals))
                ((Ambient $g $child $more) $ambient)
                ($bound (conversion:binders $ambient))
                ($collections (conversion:collections $g (gslt:tuple-list (bag set vec)) $bound))
                ($inside (conversion:contexts $g $codes $terms $collections))
                ($lines (gslt:step-lines $base (gslt:append (conversion:steps (not (== $observed none)) $ambient) $inside) $laws)))
           (ProgramEntry $carriers "redex" $lines $needs)))
        ((gslt:bad $why $part) (gslt:invalid $why $part))
        ($error $error)))))
