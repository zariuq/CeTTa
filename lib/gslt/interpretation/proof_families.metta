; Observe derivations by height. The request keeps the proof recorder's
; ports. Each source inference passes one smaller bound to all of its
; premises. Siblings receive the same bound, and the caller's continuation
; retains its own. A matching clause at the boundary emits (pending).
;
;   (gslt:compile-proof-family FILE THEORY LIBRARY RANK)
;   (goal (J INPUTS ... $proof OUTPUTS ...) (@ (answer $proof)))
;
; An exhausted finite graph with no pending outcome gives the whole
; family. Any other stopping condition leaves the question open.

!(import! &self "proof_bounds.metta")

(= (family:call $head)
   (or (== $head under) (== $head goal)))
(= (family:tree $depth $active $term)
   (let $head (image:head $term)
     (if (== $head none) (image:raw $term)
       (let $raw (image:raw $term)
         (if (or (price:has $raw "(under ") (price:has $raw "(goal "))
           (if (and $active (family:call $head))
               (let (image:node $op $arguments $next) $term
                 (gslt:format "({} {} {} {})" (repr $op) $depth (image:raw $arguments)
                   (family:tree $depth False $next)))
               (let* (($issued (or (or (== $head make) (== $head @))
                                 (and $active (or (== $head run) (== $head try)))))
                      ($pieces (map-atom $term $x (family:tree $depth $issued $x))))
                 (gslt:format "({})" (str:join " " (cdr-atom $pieces)))))
           $raw)))))

; Reading a local assumption contributes one leaf. Searching the
; context for its position contributes no further inference.
(= (family:assumptions $prefix LNil $more) $more)
(= (family:assumptions $prefix (LCons $head $rest) $more)
   (LCons (Production (gslt:format "{}Given_{}" $prefix $head) $head LNil)
          (family:assumptions $prefix $rest $more)))
(= (family:rules LNil) LNil)
(= (family:rules (LCons (dinference $name $_ $premises (judgment $j $_1)) $rest))
   (let $children (gslt:asked-by (gslt:select-premises asked $premises))
     (LCons (Production $name $j $children) (family:rules $rest))))
(= (family:positions $page $families)
   (let (Ok (gvalue $items $_ $_1 $_2 $_3)) (proof:source $page)
     (family:assumptions (hyp:prefix "Local_" (hyp:labels $items))
       $families (family:rules (gslt:items-of-kind inference $items)))))

; A branch of height h requires a proof of height at most h-1 at
; every positive premise. Start with one for every proof, take the
; maximum over children and minimum over alternative conclusions.
; Every finite iteration is a lower bound, including in an ungrounded
; cycle. One round per judgment suffices on an acyclic dependency path.
(= (family:minimum $least LNil) $least)
(= (family:minimum $least (LCons $h $more))
   (family:minimum (if (< $h $least) $h $least) $more))
(= (family:premises $known LNil) 0)
(= (family:premises $known (LCons $j $more))
   (let $minimum (case (gslt:str-map-get $known $j)
                   ((LNil 1)
                    ((LCons $h $hs) (family:minimum $h $hs))))
     (gslt:max (if (proof:test-name $j) 0 $minimum) (family:premises $known $more))))
(= (family:round $known LNil) (Bounds 0 LNil LNil))
(= (family:round $known (LCons (Production $name $j $children) $rest))
   (let* (((Bounds $top $ports $sites) (family:round $known $rest))
          ($height (+ 1 (family:premises $known $children))))
     (Bounds (gslt:max $height $top) (LCons ($j $height) $ports) (LCons ($name $height) $sites))))
(= (family:bounds $rules $previous $fuel)
   (let* (((Bounds $top $ports $sites) (family:round (gslt:str-map-build $previous) $rules)))
     (if (or (== $fuel 0) (== $ports $previous)) (Levels $top $sites)
         (family:bounds $rules $ports (- $fuel 1)))))
(= (family:heads LNil) LNil)
(= (family:heads (LCons (Production $_ $j $_1) $more))
   (LCons $j (family:heads $more)))

; The prefix is just long enough for a rule to match its lower bound
; before touching the higher-order subject. The remaining height is a
; stack of the same skew-binary blocks as a purse. Zero marks an empty
; reserve, so each stored block uses its usual rank plus one.
(= (family:prefix $n $tail)
   (if (== $n 0) $tail (gslt:format "(s {})" (family:prefix (- $n 1) $tail))))
(= (family:budget $rank $top)
   (let* (($n (if (< $rank $top) $rank $top))
          ($zero "(z. (s. z))")
          ($unit (gslt:format "(z. (s. (@apply s {})))" $zero))
          ((Rest 0 $blocks) (price:blocks (- $rank $n) 1 $unit (price:block $zero "spent"))))
     (gslt:format "(height {} {})" (family:prefix $n "spent") $blocks)))
(= (family:decrement $prefix $shorter $reserve)
   (let $split (price:block "lower" (price:block "lower" "tail"))
     (gslt:format "(@apply {} (rank. (tail. (@apply rank (height {} {}) (lower. (height {} (@apply lower tail (pred. {}))))))))"
       $reserve $shorter $reserve $prefix $split)))
(= (family:cut $name $call $reserve $n)
   (if (== $n 0) ""
       (let* (($i (- $n 1)) ($label (gslt:format "{}.{}" $name $i))
              ($height (gslt:format "(height {} {})" (family:prefix $i "spent") $reserve)))
         (gslt:format "\n(transform {} (take {}) (make (pending))){}"
           (repr $label) (family:tree $height True $call) (family:cut $name $call $reserve $i)))))

; A declaration can have several readings at different collection
; carriers. Every reading writes the same proof constructor. Recover
; that occurrence when its transform label has been disambiguated.
(= (family:proof-fields $mark $sites LNil) 0)
(= (family:proof-fields $mark $sites (LCons $field $more))
   (let $n (family:proof $mark $sites $field)
     (if (== $n 0) (family:proof-fields $mark $sites $more) $n)))
(= (family:proof $mark $sites $term)
   (if (== (get-metatype $term) Expression)
       (let $head (image:head $term)
         (if (and (== (get-type $head) String) (str:starts-with (repr $head) "\"proof:"))
             (let* (($quoted (image:label $mark $head))
                    ($name (str:char-slice $quoted 6 (str:char-length $quoted))))
               (case (gslt:str-map-get $sites $name) ((LNil 0) ((LCons $n LNil) $n))))
             (family:proof-fields $mark $sites (gslt:tuple-list $term))))
       0))
; A positive trial carries the remaining height through the search
; dispatcher. The unranked calls used to establish a negative premise
; keep their original search. Running out of height cannot prove absence.
(= (family:wrapped $call)
   (case $call
     (((image:node run normal (image:node under $_ $_1)) True)
      ((image:node run supplied (image:node under $_ $_1)) True)
      ((image:node try $_tag $_observer $skip (image:node under $_ $_1))
       (not (== (get-metatype $skip) Expression)))
      ($other False))))
(= (family:line (Height $stem $mark $sites) $term)
   (let $layout (Height $stem $mark $sites)
     (if (== (image:head $term) transform)
       (let* (($fields (image:fields $term))
              (($label $body) (decons-atom $fields))
              (($take $rest) (decons-atom $body))
              ($name (image:label $mark $label)))
         (case $take
           (((image:node take $call)
             (let $op (image:head $call)
               (if (family:call $op) (family:inference $layout $name $label $call $rest)
                   (if (family:wrapped $call)
                       (let* (((Line $n $used $ranked) (family:inference $layout $name $label $call $rest))
                              ($other (gslt:format "{}unranked.{}" $stem $name)))
                         (Line (+ 1 $n) $used
                           (gslt:format "{}\n(transform {} {})" $ranked (repr $other) (proof-bound:arguments $body))))
                       (if (proof-bound:path $op)
                           (proof-bound:rule $stem $label $op $call $rest)
                           (Line 0 0 (image:raw $term)))))))
            ($other (Line 0 0 (image:raw $term))))))
       (Line 0 0 (image:raw $term)))))
(= (family:inference (Height $stem $mark $sites) $name $label $call $rest)
   (let* (((SiteHeight $height $principal) (case (gslt:str-map-get $sites $name)
            ((LNil (SiteHeight (family:proof-fields $mark $sites (gslt:tuple-list $rest)) 0))
             ((LCons $h LNil) (SiteHeight $h 1)))))
          ($r (gslt:format "${}reserve" $stem))
          ($t (gslt:format "${}tail" $stem))
          ($prefix (family:prefix $height $t))
          ($n (if (== $height 0) $t (gslt:format "(height {} {})" $prefix $r)))
          ($d (if (== $height 0) $t (family:decrement $prefix (family:prefix (- $height 1) $t) $r)))
          ($clauses (map-atom $rest $c (family:tree $d False $c)))
          ($line (gslt:format "(transform {} (take {}) {})"
                  (image:raw $label) (family:tree $n True $call) (str:join " " $clauses)))
          ($limit (gslt:format "{}stop.{}" $stem $name)))
     (Line $height $principal (str:concat $line (family:cut $limit $call $r $height)))))

(= (family:lines $layout LNil $n $used) (Lines $n $used LNil))
(= (family:lines $layout (LCons $term $more) $n $used)
   (let* (((Line $added $principal $text) (family:line $layout $term))
          ((Lines $count $total $tail) (family:lines $layout $more (+ $added $n) (+ $principal $used))))
     (Lines $count $total (LCons $text $tail))))
(= (family:bound (Compiled $rules $frames $text) $graph $rank)
   (let* (($stem (image:unused $text "height_"))
          ($mark (str:concat $stem "variable_"))
          ($forms (image:read $text $mark))
          ($heads (gslt:length (gslt:dedup (family:heads $graph))))
          ((Levels $maximum $sites) (family:bounds $graph LNil (if (< $rank $heads) $rank $heads)))
          ($layout (Height $stem $mark (gslt:str-map-build $sites)))
          ($terms (gslt:tuple-list $forms))
          ($ports (gslt:dedup (gslt:collect-fields proof-bound:ports $terms)))
          ($entries (proof-bound:entry $stem (price:balance $rank "spent") $ports))
          ((Lines $count $used $rows) (family:lines $layout $terms 0 0))
          ($entry (str:concat $stem "request"))
          ($start (gslt:format "(transform {} (take (goal $p $k)) (make (goal {} $p $k)))"
                     (repr $entry) (family:budget $rank $maximum)))
          ($body (image:replace (str:join "\n" (gslt:list-to-tuple $rows)) $mark "$")))
     (if (== $used (gslt:length $sites))
         (Compiled (+ 1 (+ $rules (+ $count (gslt:length $ports)))) $frames
           (gslt:format "{}\n{}{}\n" $body $entries $start))
         (gslt:no-reading $sites))))

(= (gslt:compile-proof-family $path $theory $library $rank)
   (if (price:natural $rank)
       (gslt:reply-or-hold (family:compile $path $theory $library $rank)
         gslt:compile-proof-family ($path $theory $library $rank))
       (gslt:invalid "a proof rank is a natural number" $rank)))
(= (family:compile $path $theory $library $rank)
   (case (gslt:read-theory-file $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (proof-query:request $name $value none record-proof () $rank))
      ($other $other))))

!(import! &self "proof_operands.metta")
!(import! &self "proof_queries.metta")
!(import! &self "proof_order.metta")
