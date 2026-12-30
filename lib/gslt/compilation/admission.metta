; A checked request consumes only closed, well-sorted input ports.
; An output can still contain shared unknowns. The contract is on the
; caller's original occurrence, before any rule can instantiate it.
; Inside the scope the ordinary relational calls retain their meaning.
(= (gslt:compile-checked $path $theory $library)
   (gslt:reply-or-hold (gslt:compile-entry $path $theory $library CheckedPorts ())
     gslt:compile-checked ($path $theory $library)))

; A free result parameter that every alternative leaves to the caller
; is an input to a check. Keep its original position. Ordinary generation
; still enumerates inhabitants. An observed service supplies its own reply.
(= (admit:given $name $in $out LNil $found) $found)
(= (admit:given $name $in $out (LCons (dinference $_ $_ctx $ps (judgment $j $args)) $rest) $found)
   (if (== $name $j)
       (let* (($known (gslt:append (gslt:names-list (gslt:select-ports $in $args)) (inhabitant:used $ps)))
              ($asked (gslt:names-list (gslt:select-ports $out $args))))
         (if (== (gslt:filter-out $asked $known) LNil) False
             (admit:given $name $in $out $rest True)))
       (admit:given $name $in $out $rest $found)))
(= (admit:requests $rules LNil) LNil)
(= (admit:requests $rules (LCons (djudgment $name $tel $n $mode) $rest))
   (let* (($more (admit:requests $rules $rest))
          (($in $out) (gslt:cut $n (gslt:range-from 0 (gslt:length (gslt:port-types $tel))))))
     (if (and (== $mode ordinary) (== (gslt:length $out) 1))
         (if (admit:given $name $in $out $rules False)
             (LCons ($name (gslt:list-to-tuple (gslt:append $in $out))) $more) $more)
         $more)))

(= (gslt:checked-declarations $lang (gvalue $items $ex $os $cs $nt) $observations)
   (let* (($heads (gslt:items-of-kind judgment $items))
          ($ports (if (== $observations LNil)
                    (admit:requests (gslt:items-of-kind inference $items) $heads)
                    $observations))
          ($page (if (== $heads LNil) $items
                   (LCons (item admission (lbl entry-contract "ports") (Public (gslt:judgment-names $heads))) $items))))
     (gslt:compile-steps $lang (gvalue $page $ex $os $cs $nt) $ports)))

; Each dependent sort is an abstraction over earlier fields, in
; request order. The receiver opens it on the actual call operands.
(= (admit:domains $seen $scope LNil LNil) LNil)
(= (admit:domains $seen $scope (LCons $name $names) (LCons $domain $types))
   (let* (($v (gslt:transform-name (some $name) $scope))
          ($sort (gslt:sort-tree $domain $seen $scope))
          ($more (admit:domains (LCons $name $seen) (LCons $v $scope) $names $types)))
     (LCons (gslt:close-names $scope $sort) $more)))
(= (admit:fields (PortTelescope LNil $types) $order)
   (gslt:transform-sort-list (gslt:select-ports $order $types)))
(= (admit:fields (PortTelescope (LCons $name $names) $types) $order)
   (admit:domains LNil LNil (gslt:select-ports $order (LCons $name $names)) (gslt:select-ports $order $types)))
; Lowering a local hypothesis introduces helper judgments. Only the
; original signatures receive public goal entries.
(= (admit:public $names LNil) LNil)
(= (admit:public $names (LCons (JudgmentPorts $j $tel $in $out $mode) $rest))
   (let $tail (admit:public $names $rest)
     (if (gslt:member $j $names) (LCons (JudgmentPorts $j $tel $in $out $mode) $tail) $tail)))
(= (admit:entries $prefix $layer $first LNil) LNil)
(= (admit:entries $prefix $layer $first (LCons (JudgmentPorts $j $tel $in $out $mode) $rest))
   (let* (($order (gslt:append $in $out))
          (($inputs $outputs) (gslt:cut (gslt:length $in) (admit:fields $tel $order)))
          ((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil))))
          ((form (LCons (token $op) LNil)) (gslt:step-call (form (LCons (token $key) LNil))))
          ($name (gslt:written (str:concat $prefix $j)))
          ($call (gslt:format "({}{})" $op (gslt:entry-fields (gslt:length $order))))
          ($action (if (== $layer none) (gslt:format "(under (e. {}) $k)" $call)
                     (gslt:format "(run normal ({} (e. {}) (@ (done $k))))"
                        (if (gslt:first-at $first $key) "first-call" "under") $call)))
          ($line (gslt:format "(transform {} (take (goal {} $k)) (ports (0 1) (in {}) (out {})) (make {}))"
                  $name $call (gslt:transform-join $inputs) (gslt:transform-join $outputs) $action)))
     (LCons (token $line) (admit:entries $prefix $layer $first $rest))))
(= (admit:header $lang $items)
   (let* (($terms (signature:terms (gslt:language-terms $lang) ""))
          ($signature (gslt:object-signature $items)))
     (gslt:format "{}{}\n" $terms (repr $signature))))
