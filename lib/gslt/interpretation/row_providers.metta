; A native endpoint reads one position directly or packs a sequence
; of positions with a constructor. Its partner must use the complement.
(= (provider:end $side $expression)
   (if (gslt:map-section $side $expression)
       (case (gslt:receipt-fields $side $expression)
         (((LCons $sort (LCons $head $ports))
           (if (== (get-type $head) Number)
               (if (== $ports LNil) (End $sort none (LCons $head LNil)) none)
               (End $sort (some $head) $ports)))
          ($_ none)))
       none))

; Lower non-table providers to the same suspended typed row requests.
; Each occurrence reads the supplied value independently. A vector
; enumerates its tails in order. Bag and set matching choose any member.

(= (provider:member-rules $name $sorts $site)
   (case $sorts
     (((sorts ($carrier $item) $wanted)
       (if (and (gslt:same $item $wanted) (gslt:member $carrier (gslt:tuple-list (HashBag HashSet Vec))))
           (let* (($pattern (gslt:format "(take (lookup-row (row {} {} (e. (tuple ({} (@apply $x e) (@rest (@apply $xs e))) (@apply $y e)))) $k))"
                    (repr $name) (repr $sorts) (repr ($carrier $item))))
                  ($head (gslt:format "{} (tell (= $x $y)) (make (* $k))" $pattern))
                  ($rest (if (== $carrier Vec)
                     (LCons ((str:concat $site ".later")
                            (gslt:format "{} (make (lookup-row (row {} {} (e. (tuple (@apply $xs e) (@apply $y e)))) $k))"
                               $pattern (repr $name) (repr $sorts))) LNil)
                     LNil)))
             (LCons ((str:concat $site ".member") $head) $rest))
           (gslt:bad "a membership relation pairs a collection with its element sort" $sorts)))
      ($bad (gslt:bad "a membership relation needs two sorts" $sorts)))))

(= (provider:fields LNil) LNil)
(= (provider:fields (LCons $i $more))
   (LCons (gslt:format "(@apply $port{} e)" $i) (provider:fields $more)))
(= (provider:end-text none (LCons $field LNil)) $field)
(= (provider:end-text (some $head) $fields)
   (gslt:format "({})" (str:join " " (gslt:list-to-tuple (LCons (repr $head) $fields)))))
(= (provider:correct-port none (LCons $i LNil) $sort $types)
   (gslt:same (gslt:at $types $i) $sort))
(= (provider:correct-port (some $head) $ports $sort $types)
   (== (get-type $head) String))

(= (provider:step-rules $name $sorts $from $to $site)
   (case (Pair (provider:end from $from) (provider:end to $to))
     (((Pair (End $s $f $ins) (End $t $g $outs))
       (let* (($types (gslt:receipt-fields sorts $sorts))
              ($indices (gslt:range-from 0 (gslt:length $types))))
         (if (gslt:permutation $indices (gslt:append $ins $outs))
             (if (and (provider:correct-port $f $ins $s $types) (provider:correct-port $g $outs $t $types))
                 (let* (($shape (if (gslt:same $s $t) $s (sorts $s $t)))
                        ($args (str:join " " (gslt:list-to-tuple (provider:fields $indices))))
                        ($source (provider:end-text $f (provider:fields $ins)))
                        ($target (provider:end-text $g (provider:fields $outs)))
                        ($take (gslt:format "(take (lookup-row (row {} {} (e. (tuple {}))) $k))"
                                  (repr $name) (repr $sorts) $args))
                        ($next (gslt:format "(make (focus {} (e. {}) (r. (@ (stage.reply {} r (e. {}) $k)))))"
                                  (repr $shape) $source (repr $site) $target))
                        ($reply (gslt:format "(take (stage.reply {} $x $y $k)) (tell (= $x $y)) (make (* $k))" (repr $site))))
                   (LCons ((str:concat $site ".step") (gslt:format "{} {}" $take $next))
                     (LCons ((str:concat $site ".reply") $reply) LNil)))
                 (gslt:bad "a direct relation port needs its declared sort" ($from $to)))
             (gslt:bad "relation endpoints must use each port exactly once" ($from $to)))))
      ($_ (gslt:bad "a relation step needs two endpoints" ($from $to))))))

(= (provider:install $header $rest $prefix $rules)
   (let $site (gslt:format "provider.{}" (gslt:length $rules))
     (case $header
       (((collection-members $name $sorts)
         (provider:extend $rest $prefix $rules (provider:member-rules $name $sorts $site)))
        ((relation-step $name $sorts $from $to)
         (if (gslt:map-section sorts $sorts)
            (provider:extend $rest $prefix $rules (provider:step-rules $name $sorts $from $to $site))
            (gslt:bad "a relation step needs its operand sorts" $sorts)))
        ($other (gslt:no-reading $header))))))
(= (provider:extend $rest $prefix $rules $new)
   (case $new
     (((gslt:bad $reason $where) (gslt:bad $reason $where))
      ($valid (stage:tables $rest (Providers $prefix (gslt:append $rules $valid)))))))

; The same native declaration reader checks the complete environment,
; including empty tables, tuple formation and conflicting declarations
; at one signature. Reading rule classes issues no query or proof search.
; An absent result cannot stand in for an admitted program.
; An unreadable program gives an Error atom, so take the answer as data.
(: gslt:provider-status (-> %Undefined% %Undefined% Atom %Undefined%))
(= (gslt:provider-status $program $declarations $answer)
   (case (gslt:as-data $answer)
     ((((RuleClasses $_)) (Ok $program))
      (((Error $_2 "out of memory")) (TransportPending relation-program memory))
      (((Error $_3 $why)) (gslt:bad $why $declarations))
      ($_4 (TransportPending relation-program $declarations)))))

(= (gslt:provider-program $program LNil) (Ok $program))
(= (gslt:provider-program $program (LCons $decl $rest))
   (if (or (gslt:map-section relation-table $decl)
           (or (gslt:map-section relation-step $decl) (gslt:map-section collection-members $decl)))
       (gslt:provider-program (gslt:format "{}{}\n" $program (repr $decl)) $rest)
       (gslt:bad "a proof environment needs relation declarations" $decl)))

(= (gslt:with-relation-providers $program LNil) (Ok $program))
(= (gslt:with-relation-providers $program (LCons $decl $rest))
   (let $declarations (LCons $decl $rest)
     (case (gslt:provider-program $program $declarations)
       (((Ok $text)
         (let $answer (collapse (tcalc:rule-classes $text))
           (gslt:provider-status $text $declarations $answer)))
        ($bad $bad)))))

; Check the whole environment before turning rows into lookup actions.
; A row with a bad index might never be selected, or a map may discard
; that column. Neither case makes the supplied table well formed.
(= (gslt:with-providers $program LNil) (Ok $program))
(= (gslt:with-providers (StageActions $raw $lang $page $rows) (LCons $decl $rest))
   (case (gslt:inference-program $lang $page LNil)
     (((Compiled $_ $_1 $program)
       (case (gslt:with-relation-providers $program (LCons $decl $rest))
         (((Ok $_checked) (provider:install-all $raw $lang $page $rows (LCons $decl $rest)))
          ((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
          ($other $other))))
      ($bad $bad))))
(= (provider:install-all $raw $lang $page $rows $declarations)
   (case (stage:tables $declarations $rows)
     (((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
      ((gslt:no-reading $missing) (TransportPending relation-program $missing))
      ($more (provider:bind $raw $lang $page $more $declarations)))))

; A relation named by a judgment can be used both as a goal and
; by a structural condition. For an open declaration derive one
; ordinary rule per supplied signature. Its premise asks the row
; service directly, after instantiating the whole port telescope.
; The proof projection and its private conditions see the same rule.
(= (provider:parameters $n)
   (if (> $n 0) (LCons (fvar (gslt:format "column{}" $n)) (provider:parameters (- $n 1))) LNil))
(= (provider:context LNil LNil) (Fields LNil LNil LNil))
(= (provider:context (LCons (fvar $x) $xs) (LCons $type $ts))
   (let (Fields $ctx $fields $types) (provider:context $xs $ts)
     (Fields (LCons ($x $type) $ctx) (LCons (token (str:concat "$" $x)) $fields)
             (LCons (gslt:type-tree LNil $type) $types))))
; A well-formed signature alone says nothing about the values supplied
; at the ports. After matching the row, check each actual operand at
; the index determined by the preceding ones. Replay repeats the checks.
(= (provider:operands LNil LNil) LNil)
(= (provider:operands (LCons $type $types) (LCons $field $fields))
   (LCons (RuleTest (gslt:binary-form "form-input" $type $field))
          (provider:operands $types $fields)))
(= (provider:entry $name $tel $sorts $site)
   (let* (($fields (provider:parameters (gslt:length (gslt:port-types $tel))))
          ((Fields $ctx $args $types) (provider:context $fields (gslt:port-instance $tel $fields)))
          ($fixed (token (repr $sorts)))
          ($actual (form (LCons (token "sorts") $types)))
          ($type (RuleTest (gslt:binary-form "instance-of" $actual $fixed)))
          ($row (RuleTest (form (LCons (token "provided")
                     (LCons (token (repr $name)) (LCons $fixed $args))))))
          ($checks (provider:operands $types $args))
          ($rule (dinference $site $ctx (LCons $type (LCons $row $checks)) (judgment $name $fields))))
      (gslt:new-item provider inference $site $rule)))

(= (provider:defined $name LNil) False)
(= (provider:defined $name (LCons (dinference $label $_ $_1 (judgment $j $_2)) $rest))
   (if (and (== $name $j) (not (str:starts-with $label "provided:"))) True
       (provider:defined $name $rest)))
(= (provider:signatures LNil) LNil)
(= (provider:signatures (LCons $decl $more))
   (let* ((($kind $fields) (decons-atom $decl))
          ($name (car-atom $fields))
          ($sorts (index-atom $fields 1)))
     (LCons ($name $sorts) (provider:signatures $more))))
(= (provider:entries $page $rules LNil) LNil)
(= (provider:entries $page $rules (LCons ($name $sorts) $more))
   (let $tail (provider:entries $page $rules $more)
     (case (stage:declaration $name $page ())
       (((some (JudgmentPorts $_ $tel $_1 $_2 ordinary))
         (if (or (provider:defined $name $rules)
                 (not (== (size-atom $sorts) (+ 1 (gslt:length (gslt:port-types $tel))))))
             $tail
             (let $site (gslt:format "provided:{}.{}" $name (gslt:length $more))
               (LCons (provider:entry $name $tel $sorts $site) $tail))))
        ($other $tail)))))
(= (provider:bind $raw $lang (gvalue $items $exports $origins $collections $notation) $rows $declarations)
   (let* (($page (gvalue $items $exports $origins $collections $notation))
          ($added (provider:entries $page (gslt:items-of-kind inference $items)
                       (gslt:dedup (provider:signatures $declarations)))))
     (if (== $added LNil) (Ok (StageActions $raw $lang $page $rows))
         (let $linked (gvalue (gslt:append $items $added) $exports $origins $collections $notation)
           (case (gslt:compile-declarations $lang $linked LNil)
             (((Compiled $_ $_1 $program) (Ok (StageActions $program $lang $linked $rows)))
              ($bad $bad)))))))
