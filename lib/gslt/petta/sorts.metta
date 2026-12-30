; The sort of a term, as inferences like the others.
;
; A constructor C with fields a:A, t:[B -> D] and result sort R says
;
;    sort(a, A), fresh x:B in { sort(t[x], D) }  |-  sort(C(a, t), R)
;
; and goes the way of every inference. A proof is a term of the sort Proof.
; So one judgment decides whether a proof and all it holds are well formed.

; A type constructor without fields is written ("Bool") as a term and "Bool"
; as a sort. Here it is always the term.
(= (petta:type-names LNil) LNil)
(= (petta:type-names (LCons (grule $label $category $fields $law $notation) $rest))
   (if (and (== $category "Sort") (== $fields LNil)) (LCons (repr $label) (petta:type-names $rest)) (petta:type-names $rest)))
(= (petta:sort-term $types $sort)
   (case $sort
     (((token $text) (if (gslt:member $text $types) (form (LCons (token $text) LNil)) (token $text)))
      ((form (LCons (token $head) LNil)) (form (LCons (token $head) LNil)))
      ((form $fields) (form (petta:sort-terms $types $fields))))))
(= (petta:sort-terms $types LNil) LNil)
(= (petta:sort-terms $types (LCons $sort $sorts))
   (LCons (petta:sort-term $types $sort) (petta:sort-terms $types $sorts)))
(= (petta:sort-of $types $type) (petta:sort-term $types (gslt:type-tree LNil $type)))

(= (petta:has-sort $judgment $term $sort) (petta:form2 $judgment $term $sort))
(= (petta:field-formal $field) (gslt:format "${}" (gslt:param-name $field)))

(= (petta:field-premise $judgment $types $names $field)
   (let $formal (petta:field-formal $field)
     (case (gslt:parameter-type $field)
       (((some $type) (petta:sort-premise $judgment $types $names $formal (token $formal) $type 1))
        ($_ (gslt:bad "no equation for a field of this kind yet" $formal))))))
; TERM has TYPE. A function has it if its value for a new name has the sort of
; its values, and that can be a function again.
(= (petta:sort-premise $judgment $types $names $formal $term $type $n)
   (case $type
     (((tarrow (tmulti $many) $_) (gslt:bad "no equation for a field with several binders at once yet" $formal))
      ((tarrow $domain $codomain)
       (let* (($x (petta:unused (gslt:format "{}.x{}" $formal $n) $names 1))
              ($inside (petta:sort-premise $judgment $types $names $formal (petta:put $term (token $x)) $codomain (+ $n 1))))
         (case $inside
           (((gslt:bad $why $what) (gslt:bad $why $what))
            ($premise (petta:form2 "fresh" (form (LCons (token $x) (LCons (petta:sort-of $types $domain) LNil))) $premise))))))
      ((tbase $sort) (petta:has-sort $judgment $term (petta:sort-of $types (tbase $sort))))
      ($_1 (gslt:bad "no equation for a field of this kind yet" $formal)))))
(= (petta:put $term $argument)
   (case $term
     (((form (LCons (token "@apply") $fields)) (form (LCons (token "@apply") (gslt:append $fields (LCons $argument LNil)))))
      ($_ (petta:form2 "@apply" $term $argument)))))
(= (petta:field-premises $judgment $types $names LNil) LNil)
(= (petta:field-premises $judgment $types $names (LCons $field $fields))
   (LCons (petta:field-premise $judgment $types $names $field) (petta:field-premises $judgment $types $names $fields)))
(= (petta:field-formals LNil) LNil)
(= (petta:field-formals (LCons $field $fields)) (LCons (token (petta:field-formal $field)) (petta:field-formals $fields)))
(= (petta:token-texts LNil) LNil)
(= (petta:token-texts (LCons (token $text) $rest)) (LCons $text (petta:token-texts $rest)))

(= (petta:sort-goal $judgment $types (grule $label $category $fields $law $notation))
   (let* (($formals (petta:field-formals $fields))
          ($result (case $law
                     (((indexed $names $sorts $pattern) (petta:sort-of $types (tbase $pattern)))
                      ($_ (petta:sort-of $types (tbase $category))))))
          ($premises (petta:field-premises $judgment $types (petta:token-texts $formals) $fields)))
     (case (gslt:bad-in $premises)
       (((some (gslt:bad $reason $detail)) (gslt:bad $reason ($label $detail)))
        (none (GoalClause (gslt:format "{} {}" $judgment $label) (gslt:param-names $fields)
                (petta:has-sort $judgment (form (LCons (token (repr $label)) $formals)) $result) $premises))))))
; The rules also name the carriers Arrow, HashBag, HashSet and Vec, as symbols.
; They are no sorts of the language, so a proof cannot take one as a type.
(= (petta:sort-goals $judgment $types LNil) LNil)
(= (petta:sort-goals $judgment $types (LCons (grule $label $category $fields $law $notation) $rules))
   (let $more (petta:sort-goals $judgment $types $rules)
     (if (langdef:host-value? "string" $label)
         (LCons (petta:sort-goal $judgment $types (grule $label $category $fields $law $notation)) $more) $more)))
(= (petta:sort-port $judgment) (JudgmentPorts $judgment sort (LCons 0 LNil) (LCons 1 LNil) ordinary))
