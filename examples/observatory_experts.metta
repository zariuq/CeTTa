; Two observatories have independent instrument credits and rule collections.
; Each labelled trial trains the local collection. Priorities are signed
; scores. Prices are credits for a measurement. Neither is a probability.
;
; All four experts have distinct names. Each carries a one-input rule
; tested in its own space. One affordable answer qualifies the expert.
; In a tie the earlier expert wins. A correct prediction earns one point
; and a wrong prediction loses two. The reference label is used only
; after selection. The result, changed priorities, balance and evidence
; are published as one desk record. This models a teaching exercise.
;
; Echo's rule needs a different observation. Detail exceeds the northern
; allocation. Prism wins, learns from its error, then loses to Watch.
; The southern desk can afford Detail throughout.
!(import! &self (library lib_transform))
(= (sky:try (expert $name $priority $cost $premises $claim) $data $allowance $incumbent)
   (if (<= $cost $allowance)
     (let* (($space (new-space))
            ($_ (add-atom $space $data))
            ($answers (collapse (transform $space $premises $claim))))
       (case $answers
          ((($out) (sky:better (choice $name $priority $cost $out) $incumbent))
           ($_ $incumbent))))
     $incumbent))
(= (sky:better $c none) $c)
(= (sky:better (choice $who $score $cost $out) (choice $last $best $priced $result))
  (if (> $score $best) (choice $who $score $cost $out) (choice $last $best $priced $result)))
(= (sky:best $list $reading $allowance)
  (foldl-atom $list none $acc $e (sky:try $e $reading $allowance $acc)))

(= (sky:experts)
   ((expert echo 99 1 (, (echo $id)) (orbit $id))
    (expert detail 98 12 (, (blink $id)) (resolved $id))
    (expert watch 3 2 (, (blink $id)) (watch $id))
    (expert prism 4 3 (, (blink $id)) (spectrum $id))))
(= (sky:update (expert $name $n $cost $src $out) $who $predicted $actual)
  (if (== $who $name)
    (let $next (if (== $predicted $actual) (+ $n 1) (- $n 2))
         (expert $name $next $cost $src $out))
    (expert $name $n $cost $src $out)))

(= (sky:learn $store $field)
  (collapse (transform $store
     (, (take (test $field $id $input $actual))
        (take (desk $field $credits $list $history))
        (let (choice $name $rank $cost $out) (sky:best $list $input $credits))
        (let $changed (map-atom $list $item (sky:update $item $name $out $actual)))
        (let $balance (- $credits $cost)))
     (desk $field $balance $changed (record $id $name $rank $cost $out $history)) $store)))

(= (sky:scores $store $field)
  (match $store (desk $field $_credits $list $_receipts)
     (map-atom $list $e (let (expert $name $n $_cost $_in $_out) $e ($name $n)))))
(= (sky:read $store $field) (match $store (desk $field $credits $_ $history) (balance $credits $history)))
!(bind! &sky (new-space))
!(let $rules (sky:experts) (add-atom &sky (desk north 6 $rules ())))
!(let $rules (sky:experts) (add-atom &sky (desk south 20 $rules ())))
!(add-atom &sky (test north t1 (blink vega) (watch vega)))
!(add-atom &sky (test south t2 (blink sirius) (resolved sirius)))
!(first-night (sky:learn &sky north))
!(sky:read &sky north)
!(learned (sky:scores &sky north))
!(add-atom &sky (test north t3 (blink deneb) (watch deneb)))
!(second-night (sky:learn &sky north))
!(sky:read &sky north)
!(add-atom &sky (test north t4 (blink altair) (watch altair)))
!(blocked (sky:learn &sky north))
!(sky:read &sky north)
!(waiting (collapse (match &sky (test north $t $_input $_reference) $t)))
!(south (sky:learn &sky south))
!(sky:read &sky south)
