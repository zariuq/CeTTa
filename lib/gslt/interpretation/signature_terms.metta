; Constructor data shared by the article reader and place observations.
(= (signature:telescope $bound $scope LNil LNil $result)
   (gslt:format "(result {})" (gslt:transform-sort-term $result $bound $scope)))
(= (signature:telescope $bound $scope (LCons $name $names) (LCons $type $types) $result)
   (let* (($v (gslt:transform-name (some $name) $scope))
          ($domain (gslt:transform-sort-term $type $bound $scope))
          ($body (signature:telescope (LCons $name $bound) (LCons $v $scope) $names $types $result)))
     (gslt:format "(Pi {} ({}. {}))" $domain $v $body)))

(= (signature:terms LNil $text) $text)
(= (signature:terms (LCons (grule $label $sort $fields $law $notation) $more) $text)
   (let $body (case $law
          (((indexed $names $types $result)
            (gslt:format "{}(telescope {} {})\n" $text (repr $label)
              (signature:telescope LNil LNil $names $types $result)))
           ($other
            (gslt:transform-congruence-ports LNil $label 0 $fields
              (gslt:format "{}(result-sort {} {})\n" $text (repr $label) (repr $sort))))))
     (signature:terms $more $body)))
