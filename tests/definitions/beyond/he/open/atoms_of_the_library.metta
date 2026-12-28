; Library declarations are visible alongside local declarations.
!(match &self (: Error $t) $t)
(: LocalTag MyMark)
(: Error AnotherType)
!(match &self (, (: LocalTag MyMark) (: Error $t)) $t)
!(match &self (: + $t) $t)
!(match &self (: id $t) $t)
!(match &self (@doc first-from-pair $d $ps $r) doc)
!(match &self (= (first-from-pair $p) $body) equation)
