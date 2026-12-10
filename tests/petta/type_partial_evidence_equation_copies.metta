; The two held-copy occurrences have the same written value. Each carries
; the type known when its partial was made, A for the first and B for the
; second. After neither declaration is present, only the first can accept
; ev-later : A. The final observation is (typed-observed (9)).
(: ev-input A)
(: ev-later A)
(: ev-stage (-> $t $t Number Number))
(= (ev-stage $x $y $n) $n)
(= (plain-with-neighbour $v) (quote (ok $v)))
!(let $p (ev-stage ev-input) (add-atom &self (neighbor $p)))
!(plain-observed (collapse (plain-with-neighbour value)))
!(let $p (ev-stage ev-input) (add-atom &self (= (held-copy) $p)))
!(remove-atom &self (: ev-input A))
!(add-atom &self (: ev-input B))
!(let $p (ev-stage ev-input) (add-atom &self (= (held-copy) $p)))
!(remove-atom &self (: ev-input B))
!(written-copies (collapse (match &self (= (held-copy) $p) $p)))
!(typed-observed (collapse (let $p (held-copy) ($p ev-later 9))))
