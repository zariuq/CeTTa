; Beta reduction under a lambda. The function body may use both its own
; parameter and the outer one. Its argument can use only the outer one.
(: beta-under (-> Atom Atom))
(= (beta-under
      (lam (App (lam (ctx $body (idx 1) (idx 0))) (ctx $arg (idx 0)))))
   (lam (ctx $body (idx 0) (ctx $arg (idx 0)))))

; Read the very equation we just installed as the pattern and template of
; both a non-consuming query and a consuming transformation.
!(bind! &terms (new-space))
!(add-atom &terms (lam (App (lam (Pair (idx 1) (idx 0))) (tag (idx 0)))))
!(beta-under (lam (App (lam (Pair (idx 1) (idx 0))) (tag (idx 0)))))
!(let ($pattern $template)
      (match &self (= (beta-under $lhs) $rhs) ($lhs $rhs))
      (match &terms $pattern $template))
!(get-atoms &terms)
!(let ($pattern $template)
      (match &self (= (beta-under $lhs) $rhs) ($lhs $rhs))
      (reflect (transform &terms (take $pattern) $template)))
!(get-atoms &terms)

; A body that omits its dependency on the outer variable cannot match.
!(count (reify (unify (lam (lam (ctx $body (idx 0))))
                       (lam (lam (idx 1))))))

; A retained equation still opens both binders after the live rule changes.
!(import! &self tmetta)
!(let* (($world (equations:snapshot &self))
        ($term (hold (lam (App (lam (Pair (idx 1) (idx 0))) (tag (idx 0))))))
        ($_ (transform &self (take (= (beta-under $lhs) $rhs)) (= (beta-under $lhs) edited)))
        ($live (beta-under $term))
        ($past (equations:reduce $world (beta-under $term))))
   (Report $live $past))
