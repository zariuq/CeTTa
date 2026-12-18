; Declare a language in a Space: an object binder, application,
; an evaluation policy and one contextual rule. Change only the policy.
!(bind! &L (new-space))
!(add-atom &L (: Lang (AbtSignatures (AbtNames (SymbolPrefix "?")) (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body))) (AbtSignature Use (Fields fn arg) Bind0))))
!(add-atom &L (: (Strategy Use) (seq fn)))
!(add-atom &L (= (Use (Abs ?x (ctx $body ?x)) $arg) (run (ctx $body $arg))))
!(in &L (Use (Abs ?y (Pair ?y ?y)) (amb red blue)))
!(remove-atom &L (: (Strategy Use) (seq fn)))
!(add-atom &L (: (Strategy Use) (seq fn arg)))
!(in &L (Use (Abs ?y (Pair ?y ?y)) (amb red blue)))
