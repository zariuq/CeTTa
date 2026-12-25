!(import-as! &self mutual block)
!(bind! &spec (quote ((Data tree Tree ((leaf ()) (node ((List Tree))))) (ListOf forest Tree nil cons))))
!(bind! &m (module:install (block:elaborate Kind Syntax &spec)))
!(module:query &m (quote (type:infer (node (cons leaf nil)))))
!(module:query &m (quote (type:infer (node leaf))))
; The node contributes one and each immediate child contributes one.
!(module:query &m (quote (type:normal
  (IndG Syntax (Params) (fn kind (fn t Nat))
     (Cases (Case leaf (succ zero))
            (Case node (fn kids (fn n (succ n))))
            (Case nil zero)
            (Case cons (fn x (fn tail (fn nx (fn rest (succ rest)))))))
     (Indices tree) (node (cons leaf (cons leaf nil)))))))
!(module:install (block:elaborate Kind Syntax
    (quote ((Data tree Tree ((bad ((Pi arg Tree Nat)))))))))
!(block:elaborate Kind Syntax (quote ((Data tree Tree ((bad ((List Tree))))))))
