; One method, two independent observations. Neither reader compiles a
; comparison image. A question holds closed scoped equations, the caller's
; intended function and the actual register plan, never the expected result.
!(import-as! &self conversion conv)
!(bind! &theory (quote (Source
    (Record (= (reading $x) (+ $x 3)))
    (Record (= (sum-observations $n $total)
      (if (<= $n 0) $total (sum-observations (- $n 1) (+ (reading $n) $total))))))))
!(bind! &decl (module:install &theory))
!(bind! &work (new-space))
!(let (Source (Record $r) (Record $s)) &theory
  (let $_ (add-atom &work $r) (add-atom &work $s)))
!(bind! &f (fn n (sum-observations n 0)))
!(bind! &method (in &work (method:prepare &f)))
!(bind! &article (IntegerRegion (module:scoped &decl) &f (method:plan &method)))

(= (review $question)
   (case (conv:audit host:integer-region "integer" (cons-atom $question ()))
      (((Audited $reader ((Receipt $id $verdict))) $verdict)
       ($other $other))))

!(in &work (method:check &f (method:plan &method)))
!(review &article)
!(in &work (App &method 20))

; The statement has changed. Success about &article cannot change with it.
!(let (IntegerRegion $rows $fn $plan) &article
    (review (IntegerRegion $rows (fn n (sum-observations n 1)) $plan)))

; Changing the live implementation instead invalidates use, not the
; historical claim. Applying a stale method follows the live source.
!(remove-atom &work (= (reading $x) (+ $x 3)))
!(add-atom &work (= (reading $x) (+ $x 7)))
!(in &work (method:valid &method))
!(in &work (App &method 20))
!(review &article)
