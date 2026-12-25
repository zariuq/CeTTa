!(import! &self readiness (preferReady prepared-correct preparedChoice
                           readiness))
!(import! &self direction (Right))
!(import-as! &self mathematics math)
!(import! &self effects (AskFor chainProgram Choose Program Return))
!(import! &self consult)
!(import! &self adaptive)

; Two reports are ready. Which will still be ready if the caller
; attaches a follow-up that requests confirmation for nonzero reports?
(: Job (Definition (Sort 0) (Program Nat (fn i Nat Nat) Nat)))
(: immediate (Definition (Pi x Nat (Ref Job))
    (fn x (Return Nat (fn i Nat Nat) Nat x))))
(: confirm (Definition (Pi x Nat (Ref Job))
    (fn x (IndG Nat (Params) (fn n (Ref Job))
      (Cases (Case zero (Ref immediate zero))
             (Case succ (fn n (fn ih
               (AskFor Nat (fn i Nat Nat) Nat (succ n) (Ref immediate))))))
      (Indices) x))))
(: twoReports (Definition (Ref Job) (Choose Nat (fn i Nat Nat) Nat
    (Ref immediate zero) (Ref immediate (succ zero)))))

!(bind! &m (math:freeze))
!(bind! &chooser (quote (Ref preferReady Nat (fn i Nat Nat) Nat)))
!(bind! &job (adaptive:start &m (quote (Ref twoReports))))
!(bind! &page (consult:pull &job Unbounded))
!(consult:describe &page)
!(adaptive:suggest &page &chooser)
!(work:cancel &job)

; Retain the relevant right-hand value before seeing the caller.
!(bind! &status
   (let (Normal $T $s)
        (type:normal (Ref readiness Nat (fn i Nat Nat) Nat (Ref immediate (succ zero)))) $s))
!(let $s &status $s)
!(let $s &status
   (type:normal (Ref preparedChoice Nat (fn i Nat Nat) Nat $s Nat (Ref confirm))))
!(let $s &status
   (type:normal (Ref preparedChoice Nat (fn i Nat Nat) Nat $s Nat (Ref immediate))))

; Compare against full sequencing, including the still-open request.
!(bind! &p (quote (Ref chainProgram Nat (fn i Nat Nat) Nat Nat (Ref twoReports) (Ref confirm))))
!(bind! &after (adaptive:start &m &p))
!(bind! &fork (consult:pull &after Unbounded))
!(consult:describe &fork)
!(adaptive:suggest &fork &chooser)
!(adaptive:replay &m &p (quote ((Chose 0 Right))))
!(adaptive:audit &m &p (quote ((Chose 0 Right))) &chooser)
!(consult:choose &after &fork (adaptive:suggest &fork &chooser))
!(consult:pull &after Unbounded)

; This proof used induction on arbitrary programs, not a check of these
; two ground examples. Instantiate it for this particular substitution.
!(type:normal
  (Ref prepared-correct Nat (fn i Nat Nat) Nat Nat
       (Ref immediate zero) (Ref immediate (succ zero)) (Ref confirm)))
