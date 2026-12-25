; Inspect the claim issued by the checker, not a reconstruction
; from the name of the theorem.
!(import-as! &self mm0kernel mm0)
!(import-as! &self holkernel hol)
!(import-as! &self megalodon mg)
!(bind! &theory (mm0:theory))
!(mm0:declare &theory (quote (sort wff (strict provable))))
!(bind! &proved (mm0:prove &theory
  (quote (theorem again ((var P wff)) (P) P)) ()
  (quote ((Mm0Row 1 (hyp 0) ()))) 1))
!(mm0:statement &proved)
!(mm0:same-declaration &proved (mm0:theorem &theory again))
!(mm0:prove &theory (quote (theorem wrong ((var P wff) (var Q wff)) (P) Q))
     () (quote ((Mm0Row 1 (hyp 0) ()))) 1)
!(mm0:theorem &theory wrong)

!(let $k (hol:kernel) (hol:sequent (hol:refl $k (v "x" (T "bool")))))

!(let $th (mg:new-theory custom)
   (let $_ (mg:parameter (mg:authority $th) "A" (Tp.prop))
     (let $body (Tm.named "A")
       (mg:statement (mg:prove (mg:use $th) "id" (Tm.imp $body $body)
                     (Pf.proofLam $body (Pf.hyp 0)))))))
