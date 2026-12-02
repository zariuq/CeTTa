; head-apart (lib/host_terms.metta) as a generic test component of rulec's C target:
; two rules whose left sides unify (cover-paren and cover-other) are shown exclusive
; by head-apart, so Cover compiles deterministically (0 nondet) and agrees with PeTTa.
(gslt-presentation-v1 GsltCHeadApartV1
  (signature
    (operator head-apart 2)
    (operator gslt:head-apart 1)
    (operator car-atom 1)
    (operator oslf-external-relation-decl-v1 2)
    (operator oslf-external-relation-modes-v1 2)
    (operator metta-equation 2)
    (operator if 3)
    (operator == 2)
    (operator empty 0)
    (operator quote 1)
    (operator Cover 2)
    (operator Paren 1)
    (operator Paren 0)
    (operator Atom 1)
    (operator Call 2)
    (operator WasParen 1)
    (operator WasOther 1)
    (operator A 0)
    (operator B 0))
  (equations)
  (rewrites
    (rule head-apart-capability (head (oslf-external-relation-decl-v1 head-apart 2)) (body))
    (rule head-apart-modes (head (oslf-external-relation-modes-v1 head-apart "11")) (body))
    (rule head-apart-petta
      (head (metta-equation (gslt:head-apart (head-apart ?a ?b))
                            (if (== (car-atom ?a) (car-atom ?b)) (empty) (quote (head-apart ?a ?b)))))
      (body))
    (rule cover-paren
      (head (Cover (Paren ?x) (WasParen ?x)))
      (body))
    (rule cover-other
      (head (Cover ?e (WasOther ?e)))
      (body (head-apart ?e (Paren))))))
