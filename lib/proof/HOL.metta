; Sequents in the HOL Light kernel. Context union, removal and comparison
; identify alpha-equivalent terms. Identity in the beta premise is exact.
(= (contexts $p $q) (Union (Hypotheses $p) (Hypotheses $q)))
(= (derive (Refl $t)) (Sequent NoHyps (Equal $t $t)))
(= (derive (Assume $p))
   (Require (Boolean $p) (Sequent (Singleton $p) $p)))

(= (derive (Trans $p $q))
   (Require (Alpha (Right $p) (Left $q))
     (Sequent (contexts $p $q) (Equal (Left $p) (Right $q)))))

(= (derive (MkComb $f $x))
   (Require (Applicable (Right $f) (Right $x))
     (Sequent (contexts $f $x)
       (Equal (App (Left $f) (Left $x)) (App (Right $f) (Right $x))))))

(= (both-sides $p $f) (MapSides $p (proof:scope Side $f)))
(= (derive (Abs $v $p))
   (Require (Variable $v)
     (Require (Equation $p)
       (Require (Fresh $v (Hypotheses $p))
         (Sequent (Hypotheses $p)
           (both-sides $p (|-> ($side) (Lambda $v $side))))))))

(= (derive (Beta $t))
   (let $fn (Function $t)
     (Require (Identical (Binder $fn) (Argument $t))
       (Sequent NoHyps (Equal $t (Body $fn))))))

(= (derive (EqMp $p $q))
   (Require (Alpha (Left $p) (Conclusion $q))
     (Sequent (contexts $p $q) (Right $p))))

(= (discharge $p $q) (Remove (Conclusion $q) (Hypotheses $p)))
(= (derive (Deduct $p $q))
   (Sequent (Union (discharge $p $q) (discharge $q $p))
            (Equal (Conclusion $p) (Conclusion $q))))

; Each substitution acts on the entire sequent.
(= (on-sequent $p $f)
   (Sequent (Image (Hypotheses $p) (proof:scope Tm $f)) ($f (Conclusion $p))))
(= (derive (Inst $theta $p))
   (Require (Typed $theta) (on-sequent $p (|-> ($t) (Substitute $theta $t)))))
(= (derive (InstType $theta $p))
   (on-sequent $p (|-> ($t) (SubstituteType $theta $t))))
