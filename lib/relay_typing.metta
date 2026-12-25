!(import-as! &self inference il)

; Admit a finite set of typed constants. Each premise-free rule
; names exactly the supplied checked term and type.
(= (typing:extend (Bases $rules) (Given $name $term $T))
   (case (type:check $term $T)
     (((Checked $seen)
        (Bases (cons-atom (quote (Rule $name () () (Has $term $T) ())) $rules)))
      ($why (Declined $name $why)))))
(= (typing:extend (Declined $name $why) $row) (Declined $name $why))

(= (typing:application)
   (quote (Rule apply ((f 0) (a 0) (A 0) (B 1) (out 0))
            ((Has (Meta f) (Pi x (Meta A) (Meta B)))
             (Has (Meta a) (Meta A)))
            (Has (App (Meta f) (Meta a)) (Meta out))
            ((GExplicitSubstitution 0 3 1 4)))))

(= (typing:admit $bases)
   (case (foldl-atom $bases (Bases ()) $s $row (typing:extend $s $row))
     (((Bases $rs)
        (let $rules (cons-atom (typing:application) $rs)
          (il:admit (quote (Theory
            ((Nat 0) (zero 0) (succ 1) (App 2) ("Lam" 2) ("Pi" 2) ("Sigma" 2)
             (Bool 0) (Pair 2) (Id 3) (Refl 1) (Fst 1) (Snd 1))
            ((Has 2)) $rules)))))
      ($other $other))))

; Search is deliberately syntax directed. It does not repair mismatched
; written domains by assuming conversion. A successful discovery must
; still pass replay against the particular installed language.
(= (typing:compose $op $input)
   (case (Both $op $input)
     (((Both (Article $f (Pi x $dom (ctx $cod x)) $pf) (Article $a $domain $pa))
          (if (== $dom $domain)
            (let $result (ctx $cod $a)
              (quote (Article (App $f $a) $result
                       (By apply ($f $a $dom $cod $result) ($pf $pa)))))
            (CheckConversion $dom $domain)))
      ($other (Open $other)))))

(= (typing:discover $bases $term)
   (case $term
     (((App $f $a)
        (typing:compose (typing:discover $bases $f) (typing:discover $bases $a)))
      ($atom
        (foldl-atom $bases (Unresolved $atom) $prev (Given $name $x $type)
            (if (== $x $atom)
               (quote (Article $x $type (By $name () ()))) $prev))))))

(= (typing:compare $rules (Article $t $ty $proof))
   (Judgments (type:check $t $ty) (il:check $rules (quote (Has $t $ty)) $proof)))
