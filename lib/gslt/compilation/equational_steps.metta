; Finite presentations by contractions. Read both sides with the same
; formation and binding evidence as rewrites. The admitted roots discard
; a pair of inverse layers, a repeated argument or a redundant bag item.
; Their normal form is obtained by visiting children and then the root.
; The entire traversal is a family of ordinary space transforms.

(= (normalize:definitions $j LNil) LNil)
(= (normalize:definitions $j (LCons (dinference $name $context $ps (judgment $h $args)) $rest))
   (let $more (normalize:definitions $j $rest)
     (if (== $j $h) (LCons ($ps $args) $more) $more)))
(= (normalize:diagonal $j $ordinary)
   (case (normalize:definitions $j $ordinary)
     (((LCons (LNil (LCons (fvar $x) (LCons (fvar $x) LNil))) LNil) True)
      ($_ False))))

; A family is admitted by shape, independently of constructor spellings.
; Every overlap of f(f(-)) contracts to the same term. A diagonal deletes
; an equal copy. Erasing a marked member in the presence of a second
; member preserves the distinction between an empty and a nonempty bag.
(= (normalize:law $ordinary (EquationInstance $sort $views $a $b $conditions $_))
   (case ($a $b $conditions)
     ((((form (LCons (token $f) (LCons (form (LCons (token $f) (LCons (token $x) LNil))) LNil)))
        (token $x) LNil)
       (Contraction $f $a $b))
      (((form (LCons (token $f) (LCons (token $x) (LCons (token $y) LNil)))) (token $x)
        (LCons (form (LCons (token "relation") (LCons (token $j) (LCons $_sorts (LCons (token $x) (LCons (token $y) LNil)))))) LNil))
       (if (normalize:diagonal (parse $j) $ordinary)
           (Contraction $f (gslt:binary-form $f $b $b) $b)
           (gslt:bad "a diagonal contraction needs exactly the reflexive instances" $j)))
      (((form (LCons (token $h) (LCons (token $x) (LCons (form (LCons (token $zero) LNil)) (LCons $tail LNil)))))
        (form (LCons (token $h) (LCons (token $x) (LCons $tail LNil)))) LNil)
       (case $tail
         (((form (LCons (token "@rest") (LCons (token $r) LNil))) (Contraction $h $a $b))
          ($_ (gslt:bad "the two sides need the same bag remainder" $a)))))
      ($_ (gslt:bad "the equation needs a compatible presentation" ($a $b))))))
(= (normalize:instances $ordinary LNil $more) $more)
(= (normalize:instances $ordinary (LCons $instance $rest) $more)
   (LCons (normalize:law $ordinary $instance) (normalize:instances $ordinary $rest $more)))
(= (normalize:read $lang $ordinary LNil) LNil)
(= (normalize:read $lang $ordinary (LCons $law $rest))
   (case (gslt:law-readings $lang LNil $law)
     (((Alternatives $cases LNil) (normalize:instances $ordinary $cases (normalize:read $lang $ordinary $rest)))
      ((gslt:refused $why $where) (gslt:bad $why $where)))))
(= (normalize:heads LNil) LNil)
(= (normalize:heads (LCons (Contraction $head $_ $_1) $more))
   (LCons $head (normalize:heads $more)))

; One key is the whole value. An unrelated redex in the same room must
; never prevent this continuation from returning.
(= (normalize:check $laws $i $tests $lines)
   (case $laws
     ((LNil (LCons ("return" (gslt:format "(take (ready $whole $whole $k)){} (make (* (@apply $k $whole)))" $tests)) $lines))
      ((LCons (Contraction $_ $a $b) $rest)
       (let* (($tokens (gslt:step-tokens $a LNil))
              ($e (gslt:unused-binder-name "e" $tokens))
              ($resume (OpeningName "$k" (gslt:unused-binder-name "$k_" $tokens)))
              ($whole (OpeningName "$whole" (gslt:unused-binder-name "$whole_" $tokens)))
              ($lhs (gslt:localize $whole (gslt:localize $resume $a)))
              ($rhs (gslt:localize $whole (gslt:localize $resume $b)))
              ($left (gslt:transform-text (gslt:binder-form $e (gslt:focus-term $e $lhs))))
              ($right (gslt:transform-text (gslt:binder-form $e (gslt:focus-term $e $rhs))))
              ($body (gslt:format "(take (ready $whole {} $k)) (make (ready {} {} $k))" $left $right $right)))
         (normalize:check $rest (+ 1 $i) (gslt:format "{} (absent (ready $whole {} $k))" $tests $left)
           (LCons ((gslt:format "law{}" $i) $body) $lines)))))))

(= (normalize:fields $n $prefix)
   (if (== $n 0) "" (gslt:format " (@apply {}{} e){}" $prefix $n (normalize:fields (- $n 1) $prefix))))
(= (normalize:children $n $last)
   (if (== $n 0) $last (gslt:format "(simplify $a{} (b{}. (@ {})))" $n $n
                            (normalize:children (- $n 1) $last))))
(= (normalize:constructor $label $n)
   (let* (($result (gslt:format "(e. ({}{}))" $label (normalize:fields $n "b")))
          ($check (gslt:format "(ready {} {} $k)" $result $result)))
     (gslt:format "(take (look $original (e. ({}{})) $k)) (make {})"
       $label (normalize:fields $n "$a") (normalize:children $n $check))))
(= (normalize:bag $head $tag $guard $empty)
   (let* (($p (gslt:format "(e. ({} (@apply x e) (@rest (@apply r e))))" $head))
          ($body (gslt:format "(take (look $original (e. ({} (@apply $part e) (@rest (@apply $tail e)))) $k)){} (make (simplify $part (x. (@ (simplify $tail (r. (@ (ready {} {} $k))))))))"
                     $head $guard $p $p)))
     (LCons ((str:concat "member." $tag) $body)
       (if $empty (LCons ((str:concat "empty." $tag) (normalize:constructor $head 0)) LNil) LNil))))
; After entering a binder, a projected local may have arbitrarily many
; nested projections. Its whole spine stays neutral. Inspect only the
; constructor arities of this signature and the two binding shapes.
(= (normalize:arities LNil) LNil)
(= (normalize:arities (LCons (grule $_ $_1 $params $_2 $_3) $rest))
   (LCons (gslt:length $params) (normalize:arities $rest)))
(= (normalize:shapes LNil) "")
(= (normalize:shapes (LCons $n $ns))
   (gslt:format " (absent (look $p (e. ($f{})) $k)){}"
     (normalize:fields $n "$a") (normalize:shapes $ns)))
(= (normalize:neutral $terms)
   (gslt:format "(take (look $p $p $k)) (absent (look $p (e. (x. (@apply $q e x))) $k)) (absent (look $p (e. ($h (@rest (@apply $tail e)))) $k)){} (make (* (@apply $k $p)))"
     (normalize:shapes (gslt:dedup (normalize:arities $terms)))))
(= (normalize:lines $prefix $terms $laws)
   (gslt:step-lines (str:concat $prefix "normalize.")
     (LCons ("neutral" (normalize:neutral $terms))
      (gslt:append (gslt:tuple-list (
       ("enter" "(take (focus $s $p $k)) (make (simplify $p (p. (@ (redex $s p (v. (@ (simplify v $k))))))))")
       ("visit" "(take (simplify $p $k)) (make (look $p $p $k))")
       ("free" "(take (look $original (e. ((Free $t) $x)) $k)) (make (* (@apply $k (e. ((Free $t) $x)))))")
       ("open" "(take (look $original (e. (v. (@apply $p e v))) $k)) (make (simplify (pair. (@apply $p (@apply pair (a. (b. a))) (@apply pair (a. (b. b))))) (r. (@ (* (@apply $k (e. (v. (@apply r (pick. (@apply pick e v)))))))))))")
     )) (normalize:check $laws 0 "" (gslt:dedup (gslt:fold-rules normalize:constructor normalize:bag True $terms))))) LNil))
