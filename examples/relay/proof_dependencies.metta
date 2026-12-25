; Which assumptions travel with this proof? Compare a concrete article,
; not the source theory's entire import list. No search in the target.
!(import! &self set)
!(import! &self article)
!(import! &self theory)

(= (used-rules $name $claim $proof)
   (case (article:usage $name $claim $proof 5000)
     (((Rules $labels) $labels)
      ($other $other))))

(= (compare-article $claim)
   (let $p (theory:article (theory:derive Aczel $claim 5000))
     (Uses (used-rules Aczel $claim $p)
       (map-atom (Common Foundation Aczel Compact HOTG) $target
         (At $target (theory:replay $target $claim $p 5000))))))

; Both proofs use reflexivity. Only the second names a decoration.
(= (reflexive-claim $x) (quote (proves (Reflexive $x) (Same $x $x))))
!(compare-article (reflexive-claim EmptySet))
!(compare-article (reflexive-claim (Decorate EmptySet EmptySet EmptySet)))

; A proof that actually uses decoration, and one that uses the common
; infinite set. The latter is not in the compact presentation.
!(compare-article (set:loop-claim EmptySet))
!(compare-article (quote (proves Initial (In EmptySet Infinity))))

; A proof with two local assumptions. Never interpret an assumption
; number as an inference ordinal, or a displayed list as authority.
!(let* (($q (set:no-self-members))
        ($p (theory:article (theory:derive Foundation $q 5000))))
   (Uses (used-rules Foundation $q $p)
         (theory:replay HOTG $q $p 5000)
         (theory:replay Aczel $q $p 5000)
         (used-rules Foundation (reflexive-claim EmptySet) $p)))
