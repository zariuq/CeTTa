; Use the ordinary running vector program and the proof it checks.
!(include "../length_after_map.metta")
!(import-as! &self lean-terms out)
!(import-as! &self lib_lean lean)

; Interpret data at Type, the equality motive at Prop. The lengths
; in the declaration, constructor and recursor stay explicit.
(= (cells:links)
   (quote ((Universe 0 One)
           (Link Nat "Nat" () ())
           (Link zero "Nat.zero" () ())
           (Link succ "Nat.succ" () ())
           (Link Vec "Indexed.Cells" () ())
           (Link Nil "Indexed.Cells.empty" () ())
           (Link Cons "Indexed.Cells.push" () ())
           (Link Id "Eq" (One) ())
           (Link Refl "Eq.refl" (One) (Nat))
           (Link J "Eq.rec" (0 One) ())
           (Link (Elim Vec Id) "Indexed.Cells.rec" (0) ())
           (Link (Elim Vec Nat) "Indexed.Cells.rec" (One) ())
           (Link (Elim Vec Vec) "Indexed.Cells.rec" (One) ()))))

(= (cells:export $m $t $T $file)
   (let $text (out:receiver $file
           (Document "1f194ddbaf1a704ce56458a18c26e21739d54e9509e7d390a00184ded6b43bb9" 15855))
      (if (== (get-metatype $text) Grounded)
          (out:from-module $m $text (cells:links) (Has $t $T) "Indexed.lengthAfterMap") $text)))

!(bind! &article (cells:export &m &proof &claim &indexed))
!(let $doc &article
   (if (== (get-metatype $doc) Grounded)
      (lean:check-ndjson (lean:theory sealed) $doc) $doc))
