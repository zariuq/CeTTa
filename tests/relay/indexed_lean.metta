; This is a true statement. It does not mention map.
!(bind! &smaller (quote
   (Pi A (Sort 0) (Pi n Nat (Pi v (Vec A n)
       (Id Nat (Ref rec.length A n v) n))))))
!(bind! &witness (quote (fn A (fn n (fn v (Ref rec.length-is-index A n v))))))
!(bind! &short (cells:export &m &witness &smaller &indexed))
!(let $doc &short
   (if (== (get-metatype $doc) Grounded)
      (lean:check-ndjson (lean:theory sealed) $doc) $doc))
!(car-atom (cells:export &m &witness &claim &indexed))

; The name of a statement supplied by this article is never a
; destination in the receiver.
!(let* (($text (document:text &indexed)) ($t &proof) ($T &claim))
   (out:from-module &m $text (cells:links) (Has $t $T) "expanded"))

; An opaque proof does not travel as if it were a definition.
!(cells:export &m (quote (Ref rec.length.Nil))
   (quote (Pi A (Sort 0) (Id Nat (Ref rec.length A zero (Nil A)) zero))) &indexed)
!(let (Residual $why $_asked) (cells:export &m (quote (Ref not-a-length)) &claim &indexed)
   (Residual $why))
!(let $doc &short $doc)
