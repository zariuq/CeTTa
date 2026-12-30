!(import-as! &self lean-terms out)
!(import! &self principle)
!(import-as! &self lib_lean lean)

; A monomorphic list of numbers is interpreted as List Nat. Identity
; motives eliminate into Prop. A Nat-valued motive needs Sort 1.
(= (reading:base)
   (quote (
      (Link Nat "Nat" () ())
      (Link zero "Nat.zero" () ())
      (Link succ "Nat.succ" () ())
      (Link Numbers "List" (0) (Nat))
      (Link Nil "List.nil" (0) (Nat))
      (Link Cons "List.cons" (0) (Nat))
      (Link Id "Eq" (One) ())
      (Link Refl "Eq.refl" (One) (Nat))
      (Link J "Eq.rec" (0 One) ())
      (Link (Elim Nat Id) "Nat.rec" (0) ())
      (Link (Elim Nat Nat) "Nat.rec" (One) ())
      (Link (Elim Numbers Id) "List.rec" (0 0) (Nat))
      (Link (Elim Numbers Numbers) "List.rec" (One 0) (Nat))
      (Link (Elim Numbers Nat) "List.rec" (One 0) (Nat)))))

; Expand a saved, transparent function at its own type. Changes to
; the live program are considered separately at each use of the proof.
(= (reading:local $sp $name)
   (let* (((($T $body)) (answers:values (reify (reading:definition $sp $name))))
          ((Elaborated $_inferred $term) (in $sp (type:elaborate $body)))
          ((Equal $_T) (in $sp (type:equal $T (Ref $name) $term))))
     (quote (Local $name $T $term))))
(= (reading:definition $sp $name)
   (match $sp (: $name (Definition $T $body)) (quote ($T $body))))
(= (reading:locals $sp $names)
   (let $defs (map-atom $names $name (reading:local $sp $name))
     (if (== (size-atom $defs) (size-atom $names))
       (union-atom (reading:base) $defs) (empty))))

(= (reading:links)
   (union-atom (reading:base) (quote (
      (Link (Reference times) "Measure.times" () ())
      (Link (Reference plus) "Measure.plus" () ())))))

; Match variables belong to this invocation. Moving the match under
; map-atom would ask all the named lemmas to share one proof.
(= (reading:lemma $sp ($key $name $target))
   (let $p (match $sp (: $key (Definition $_type $term)) $term)
      (quote (Claim $name $target $key $p))))
(= (reading:additions)
   (quote ((plus-zero "rightZero" "Measure.plusZero")
           (plus-succ "rightSucc" "Measure.plusSucc")
           (plus-comm "commutes" "Measure.comm"))))
(= (reading:lemmas $sp $rest)
   (map-atom (union-atom (reading:additions) $rest) $item (reading:lemma $sp $item)))

; Derive the method binders in a module containing just the relevant
; data declarations. The arithmetic examples need only Nat.
(= (reading:families)
   (let* (($extra (filter-atom (cdr-atom (type:declarations)) (: $key $_) (== $key Numbers)))
          ($source (cons-atom Source (map-atom $extra $decl (quote (Record $decl)))))
          ($m (module:install $source))
          ($names (cons-atom Nat (map-atom $extra (: $key $_) $key))))
     (map-atom $names $data (principle:derive $m $data 0))))

; The receiver pins its environment separately from the evidence.
; The sealed checker still checks all declarations from the beginning.
(= (reading:over $file $links $proofs)
   (let $text (out:receiver $file
          (Document "c30013d73931c1ec84df1c1e4d1d03341dcf041b301f02b2778c5619fbd9100b" 22656))
     (if (== (get-metatype $text) Grounded)
         (out:extend $text $links (reading:families) $proofs) $text)))

(= (reading:check $doc)
   (if (== (get-metatype $doc) Grounded)
      (lean:check-ndjson (lean:theory sealed) $doc) $doc))
