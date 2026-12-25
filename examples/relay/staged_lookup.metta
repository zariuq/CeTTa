; Select an entry in two ways. The index is a number and a witness
; for this length; False is the value at position one, not a refusal.
!(import! &self vector-index (at-tuple at-vector exclude-length first-index
                              next-index run-stage-vector stage-vector
                              transport-tuple))
!(import! &self stage)
!(import! &self vectors (Cons end Nil))
!(Ref at-vector Bool (succ (succ zero))
   (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool)))
   (Pair (succ zero) end))

; Assemble code for packing and lookup. Keep the application visible.
!(type:normal
  (Ref stage-vector (quote Bool) (quote (succ (succ zero)))
    (quote (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool))))
    (quote (Ref next-index (succ zero) (Ref first-index zero)))))
!(type:normal
  (Ref run-stage-vector (quote Bool) (quote (succ (succ zero)))
    (quote (Cons Bool (succ zero) True (Cons Bool zero False (Nil Bool))))
    (quote (Ref next-index (succ zero) (Ref first-index zero)))))

; The last pair needs a dependent type. The elaborator inserts Ann
; inside the literal. Inspect its subject before executing it.
!(bind! &read (stage:build (quote (Ref at-tuple))
  (quote (Bool (succ (succ zero)) (Pair True (Pair False end)) (Pair (succ zero) end)))))
!(case (stage:materialize &read)
    (((Staged (quote (App $fn (Ann $type $subject))) Bool) (Ascribed $subject))
     ($other $other)))
!(stage:run &read)

; The same pair is not an index into a shorter vector.
!(case (stage:build (quote (Ref at-tuple))
    (quote (Bool (succ zero) (Pair True end) (Pair (succ zero) end))))
  (((NotStaged (Rejected $why $term)) (Refused $why))
   ($else $else)))

; Check the negative observer itself, challenge it with the wrong
; reflexivity witness, then transport a real tuple by reflexivity.
!(type:infer (Ref exclude-length))
!(type:normal (Ref exclude-length (quote zero) (quote (Refl zero))))
!(type:normal (Ref transport-tuple Bool (succ zero) (succ zero) (Refl (succ zero)) (Pair True end)))
