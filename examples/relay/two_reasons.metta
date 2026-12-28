; The same equation has two independent ways to justify it.
; Across an edit, ask which proof still checks before using its answer.
!(import! &self interface)
!(import! &self reasons)

!(bind! &left  (quote (Record (: left  (Definition Nat zero)))))
!(bind! &right (quote (Record (: right (Definition Nat zero)))))
!(bind! &one   (quote (Record (: right (Definition Nat (succ zero))))))
!(bind! &const (quote (Record (: f (Definition (Pi x Nat Nat) (fn x zero))))))
!(bind! &identity (quote (Record (: f (Definition (Pi x Nat Nat) (fn x x))))))

!(bind! &start (module:install (Source &left &right &const)))
!(bind! &new-function (module:install (Source &left &right &identity)))
!(bind! &new-input (module:install (Source &left &one &const)))
!(bind! &both (module:install (Source &left &one &identity)))

!(bind! &goal (quote (Has (Refl (Ref f (Ref left)))
    (Id Nat (Ref f (Ref left)) (Ref f (Ref right))))))
!(bind! &by-function (interface:translate-one &start &goal (quote (Using (f))) 400000))
!(bind! &by-inputs (interface:translate-one &start &goal (quote (Using (left right))) 400000))

(= (explanation $path)
   (let (Translation $id $ss $src $dst $article) $path
      (Needed (foldl-atom $ss () $names (Slot $name $role $type)
         (case $role
           (((Visible $body) (union-atom $names (cons-atom $name ())))
            ($other $names))))
        (Unchanged (== $src $dst))
        (Replayed (== $path (interface:replay &start &goal $path 400000))))))

(= (survival $m)
   (map-atom (&by-function &by-inputs) $path
     (car-atom (interface:carry &start $m &goal $path 400000))))

!(explanation &by-function)
!(explanation &by-inputs)
!(NewFunction (survival &new-function))
!(NewInput (survival &new-input))
!(BothChanged (survival &both))

; Find the alternatives without naming either set. A page reports
; unfinished work, not a promise of a further proof.
(= (show-reasons (Page $rows $status))
   (Page (map-atom $rows $row
      (case $row (((Reason $names $p) (Via $names)) ($other $row)))) $status))
!(bind! &front (reasons:search &start &goal 400000))
!(show-reasons (take &front 1))
!(show-reasons (take &front 1))
!(show-reasons (take &front 8))
