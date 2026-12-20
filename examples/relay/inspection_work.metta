; Ignore a second answer but request the very same child twice.
; The checked family can share its evidence, not the live calls.
!(import! &self relay_inspection_order)
!(bind! &base (module:install (quote (Source (Record (: hidden (Opaque Nat zero)))))))
!(bind! &doc (quote (Source
    (Record (: rec.f (Pi x Nat Nat)))
    (Record (= (rec.f zero) zero))
    (Record (= (rec.f (succ $k)) (App (App (fn x Nat (fn y Nat x)) (rec.f $k)) (rec.f $k)))))))

!(bind! &i (inspect:install &base Nat &doc))

!(bind! &m (inspect:module &i))
!(module:query &m (quote (type:check
  (Inspections.rec.f.succ zero Inspections.rec.f.zero)
  (Inspections.rec.f (succ zero)))))
!(module:query &m (quote (type:check
  (Inspections.rec.f.succ (Ref hidden) Inspections.rec.f.zero)
  (Inspections.rec.f (succ (Ref hidden))))))
!(module:query &m (quote (type:check (Ref rec.inspect.rec.f (succ (Ref hidden)))
  (Inspections.rec.f (succ (Ref hidden))))))
!(inspect:read &i (quote ((succ (Ref hidden)))))
!(inspect:read &i (quote ((succ (succ zero)))))
!(inspect:unfold (inspect:read &i (quote ((succ zero)))))
!(bind! &large (foldl-atom (range-atom 0 30) zero $n $j (succ $n)))
!(bind! &report (inspect:read &i (cons-atom &large ())))
!(inspect:count &report)

; The root is visit zero. A change in willingness to answer after
; the first consultation can distinguish the following two visits.
; They use the same path but occur over a billion entries apart.
!(bind! &index (inspect:index &report))
!(inspect:at &index 1)
!(inspect:at &index 1073741824)
!(inspect:at &index 2147483647)
