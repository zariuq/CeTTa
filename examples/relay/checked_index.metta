; Compile the same scoped source along two routes. The optional receipt
; concerns the three supplied objects, not this run's numerical answers.
!(import-as! &self "index_lower.metta" index)
!(import-as! &self conversion conv)

!(bind! &guard (fn i (if (< i 0) 0 (if (< i 2) 1 0))))
!(bind! &method (method:prepare &guard))
!(bind! &target (index:lower &guard))
!(bind! &region (IntegerRegion (ScopedRecords) &guard (method:plan &method)))

!(method:plan &method)
!(Assembly &target)
!(map-atom (-1 0 1 2) $i (App &method $i))
!(index:lower (fn i (if (< i 2) 1 0)))

(= (judge-index $program)
   (let $item (IndexLowering &region $program)
     (case (conv:audit host:integer-region "integer" (cons-atom $item ()))
       (((Audited $reader ((Receipt $id $verdict))) $verdict)
        ($other $other)))))
!(judge-index &target)
; At -1 the signed instruction would disagree. It is data only.
!(judge-index (quote (TProg () ((1 TyU64 0))
    (TSeq (TInstr (TCmp CondSlt TyU64 2 1 (OpImm 2))) (TReturn 1 2)))))
