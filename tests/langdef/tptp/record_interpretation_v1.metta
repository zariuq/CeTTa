; The same record is data during selection. It becomes a call only in
; the Space supplied to tptp:evaluate. Both occurrences must survive.
!(import! &self (library lib_tptp))
(= (fof $name $role $formula) host)
(= (p $x) unintended)
!(bind! &target (new-space))
!(add-atom &target (= (fof $name $role $formula) target))

(= (observe-records $records)
   (RecordInterpretationV1
     (tptp:select-family fof $records)
     (tptp:select-family cnf $records)
     (tptp:select-name a $records)
     (tptp:select-role axiom $records)
     (tptp:record-statistics $records)
     (tptp:evaluate &self $records)
     (tptp:evaluate &target $records)))
!(observe-records (tptp:read-text "fof(a,axiom,p(q)).fof(a,axiom,p(q))."))
