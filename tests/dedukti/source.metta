; The reader of Dedukti's files (lib/dk_source.metta) is there in HE as in PeTTa. A text has one answer: it is checked, or
; it stops at an entry that is wrong, or it goes wrong behind so many bytes.
!(import! &self (library dk_source))
!(bind! &parser (new-state none))
!(let* (($parser (dk:source-parser)) ($_state (change-state! &parser $parser))) made)
(= (said $text)
   (let* (($session (dk:tcalc)) ($parser (get-state &parser)) ($answer (dk:read-text $session $parser $text)))
     (case $answer (((dk:checked $_last) checked) ((dk:parse-failed (ParserRejectedV1 $_character $byte $_words)) (wrong $byte))
                    ($_ $answer)))))
!(said "A : Type. a : A. def f : A -> A. [x] f x --> x. #ASSERT f a == a.")
!(said "A : Type. B : Type. a : A. #ASSERT a : B.")
!(said "A : Type.\na A.")
!(said "A : Type. a : é.b.")
!(let* (($parser (get-state &parser)) ($_closed (langdef:close-parser $parser))) closed)
