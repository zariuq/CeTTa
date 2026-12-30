; Source capture is separate from evaluation and scope admission. The active
; document reader owns source syntax. Every form has its own variable inventory;
; references preserve co-occurrence, not process-local variable identifiers.
; restore returns an owned opaque SourceSyntax value. write checks that the
; current reader reads the rendered text back to the same captured document.
(: syntax:read (-> %Undefined% %Undefined%))
; (syntax:read-in NAME TEXT): the atoms the presentation NAME, compiled into the
; executable, builds from TEXT, unevaluated, as one expression.
(: syntax:read-in (-> %Undefined% %Undefined% %Undefined%))
(: syntax:restore (-> %Undefined% %Undefined%))
(: syntax:freeze (-> %Undefined% %Undefined%))
(: syntax:write (-> %Undefined% %Undefined%))
; Conservative PeTTa intrinsic head classification. False is not purity evidence.
(: syntax:intrinsic-head? (-> %Undefined% %Undefined%))
; (syntax:intrinsic-head? LANGUAGE WORD) asks the same of petta or relay, whichever
; of them runs. True for relay also means a judgment, an eliminator or a binder.
(: syntax:intrinsic-head? (-> %Undefined% %Undefined% %Undefined%))
; (syntax:inert? ATOM) is true if no part of ATOM is a call where it is asked:
; evaluating ATOM, or any part of it, runs nothing. ATOM itself is not
; evaluated. A variable in it is not looked into.
(: syntax:inert? (-> Atom Bool))
