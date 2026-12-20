; A library fault keeps its error payload as data: in HE an Error argument
; of an undeclared constructor would replace the whole fault, and an error
; passed by value would replace the call before its Error branch runs.
!(import! &self ../../lib/lib_bnf.metta)
!(import! &self ../../lib/lib_tptp.metta)
!(import! &self ../../lib/lang.metta)
!(collapse (bnf:text 42))
!(collapse (bnf:text "ok"))
!(collapse (tptp:admit-or-propagate parse "p" "c" (Error src msg)))
!(collapse (tptp:admit-include-resolution-result (Error src msg)))
!(collapse (lang-internal:repl-results (Error call boom)))
