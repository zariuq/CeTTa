; Compile a page of syntax to a program that derives the trees of its texts
; from their characters. lib/gslt/compilation/texts.metta says how.
;
;   (gslt:compile-texts SYNTAX)      the program, or (gslt:invalid WHY WHAT) for malformed input
;   (gslt:text-plan SYNTAX)          also exposes (gslt:no-reading DECLARATION) when the syntax
;                                    needs another interpretation and the public call stays open
;
; SYNTAX is a definition as module:language-syntax and langdef:lower-lbnf answer it. A session with the program reads
; texts by lib/tcalc_texts.metta.
!(import! &self str)
!(import! &self langdef)
!(import! &self (library lib_ast))
!(import! &self "gslt/syntax/sequences.metta")
!(import! &self "gslt/syntax/fields.metta")
!(import! &self "gslt/syntax/diagnostics.metta")
!(import! &self "gslt/compilation/demand_rules.metta")
!(import! &self "gslt/compilation/render.metta")
!(import! &self "gslt/compilation/texts.metta")
