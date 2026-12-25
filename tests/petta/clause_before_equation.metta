; SWI-PeTTa knows a document's functions from the start: before the first
; equation of `early` is reached, its calls are answered by the clauses that
; Prolog has for it.  Neither a transaction nor an import in between changes
; that.
!(let $_ (assertzPredicate (Predicate (quote (early a 7)))) (collapse (early a)))
!(collapse (transaction (add-atom &self (fact 1))))
!(collapse (early a))
!(collapse (transaction (add-atom &self (holds (new-space)))))
!(collapse (early a))
!(collapse (transaction (let $_ (add-atom &self (fact 2)) (empty))))
!(collapse (early a))
!(import! &self fixtures/import_forward)
!(collapse (early a))
!(let $x a (early $x))
; A name the document defines nowhere is data, whatever Prolog has for it.
!(let $_ (assertzPredicate (Predicate (quote (never a 7)))) (collapse (never a)))
(= (early b) 8)
!(early b)
