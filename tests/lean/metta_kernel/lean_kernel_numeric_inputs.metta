; Quotient witnesses, and compact operands obtained from line endpoints.
!(import! &self "lean_kernel_writer.metta")
!(start)

; A type assigned to a word cannot turn it into literal data on a page.
(: IndexWord Number)
(: NameWord String)
!(answers "a declared numerical word has the numerical type" (collapse (get-type IndexWord)) Number)
!(answers "a declared name has the string type" (collapse (get-type NameWord)) String)
!(answers "a numerical word cannot supply an integer" (collapse (kernel:do Number IndexWord)) false)
!(answers "a name cannot supply a literal string" (collapse (kernel:do Text NameWord)) false)
!(answers "a numeral is not text" (collapse (kernel:do Text 0)) false)
!(answers "literal text still reads" (collapse (kernel:do Text "NameWord")) true)
!(answers "a signed integer in a message" (collapse (kernel:do Ground -5)) true)
!(answers "an integer wider than a word in a message"
  (collapse (kernel:do Ground 18446744073709551616)) true)
!(answers "a floating-point number in a message" (collapse (kernel:do Ground 1.0)) false)
!(answers "a truth value is not a parameter index" (collapse (kernel:do Number true)) false)
!(answers "a signed parameter index" (collapse (kernel:do Number -1)) true)
!(answers "a fractional parameter index" (collapse (kernel:do Number -1.5)) false)
!(answers "a floating point index does not name a field" (collapse (kernel:do Natural 0.0)) false)

!(answers "a correct quotient and remainder" (collapse (kernel:checked-quotient 23 5 4 3)) 4)
!(refused "the quotient must be natural" (collapse (kernel:checked-quotient -2 3 -1 1)))
!(refused "the remainder must be natural" (collapse (kernel:checked-quotient 8 3 3 -1)))
!(refused "the remainder is below the divisor" (collapse (kernel:checked-quotient 6 3 1 3)))
!(refused "a wrong quotient with an admissible remainder" (collapse (kernel:checked-quotient 8 3 1 2)))
!(refused "a wrong remainder with the right quotient" (collapse (kernel:checked-quotient 8 3 2 1)))
!(answers "a nontrivial remainder" (collapse (kernel:quotient-of 23 5)) 4)
!(answers "a zero quotient" (collapse (kernel:quotient-of 5 23)) 0)
!(answers "an exact quotient" (collapse (kernel:quotient-of 21 3)) 7)

!(refused "not enough parameter slots" (collapse (kernel:renamed (7 9) ((Param 0)))))
!(refused "excess parameter slots" (collapse (kernel:renamed (7) ((Param 0) (Param 1)))))
!(answers "an inline operand" (collapse (kernel:do Operand (Literal 13))) 13)
!(refused "a missing result" (collapse (kernel:do Operand (Result 99))))
!(refused "an incomplete result reference" (collapse (kernel:do Operand (Result))))
!(refused "an extra selector" (collapse (kernel:do Operand (Result 0 0))))
!(refused "a list is not an operand" (collapse (kernel:do Operand (5))))

; Tests of the reader in isolation. An absent suspension on the left makes
; forcing the whole page fail. Only the right endpoint is consulted here.
(= (offer-right $i $node)
   (let $ref (kernel:node $node)
     (add-atom &kernel:lines (Line $i () (Waiting 5000) $ref 0))))
!(offer-right 0 (Nat 27))
!(offer-right 1 (Nat 0))
!(offer-right 2 (Sort Zero))
!(offer-right 3 (Nat -2))
!(answers "read a result by address" (collapse (kernel:do Operand (Result 0))) 27)
!(answers "a positive predecessor" (collapse (kernel:do Operand (Predecessor 0))) 26)
!(refused "zero has no predecessor" (collapse (kernel:do Operand (Predecessor 1))))
!(refused "a negative endpoint cannot supply a predecessor"
  (collapse (kernel:do Operand (Predecessor 3))))
!(refused "the referenced node must be a numeral" (collapse (kernel:do Operand (Result 2))))
!(refused "reading the whole suspended line fails" (collapse (kernel:line 0)))
!(answers "operand order and multiplicity"
  (collapse (kernel:each Operand ((Result 0) (Literal 2) (Predecessor 0) (Result 0))))
  (27 2 26 27))
!(refused "a hint cannot grant a missing licence"
  (collapse (kernel:derive (ComputeFrom 12 ((Result 0) (Literal 2))))))

!(answers "common bits" (collapse (kernel:value land (5 6))) (lit 4))
!(answers "all bits" (collapse (kernel:value lor (5 6))) (lit 7))
!(answers "different bits" (collapse (kernel:value xor (5 6))) (lit 3))
!(answers "a left shift" (collapse (kernel:value shiftLeft (3 11))) (lit 88))
!(answers "a right shift" (collapse (kernel:value shiftRight (3 11))) (lit 1))
!(answers "an exact shift beyond one word"
  (collapse (kernel:value shiftLeft (64 1))) (lit 18446744073709551616))
!(answers "a high bit shifts into the low word"
  (collapse (kernel:value shiftRight (64 18446744073709551616))) (lit 1))
!(answers "the leading bit" (collapse (kernel:value log2 (65536))) (lit 16))
!(answers "a right shift at the leading bit" (collapse (kernel:value shiftRight (16 65536))) (lit 1))
!(answers "a right shift past the leading bit" (collapse (kernel:value shiftRight (17 65536))) (lit 0))
!(answers "shifting zero by a non-word amount"
  (collapse (kernel:value shiftRight (18446744073709551616 0))) (lit 0))
!(answers "comparison includes equality" (collapse (kernel:value ble (15 15))) Bool.true)
!(refused "parameter names are distinct" (collapse (kernel:renamed (7 7) ((Param 0) (Param 1)))))
!(answers "the last narrow numeral"
   (collapse (kernel:stored Nat 4294967295 (Nat 4294967295))) (Nat 4294967295))
!(answers "the first wide numeral"
   (collapse (kernel:stored Nat 4294967296 (Nat 4294967296))) WideNumeral)
!(answers "the first variable outside a removed interval"
   (collapse (kernel:image (Thin 2) (kernel:node (Bound 2)))) (kernel:node (Bound 1)))
!(refused "the discarded variable has no smaller spelling"
   (collapse (kernel:image (Thin 2) (kernel:node (Bound 1)))))
!(answers "the retained binder remains nearest"
   (collapse (kernel:image (Thin 2) (kernel:node (Bound 0)))) (kernel:node (Bound 0)))
!(summary numeric-inputs)
