; Rules of PeTTa.module made wrong, one at a time (lib/definition_mutations.metta).  Each is noticed on a program of the
; folder petta.
(= (petta:mutations) (
  (mutation "if-takes-the-other-branch" "PeTTa.module"
    "\"chosen\"(\"symbol\"(\"true\"()), yes, no) ~> yes;" "\"chosen\"(\"symbol\"(\"true\"()), yes, no) ~> no;")
  (mutation "subtraction-adds" "PeTTa.module"
    "\"int-subtract\"(x, y, z) |- \"compute\"(\"-\"(), x, y)" "\"int-add\"(x, y, z) |- \"compute\"(\"-\"(), x, y)")
  (mutation "less-the-other-way" "PeTTa.module"
    "\"int-less\"(x, y, r), \"truthAtom\"(r) ~> a |- \"compute\"(\"<\"(), x, y)"
    "\"int-less\"(y, x, r), \"truthAtom\"(r) ~> a |- \"compute\"(\"<\"(), x, y)")
  (mutation "a-repeated-variable-tests-nothing" "Matching.module"
    "\"hasVariable\"(\"expression\"(\"::\"(a, \"::\"(v, \"[]\"())))) ~> \"ff\"()\n        |- \"matchAtom\"(b, \"variable\"(n), v) ~> \"mismatch\"();"
    "\"hasVariable\"(\"expression\"(\"::\"(a, \"::\"(v, \"[]\"())))) ~> \"ff\"()\n        |- \"matchAtom\"(b, \"variable\"(n), v) ~> \"matched\"(b);")
  (mutation "only-the-first-case-is-tried" "PeTTa.module"
    "|- \"selectCase\"(b, v, \"one-case\"(pattern, body, cs)) ~> sel;"
    "|- \"selectCase\"(b, v, \"one-case\"(pattern, body, cs)) ~> \"no-choice\"();")
  (mutation "only-the-first-equation-that-matches" "PeTTa.module"
    "\"matchValues\"(\"unbound\"(), ps, values) ~> m, \"matchedBranch\"(m, body, k, later) ~> more,"
    "\"matchValues\"(\"unbound\"(), ps, values) ~> m, \"matchedBranch\"(m, body, k, \"no-branch\"()) ~> more,")
  (mutation "no-matching-equation-is-a-partial-application" "PeTTa.module"
    "\"unmatched\"(\"as-many\"(), h, values, k) ~> \"alternatives\"(\"no-branch\"());"
    "\"unmatched\"(\"as-many\"(), h, values, k) ~> \"next\"(\"branch\"(\"returned\"(\"grounded\"(\"partial-application\"(h, values))), k));")
  (mutation "superpose-gives-one-answer" "PeTTa.module"
    "\"evaluatedBranches\"(b, \"::\"(x, xs), k) ~> \"branches\"(\"branch\"(\"evaluate\"(b, x), k), bs);"
    "\"evaluatedBranches\"(b, \"::\"(x, xs), k) ~> \"branches\"(\"branch\"(\"evaluate\"(b, x), k), \"no-branch\"());")
  (mutation "a-query-ends-with-its-first-answer" "PeTTa.module"
    "~> \"configuration\"(w, \"scope\"(pending, \"::\"(v, collected), above));"
    "~> \"configuration\"(w, \"scope\"(\"no-branch\"(), \"::\"(v, collected), above));")
  (mutation "collapse-puts-its-list-in-a-list" "PeTTa.module"
    "\"branch\"(\"returned\"(\"expression\"(xs)), k), pending), earlier, above));"
    "\"branch\"(\"returned\"(\"expression\"(\"::\"(\"expression\"(xs), \"[]\"()))), k), pending), earlier, above));")
  (mutation "new-alternatives-run-after-the-others" "PeTTa.module"
    "\"appendBranches\"(bs, pending) ~> bs1" "\"appendBranches\"(pending, bs) ~> bs1")
  (mutation "an-error-in-a-call-through-a-value-ends-the-program" "PeTTa.module"
    "~> \"caught\"(\"scope\"(bs, collected, above));" "~> \"uncaught\"();")
  (mutation "printing-prints-nothing" "PeTTa.module"
    "~> \"moved\"(\"world\"(s, i, \"::\"(v, o)), \"next\"(\"branch\"(\"returned\"(\"symbol\"(\"true\"())), k)));"
    "~> \"moved\"(\"world\"(s, i, o), \"next\"(\"branch\"(\"returned\"(\"symbol\"(\"true\"())), k)));")
  (mutation "quote-evaluates" "PeTTa.module"
    "~> \"moved\"(w, \"next\"(\"branch\"(\"returned\"(a1), k)));"
    "~> \"moved\"(w, \"next\"(\"branch\"(\"evaluate\"(\"unbound\"(), a1), k)));")
  (mutation "add-atom-adds-nothing" "PeTTa.module"
    "\"write\"(s, location, \"::\"(a, xs)) ~> s1" "\"write\"(s, location, xs) ~> s1")
  (mutation "remove-atom-loses-other-atoms" "PeTTa.module"
    "|- \"kept\"(\"::\"(x, xs), pattern) ~> r1;" "|- \"kept\"(\"::\"(x, xs), pattern) ~> r;")
  (mutation "unique-atom-keeps-repeats" "PeTTa.module"
    "\"withoutRepeats\"(xs, seen) ~> ys |- \"withoutRepeats\"(\"::\"(x, xs), seen) ~> ys;"
    "\"withoutRepeats\"(xs, seen) ~> ys |- \"withoutRepeats\"(\"::\"(x, xs), seen) ~> \"::\"(x, ys);")
  (mutation "different-atoms-are-equal" "PeTTa.module"
    "\"different\"(x, y) |- \"applyTwo\"(\"==\"(), x, y, s) ~> \"ok\"(s, \"::\"(\"symbol\"(\"false\"()), \"[]\"()));"
    "\"different\"(x, y) |- \"applyTwo\"(\"==\"(), x, y, s) ~> \"ok\"(s, \"::\"(\"symbol\"(\"true\"()), \"[]\"()));")
  (mutation "an-Atom-argument-is-evaluated" "PeTTa.module"
    "\"atomAt\"(\"::\"(\"symbol\"(\"Atom\"()), types), \"zero\"()) ~> \"tt\"();"
    "\"atomAt\"(\"::\"(\"symbol\"(\"Atom\"()), types), \"zero\"()) ~> \"ff\"();")))

; The same definition with the answers in another order.  Order is not compared: the program petta/order.metta, which
; does not look at it, stays equal.
(= (petta:reorderings) (
  (mutation "the-last-equation-first" "PeTTa.module"
    "\"matchedBranch\"(m, body, k, later) ~> more,\n        \"clauses\"(es, h, values, k, more) ~> bs"
    "\"clauses\"(es, h, values, k, later) ~> more,\n        \"matchedBranch\"(m, body, k, more) ~> bs")
  (mutation "the-last-atom-first" "PeTTa.module"
    "\"matchedBranch\"(m1, body, k, later) ~> more,\n        \"queryBranches\"(xs, b, pattern, body, k, more) ~> bs"
    "\"queryBranches\"(xs, b, pattern, body, k, later) ~> more,\n        \"matchedBranch\"(m1, body, k, more) ~> bs")))
