; A rule can ask for a value that only its result names, as Go ~> Wrap(p).
; It has a step for each value of p. A claim about one step says what the
; step makes, and that settles the value. So each claim here is proved or
; refused, wherever in the term the step happens.
!(import! &self tcalc)

(= (asked:join $front $back)
   (if (== $front ()) $back
     (let* ((($first $more) (decons-atom $front)) ($rest (asked:join $more $back))) (cons-atom $first $rest))))

(= (asked:words)
   ((step one) (native-binder lam)
    (result-sort "A" "T") (result-sort "B" "T") (result-sort "C" "T") (result-sort "Go" "T") (result-sort "Ok" "T")
    (result-sort "Stop" "T") (result-sort "Wrap" "T") (congruence "Wrap" 0 "T")
    (result-sort "Pair" "T") (congruence "Pair" 0 "T") (congruence "Pair" 1 "T")
    (result-sort "Lam" "T") (congruence "Lam" 0 (Arrow "T" "T") (body "T"))
    (result-sort "Par" "T") (congruence "Par" each "T")
    (result-sort "Bag" "T") (congruence "Bag" 0 (HashBag "T")) (congruence (HashBag "T") each "T")
    (context "Wrap" 0) (context "Pair" 0) (context "Lam" 0 (body "T"))
    (context "Par" each) (context "Bag" 0) (context (HashBag "T") each)
    (relation-table "in" (sorts "T" "T") (tuple ("A") ("B")) (tuple ("Wrap" ("A")) ("C")))))

; Members of Par: a bag that merges with one or without a unit, a list that
; merges, and a bag that keeps an inner Par as a member. The word sort is
; a function of PeTTa, so its field is built as data.
(= (asked:law $kind $field $end)
   (let* (($sort (cons-atom sort ("T"))) ($front (collection "Par" $kind (rest ($field "T")) $sort))
          ($law (asked:join $front $end)))
     ($law)))
(= (asked:carrier merging) (asked:law bag HashBag (flatten (unit ("Stop")))))
(= (asked:carrier merging-no-unit) (asked:law bag HashBag (flatten)))
(= (asked:carrier list) (asked:law vec Vec (flatten)))
(= (asked:carrier keeping) (asked:law bag HashBag ()))

(= (asked:rules wrap) ((rewrite "Go" (at "T" ("Go") ~> ("Wrap" $p) (when (inhabited "T" $p))))))
(= (asked:rules any) ((rewrite "Go" (at "T" ("Go") ~> $p (when (inhabited "T" $p))))))
(= (asked:rules two) ((rewrite "Go" (at "T" ("Go") ~> ("Pair" $p $q) (when (inhabited "T" $p) (inhabited "T" $q))))))
(= (asked:rules same) ((rewrite "Go" (at "T" ("Go") ~> ("Pair" $p $p) (when (inhabited "T" $p))))))
; The value is known when the second premise is asked.
(= (asked:rules listed)
   ((rewrite "Go" (at "T" ("Wrap" $x) ~> $p (when (inhabited "T" $p) (relation "in" (sorts "T" "T") $p $x))))))
; The claim about Pair settles what the premise about its second field makes.
(= (asked:rules inside)
   ((rewrite "Go" (at "T" ("Go") ~> ("Wrap" $p) (when (inhabited "T" $p))))
    (rewrite "In" (at "T" ("Pair" $x $y) ~> ("Pair" $x $z) (when (step "T" $y $z))))))
(= (asked:rules function) ((rewrite "Go" (at "T" ("Go") ~> ("Lam" $f) (when (inhabited (Arrow "T" "T") $f))))))
(= (asked:rules below)
   ((rewrite "Go" (at "T" ("Go") ~> ("Lam" (x. ("Wrap" (@apply $f x)))) (when (inhabited (Arrow "T" "T") $f))))))
; The value p stands below the binder but cannot use its name.
(= (asked:rules closed)
   ((rewrite "Go" (at "T" ("Go") ~> ("Lam" (x. ("Wrap" $p))) (when (inhabited "T" $p))))))

(= (asked:outcomes $rules $carrier $goal)
   (let* (($words (asked:words)) ($law (asked:carrier $carrier)) ($theory (asked:rules $rules))
          ($end (asked:join $theory ($goal))) ($more (asked:join $law $end)) ($program (asked:join $words $more)))
     (tcalc:outcomes $program "budget=20000")))
(= (asked:verdict $rules $carrier ($left $right))
   (case (asked:outcomes $rules $carrier (prove "T" $left ~> $right))
     ((($witness (proof $verdict $work)) $verdict)
      (((proof $verdict $work)) $verdict)
      ($other $other))))
; Every proof is accepted by a new check, and there is one unless REFUSED.
(= (asked:proofs $rules $carrier ($left $right))
   (asked:checked $rules $carrier (asked:outcomes $rules $carrier (derivations "T" $left ~> $right)) none))
(= (asked:checked $rules $carrier $found $so-far)
   (let ($first $more) (decons-atom $found)
     (case $first
       (((edge $claim)
         (case (asked:outcomes $rules $carrier (check-proof $claim))
           ((((proof checked $work)) (asked:checked $rules $carrier $more checked))
            ($other (rejected $claim $other)))))
        ((derivations complete $work) $so-far)
        ($other $other)))))
(= (asked:expected proved) (proved checked))
(= (asked:expected refused) (refused none))

(= (asked:all () $count $right) (claims $count as-expected $right))
(= (asked:all $rows $count $right)
   (let* ((($row $more) (decons-atom $rows)) (($rules $carrier $want $left $right-side) $row) ($claim ($left $right-side))
          ($verdict (asked:verdict $rules $carrier $claim)) ($proofs (asked:proofs $rules $carrier $claim))
          ($expected (asked:expected $want)))
     (if (== ($verdict $proofs) $expected) (asked:all $more (+ $count 1) (+ $right 1))
       (let $_ (println! (unexpected $row $verdict $proofs)) (asked:all $more (+ $count 1) $right)))))

; At the root, in a field, below a binder and in a collection.
!(println! (asked:all (
  (wrap merging proved ("Go") ("Wrap" ("Wrap" ("A"))))
  (wrap merging refused ("Go") ("Ok"))
  (wrap merging proved ("Wrap" ("Go")) ("Wrap" ("Wrap" ("B"))))
  (wrap merging refused ("Wrap" ("Go")) ("Wrap" ("Ok")))
  (wrap merging proved ("Pair" ("Go") ("A")) ("Pair" ("Wrap" ("C")) ("A")))
  (wrap merging refused ("Pair" ("Go") ("A")) ("Pair" ("Wrap" ("C")) ("B")))
  (wrap merging refused ("Pair" ("A") ("Go")) ("Pair" ("A") ("Wrap" ("B"))))
  (wrap merging proved ("Lam" (x. ("Go"))) ("Lam" (x. ("Wrap" x))))
  (wrap merging refused ("Lam" (x. ("Go"))) ("Lam" (x. x)))
  (wrap merging proved ("Bag" ((HashBag "T") ("Go") ("A"))) ("Bag" ((HashBag "T") ("Wrap" ("B")) ("A"))))
  (wrap merging refused ("Bag" ((HashBag "T") ("Go") ("A"))) ("Bag" ((HashBag "T") ("B") ("A"))))
  (two merging proved ("Go") ("Pair" ("A") ("B")))
  (same merging proved ("Go") ("Pair" ("A") ("A")))
  (same merging refused ("Go") ("Pair" ("A") ("B")))) 0 0))

; A member of a merging carrier can become several members, or none. A step
; inside a member leaves one member.
!(println! (asked:all (
  (any merging proved ("Par" ("Go") ("A")) ("Par" ("B") ("A")))
  (any merging proved ("Par" ("Go") ("A")) ("Par" ("B") ("A") ("C")))
  (any merging proved ("Par" ("Go") ("A")) ("A"))
  (any merging refused ("Par" ("Go") ("A")) ("Par" ("B") ("C")))
  (any merging refused ("Par" ("Go") ("A")) ("Stop"))
  (any merging refused ("Par" ("Wrap" ("Go")) ("A")) ("A"))
  (any merging refused ("Par" ("Wrap" ("Go")) ("A")) ("Par" ("Wrap" ("A")) ("B") ("A")))
  (any merging-no-unit proved ("Par" ("Go") ("A")) ("A"))
  (any merging-no-unit proved ("Par" ("Go") ("A") ("B")) ("Par" ("A") ("B")))
  (any merging-no-unit refused ("Par" ("Wrap" ("Go")) ("A")) ("A"))
  (any list proved ("Par" ("A") ("Go") ("B")) ("Par" ("A") ("C") ("C") ("B")))
  (any list refused ("Par" ("A") ("Go") ("B")) ("Par" ("C") ("A") ("B")))
  (any keeping proved ("Par" ("Go") ("A")) ("Par" ("A") ("Par" ("B") ("C"))))
  (any keeping refused ("Par" ("Go") ("A")) ("Par" ("A") ("B") ("C")))
  (any keeping refused ("Par" ("Go") ("A")) ("Par" ("A")))) 0 0))

; The value is known to the premises after it and inside a premise.
!(println! (asked:all (
  (listed merging proved ("Wrap" ("B")) ("A"))
  (listed merging refused ("Wrap" ("B")) ("B"))
  (listed merging refused ("Wrap" ("A")) ("A"))
  (listed merging proved ("Par" ("Wrap" ("C")) ("C")) ("Par" ("Wrap" ("A")) ("C")))
  (inside merging proved ("Pair" ("A") ("Go")) ("Pair" ("A") ("Wrap" ("B"))))
  (inside merging refused ("Pair" ("A") ("Go")) ("Pair" ("A") ("B")))
  (inside merging proved ("Pair" ("A") ("Pair" ("B") ("Go"))) ("Pair" ("A") ("Pair" ("B") ("Wrap" ("C")))))
  (inside merging refused ("Pair" ("A") ("Pair" ("B") ("Go"))) ("Pair" ("A") ("Pair" ("B") ("C"))))) 0 0))

; Functions, and a value that stands below a binder.
!(println! (asked:all (
  (function merging proved ("Go") ("Lam" (x. ("Pair" x ("A")))))
  (function merging proved ("Go") ("Lam" (x. ("Lam" (y. ("Pair" x y))))))
  (function merging refused ("Go") ("Ok"))
  (below merging proved ("Go") ("Lam" (x. ("Wrap" ("Pair" x x)))))
  (below merging proved ("Go") ("Lam" (x. ("Wrap" ("Lam" (y. ("Pair" x y)))))))
  (below merging refused ("Go") ("Lam" (x. ("Pair" x x))))
  (closed merging proved ("Go") ("Lam" (x. ("Wrap" ("A")))))
  (closed merging proved ("Go") ("Lam" (x. ("Wrap" ("Lam" (y. y))))))
  (closed merging refused ("Go") ("Lam" (x. ("Wrap" x))))
  (closed merging refused ("Lam" (y. ("Go"))) ("Lam" (y. ("Lam" (x. ("Wrap" x))))))
  (closed merging proved ("Lam" (y. ("Go"))) ("Lam" (y. ("Lam" (x. ("Wrap" y))))))) 0 0))
