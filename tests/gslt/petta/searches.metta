; once, collect and not inside of each other, from tests/gslt/petta/Searches.module.
; Each question is asked twice, of the definition as a MeTTa program and of its
; transforms, and both have to give the same answer.
!(import! &self (library gslt_petta))
!(import! &self (library tcalc))
!(import! &self (library str))
!(let $p (gslt:to-metta "tests/gslt/petta/Searches.module" "Searches" LNil) (gslt:define &self $p))
!(bind! &transforms (new-state ""))
!(let (Compiled $n $frames $text) (gslt:compile-transform "tests/gslt/petta/Searches.module" "Searches" LNil)
   (let $_ (change-state! &transforms $text) (println! compiled)))

; The outcomes of a goal, and whether all of them were found.
(= (outcomes $goal $budget)
   (let $program (str:concat (get-state &transforms) $goal)
     (let ($reading $rest) (decons-atom (tcalc:outcomes $program $budget)) $rest)))
(= (replies $rest)
   (case $rest
     (((cons (outcome (reply $answer)) $more) (cons $answer (replies $more)))
      ((cons $_other $more2) (replies $more2))
      (() ()))))
(= (ended $rest) (case (car-atom (reverse $rest)) (((explored $_states $_work (finished $all) $_cycle) $all))))

; A bag is written in any order.
(= (free $term)
   (case (get-metatype $term)
     ((Expression
       (if (== $term ()) ()
           (let $parts (map-atom $term $part (free $part))
             (if (== (car-atom $parts) "Bag") (cons "Bag" (msort (cdr-atom $parts))) $parts))))
      ($_ $term))))
(= (compared $name $defined $asked)
   (let* (($a (msort (map-atom $defined $x (free $x)))) ($b (msort (map-atom $asked $y (free $y)))))
     (println! ($name $a (if (== $a $b) both-ways (the-transforms-say $b))))))
(= (goal $judgment $term $answer) (format-args "(goal ({} {}{}) (@ (reply {})))\n" ($judgment (repr $term) (if (== $answer "") "" " $out") (if (== $answer "") "yes" "$out"))))
(= (transforms $judgment $term) (replies (outcomes (goal $judgment $term "$out") "budget=1000000")))
(= (whether $judgment $term) (replies (outcomes (goal $judgment $term "") "budget=1000000")))
(= (yes $answers) (map-atom $answers $_ yes))

!(let* (($a (collapse (Searches:all ("A")))) ($b (transforms "all" ("A")))) (compared all-answers $a $b))
!(let* (($a (collapse (Searches:all ("B")))) ($b (transforms "all" ("B")))) (compared all-of-no-answer $a $b))
!(let* (($a (collapse (Searches:all ("D")))) ($b (transforms "all" ("D")))) (compared a-bag-in-a-bag $a $b))
!(let* (($a (collapse (Searches:all ("E")))) ($b (transforms "all" ("E")))) (compared a-bag-in-a-bag-in-a-bag $a $b))
!(let* (($a (collapse (Searches:all ("F")))) ($b (transforms "all" ("F")))) (compared a-first-answer-cuts-its-own-search $a $b))
!(let* (($a (collapse (Searches:all ("Pair" ("D") ("A"))))) ($b (transforms "all" ("Pair" ("D") ("A"))))) (compared every-pair $a $b))
!(let* (($a (collapse (Searches:all ("H")))) ($b (transforms "all" ("H")))) (compared a-first-answer-of-an-endless-search $a $b))
!(let* (($a (collapse (Searches:one ("G")))) ($b (transforms "one" ("G")))) (compared a-first-answer $a $b))
!(let* (($a (collapse (Searches:one ("B")))) ($b (transforms "one" ("B")))) (compared no-first-answer $a $b))
!(let* (($a (collapse (Searches:both ("D")))) ($b (transforms "both" ("D")))) (compared a-bag-and-its-first $a $b))
!(let* (($a (yes (collapse (Searches:fits ("A"))))) ($b (whether "fits" ("A")))) (compared the-second-answer-fits $a $b))
!(let* (($a (yes (collapse (Searches:fits ("D"))))) ($b (whether "fits" ("D")))) (compared no-answer-fits $a $b))
!(let* (($a (collapse (Searches:firsts ("Pair" ("D") ("A"))))) ($b (transforms "firsts" ("Pair" ("D") ("A"))))) (compared the-answers-that-fit $a $b))
!(let* (($a (yes (collapse (Searches:none ("B"))))) ($b (whether "none" ("B")))) (compared none $a $b))
!(let* (($a (yes (collapse (Searches:none ("G"))))) ($b (whether "none" ("G")))) (compared not-none $a $b))
!(let* (($a (collapse (Searches:below ("Under" (binding:scope ("A")))))) ($b (replies (outcomes "(goal (below (\"Under\" (x. (\"A\"))) $out) (@ (reply $out)))\n" "budget=1000000"))))
   (compared all-answers-below-a-binder $a $b))

; A search without an end has no bag, and that is not the empty one.
!(let $r (outcomes (goal "all" ("G") "$out") "budget=20000") (println! (all-of-an-endless-search (replies $r) (finished (ended $r)))))
; A question waits for its input. Here another transform brings it.
!(let $r (outcomes "(goal (all $x $out) (@ (reply $out)))\n(later $x)\n(await (take (later $y)) (tell (= $y (\"A\"))))\n" "budget=1000000")
   (println! (an-input-that-comes-later (free (replies $r)))))
!(let $r (outcomes "(goal (all $x $out) (@ (reply $out)))\n" "budget=1000000") (println! (an-input-that-never-comes (replies $r) (finished (ended $r)))))

; A clause that meets a bag in several ways has no such transforms (see
; tests/langdef/basis/test_once_collect_syntax.metta). The program sees all ways.
(= (checks $theory) (let $p (gslt:to-metta "tests/langdef/basis/OnceCollectChecks.module" $theory LNil) (gslt:define &self $p)))
!(let $_ (checks "NotMembers") (println! (none-is-good (collapse (NotMembers:none ("Bag" ("A") ("B"))))
   (one-is-good (collapse (NotMembers:none ("Bag" ("A") ("B") ("C"))))))))
!(let $_ (checks "AllMembers") (let $a (collapse (AllMembers:all ("Bag" ("A") ("B") ("A")))) (println! (all-members (free $a)))))
!(let $_ (checks "OneMember") (let $a (collapse (OneMember:one ("Bag" ("A") ("B")))) (println! (one-member (length $a)))))
; One way: the question says the member.
(= (holds $goal) (replies (outcomes (str:concat "(goal " (str:concat $goal " (@ (reply yes)))\n")) "budget=1000000")))
!(let $_ (checks "KnownMembers") (println! known-members))
!(let (Compiled $n $frames $text) (gslt:compile-transform "tests/langdef/basis/OnceCollectChecks.module" "KnownMembers" LNil)
   (let $_ (change-state! &transforms $text) (println! compiled)))
!(let* (($a (yes (collapse (KnownMembers:out ("A") ("Bag" ("B") ("A") ("C")))))) ($b (holds "(out (\"A\") (\"Bag\" (\"B\") (\"A\") (\"C\")))"))) (compared a-member $a $b))
!(let* (($a (yes (collapse (KnownMembers:out ("A") ("Bag" ("B") ("C")))))) ($b (holds "(out (\"A\") (\"Bag\" (\"B\") (\"C\")))"))) (compared no-member $a $b))
!(let* (($a (collapse (KnownMembers:alone ("Bag" ("B"))))) ($b (transforms "alone" ("Bag" ("B"))))) (compared a-single-member $a $b))
