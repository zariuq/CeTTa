; A module as atoms of a space, and a space as a module, there and back.
!(import! &self "../../../lib/gslt/petta/live.metta")
; The program has functions with names that the spaces use too.
(= (Plus $a $b) not-from-here)
(= (Z) not-from-here)
(= (file $theory) (gslt:compiler-page "tests/gslt/live/Sums.module" $theory LNil))
; The atoms of a space, each as a text, with their variables numbered.
(: atoms-of (-> Atom %Undefined%))
(= (atoms-of $space) (let $all (collapse (let* (($atom (get-atoms $space)) ($form (live:form $atom))) (gslt:transform-text $form))) (sort-strings $all)))
(: compared (-> Atom Atom %Undefined%))
(= (compared $a $b) (let* (($x (atoms-of $a)) ($y (atoms-of $b))) (if (== $x $y) the-same-atoms (different $x $y))))
!(bind! &from-file (new-space))
!(bind! &again (new-space))
!(bind! &by-hand (new-space))
!(bind! &copy (new-space))
!(bind! &beside (new-space))

; ---- from a file ----
!(let* (($document (file "Sums")) ($put (live:put &from-file $document)) ($atoms (atoms-of &from-file))) (println! (put $put $atoms)))
!(let* (($document (live:document &from-file "Sums")) ($put (live:put &again $document)) ($same (compared &from-file &again))) (println! (and-again $put $same)))
; What a file says and no atom can say stays in the file, with the reason.
(= (stays LNil) nothing-more)
(= (stays (LCons $one $more)) (let $_ (println! $one) (stays $more)))
!(let* (((Put $count $stays) (live:put &beside (file "Beside"))) ($_ (println! (beside $count))) ($_1 (stays $stays)) ($atoms (atoms-of &beside))) (println! (its-atoms $atoms)))

; ---- the same functions ----
; One compiler makes the functions step and type, from the file and from the space.
!(let* (($document (file "Sums")) ($program (live:compiled "file" $document)) ($done (gslt:define &self $program))) (println! (from-the-file $done)))
!(let* (($document (live:document &from-file "Sums")) ($program (live:compiled "space" $document)) ($done (gslt:define &self $program))) (println! (from-the-space $done)))
(= (sorted $answers) (let $texts (collapse (let $answer (superpose $answers) (repr $answer))) (sort-strings $texts)))
(= (both $what $file $space) (let* (($a (sorted $file)) ($b (sorted $space))) (println! ($what (if (== $a $b) the-same DIFFERENT) $a $b))))
!(let* (($a (collapse (file:step ("Plus" ("Z") ("S" ("Z")))))) ($b (collapse (space:step ("Plus" ("Z") ("S" ("Z"))))))) (both step $a $b))
!(let* (($a (collapse (file:step ("Sum" ("One") ("Z"))))) ($b (collapse (space:step ("Sum" ("One") ("Z")))))) (both modulo-both-equations $a $b))
!(let* (($a (collapse (file:step ("S" ("Plus" ("Z") ("Z")))))) ($b (collapse (space:step ("S" ("Plus" ("Z") ("Z"))))))) (both no-step $a $b))
!(let* (($a (collapse (file:type ("Sum" ("One") ("S" ("Z")))))) ($b (collapse (space:type ("Sum" ("One") ("S" ("Z"))))))) (both type $a $b))
!(let* (($a (collapse (file:type ("Nat")))) ($b (collapse (space:type ("Nat"))))) (both no-type $a $b))

; ---- from a space ----
; Copies count, equal words stand at the same places, a function can stand alone, and
; (color), a, "a b" and 5 are terms.
!(add-atom &by-hand (= (Plus Z $y) $y))
!(add-atom &by-hand (= (Plus (S $x) $y) (S (Plus $x $y))))
!(add-atom &by-hand (= (Plus Z $y) $y))
!(add-atom &by-hand (=e Sum Plus))
!(add-atom &by-hand (=e Add Sum))
!(add-atom &by-hand (=e (S Z) one))
!(add-atom &by-hand (: Z Nat))
!(add-atom &by-hand (: S (-> Nat Nat)))
!(add-atom &by-hand (: S (-> Nat Nat)))
!(add-atom &by-hand (: Cons (-> $a (List $a) (List $a))))
!(add-atom &by-hand (= (color) red))
!(add-atom &by-hand (= (same $x $x) (pair $x "a b" 5)))
!(add-atom &by-hand (= (start) (map S (Cons Z none))))
!(let* (($document (live:document &by-hand "ByHand")) ($put (live:put &copy $document)) ($same (compared &by-hand &copy))) (println! (by-hand $put $same)))
; Other atoms are data, also with one operand less or more than a rewrite has.
!(add-atom &by-hand (likes Z one))
!(add-atom &by-hand (= Z))
!(add-atom &by-hand (= Z Z Z))
!(add-atom &by-hand (=e Z))
!(bind! &copy2 (new-space))
!(let* (($document (live:document &by-hand "ByHand")) ($put (live:put &copy2 $document)) ($same (compared &copy &copy2))) (println! (data-is-no-part-of-it $put $same)))

; ---- what a page cannot say ----
(: refused (-> Atom %Undefined%))
(= (refused $atom)
   (let* (($space (new-space)) ($_ (add-atom $space (= (f Z) Z))) ($_1 (add-atom $space (= (g Z Z) f))) ($_2 (add-atom $space $atom)))
     (case (live:document $space "Refused") (((gslt:invalid $why $what) (println! (because $why))) ($document (println! (NOT REFUSED)))))))
!(refused (= (twice $f $x) ($f ($f $x))))
!(refused (=e (h $x) (g $x $x)))
!(refused (=e f h))
!(refused (=e g (h Z)))
!(refused (=% (f Z) Z))
!(refused (:< Nat Int))
!(refused (: quoted (-> Atom Atom)))
