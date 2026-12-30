; Questions to the atoms of a space: a step and a type, modulo the equations.
!(import! &self "../../../lib/gslt/petta/live.metta")
; The program has functions with names that the space uses too.
(= (Plus $a $b) not-from-here)
(= (S $x) not-from-here)
!(bind! &s (new-space))
(: text-of (-> Atom %Undefined%))
(= (text-of $answer) (case $answer (((quote $atom) (repr $atom)) ($other (repr $other)))))
(: answers-to (-> Atom %Undefined%))
(= (answers-to $question) (let $all (collapse (let $answer (live:answers &s page $question) (text-of $answer))) (sort-strings $all)))
(: ask (-> Atom Atom %Undefined%))
(= (ask $label $question) (let $all (answers-to $question) (println! ($label $all))))

; ---- a step and a type ----
!(add-atom &s (= (Plus Z $y) $y))
!(add-atom &s (= (Plus (S $x) $y) (S (Plus $x $y))))
!(add-atom &s (: Z Nat))
!(add-atom &s (: S (-> Nat Nat)))
!(add-atom &s (: Plus (-> Nat Nat Nat)))
!(add-atom &s (likes Z everybody))
!(ask step (step (Plus (S Z) Z)))
!(ask no-step (step (S (Plus Z Z))))
!(ask type (type (Plus (S Z) Z)))
!(ask no-type (type (S everybody)))
!(ask a-function-has-one-too (type S))

; ---- modulo the equations ----
!(add-atom &s (=e Sum Plus))
!(add-atom &s (=e (S Z) one))
!(ask equal-words (step (Sum Z Z)))
; one is (S Z) for the pattern (S $x) as well, and the space prefers the shorter term.
!(ask a-word-for-a-term (step (Sum one (S one))))
!(ask its-type (type (Sum one one)))
!(add-atom &s (= (Sum one one) two))
!(ask written-with-the-other-words (step (Plus (S Z) (S Z))))
; A term is asked after one that has its name inside.
!(add-atom &s (= one uno))
!(ask one-inside (step (S one)))
!(ask one-itself (step (S Z)))

; ---- types with variables, and values of the dialect ----
!(add-atom &s (: Cons (-> $a (List $a) (List $a))))
!(add-atom &s (: numbers (List Number)))
!(add-atom &s (: map (-> (-> $a $b) (List $a) (List $b))))
!(add-atom &s (: even (-> Number Bool)))
!(ask a-list (type (Cons 1 (Cons -2.5 numbers))))
!(ask not-a-list-of-strings (type (Cons "1" numbers)))
!(ask a-function-as-data (type (map even (Cons 1 numbers))))
!(ask but-of-another-type (type (map S (Cons 1 numbers))))

; ---- questions that a page does not have ----
!(ask a-variable (step (Sum Z $y)))
!(ask no-judgment (goes (Sum Z Z)))
!(ask no-word-in-front (step ((Sum Z) Z)))

; ---- copies, and a variable at a head ----
!(add-atom &s (= (Minus $x Z) $x))
!(add-atom &s (= (Minus $x Z) $x))
!(ask copies-count (step (Minus everybody Z)))
; It is about every word, and once for words that are equal.
!(add-atom &s (= ($f Z everybody) (applied $f)))
!(ask every-word (step (Minus Z everybody)))
!(ask equal-words-are-one (step (Sum Z everybody)))
; No equation is about this word. So the space finds the rewrite itself, although a page
; could not say it.
!(add-atom &s (= (twice $f $x) ($f ($f $x))))
!(ask no-page-needed (step (twice S everybody)))
