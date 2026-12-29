; A name that a rule declares or binds is a variable, also if a constant of the page is written with the same word.
; What a rule says does not depend on the other rules of its page: the rules of plain_names.module are the same
; beside a rule that only the notation reads, in any order.
!(import! &self (library lang))
(= (value-of $page $theory)
   (case (gslt:read-theory-in (gslt:formatted "tests/langdef/notation/{}.module" ($page)) $theory ())
     (((gslt:theory-document $name $value $blocks) $value)
      ($refused $refused))))
(= (rules-of $page $theory)
   (case (value-of $page $theory)
     (((gvalue $items $exports $instances $binary $notation) (declared-rules $items))
      ($refused $refused))))
; The rules without the one that only the notation reads
(= (declared-rules LNil) LNil)
(= (declared-rules (LCons (item $origin $label $body) $items))
   (let $rest (declared-rules $items)
     (case $body
       (((dequation (equation $name $c $ps $l $r $b)) (if (own $name) $rest (LCons $body $rest)))
        ((drewrite (rewrite $name2 $c2 $ps2 $l2 $r2 $b2)) (if (own $name2) $rest (LCons $body $rest)))
        ((dinference $name3 $c3 $ps3 $goal) (if (own $name3) $rest (LCons $body $rest)))
        ($other $rest)))))
(= (own $name) (== (str:char-slice $name 0 3) "Own"))
!(println! (how-many (gslt:length (rules-of "plain_names" "Declared"))))
!(println! (if (== (rules-of "plain_names" "Declared") (rules-of "mixed_names" "Before")) (the same after it) (another rule after it)))
!(println! (if (== (rules-of "plain_names" "Declared") (rules-of "mixed_names" "After")) (the same before it) (another rule before it)))

; The rules are printed so that the same variables and constants come back.
(= (print-rules $page $theory)
   (let $value (value-of $page $theory)
     (let (gvalue $items $exports $instances $binary $notation) $value
       (print-each (written:notation $value LNil) $value $items))))
(= (print-each $c $value LNil) ())
(= (print-each $c $value (LCons (item $origin $label $body) $items))
   (let $printed
        (case $body
          (((dequation $equation) (println! (written:write-item $c $value (item $origin $label $body))))
           ((drewrite $rewrite) (println! (written:write-item $c $value (item $origin $label $body))))
           ((dinference $name $context $premises $goal) (println! (written:write-item $c $value (item $origin $label $body))))
           ($other ())))
     (print-each $c $value $items)))
!(print-rules "mixed_names" "Before")

; A name that nothing declares and that is written like a constant is this constant. The format alone does not know how a
; constant is written, so there such a name is refused.
!(println! (a-constant (rules-of "mixed_names" "Undeclared")))
!(println! (not-known (rules-of "plain_names" "Undeclared")))

; A premise can name a binder of the pattern, which has this name in the text, too. With another one the text is
; another rule, although the names of bound variables do not count elsewhere.
!(print-rules "named_binders" "Named")
(= (rule-named $name (LCons $body $rules))
   (case $body
     (((drewrite (rewrite $name $c $ps $l $r $b)) (rewrite $name $c $ps $l $r $b))
      ($other (rule-named $name $rules)))))
(= (is-text $text $name)
   (let* (($c (written:notation (value-of "named_binders" "Named") LNil))
          ($rule (rule-named $name (rules-of "named_binders" "Named"))))
     (println! ($name (if (written:reads-as $c "BRewrites" $text $rule $rule) (the same rule) (another rule))))))
!(is-text "One . p:Term | p ~> var(w) |- lam w. p ~> ok;" "One")
!(is-text "One . p:Term | p ~> var(w) |- lam v. p ~> ok;" "One")
!(is-text "Below . p:Term | p ~> lam x. pair(var(x), var(w)) |- lam w. p ~> ok;" "Below")

; So it is in terms: a bound name hides the constant, which is printed by its own name then.
!(lang:use names "tests/langdef/notation/mixed_names.module" "Calculus")
!(println! (bound (lang:parse names r#"new «n». «n» meets m"#)))
!(println! (its-text (lang:repr names ("New" (n. ("Meet" n ("N")))))))
!(println! (its-reading (lang:parse names r#"new «n». «n» meets N"#)))

; A name between guillemets, a constructor or a variable, is written so again. The word of a constructor is
; the name with the bracket behind it: without the bracket it is a variable, and put! is a name and an operator.
!(print-rules "plain_names" "Marks")
!(lang:use marks "tests/langdef/notation/plain_names.module" "Marks")
(= (variable $name) ((Free "Term") $name))
(= (there-and-back $term)
   (let* (($text (lang:repr marks $term)) ($again (lang:parse marks $text)))
     (println! ((if (== $again $term) the-same (another $again)) $text))))
!(there-and-back (let* (($x (variable "x!")) ($y (variable "x?"))) ("ask?" $x $y)))
!(there-and-back (let $x (variable "x'") ("twice'" $x)))
!(there-and-back (let $x (variable "x!") ("Now" $x)))
!(there-and-back (let $x (variable "x") ("Now" ("Maybe" $x))))
!(there-and-back (let $x (variable "put!") ("Both" $x ("put!" $x))))
!(there-and-back (let $x (variable "put") ("Now" $x)))
!(there-and-back (let $x (variable "twice'") ("twice'" $x)))
!(there-and-back ("Fun" (x!. ("Fun" (x?. ("ask?" x! x?))))))
!(println! (a-name-with-a-text (lang:repr marks ("Fun" (a»b. ("Now" a»b))))))
!(println! (an-operator (lang:parse marks r#"put! + «put!»"#)))
!(println! (no-constructor (lang:parse marks r#"put!(x)"#)))
!(println! (no-constant (lang:parse marks r#"none!"#)))
!(println! (a-constant (lang:parse marks r#"«none!»"#)))
