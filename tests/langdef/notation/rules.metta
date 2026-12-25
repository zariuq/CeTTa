; The rules of a page can be written in its own notation. They are the same
; rules as with the names of the constructors. A rule that cannot be read, or
; can be read in two ways, is refused with its line and column.
!(import! &self (library lang))
(= (value-of $theory)
   (case (gslt:read-theory-in "tests/langdef/notation/rules.module" $theory ())
     (((gslt:theory-document $name $value $blocks) $value)
      ($refused $refused))))
(= (declarations $theory)
   (case (value-of $theory)
     (((gvalue $items $exports $instances $binary $notation) $items)
      ($refused $refused))))
!(println! (if (== (declarations "Written") (declarations "Spelled")) (rules are the same) (rules differ)))
!(println! (two-readings (declarations "Negated")))
!(println! (not-finished (declarations "Unfinished")))
!(println! (wrong-sort (declarations "WrongSort")))

; Rules are printed in the notation, too.
(= (print-rules $theory)
   (let $value (value-of $theory)
     (let (gvalue $items $exports $instances $binary $notation) $value
       (print-each (written:notation $value LNil) $value $items))))
(= (print-each $c $value LNil) ())
(= (print-each $c $value (LCons (item $origin $label $body) $items))
   (let $printed
        (case $body
          (((drewrite $rule) (println! (written:write-item $c $value (item $origin $label $body))))
           ((dinference $name $context $premises $conclusion)
             (println! (written:write-item $c $value (item $origin $label $body))))
           ($other ())))
     (print-each $c $value $items)))
!(print-rules "Spelled")

!(print-rules "Bodies")
!(println! (no-body (declarations "NoBodies")))

; Without words of the notation they are printed as the format writes them.
!(print-rules "Mixed")
!(println! (mixed-up (declarations "MixedUp")))
!(print-rules "Families")
; A constructor that comes later takes no collection of an earlier rule. The rule  a ~> #{ a }  is one with a
; variable for the format, so the constant that is written "a" is printed as a tree there (names_in_rules.metta).
!(print-rules "MoreBoxes")
!(print-rules "TwoPools")
