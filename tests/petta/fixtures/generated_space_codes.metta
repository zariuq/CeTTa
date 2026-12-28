; An independent spelling and round trip through the Prolog bridge.
; Whether text spells &space( around a numeral and ): character codes that
; are dot-separated parts, each of one or more decimal or hexadecimal
; digits.  $open: no digit since the start or the last dot.
(= (numeral-digit $c) (or (and (>= $c 48) (<= $c 57)) (and (>= $c 97) (<= $c 102))))
(= (numeral-parts $cs $open)
   (if (== $cs ()) (if $open False True)
     (let $c (car-atom $cs)
       (if (== $c 46)
           (if $open False (numeral-parts (cdr-atom $cs) True))
           (if (numeral-digit $c) (numeral-parts (cdr-atom $cs) False) False)))))
(= (numeral-name $t)
   (let* (($_ (translatePredicate (atom_concat "&space(" $rest $t)))
          ($_ (translatePredicate (atom_concat $digits ")" $rest)))
          ($_ (translatePredicate (atom_codes $digits $cs))))
     (numeral-parts $cs True)))
(= (spelled-name? $t) (if (== (collapse (numeral-name $t)) (True)) True False))
!(let $s (new-space) (Spelled (spelled-name? (repr $s)) (spelled-name? "&space(x)") (spelled-name? "&spaces(3)") (spelled-name? "&space()")))
; The law's controls: a root's, a child's and a keyed block's numerals; an
; empty part at either end or between dots, a letter past f, a blank.
!(Law (spelled-name? "&space(12)") (spelled-name? "&space(0.3.1)") (spelled-name? "&space(529d30b948a8330fdb6a1996a5480869.0.1)") (spelled-name? "&space(.1)") (spelled-name? "&space(1.)") (spelled-name? "&space(1..2)") (spelled-name? "&space(0.g)") (spelled-name? "&space(1 2)"))
!(let* (($s (new-space)) ($_ (add-atom $s (secret 1))) ($t (repr $s)) ($_ (translatePredicate (atom_codes $t $cs))) ($_ (translatePredicate (atom_codes $read $cs)))) (Read (get-metatype $read) (== $read $s) (collapse (match $read (secret $x) $x))))
