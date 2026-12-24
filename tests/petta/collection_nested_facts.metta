; The facts of one head move into a relation once 4,096 of them were added.
; Until then they are ordinary atoms that come and go.  When the last of them
; leaves, the words they were made of may be collected and their places given
; to other terms.  The relation must name the words of the facts there are
; now, not those of the first fact it counted: the head of a flat fact, the
; head and every inner head of a nested one.
;
; The words are made from text while the program runs, so that nothing but
; the facts holds them.

!(bind! &facts (new-space))
!(bind! &others (new-space))

(= (fact flat $key $value)
   (let $head (parse "mark") ($head $key $value)))
(= (fact nested $key $value)
   (let* (($head (parse "entry")) ($box (parse "box")))
     ($head $key ($box $value))))

(= (pass $kind $from $to)
   (if (== $from $to)
       done
       (let* (($fact (fact $kind $from $from))
              ($added (add-atom &facts $fact))
              ($gone (remove-atom &facts $fact)))
         (pass $kind (+ $from 1) $to))))

(= (fill $from $to)
   (if (== $from $to)
       done
       (let $added (add-atom &others (other $from (thing $from)))
         (fill (+ $from 1) $to))))

(= (keep $kind $key $value)
   (let $fact (fact $kind $key $value) (add-atom &facts $fact)))
(= (drop $kind $key $value)
   (let $fact (fact $kind $key $value) (remove-atom &facts $fact)))
(= (look $kind $key)
   (let ($head $k $v) (fact $kind $key none)
     (collapse (match &facts ($head $key $x) $x))))

!(pass flat 0 2000)
!(pass nested 0 2000)
!(fill 0 9000)
!(pass flat 2000 5000)
!(pass nested 2000 5000)
!(keep flat k1 1)
!(keep nested k1 1)
!(keep flat k2 2)
!(keep nested k2 2)
!(look flat k1)
!(look nested k1)
!(look flat k2)
!(look nested k2)
!(drop flat k1 1)
!(drop nested k1 1)
!(look flat k1)
!(look nested k1)
!(size-atom (collapse (match &facts ($h k2 $x) $x)))
!(collapse (match &facts ($h k2 (box $x)) $x))
!(collapse (match &others (other 8999 $x) $x))
