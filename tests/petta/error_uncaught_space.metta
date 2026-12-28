; The space of a match that is a value is taken as it is, also when it spells a
; call whose answer is a space: it is none, and the run ends.  A call that is
; written there is evaluated.
(= (space-of $n) &self)
(= (held) (cons space-of (1)))
(item 1)
!(println! (match (space-of 1) (item $m) $m))
!(let $x (held) (match $x (item $m) $m))
!(println! after)
