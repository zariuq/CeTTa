; new-space creates a space of type SpaceType and kind Grounded that supports add-atom, match and get-atoms.
!(let $s (new-space) (let () (add-atom $s (fact 1)) (match $s (fact $x) $x)))
!(let $s (new-space) (let () (add-atom $s (fact 1)) (get-atoms $s)))
!(let $s (new-space) (get-type $s))
!(let $s (new-space) (get-metatype $s))
