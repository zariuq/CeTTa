; Material choices in one evolving graph. Two labels can have equal
; extensions while remaining different vertices with different notes.
!(import! &self set)
!(import! &self graph)
!(bind! &g (new-space))
!(graph:sort &g Item)
!(graph:role &g Item sees Item bag)
!(graph:node &g box Item b)
!(graph:node &g red Item r)
!(graph:node &g blue Item b)
!(graph:attach &g box sees 0 blue)
!(bind! &initial (set:selection &g Item sees (quote (red red box))))
!(let (Selection $names $review) &initial $names)
!(set:selection &g Item sees (quote (blue red)))

; A second readout of the same class and a change of enumeration
; preserve the choice. Losing the final edge merges two classes.
!(graph:attach &g box sees 1 red)
!(remove-atom &g (quote (Node blue Item b)))
!(graph:node &g blue Item b)
!(let (Selection $before $check) &initial ($check &g))
!(remove-atom &g (quote (Port box sees 0 blue)))
!(remove-atom &g (quote (Port box sees 1 red)))
!(let (Selection $before $check) &initial ($check &g))
!(bind! &merged (set:selection &g Item sees (quote (blue))))

; Reopening a distinction invalidates the quotient map. The shorter
; priority list no longer meets every class.
!(graph:attach &g box sees 0 red)
!(let (Selection $before $check) &merged ($check &g))
!(let (Selection $before $check) &initial ($check &g))
!(set:selection &g Item sees (quote (red $missing)))
!(set:selection &g Item sees (quote (red absent)))
!(graph:node &g orange Item c)
!(let (Selection $before $check) &initial ($check &g))
