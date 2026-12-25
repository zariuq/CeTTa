; Ten files make the module set. Two of them define set:project, with two
; and with three arguments.
!(import! &self set)
!(set:project (quote (Shadow 0 ())) 0)
!(set:project (quote (Shadow 0 ())) 1)
!(set:project (quote ((Kind thing) (Node a thing none) (Role thing has thing bag))) thing has)
!(set:project () thing has)
!(== (quote (set:member a b)) (quote (set::member a b)))
