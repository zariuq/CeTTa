; An error among the types of an atom says that it is ill typed, beside the types that it has.
(: g (-> $t Atom String))
(: g (-> Bool $t String))
!(- (g (1 2) -3) 1)
