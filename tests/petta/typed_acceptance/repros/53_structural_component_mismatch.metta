; Equal structural heads and arities do not hide an incompatible field.

(: need-atom (-> (Record Number String) Number))
(= (need-atom $atom) 1)

(: invalid-atom (-> (Record Number Bool) Number))
(= (invalid-atom $atom) (need-atom $atom))
