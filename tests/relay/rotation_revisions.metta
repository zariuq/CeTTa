; Run after the first request in benchmarks/relay/rotation.metta.
; Only the third run changes the lengths. The last makes every
; computation of a length observable without changing any score.
!(add-atom &self (= (unrelated $x) $x))
!(measure-cuts (cells 3))
!(remove-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(measure-cuts (cells 3))
!(remove-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $l $r)))
!(measure-cuts (cells 3))
!(remove-atom &self (= (rotate $l $r) (join-lists $l $r)))
!(add-atom &self (= (rotate $l $r) (let $u (add-atom &self (touch)) (join-lists $r $l))))
!(measure-cuts (cells 3))
!(match &self (touch) seen)
