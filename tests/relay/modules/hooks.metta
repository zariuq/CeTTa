; An importer gets hooks:ask and hooks:rule, and may extend the second.
(= (hooks:ask $x) (hooks:rule $x))
(= (hooks:rule 0) zero)
(= (hooks:count) (count (collapse (hooks:rule $any))))
