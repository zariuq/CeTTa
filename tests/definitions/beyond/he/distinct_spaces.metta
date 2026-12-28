; Distinct spaces stay isolated, equal only themselves, and support conjunction queries.
!(let $s1 (new-space) (let $s2 (new-space) (== $s1 $s2)))
!(let $s (new-space) (== $s $s))
!(let $s1 (new-space) (let $s2 (new-space) (let () (add-atom $s1 (a 1)) (collapse (match $s2 (a $x) $x)))))
!(let $s (new-space) (let () (add-atom $s (a 1)) (let () (add-atom $s (a 2)) (match $s (, (a 1) (a $x)) $x))))
