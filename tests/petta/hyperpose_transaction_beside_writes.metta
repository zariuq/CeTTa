; Transactions inside hyperpose branches compose cleanly with nested
; hyperpose, sibling writes, branch-local spaces, imports, dynamic equation
; definitions, newly named space rollback, and cooperative-mode errors.
(= (put $s $x) (add-atom $s (item $x)))
(= (all $s) (msort (collapse (match $s (item $x) $x))))
(= (bad $x) (+ $x a))
(= (err-tag $e) (case $e (((Error $kind $_) $kind) ($other $other))))

!(msort (collapse (hyperpose (
    (transaction (msort (collapse (hyperpose ((let $_ (add-atom &self (a 1)) 1)
                                              (let $_ (add-atom &self (a 2)) 2))))))
    (let $_ (add-atom &self (a 3)) 3)))))
!(msort (collapse (match &self (a $x) $x)))

!(msort (collapse (hyperpose (
    (transaction (let $s (new-space)
                   (let $t (new-space)
                     (let $_ (add-atom $t (c 1))
                       (let $_ (add-atom $s (d 1))
                         (append (collapse (match $s $y $y))
                                 (collapse (match $t $y $y))))))))
    (let $_ (+ 1 2) 3)))))

!(msort (collapse (hyperpose (
    (transaction (let $_ (import! &self fixtures/hyperpose_branch_data) (col)))
    (let $_ (add-atom &self (b 7)) 7)))))
!(col)
!(msort (collapse (match &self (b $x) $x)))

!(msort (collapse (hyperpose (
    (transaction (let $_ (add-atom &self (= (local-fn $x) (* $x 10))) (local-fn 2)))
    (let $_ (+ 1 1) 2)))))
!(local-fn 3)

!(collapse (hyperpose ((transaction (put bag 1)) (empty))))
!(all bag)
!(msort (collapse (hyperpose ((transaction (progn (put sack 1) (empty))) done))))
!(all sack)

!(msort (transaction (collapse (hyperpose (1 (Error made-up here) 3)))))
!(msort (transaction (collapse (hyperpose (1 (err-tag (catch (bad 2))) 3)))))
!(err-tag (catch (transaction (collapse (hyperpose (1 (bad 2) 3))))))
