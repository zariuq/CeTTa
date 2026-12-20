; Prime's typed == can reject heterogeneous operands. Explicit structural
; comparison is total over delivered values.
!(assertEqual (prime-structural-eq 1 "S") False)
!(assertEqual (prime-structural-eq (42 (1 2 3)) (42 1 2 3)) False)
!(assertEqual (prime-structural-eq (foo (1 2 3)) (foo 1 2 3)) False)
!(assertEqual (prime-structural-eq (foo 1) (foo 1)) True)
