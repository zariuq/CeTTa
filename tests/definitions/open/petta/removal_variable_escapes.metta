; A match local to removal cannot account for this escaping variable.
(= (unsafe-use) (Pair (remove-atom &items (Pair $x $x)) $x))
!(add-atom &items (Pair same same))
!(unsafe-use)
