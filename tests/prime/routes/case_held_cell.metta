; A case reads a value that is one cell the evaluator owes, also when the case
; before it took the cell from a held value: the parameter declared Atom holds
; the list, and the rest of the list is a cell.
(: walk (-> Atom %Undefined%))
(= (walk $rows)
   (case $rows ((LNil done) ((LCons $x $rest) (walk $rest)) ($other (seen $other)))))
!(walk LNil)
!(walk (LCons a LNil))
!(walk (LCons a (LCons b LNil)))
