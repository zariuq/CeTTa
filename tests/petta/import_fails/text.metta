; Runs a text of its own: what that writes is the file's, as if it stood here.
(row 1)
!(let $r (module:run-source &self "(row 7) (= (seven) 7) !(add-atom &self (row 8)) (row 9)") (println! (text $r)))
!(println! (in the file (collapse (match &self (row $n) $n)) (seven)))
!(/ 1 0)
