; Catches the failure of a file that it loads, and goes on.
(row 40)
!(catch (import! &self stops))
!(let $left (collapse (match &self (row 10) left)) (println! (goes on $left)))
(row 41)
