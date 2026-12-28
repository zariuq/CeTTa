; Catches the failure of a file that it includes, and goes on.
(row 40)
!(let $refused (collapse (include included_stops)) (let $n (size-atom $refused) (println! (refused $n))))
!(show inside)
(row 41)
