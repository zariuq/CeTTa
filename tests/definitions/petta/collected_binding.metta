; A completed collection hides its match variable. The next binding
; uses the returned list, including when that list is empty.
(= (lookup $key)
   (case (collapse (match &rows (Item $key $x) $x))
     (((cons $x ()) (Found $x)) (() Missing) ($_ Many))))
(= (use $key)
   (let (cons $x ()) (collapse (match &rows (Item $key $x) $x)) $x))
!(lookup a)
!(add-atom &rows (Item a left))
!(lookup a)
!(use a)
!(add-atom &rows (Item a right))
!(lookup a)
!(use a)
