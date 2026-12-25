; Keeps the handle of a row that it puts into the space it is loaded into.
!(let $_ (callPredicate (Predicate (assertz (Predicate (&self kept 1)) $row))) (add-atom &self (handle $row)))
(kept 2)
