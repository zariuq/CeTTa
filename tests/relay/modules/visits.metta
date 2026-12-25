(Visited ghent)
!(add-atom &self (Visited paris))
(= (visits:each) (match &self (Visited $x) $x))
(= (visits:here) (answers:values (collapse (visits:each))))
