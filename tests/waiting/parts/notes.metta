; Notes which rows are there.
!(let $rows (collapse (match &self (row $x) $x)) (add-atom &self (noted $rows)))
