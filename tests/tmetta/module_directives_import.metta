; A module's directives read and write the space it is imported into.
!(add-atom &self (module-marker 1))
!(import! &self math)
(= (module-max $a $b) (math:max $a $b))
