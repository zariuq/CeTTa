!(import! &self mi_transaction_self)
!(module-atoms)
!(tx-add after)
!(module-atoms)
!(let $s (tx-self) (get-type $s))
!(case (tx-reject) (((Error $call $reason) rejected) ($other unexpected)))
!(module-atoms)
; The importer has not acquired the module's atoms as its own stored atoms.
!(collapse (get-atoms &self))
