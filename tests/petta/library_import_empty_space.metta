; Needs --profile extended: register-module! is offered there only, and plain
; PeTTa reads it as data.
!(register-module! ../support/import_pkg)
!(import! &self (library import_pkg empty_space))
!(is-space (imported-empty-space))
!(add-atom (imported-empty-space) (item alpha))
!(match (imported-empty-space) (item $value) $value)
