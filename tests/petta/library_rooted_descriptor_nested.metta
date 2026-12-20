; Needs --profile extended: register-module! is offered there only, and plain
; PeTTa reads it as data.
!(register-module! ../support/import_pkg)
!(import! &self (library import_pkg nested/helper))
!(match &self (pkg-helper $value) $value)
