; Needs --profile extended: register-module! is offered there only, and plain
; PeTTa reads it as data.
!(register-module! ../support/import_pkg)
!(import! &self (library import_pkg ../import_pkg_deep/moduleA))
!(match &self (pkg-deep-root $value) $value)
