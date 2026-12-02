; Needs --profile extended: register-module! is offered there only, and plain
; PeTTa reads it as data.
!(import! &self (library lib_he))
!(if-equal descriptor descriptor equal unequal)

!(register-module! ../../support/import_pkg)
!(import! &self (library import_pkg moduleA))
!(match &self (pkg-root $x) $x)
