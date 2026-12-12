; holm:measure returns (holm:measure RECORDS READ-NS MODULE-NS YOUNG-BYTES PROMOTED-BYTES OLD-PEAK-BYTES)
; under both HE and PeTTa, and (holm:error ...) on an invalid policy or unreadable stream.
!(import! &self holmodule)
!(holm:measure "tests/rulec/holmodule/fixtures/p_assume.holr" standard)
!(holm:measure "tests/rulec/holmodule/fixtures/p_assume.holr" "open")
!(holm:measure "tests/rulec/holmodule/fixtures/p_assume.holr" sealed)
!(holm:measure "tests/rulec/holmodule/fixtures/p_assume.holr" bogus)
!(holm:measure "tests/rulec/holmodule/fixtures/no_such_stream.holr" standard)
