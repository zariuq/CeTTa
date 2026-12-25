; Supply two immutable documents with --relay-input export and proof.
; A binary proof fixes public obligations, not every source label.
!(import-as! &self lib_lean lean)
!(lean:replay &export &proof standard)
