; Supply two immutable documents with --relay-input export and proof.
; A binary proof fixes public obligations, not every source label.
!(import! &self relay_lean_evidence)
!(lean:replay &export &proof standard)
