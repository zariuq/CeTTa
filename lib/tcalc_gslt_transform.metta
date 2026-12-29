; Interpret an authored rewrite as one scoped Transform rule. A pure
; congruence rule declares a frame of the same step.
; Judgments and scoped rules share the lowering of premises and typed endpoints.
!(import! &self "tcalc_gslt_declared.metta")
!(import! &self "gslt/execution/transform.metta")
!(import! &self "gslt/compilation/judgments.metta")
!(import! &self "gslt/interpretation/judgments_with_proofs.metta")
!(import! &self "gslt/interpretation/hypotheses.metta")
!(import! &self "gslt/compilation/syntax.metta")
!(import! &self "gslt/compilation/direct_output.metta")
!(import! &self "gslt/compilation/scoped_rules.metta")
!(import! &self "gslt/compilation/outcomes.metta")
!(import! &self "gslt/compilation/quasiquotation.metta")
!(import! &self str)
