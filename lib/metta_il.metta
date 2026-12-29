; MeTTa-IL (= GSLT-IL) Top-Level Library Shim
; Re-exports core representation, lean runtime operations, fail-closed MAM regional
; admission, universal Ind(GSLT) .module lowering, and integrated CeTTa execution.

!(import! &self "metta_il/core.metta")
!(import! &self "metta_il/operations.metta")
!(import! &self "metta_il/admit.metta")
!(import! &self "metta_il/lower.metta")
!(import! &self "metta_il/native_exec.metta")
!(import! &self "metta_il/exec.metta")
