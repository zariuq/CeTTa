; Relay reads its own spelling of a library, lib/relay/<file>, where there is
; one: module:declarations, which only HE's spelling defines, stays as it is
; written.  The path of HE's file leads to the same module, and a file that
; belongs to a module is not imported by itself: the answer names the module.
!(import! &self lib_module)
!(module:declarations (NotAPresentation))
!(import! &self "../../lib/lib_module.metta")
