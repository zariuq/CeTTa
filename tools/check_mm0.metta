; Checks MM0 libraries (.mmu files) by a compiled definition of MM0's logic:
;
;   cetta --no-results --lang petta tools/check_mm0.metta [--budget N] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/mm0/MM0Logic.module (theory MM0) as a program of
; Transform. Each FILE is an MM0 proof file (.mmu). For each FILE there is one line with the verdict
; (lib/mm0_session.metta says what its parts mean). The exit status is that of the worst line:
;   0   all that the libraries state is right
;   1   something is wrong: refused by the reader or by the program
;   2   nothing is known: a proof was left undecided or met a limit, or something was not read here
;   3   there is no verdict: PROGRAM is not MM0's logic, a FILE cannot be read, or the arguments are wrong
; With --budget N a proof or operation may take as much work as N says.
!(import! &self "../lib/mm0_session.metta")
!(checker:run "arguments: [--budget N] PROGRAM FILE..." mm0-session:check)
