; Checks MM0 libraries (.mmu files) by a compiled definition of MM0's logic:
;
;   cetta --no-results --lang petta tools/check_mm0.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/mm0/MM0Logic.module (theory MM0) as a program of
; Transform. Each FILE is an MM0 proof file (.mmu). For each FILE there is one line with the verdict
; (lib/mm0_session.metta says what its parts mean). The exit status is that of the worst line:
;   0   all that the libraries state is right
;   1   something is wrong: invalid according to the reader or by the program
;   2   nothing is known: a proof was left undecided or met a limit, or something was not read here
;   3   there is no verdict: PROGRAM is not MM0's logic, a FILE cannot be read, or the arguments are wrong
; The options are
;   --budget N     a proof or operation may take as much work as N says
;   --retry-budget N  cap a second search for all answers, within the question budget (0 disables it)
;   --reader NAME  what reads the files: transform, a program of the calculus that is made from their
;                  grammar, or parser, a parser that is made from it. Without this option it is transform
!(import! &self "../lib/mm0_session.metta")
(= (checker:option "--reader" $name) (checker:use-reader $name))
!(checker:use-reader "transform")
!(checker:options)
!(checker:run "arguments: [--budget N] [--retry-budget N] [--reader NAME] PROGRAM FILE..." mm0-session:check)
