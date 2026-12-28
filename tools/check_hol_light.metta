; Checks records of theorems of HOL Light by a compiled definition of HOL Light's logic:
;
;   cetta --no-results --lang petta tools/check_hol_light.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/hol_light/HOLLogic.module (theory HOL) as a program of Transform.
; A FILE is a record of theorems with their proofs, which tests/tcalc/libraries/hol_light_proofs.py makes from the
; inferences of a running HOL Light (langdef/hol_light/HolSyntax.module is its grammar). For each FILE there is one
; line with the verdict (lib/hol_light_session.metta says what its parts mean). The exit status is that of the worst
; line:
;   0   all that the records state is right
;   1   a line is wrong: it is refused, by the reader or by the program
;   2   nothing is known: a question met a limit or was left undecided
;   3   there is no verdict: PROGRAM is no such program, a FILE cannot be read, or the arguments are wrong
; The options are
;   --budget N     a question may take as much work as N says
;   --retry-budget N  cap a second search for all answers, within the question budget (0 disables it)
;   --reader NAME  what reads the lines: transform, a program of the calculus that is made from their grammar, or
;                  parser, a parser that is made from it, or lines, which cuts them at their signs. This is the fastest
;                  by far, for a record of some hundred megabytes. Without this option it is transform
!(import! &self "../lib/hol_light_session.metta")
(= (checker:option "--reader" $name) (hol-session:use-reader $name))
!(hol-session:use-reader "transform")
!(checker:options)
!(checker:run "arguments: [--budget N] [--retry-budget N] [--reader NAME] PROGRAM FILE..." hol-session:check)
