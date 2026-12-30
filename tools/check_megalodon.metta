; Checks documents of Megalodon by a compiled definition of Megalodon's logic:
;
;   cetta --no-results --lang petta tools/check_megalodon.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition, langdef/megalodon/MegalodonComputation.module as a program of
; Transform. A FILE is what `megalodon -sexprinfo` prints about a document. For each FILE there is one line
; with the verdict (lib/mg_session.metta says what its parts mean). The exit status is that of the worst line:
;   0   all that the documents state is right
;   1   a record is wrong: it is invalid, by the reader or by the program
;   2   nothing is known: a question was left undecided or met a limit, or a record is not read here
;   3   there is no verdict: PROGRAM is no such program, a FILE cannot be read, or the arguments are wrong
; The options are
;   --budget N     a question may take as much work as N says
;   --retry-budget N  cap a second search for all answers, within the question budget (0 disables it)
;   --parameters MODE  monomorphic (default), or polymorphic for Mathdata type schemes
;   --reader NAME  what reads the files: transform, a program of the calculus that is made from their
;                  grammar, or parser, a parser that is made from it. Without this option it is transform
!(import! &self "../lib/mg_session.metta")
(= (checker:option "--reader" $name) (checker:use-reader $name))
(= (checker:option "--parameters" $mode)
   (if (and (== (get-state &mg-session:parameter-mode) none) (is-member $mode ("monomorphic" "polymorphic")))
       (let $_chosen (change-state! &mg-session:parameter-mode $mode) true) false))
!(checker:use-reader "transform")
!(checker:options)
!(checker:run "arguments: [--budget N] [--retry-budget N] [--parameters MODE] [--reader NAME] PROGRAM FILE..." mg-session:check)
