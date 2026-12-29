; Checks Dedukti files by a compiled definition of Dedukti's logic:
;
;   cetta --no-results --lang petta tools/check_dedukti.metta [OPTION...] PROGRAM FILE...
;
; PROGRAM is the compiled definition. dedukti-patterns adds pattern checks. dedukti-eta also
; permits function eta. For each FILE there is one line with the verdict (lib/dk_session.metta says what its
; parts mean). The exit status is that of the worst line:
;   0   all entries of the files are right
;   1   an entry is wrong: it is refused, by the reader or by the program
;   2   nothing is known: a question was left undecided or met a limit, or a file has something that is
;       not read here, or a module that is not found
;   3   there is no verdict: PROGRAM is no such program, a FILE cannot be read, or the arguments are wrong
; The options are
;   --folder DIR   where the modules are that a file requires, beside its own folder
;   --explicit-import BOOL  true restricts external names to earlier require entries and their imports
;   --budget N     a question may take as much work as N says
;   --retry-budget N  cap a second search within the question budget (default 32000000, 0 disables it)
;   --arity MODE   strict requires at least the pattern arity on the right, functional permits fewer
;   --roots MODE   first selects the earliest equation at a bare constant, all permits every one
;   --guards MODE  checked inspects bracket dependencies and requested matches, conditional only tests firing
;   --type-lhs BOOL  true requires the pattern or eta program to check for conflicts
;   --left-linear BOOL  true restricts each variable to one pattern occurrence, false permits repeats
;   --reader NAME  what reads the files: transform, a program of the calculus that is made from the
;                  grammar, or parser, a parser that is made from it. Without this option it is transform
!(import! &self "../lib/dk_session.metta")
(= (checker:option "--folder" $folder)
   (let* (($path (if (str:ends-with $folder "/") $folder (str:concat $folder "/")))
          ($folders (get-state &dk-session:folders)) ($all (append $folders ($path)))
          ($_kept (change-state! &dk-session:folders $all)))
     true))
(= (checker:option "--reader" $name) (checker:use-reader $name))
(= (dk-session:set-option $state $value $yes $no)
   (if (and (== (get-state $state) none) (is-member $value ($yes $no)))
       (let $_chosen (change-state! $state (== $value $yes)) true) false))
(= (checker:option "--explicit-import" $value)
   (dk-session:set-option &dk-session:explicit-import $value "true" "false"))
(= (checker:option "--arity" $mode)
   (dk-session:set-option &dk-session:strict-arity $mode "strict" "functional"))
(= (checker:option "--left-linear" $value)
   (dk-session:set-option &dk-session:left-linear $value "true" "false"))
(= (checker:option "--type-lhs" $value)
   (dk-session:set-option &dk-session:type-lhs $value "true" "false"))
(= (checker:option "--roots" $value)
   (dk-session:set-option &dk-session:first-root $value "first" "all"))
(= (checker:option "--guards" $value)
   (dk-session:set-option &dk-session:checked-guards $value "checked" "conditional"))
!(checker:use-reader "transform")
; Comparing large beta normal forms can require a long exhaustive
; search to establish a refusal. Command options can lower either cap.
!(change-state! &checker:second-budget 32000000)
!(checker:options)
!(checker:run "arguments: [--folder DIR] [--explicit-import BOOL] [--budget N] [--retry-budget N] [--reader NAME] [--arity MODE] [--left-linear BOOL] [--type-lhs BOOL] [--guards MODE] [--roots MODE] PROGRAM FILE..." dk-session:check)
