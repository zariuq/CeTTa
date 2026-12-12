; The stage operations of langdef/python/ on the PeTTa lane: each one the native stage module's
; (__cetta_lib_pystage_*, native/compiled_stage_module.c), which asks the compiled host that holds
; the stages (Ast.module, Scope.module and Core.module compiled into one program with the machine).
; The compiled host's own (langdef/python/stage_entries.metta) run its stages as nested entries.
; Import with (import! &self python_stages).  Each takes its configuration quoted, as data.

; Ast.module's fold, with the SyntaxWarnings the reading of its literals gives beside it:
; (py-stage:ast-result AST WARNINGS), or (py-stage:none)
(= (pystage:ast-rewrite $config) (__cetta_lib_pystage_ast-rewrite (quote $config)))
; Scope.module's tables: (py-stage:ok TABLES), or (py-stage:none)
(= (pystage:scope-rewrite $config) (__cetta_lib_pystage_scope-rewrite (quote $config)))
; the SyntaxWarnings the AST preprocessor finds (return, break or continue in a finally block)
(= (pystage:finally-warnings $ast) (__cetta_lib_pystage_finally-warnings (quote $ast)))
; the module's code: (py-stage:core-result CODE WARNINGS), or (py-stage:none)
(= (pystage:core-of $ast $table $file) (__cetta_lib_pystage_core-of (quote $ast) (quote $table) $file))
; the standard library's directories: the environment's CETTA_PY_STDLIB, else the build's
(= (pystage:library-paths) (__cetta_lib_pystage_library-paths))
; the identity of the stages that compile a module, which keys the compiled modules' cache
(= (pystage:compiler) (__cetta_lib_pystage_compiler))
