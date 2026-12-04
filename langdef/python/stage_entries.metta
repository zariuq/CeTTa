; The stage operations of the compiled host, which holds the stages: Ast.module, Scope.module and
; Core.module compiled into one program with the machine (native/python/build.mk), each stage's
; rewrite run as the program's own nested entry and the core stage's functions called as its own,
; so a stage's tree never leaves the program.  They answer as the PeTTa lane's do
; (lib/python_stages.metta), and the native stage module asks them for that lane.

; Ast.module's fold, with the SyntaxWarnings the reading of its literals gives (pyhost:literal-warnings,
; a pass over the reader's tree) beside it: (py-stage:ast-result AST WARNINGS), or (py-stage:none)
(= (pystage:ast-rewrite $config)
   (case (collapse (gslt:entry:python-ast:rewrite:10 (quote $config)))
     ((((gslt:result:python-ast:rewrite:10 $ast)) (py-stage:ast-result $ast (pyhost:literal-warnings $config)))
      ($none (py-stage:none)))))
; Scope.module's tables: (py-stage:ok TABLES), or (py-stage:none)
(= (pystage:scope-rewrite $config)
   (case (collapse (gslt:entry:python-scope:rewrite:10 (quote $config)))
     ((((gslt:result:python-scope:rewrite:10 $tables)) (py-stage:ok $tables))
      ($none (py-stage:none)))))
; the SyntaxWarnings the AST preprocessor finds (return, break or continue in a finally block)
(= (pystage:finally-warnings $ast) (pyhost:finally-warnings $ast))
; the module's code: (py-stage:core-result CODE WARNINGS), or (py-stage:none)
(= (pystage:core-of $ast $table $file) (pyhost:core-of $ast $table $file))
; the build's settings, the stage module's own on either lane: the standard library's directories,
; and the identity of the stages that compile a module (the host program's source composition)
(= (pystage:library-paths) (__cetta_lib_pystage_library-paths))
(= (pystage:compiler) (__cetta_lib_pystage_compiler))
