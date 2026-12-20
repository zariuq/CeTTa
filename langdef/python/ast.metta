; Python's abstract syntax, as CPython's ast module gives it: the statements
; the python presentation (Syntax.module) reads, folded by Ast.module's
; compiled program (generated/ast_program_v1.metta), whose host relations ask
; host_literals.metta.  The ast stage of langdef.metta.  A text the reader
; refuses, or one with no abstract syntax (an invalid target, say), is an
; (Error WHERE WHY).
!(import! &self syntax)
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self python_stages)
; how a refused program is reported
!(import! &self refusal)

; the fold's answer, collapsed: (python:parsed AST WARNINGS), WARNINGS the
; SyntaxWarnings CPython's parser emits as it reads the program's literals, in
; its order; an invalid program has none
(= (python:parsed-of $r)
   (case $r
     (((py-stage:ast-result $ast $ws) (python:parsed $ast $ws))
      ($other (Error (python:ast) "invalid syntax")))))
(= (python:parse-cst $stmts) (python:parsed-of (pystage:ast-rewrite (quote (FMod $stmts)))))

; the ast stage of the program run: its value the tree, the parser's warnings
; shown as CPython shows them while it reads the program, before the
; compiler's (python:core-of-main)
(= (python:ast-of-cst $stmts)
   (case (python:parse-cst $stmts)
     (((python:parsed $ast $ws) (let $u (python:show-warnings (python:main-source) $ws) $ast))
      ($error $error))))

(= (python:parse-text $text)
   (let $cst (syntax:read-in "python" $text)
     (case $cst
       (((Syntax:Fault $kind $why) (Error (python:read) $why))
        ($stmts (python:parse-cst $stmts))))))

(= (python:parse-file $path) (python:parse-text (fs:read-text $path)))

; eval()'s input, read by the presentation python-eval (the entry EvalInput):
; the reader gives an entry that is not a list as its node's items, rebuilt
; into the node here
(= (python:parse-eval-text $text)
   (let $cst (syntax:read-in "python-eval" $text)
     (case $cst
       (((Syntax:Fault $kind $why) (Error (python:read) $why))
        ($items (python:parse-eval-node (python:node-of-items $items)))))))
(= (python:node-of-items $items)
   (case $items
     (((LCons $x $rest) (cons-atom $x (python:node-of-items $rest)))
      ($nil ()))))
(= (python:parse-eval-node $node) (python:parsed-of (pystage:ast-rewrite (quote (FEval $node)))))

; a compilation's warnings shown as CPython shows them as it reads and
; compiles a program (Python/_warnings.c with the default filters, which show
; every SyntaxWarning, and warnings._formatwarnmsg_impl): FILE:LINE:
; SyntaxWarning: MESSAGE, then the line's text stripped, the file's lines read
; once for all its warnings (linecache's)
(= (python:show-warnings $file $ws)
   (if (== $ws ()) () (python:show-warnings-of $file (python:file-lines $file) $ws)))
(= (python:show-warnings-of $file $lines $ws)
   (if (== $ws ()) ()
     (let (c:syntax-warning $m $l $c $el $ec) (car-atom $ws)
       (let $u (system:write stderr (python:warning-text $file $lines $l "SyntaxWarning" $m))
         (python:show-warnings-of $file $lines (cdr-atom $ws))))))
(= (python:warning-text $file $lines $l $category $m)
   (let $head (str:concat (str:concat (str:concat $file ":") (str:concat (str:number->string $l) ": "))
                          (str:concat (str:concat $category ": ") (str:concat $m "\n")))
     (case (python:file-line $lines $l)
       (((line $t) (str:concat $head (str:concat (str:concat "  " (str:trim-props 3848294891520 "both" $t)) "\n")))
        ($none $head)))))
; a file's lines, () when it does not exist; linecache.getline: line L of
; them as text, (line TEXT), or (no-line)
(= (python:file-lines $file) (if (fs:exists $file) (str:split "\n" (fs:read-text $file)) ()))
(= (python:file-line $lines $l)
   (if (if (>= $l 1) (<= $l (size-atom $lines)) false)
       (let $t (index-atom $lines (- $l 1))
         (if (if (== $l (size-atom $lines)) (== $t "") false) (no-line) (line $t)))
       (no-line)))
; the main program's file as CPython names it (config_run_filename_abspath):
; a relative path joined to the working directory as written, unnormalized;
; else the name a build stage gives it (CETTA_PY_CO_FILENAME, as CPython's
; compileall -d names the files it compiles)
(= (python:main-source)
   (let $named (system:getenv-or-default "CETTA_PY_CO_FILENAME" "")
     (if (== $named "")
         (let $ps (pipeline:current-sources)
           (if (== $ps ()) "" (python:absolute-path (car-atom $ps))))
         $named)))
(= (python:absolute-path $p)
   (if (== $p "") $p
     (if (== (str:byte-slice $p 0 1) "/") $p (str:concat (str:concat (fs:canonical-path ".") "/") $p))))
