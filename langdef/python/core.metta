; Python's core: the abstract syntax of the ast stage, with the symbol tables
; the scope program gives it, desugared by Core.module's compiled program
; (generated/core_program_v1.metta), whose host relations ask host_core.metta
; and the scope and ast stages' hosts, which that program links.  The core
; stage of langdef.metta: its value is the module's code object.
!(import! &self scope)
!(import! &self python_stages)
!(import! &self str)
!(import! &self fs)
!(import! &self system)
!(import! &self float)

(= (python:append-flat $xs $ys)
   (if (== $xs ()) $ys
     (let ($h $t) (decons-atom $xs) (cons-atom $h (python:append-flat $t $ys)))))

; a compilation: (python:compiled CODE WARNINGS), CODE the module's code or the
; (Error WHERE WHY) that refuses it, WARNINGS its SyntaxWarnings in the order
; CPython emits them: the AST preprocessor's, found before the symbol tables
; are built, then the code generator's
(= (python:core-of-ast $ast $file)
   (let $fw (pystage:finally-warnings $ast)
     (case (pystage:scope-rewrite (quote (SScope $ast)))
       (((py-stage:ok (st:fail (st:err $why $line $col $eline $ecol)))
         (python:compiled (Error (python:scope) (python:syntax-error $why $line $col $eline $ecol)) $fw))
        ((py-stage:ok $table) (python:core-of $ast $table $file $fw))
        ($other (python:compiled (Error (python:scope) "no symbol table") $fw))))))

; the core stage of the program run: its compilation's warnings are shown as
; CPython shows them while it compiles (python:show-warnings), after the
; parser's (the ast stage's)
(= (python:core-of-main $ast)
   (case (python:core-of-ast $ast (python:main-source))
     (((python:compiled $code $ws) (let $u (python:show-warnings (python:main-source) $ws) $code)))))

; a compilation's names are interned before its code objects are made, and
; its constants after; under from __future__ import annotations its annotations
; are compiled as their text; its code objects carry FILE (co_filename).  FW:
; the warnings found before it
(= (python:core-of $ast $table $file $fw)
   (case (pystage:core-of $ast $table $file)
     (((py-stage:core-result $res $cw) (python:compiled $res (python:append-flat $fw $cw)))
      ($other (python:compiled (Error (python:core) "no core") $fw)))))
