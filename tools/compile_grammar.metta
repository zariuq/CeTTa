; Compiles a grammar and stores its parser, for the commands that read files of this language:
;
;   cetta --no-results --lang petta tools/compile_grammar.metta [--reader NAME] PARSER MODULE THEORY CATEGORY
;
; PARSER is the file that is written. MODULE is a file in langdef, for instance megalodon/MgSyntax.module,
; and the parser reads the texts of this category of its theory. With --reader transform the file is the
; program of the calculus that these commands take with the same option.
; The exit status is 0 if PARSER is written, 1 if it is not, and 3 for other arguments than these.
!(import! &self "../lib/checker_session.metta")
!(import! &self "../lib/tcalc_gslt_texts.metta") ; so it is there for the directive below, which asks for it
(= (compile-grammar:main $arguments)
   (case $arguments
     (((cons $parser (cons $module (cons $theory (cons $category ()))))
       (let ($file $grammar $of $start) (map-atom ($parser $module $theory $category) $x (checker:text $x))
         (case (checker:store-parser $file $grammar $of $start)
           ((true 0) ($why (let $_said (println! $why) 1))))))
      ((cons $option (cons $name $more))
       (let* (($given (checker:text $option)) ($reader (checker:text $name)))
         (if (== $given "--reader") (if (checker:use-reader $reader) (compile-grammar:main $more) (compile-grammar:usage))
             (compile-grammar:usage))))
      ($_ (compile-grammar:usage)))))
(= (compile-grammar:usage) (checker:usage "arguments: [--reader NAME] PARSER MODULE THEORY CATEGORY"))
!(let $status (compile-grammar:main (system:args)) (system:exit $status))
!(system:exit 3)
