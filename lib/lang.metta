; First-class language packages (HE dialect entrypoint).
; Imports HE standard libraries, provides the HE lang-dialect:* hooks,
; and loads the shared implementation in lib/lang_core.metta.
; Keep execution with the selected language's own compiler and runtime.
!(import! &self lib_module)
!(import! &self langdef)
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self json)
!(import! &self gslt_petta)

(: __cetta_lib_module_compile_language_v1 (-> Atom Atom Atom))

(= (lang-dialect:resolve-state $other)
   (if (== (get-metatype $other) Grounded)
     (case (get-state $other)
       (((Error $call $reason) $other)
        ($value $value)))
     $other))

(= (lang-dialect:compile-native $language $source)
   (function (chain (eval (__cetta_lib_module_compile_language_v1 $language $source))
     $result (return $result))))

; Programs are unfolded into PeTTa so far.
(= (lang-dialect:definition $path $theory $library) (gslt:invalid "a program is unfolded for PeTTa only" $theory))
(= (lang-dialect:unfold $definition $text) $definition)

(= (lang-dialect:try-parse $source)
   (parse $source))

; In a module &self is the module's own space.
(= (lang-dialect:program-space) (context-space))

(= (lang-dialect:init-compiler-space $space)
   (let* (($_1 (import! $space str))
          ($_2 (import! $space json)))
     ()))

(= (lang-dialect:is-space? $x)
   (let $ty (get-type $x)
     (if (== $ty SpaceType)
       True
       (if (== (get-metatype $ty) Expression)
         (if (> (size-atom $ty) 0) (== (car-atom $ty) Space) False)
         False))))

!(import! &self "lang_core.metta")
