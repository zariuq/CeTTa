; First-class language packages (PeTTa dialect entrypoint).
; Imports PeTTa standard libraries, provides the PeTTa lang-dialect:* hooks,
; and loads the shared implementation in lib/lang_core.metta.
; Keep execution with the selected language's own compiler and runtime.
!(import! &self lib_he)
!(import! &self (library lib_module))
!(import! &self (library langdef))
!(import! &self (library system))
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self (library json))
!(import! &self (library gslt_programs))

(= (lang-dialect:resolve-state $other)
   (case (catch (get-state $other))
     (((Error $call $reason) $other)
      ($value $value))))

(= (lang-dialect:compile-native $language $source)
   (__cetta_lib_module_compile_language_v1 $language $source))

(= (lang-dialect:definition $path $theory $library) (gslt:definition-of $path $theory $library))
(= (lang-dialect:unfold $definition $text) (gslt:unfolded-program $definition $text))

(= (lang-dialect:try-parse $source)
   (catch (parse $source)))

(= (lang-dialect:program-space) &self)

(= (lang-dialect:init-compiler-space $space)
   (let* (($_1 (import! $space (library str)))
          ($_2 (import! $space (library json))))
     ()))

(= (lang-dialect:is-space? $x)
   (is-space $x))

!(import! &self (library lang_core))
