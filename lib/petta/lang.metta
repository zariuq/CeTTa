; First-class language packages (PeTTa dialect entrypoint).
; Imports PeTTa standard libraries, provides the 6 PeTTa lang-dialect:* hooks,
; and loads the shared implementation in lib/lang_core.metta.
!(import! &self lib_he)
!(import! &self (library lib_module))
!(import! &self (library langdef))
!(import! &self (library system))
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self (library json))
!(import! &self (library tcalc_gslt_transform))

(= (lang-dialect:resolve-state $other)
   (case (catch (get-state $other))
     (((Error $call $reason) $other)
      ($value $value))))

(= (lang-dialect:compile-native $language $source)
   (__cetta_lib_module_compile_language_v1 $language $source))

(= (lang-dialect:try-import-mil)
   (catch (import! &self (library metta_il))))

(= (lang-dialect:try-parse $source)
   (catch (parse $source)))

(= (lang-dialect:init-compiler-space $space)
   (let* (($_1 (import! $space (library str)))
          ($_2 (import! $space (library json))))
     ()))

(= (lang-dialect:is-space? $x)
   (is-space $x))

!(import! &self (library lang_core))
