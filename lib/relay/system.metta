; The session supplies the arguments as data. The clock reads elapsed
; time from the same monotonic source used by the other languages.
(= (system:args) (__cetta_lib_system_args ()))
(= (system:arg $i) (__cetta_lib_system_arg $i))
(= (system:argc) (__cetta_lib_system_arg_count ()))
(= (system:has-args) (__cetta_lib_system_has_args ()))
(= (system:is-flag $arg) (__cetta_lib_system_is_flag_arg $arg))
(= (system:monotonic-ns) (__cetta_lib_system_monotonic_ns ()))
