; A module's equations, run after the importer gives a head they hold as
; data its first definition, call it; with import! linking the module as a
; dependency as with import! copying it.
!(import! &self live_reading_fast_paths_module)
!(Imported (from-module31))
!(add-atom &self (= (late31) defined))
!(ImportedDefined (from-module31))
; A directive that runs inside the running one, a form of a file it imports,
; leaves the running one to read the program as it has changed since it began.
(= (importing) (let $u (add-atom &self (= (late32) defined))
                 (let $v (import! &forms live_reading_fast_paths_forms) (late32))))
!(ImportedMeanwhile (importing))
