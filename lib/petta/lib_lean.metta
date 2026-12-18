; Lean 4 export checking with sealed declaration handles.
; Import with (import! &self lib_lean).
; Profiles standard, open and sealed use the default engine. An explicit
; native, metta or derived selection can take -open or -sealed as a suffix.
; To use the legacy Transform catalogue, select fast or fast-open.

; Relative to the supplied compiled GSLTs. This operation issues no sealed declarations.
(= (lean:check-authored $input $kernel $logic $policy $fuel $work)
   (__cetta_lib_lean_check-authored $input $kernel $logic $policy $fuel $work))

(= (lean:write-derivations $input $kernel $logic $policy $fuel $work $output)
   (__cetta_lib_lean_write-derivations $input $kernel $logic $policy $fuel $work $output))

(= (lean:theory) (__cetta_lib_lean_theory standard))
(= (lean:theory $profile) (__cetta_lib_lean_theory $profile))

(= (lean:environment $path) (__cetta_lib_lean_environment $path standard))
(= (lean:environment $path $backend) (__cetta_lib_lean_environment $path $backend))

; A sealed theory in place of a backend supplies the common assumptions.
; Checking a branch leaves that theory intact. A load extends the theory.
(= (lean:check-file $path) (__cetta_lib_lean_check-file $path standard))
(= (lean:check-file $path $backend) (__cetta_lib_lean_check-file $path $backend))

(= (lean:check-receipt $export $proof) (__cetta_lib_lean_check-receipt $export $proof standard))
(= (lean:check-receipt $export $proof $profile) (__cetta_lib_lean_check-receipt $export $proof $profile))

(= (lean:load-file $th $path) (__cetta_lib_lean_load-file $th $path))

(= (lean:add $th $path) (__cetta_lib_lean_add $th $path inherit))
(= (lean:add $th $path $backend) (__cetta_lib_lean_add $th $path $backend))

(= (lean:check-ndjson $th $ndjson) (__cetta_lib_lean_check-ndjson $th $ndjson))

(= (lean:theorem $th $name) (__cetta_lib_lean_theorem $th $name))
(= (lean:name $thm) (__cetta_lib_lean_name $thm))
(= (lean:kind $thm) (__cetta_lib_lean_kind $thm))
(= (lean:hashes $thm) (__cetta_lib_lean_hashes $thm))

(= (lean:axioms $thm) (__cetta_lib_lean_axioms $thm))
(= (lean:axioms $th $name) (__cetta_lib_lean_axioms $th $name))

(= (lean:same-declaration $a $b) (__cetta_lib_lean_same-declaration $a $b))

(= (lean:explain $th) (__cetta_lib_lean_explain $th ""))
(= (lean:explain $th $root) (__cetta_lib_lean_explain $th $root))

(= (lean:rules) (__cetta_lib_lean_rules all))
(= (lean:backend $th) (__cetta_lib_lean_backend $th))
(= (lean:stats $th) (__cetta_lib_lean_stats $th))
(= (lean:budget $th $steps) (__cetta_lib_lean_budget $th $steps))
(= (lean:live) (__cetta_lib_lean_live all))
