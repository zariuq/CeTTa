; Lean 4 export checking with sealed declaration handles.
; Import with (import! &self lib_lean).
;
; Environments/theories and admitted declarations are opaque sealed handles:
; printed forms carry no authority and cannot reconstruct a theory or theorem.
;
; Profiles / Backends:
;   standard / open / sealed  default engine with standard, user or no axioms
;   native / metta / derived  choose a procedure, optionally suffixed by
;                             -open or -sealed. For example, metta-open.
;   fast / fast-open          legacy Transform catalogue
;   c11 / c                   reference C11 tcalc engine (standard Lean axioms)
;   vericore                  x86-64 decision objects (standard axioms)
;   vericore-open             x86-64 decision objects (allows user axioms)
;   vericore-sealed           x86-64 decision objects (refuses all axioms)
;   checked / differential    compare C11 and x86-64 decisions

; Relative to the supplied compiled GSLTs. This operation issues no sealed declarations.
(: lean:check-authored (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_check-authored (-> Atom Atom Atom Atom Atom Atom Atom))
(= (lean:check-authored $input $kernel $logic $policy $fuel $work)
   (function (chain (eval (__cetta_lib_lean_check-authored $input $kernel $logic $policy $fuel $work))
                    $answer (return $answer))))

(: lean:write-derivations (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_write-derivations (-> Atom Atom Atom Atom Atom Atom Atom Atom))
(= (lean:write-derivations $input $kernel $logic $policy $fuel $work $output)
   (function (chain (eval (__cetta_lib_lean_write-derivations $input $kernel $logic $policy $fuel $work $output))
                    $answer (return $answer))))

(: lean:theory (-> Atom))
(: __cetta_lib_lean_theory (-> Atom Atom))
(= (lean:theory)
   (function (chain (eval (__cetta_lib_lean_theory standard)) $result (return $result))))

(: lean:theory (-> %Undefined% Atom))
(= (lean:theory $profile)
   (function (chain (eval (__cetta_lib_lean_theory $profile)) $result (return $result))))

(: lean:environment (-> %Undefined% Atom))
(: __cetta_lib_lean_environment (-> Atom Atom Atom))
(= (lean:environment $path)
   (function (chain (eval (__cetta_lib_lean_environment $path standard)) $result (return $result))))

(: lean:environment (-> %Undefined% %Undefined% Atom))
(= (lean:environment $path $backend)
   (function (chain (eval (__cetta_lib_lean_environment $path $backend)) $result (return $result))))

; The optional second argument can also be a sealed theory from a named
; engine. The file is then checked over that theory in a temporary scope.
; Use lean:load-file to retain the admitted declarations.
(: lean:check-file (-> %Undefined% Atom))
(: __cetta_lib_lean_check-file (-> Atom Atom Atom))
(= (lean:check-file $path)
   (function (chain (eval (__cetta_lib_lean_check-file $path standard)) $result (return $result))))

(: lean:check-file (-> %Undefined% %Undefined% Atom))
(= (lean:check-file $path $backend)
   (function (chain (eval (__cetta_lib_lean_check-file $path $backend)) $result (return $result))))

; Replay an MMB proof against the claims reconstructed from a full
; export. No separately supplied MM0 specification selects those claims.
(: lean:check-receipt (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_check-receipt (-> Atom Atom Atom Atom))
(= (lean:check-receipt $export $proof)
   (function (chain (eval (__cetta_lib_lean_check-receipt $export $proof standard)) $result (return $result))))

(: lean:check-receipt (-> %Undefined% %Undefined% %Undefined% Atom))
(= (lean:check-receipt $export $proof $profile)
   (function (chain (eval (__cetta_lib_lean_check-receipt $export $proof $profile)) $result (return $result))))

(: lean:load-file (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_load-file (-> Atom Atom Atom))
(= (lean:load-file $th $path)
   (function (chain (eval (__cetta_lib_lean_load-file $th $path)) $result (return $result))))

(: lean:add (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_add (-> Atom Atom Atom Atom))
(= (lean:add $th $path)
   (function (chain (eval (__cetta_lib_lean_add $th $path inherit)) $result (return $result))))

(: lean:add (-> %Undefined% %Undefined% %Undefined% Atom))
(= (lean:add $th $path $backend)
   (function (chain (eval (__cetta_lib_lean_add $th $path $backend)) $result (return $result))))

(: lean:check-ndjson (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_check-ndjson (-> Atom Atom Atom))
(= (lean:check-ndjson $th $ndjson)
   (function (chain (eval (__cetta_lib_lean_check-ndjson $th $ndjson)) $result (return $result))))

(: lean:theorem (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_theorem (-> Atom Atom Atom))
(= (lean:theorem $th $name)
   (function (chain (eval (__cetta_lib_lean_theorem $th $name)) $result (return $result))))

(: lean:name (-> %Undefined% Atom))
(: __cetta_lib_lean_name (-> Atom Atom))
(= (lean:name $thm)
   (function (chain (eval (__cetta_lib_lean_name $thm)) $result (return $result))))

(: lean:kind (-> %Undefined% Atom))
(: __cetta_lib_lean_kind (-> Atom Atom))
(= (lean:kind $thm)
   (function (chain (eval (__cetta_lib_lean_kind $thm)) $result (return $result))))

(: lean:hashes (-> %Undefined% Atom))
(: __cetta_lib_lean_hashes (-> Atom Atom))
(= (lean:hashes $thm)
   (function (chain (eval (__cetta_lib_lean_hashes $thm)) $result (return $result))))

(: lean:axioms (-> %Undefined% Atom))
(: __cetta_lib_lean_axioms (-> Atom Atom))
(= (lean:axioms $thm)
   (function (chain (eval (__cetta_lib_lean_axioms $thm)) $result (return $result))))

(: lean:axioms (-> %Undefined% %Undefined% Atom))
(= (lean:axioms $th $name)
   (function (chain (eval (__cetta_lib_lean_axioms $th $name)) $result (return $result))))

(: lean:same-declaration (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_same-declaration (-> Atom Atom Atom))
(= (lean:same-declaration $a $b)
   (function (chain (eval (__cetta_lib_lean_same-declaration $a $b)) $result (return $result))))

(: lean:explain (-> %Undefined% Atom))
(: __cetta_lib_lean_explain (-> Atom Atom Atom))
(= (lean:explain $th)
   (function (chain (eval (__cetta_lib_lean_explain $th "")) $result (return $result))))

(: lean:explain (-> %Undefined% %Undefined% Atom))
(= (lean:explain $th $root)
   (function (chain (eval (__cetta_lib_lean_explain $th $root)) $result (return $result))))

(: lean:rules (-> Atom))
(: __cetta_lib_lean_rules (-> Atom Atom))
(= (lean:rules)
   (function (chain (eval (__cetta_lib_lean_rules all)) $result (return $result))))

(: lean:backend (-> %Undefined% Atom))
(: __cetta_lib_lean_backend (-> Atom Atom))
(= (lean:backend $th)
   (function (chain (eval (__cetta_lib_lean_backend $th)) $result (return $result))))

(: lean:stats (-> %Undefined% Atom))
(: __cetta_lib_lean_stats (-> Atom Atom))
(= (lean:stats $th)
   (function (chain (eval (__cetta_lib_lean_stats $th)) $result (return $result))))

(: lean:budget (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_lean_budget (-> Atom Atom Atom))
(= (lean:budget $th $steps)
   (function (chain (eval (__cetta_lib_lean_budget $th $steps)) $result (return $result))))

(: lean:live (-> Atom))
(: __cetta_lib_lean_live (-> Atom Atom))
(= (lean:live)
   (function (chain (eval (__cetta_lib_lean_live all)) $result (return $result))))
