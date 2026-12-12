; Parity test: (kernel-mode paper) and (kernel-mode tcalc-binder) produce the
; exact same verdict, summary, and entries as the default compiled kernel.
; Run from repository root: ./cetta tests/megalodon/test_paper_kernel_mode.metta
!(import! &self megalodon)

(= (doc-report (Megalodon.document $t $a $verdict $summary $entries))
   ($verdict $summary $entries))

(= (check-parity $path)
   (let* (($r-def   (doc-report (mg:check-document () $path ())))
          ($r-comp  (doc-report (mg:check-document () $path ((kernel-mode compiled)))))
          ($r-bind  (doc-report (mg:check-document () $path ((kernel-mode tcalc-binder)))))
          ($r-paper (doc-report (mg:check-document () $path ((kernel-mode paper))))))
     (if (and (== $r-def $r-comp) (and (== $r-def $r-bind) (== $r-def $r-paper)))
         (PASS $path)
         (FAIL $path $r-def $r-paper))))

!(check-parity "examples/tcalc_hotg_checked_source.mg")
!(check-parity "tests/megalodon/verdict/checked-identity.mg")
!(check-parity "tests/megalodon/verdict/transitive.mg")
!(check-parity "tests/megalodon/verdict/budget.mg")
!(check-parity "tests/megalodon/verdict/proved-after-admit.mg")
!(check-parity "tests/megalodon/elab/sections_ok.mg")
!(check-parity "tests/megalodon/elab/binders_ok.mg")
!(check-parity "tests/megalodon/elab/tac_basic_ok.mg")
!(check-parity "tests/megalodon/elab/tac_type_megaauto_ok.mg")
