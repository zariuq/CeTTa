; Move a signed modal answer along a checked route.
; gslt:transport-transform-modal ROUTE FRAMES ENDPOINT FORMULA RECEIPT LIBRARY WORK
;
; A visit compiles each arrow once. Terms in the question and proof
; edges travel by that same action. The receiver checks the resulting
; evidence, including coverage at just the sites where it was used.
!(import! &self "tcalc_gslt_ind.metta")

(: gslt:transport-transform-modal (-> %Undefined% %Undefined% %Undefined% Atom Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-transform-modal $route $frames $endpoint $formula $receipt $library $work)
   (modal:outcomes transport (collapse
     (modal:transport $route $frames $endpoint $formula $receipt $library $work))))

(: modal:transport (-> %Undefined% %Undefined% %Undefined% Atom Atom %Undefined% %Undefined% %Undefined%))
(= (modal:transport $route $frames $endpoint $formula $receipt $library $work)
   (if (is-ground (quote $route))
       (case (ind:fields via $route)
         (((Ok $path)
           (case (modal:start $frames $endpoint $formula $library $work (replay $receipt))
             (((CheckedModal $stage $sign $question $proof)
               (modal:result (modal:send $path (CheckedModal $stage $sign $question $proof) $library $work)))
              ($bad (modal:result $bad)))))
          ($bad $bad)))
       (gslt:refused "expected a ground route for a modal answer" $route)))
