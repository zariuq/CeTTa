; Live transactional plan execution for parametric valuation & resolver
; (PeTTa-only; requires lib_tcalc_control and logic_plans).
(= (res:exec-live-plan speculative-commit $plan $answer)
   (let $got (collapse (once (tcalc:commit-first $plan $answer)))
     (if (== $got ()) PlanFail (let ($first $more) (decons-atom $got) (PlanOk $first)))))
(= (res:exec-live-plan immediate-once $plan $answer)
   (if (tc-control:valid $plan)
       (let $got (collapse (once (logic:imm-walk $plan $answer)))
         (if (== $got ()) PlanFail (let ($first $more) (decons-atom $got) (PlanOk $first))))
       (Error $plan InvalidTransformPlan)))
