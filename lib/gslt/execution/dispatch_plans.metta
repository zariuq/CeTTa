; Guarded arms and live publication.
; ARMS is a PeTTa expression list of:
;   (guarded NAME GUARD-VERDICT PLAN ANSWER)
;   (otherwise NAME PLAN ANSWER)  ; optional, only allowed as the final arm
; Note: GUARD-VERDICT is evaluated by the caller or passed as an already-computed observation verdict
;       (observed yes | no | unknown ...) — or a lazy thunk via (disp:run-plan ...)
; Passing a list of arms where GUARD is evaluated ONLY when reached (short-circuit!), we represent
; each guarded arm's guard as a 0-ary observation spec:
;   (guarded NAME (obs-control OBS PATH THEORY LIB DECL SORT START) PLAN ANSWER)
;   or (guarded NAME (verdict V) PLAN ANSWER)
; so later arms' guards are NOT even evaluated if an earlier arm commits or stays pending!

(: tcalc:dispatch-resolve (-> Symbol Atom %Undefined%))
(: execution:dispatch-resolve (-> Symbol Atom %Undefined%))
(= (tcalc:dispatch-resolve $policy $arms)
   (gslt:reply-or-hold (execution:dispatch-resolve $policy $arms)
     tcalc:dispatch-resolve ($policy $arms)))
(= (execution:dispatch-resolve $policy $arms)
   (if (or (== $policy speculative-commit) (== $policy immediate-once))
       (if (disp:valid-arms $arms)
           (disp:walk-arms $policy $arms)
           (tcalc:dispatch-invalid "malformed dispatch arms (expected guarded arms and optional final otherwise)" $arms))
       (tcalc:dispatch-invalid "dispatch policy must be speculative-commit or immediate-once" $policy)))

(= (disp:valid-arms $arms)
   (if (== (get-metatype $arms) Expression)
       (if (== $arms ()) True
           (let ($arm $rest) (decons-atom $arms)
             (if (and (== (get-metatype $arm) Expression) (not (== $arm ())))
                 (let ($tag $body) (decons-atom $arm)
                   (if (== $tag guarded)
                       (if (== (size-atom $arm) 5) (disp:valid-arms $rest) False)
                   (if (== $tag otherwise)
                       (and (== (size-atom $arm) 4) (== $rest ()))
                       False)))
                 False)))
       False))

(= (disp:eval-guard $g)
   (case $g
     (((verdict $v) $v)
      ((obs-control $obs $path $theory $lib $decl $sort $start)
       (execution:control-observe $obs $path $theory $lib $decl $sort $start))
      ($other (tcalc:dispatch-invalid "unknown guard form" $g)))))

(= (disp:walk-arms $policy $arms)
   (if (== $arms ()) (dispatch-exhausted none)
       (let ($arm $rest) (decons-atom $arms)
         (case $arm
           (((guarded $name $guard $plan $answer)
             (let $verdict (disp:eval-guard $guard)
               (case $verdict
                 (((observed yes) (disp:try-plan $policy $name $plan $answer $rest))
                  ((observed yes $detail) (disp:try-plan $policy $name $plan $answer $rest))
                  ((observed no) (disp:walk-arms $policy $rest))
                  ((observed no $detail) (disp:walk-arms $policy $rest))
                  ((observed unknown) (dispatch-pending $name unknown))
                  ((observed unknown $detail) (dispatch-pending $name unknown))
                  ($otherResult $otherResult)))))
            ((otherwise $name $plan $answer)
             (disp:try-plan $policy $name $plan $answer ())))))))

(= (disp:try-plan $policy $name $plan $answer $rest)
   (let $got (collapse (disp:run-plan $policy $plan $answer))
     (if (== $got ())
         (if (== $rest ()) (dispatch-exhausted $name) (disp:walk-arms $policy $rest))
         (let ($first $more) (decons-atom $got) (dispatched $name $first)))))

; speculative-commit delegates directly to tcalc:commit-first (private transaction, rolls back on fail)
(= (disp:run-plan speculative-commit $plan $answer)
   (once (tcalc:commit-first $plan $answer)))

; immediate-once runs the exact same plan spine directly on live spaces without transaction rollback,
; wrapped in PeTTa's once (matching docs/stream-control.txt: answerless branch writes persist!)
(= (disp:run-plan immediate-once $plan $answer)
   (if (tc-control:valid $plan)
       (once (disp:imm-walk $plan $answer))
       (Error $plan InvalidTransformPlan)))

(= (disp:imm-walk $plan $answer)
   (if (== $plan ()) $answer
       (let ($first $rest) (decons-atom $plan) (disp:imm-step $first $rest $answer))))

(= (disp:imm-step (fail) $rest $answer) (empty))
(= (disp:imm-step (make $space $term) $rest $answer)
   (let $_m (add-atom $space $term) (disp:imm-walk $rest $answer)))
(= (disp:imm-step (choose $left $right) $rest $answer)
   (let $path (superpose ($left $right))
     (let $full (tc-control:append $path $rest) (disp:imm-walk $full $answer))))
(= (disp:imm-step (read $space $pattern) $rest $answer)
   (disp:imm-match read $space $pattern $rest $answer))
(= (disp:imm-step (take $space $pattern) $rest $answer)
   (disp:imm-match take $space $pattern $rest $answer))
(= (disp:imm-match $mode $space $pattern $rest $answer)
   (let $candidates (tf:propose $space (($mode $pattern)) (tc-control:next $rest $answer))
     (let (tf:cand (($use $where $atom))) (superpose $candidates)
       (let (tf:fired ((tc-control:next $tail $value)))
            (tf:fire $space (($use $where $atom) (tf:as $pattern $atom))
              (tc-control:next $rest $answer))
         (disp:imm-walk $tail $value)))))
(= (disp:imm-step (absent $space $pattern) $rest $answer)
   (let (tf:fired ((tc-control:continue))) (tf:fire $space ((absent $pattern)) (tc-control:continue))
     (disp:imm-walk $rest $answer)))
