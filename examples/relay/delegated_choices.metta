; 3-step tool-change inspection: Fixed vs Delegated vs Replan under identical
; observations (o0=tool, o1=flaw|Unseen, o2=Intact|Ruined) and horizon 3; (Delibs upfront online).
; Steady: Grind fixes Crack on both tools. Changed: Grind shatters Ceramic (Broken);
; Lap fixes Ceramic only (-2). Gate sees Intact (Good/Flawed) vs Ruined (Broken/Overcut).
; Delegated intention is pure (stage, obs) -> action, forgetting tool-at-step-0 at stage 1.
!(bind! &worlds (quote ((Steel Clear) (Steel Crack) (Ceramic Clear) (Ceramic Crack))))
!(bind! &cheap-intention
   (fn stage (fn obs (case (stage obs)
     (((0 $_o) Inspect) ((1 Clear) Pass) ((1 Crack) Grind) ((1 $_o) Pass) ((2 Intact) Ship) ((2 $_o) Hold))))))
(= (actions $st) (case $st ((0 (quote (Inspect Bypass))) (1 (quote (Pass Grind Lap))) (2 (quote (Ship Hold))))))
(= (gate-obs $s) (if (or (== $s Good) (== $s Flawed)) Intact Ruined))

(= (step $ctx $stage (State $t $f $st) $act)
   (case ($stage $act)
     (((0 Inspect) (Step -1 (State $t $f $st) $f))
      ((0 Bypass)  (Step 0  (State $t $f $st) Unseen))
      ((1 Pass)    (let $s (if (== $f Clear) Good Flawed) (Step 0 (State $t $f $s) (gate-obs $s))))
      ((1 Grind)   (let $s (if (== $f Clear) Overcut
                             (if (and (== $ctx Changed) (== $t Ceramic)) Broken Good))
                     (Step -1 (State $t $f $s) (gate-obs $s))))
      ((1 Lap)     (let $s (if (== $f Clear) Overcut (if (== $t Ceramic) Good Flawed))
                     (Step -2 (State $t $f $s) (gate-obs $s))))
      ((2 Ship)    (Step (if (== $st Good) 10 (if (== $st Broken) -10 -6)) (State $t $f $st) Done))
      ((2 Hold)    (Step 0 (State $t $f $st) Done)))))

(= (step-rew   (Step $r $_s $_o)) $r)
(= (step-state (Step $_r $s $_o)) $s)
(= (step-obs   (Step $_r $_s $o)) $o)
(= (ep-rew     (Ep $_w $_a $_s $r $_d)) $r)
(= (ep-del     (Ep $_w $_a $_s $_r $d)) $d)
(= (ep-good    (Ep $_w $_a $s $_r $_d)) (if (== $s Good) 1 0))
(= (ep-world   (Ep $w $_a $_s $_r $_d)) $w)
(= (sum-vals   $xs) (foldl-atom $xs 0 $a $x (+ $a $x)))
(= (append-one $xs $y) (if (== $xs ()) (quote ($y)) (cons-atom (car-atom $xs) (append-one (cdr-atom $xs) $y))))
(= (better     (Choice $a $v) (Choice $b $w)) (if (> $w $v) (Choice $b $w) (Choice $a $v)))
(= (pick-best  $cs) (foldl-atom (cdr-atom $cs) (car-atom $cs) $b $c (better $b $c)))
(= (choice-val (Choice $_a $v)) $v)

(= (belief-init $worlds $obs)
   (map-atom (filter-atom $worlds $w (== (car-atom $w) $obs)) $w (State (car-atom $w) (car-atom (cdr-atom $w)) Raw)))
(= (eval-act $ctx $stage $belief $act)
   (let* (($steps (map-atom $belief $s (step $ctx $stage $s $act)))
          ($imm   (sum-vals (map-atom $steps $x (step-rew $x)))))
     (if (== $stage 2) (Choice $act $imm)
       (let* (($obs-set (unique-atom (map-atom $steps $x (step-obs $x))))
              ($fut (sum-vals (map-atom $obs-set $o
                      (let $sub (map-atom (filter-atom $steps $x (== (step-obs $x) $o)) $y (step-state $y))
                        (choice-val (best-act $ctx (+ $stage 1) $sub)))))))
         (Choice $act (+ $imm $fut))))))
(= (best-act $ctx $stage $belief)
   (pick-best (map-atom (actions $stage) $a (eval-act $ctx $stage $belief $a))))

(= (decide $ctx $stage $obs $ctrl $worlds)
   (case $ctrl
     (((Fixed $plan)  (Dec (car-atom $plan) (Fixed (cdr-atom $plan)) 0))
      ((Delegated $f) (Dec (($f $stage) $obs) (Delegated $f) 0))
      ; Save one distinction at the rack and discard it after the bench.
      ((Remember $f)
       (Dec (($f $stage) $obs) (Bench $f (== $obs Ceramic)) 0))
      ((Bench $f $ceramic)
       (Dec (if (and (== $ctx Changed) (and $ceramic (== $obs Crack)))
              Lap (($f $stage) $obs)) (Delegated $f) 0))
      ((Replan $b)
       (let* (($bel (if (== $b Start) (belief-init $worlds $obs)
                      (map-atom (filter-atom $b $x (== (step-obs $x) $obs)) $y (step-state $y))))
              ((Choice $a $_v) (best-act $ctx $stage $bel)))
         (Dec $a (Replan (map-atom $bel $s (step $ctx $stage $s $a))) 1))))))

(= (run-loop $ctx $stage $st $obs $ctrl $worlds $acts $rew $del)
   (if (== $stage 3) (let (State $t $f $s) $st (Ep ($t $f) $acts $s $rew $del))
       (let* (((Dec $a $ctrl2 $d) (decide $ctx $stage $obs $ctrl $worlds))
              ((Step $r $st2 $obs2) (step $ctx $stage $st $a)))
         (run-loop $ctx (+ $stage 1) $st2 $obs2 $ctrl2 $worlds (append-one $acts $a) (+ $rew $r) (+ $del $d)))))
(= (run-ep $ctx $w $ctrl $worlds)
   (run-loop $ctx 0 (State (car-atom $w) (car-atom (cdr-atom $w)) Raw) (car-atom $w) $ctrl $worlds () 0 0))
(= (best-fixed $ctx $worlds)
   (pick-best (foldl-atom (actions 0) () $a0s $a0 (foldl-atom (actions 1) $a0s $a1s $a1
     (foldl-atom (actions 2) $a1s $a2s $a2
       (let $seq (quote ($a0 $a1 $a2))
         (cons-atom (Choice $seq (sum-vals (map-atom $worlds $w (ep-rew (run-ep $ctx $w (Fixed $seq) $worlds))))) $a2s)))))))
(= (eval-policy $name $note $up $ctx $ctrl $worlds)
   (let $eps (map-atom $worlds $w (run-ep $ctx $w $ctrl $worlds))
     (Policy $name $note (Total (sum-vals (map-atom $eps $e (ep-rew $e))))
       (Good (sum-vals (map-atom $eps $e (ep-good $e))))
       (Delibs $up (sum-vals (map-atom $eps $e (ep-del $e)))) (Episodes $eps))))

(= (eval-context $ctx $worlds)
   (let* (((Choice $plan $_v) (best-fixed $ctx $worlds))
          ($pf (eval-policy Fixed     (Plan $plan)         1 $ctx (Fixed $plan)              $worlds))
          ($pd (eval-policy Delegated (Memory current-obs) 1 $ctx (Delegated &cheap-intention) $worlds))
          ($pm (eval-policy Remember  (Memory material)    1 $ctx (Remember &cheap-intention) $worlds))
          ($pr (eval-policy Replan    (Memory full-belief) 0 $ctx (Replan Start)             $worlds))
          ((Policy $_1 $_2 (Total $td) $_3 $_4 (Episodes $ed)) $pd)
          ((Policy $_5 $_6 (Total $tr) $_7 $_8 (Episodes $_er)) $pr))
     (Context $ctx (Regret (- $tr $td))
       (DelegatedMissed (map-atom (filter-atom $ed $e (== (ep-good $e) 0)) $e (ep-world $e))) ($pf $pd $pm $pr))))

; --- SUMMARY ---
!(DelegatedChoices (Horizon 3)
   (Steady  (eval-context Steady  &worlds))
   (Changed (eval-context Changed &worlds) (Forgets tool-at-step-0)))
