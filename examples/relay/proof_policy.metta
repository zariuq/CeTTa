; One checked proof, then change which reductions are admitted.
; The remaining DFS agenda is not restarted. Completion refers only
; to the policy used; it is not a decision of satisfiability.
!(import-as! &self superposition sp)
(= (order) (quote ((q 2) (f 1) (g 1) (a 0) (b 0))))
(Equation orient (f $x) (g $x))
(Neg root (q (f a) (f a)))
(Pos finish (q (g a) (g a)))
!(bind! &control (new-space))
!(add-atom &control (Use sp:keep))
(= (allow-step $side $before $after)
   (let $p (match &control (Use $p) $p) ($p $side $before $after)))
!(bind! &jobs (work:live (sp:search &self (order) allow-step)))
!(work:schedule &jobs dfs)
!(let (Page ($p) $more) (take &jobs 1) (Checked (sp:verify &self (order) $p) $more))
!(count (transform:commit-one &control (take (Use sp:keep)) (Use sp:positive)))
!(take &jobs 2)
