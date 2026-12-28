; Compile a granted document at two entries. There is no global install.
!(import! &self guest)
!(import! &self mathematics)
!(import! &self routes)
!(import! &self derive)

!(bind! &m (mathematics:freeze))
!(bind! &book (guest:book (document:text &source)))
(= (service $name)
   (let (Book $pick) &book ($pick (quote (Open $name)))))
!(bind! &echo (service "EchoService"))
!(bind! &bump (service "BumpService"))

; The new rule replies with Succ(q), not q. The outer name is retained.
!(bind! &job (quote (Let Zero (fn x (Fetch x (fn y (Done (Pair x y))))))))
(= (review $term)
   (let* (((Guest $a $left $before) &echo)
          ((Guest $b $right $after) &bump)
          ($query (quote (exec $term)))
          ((Inferred $old (exec $p $v) $article) ($before (quote (Query Infer $query 60000))))
          ($replay ($after (quote (Query (Replay $article) (exec $p $v) 60000))))
          ((Inferred $new (exec $q $w) $next) ($after (quote (Query Infer $query 60000)))))
     (Review (SameRules (== $a $b)) (SameFields (== $left $right))
             (Before $v)
             (Replay (case $replay (((Checked $id) Accepted) ($other $other))))
             (After $w))))
!(review (quote (Let Zero (fn x (Done x)))))
!(review &job)
; Discard the fetched value. The final answer agrees again, but the
; proof remembers the result of the intermediate computation.
!(review (quote (Then (Fetch Zero (fn x (Done x))) (fn y (Done Zero)))))
; Ignoring the reply inside Fetch itself leaves the substituted
; premise unchanged, so this article survives the changed rule.
!(review (quote (Fetch Zero (fn x (Done Zero)))))

; The typing of the route does not need the rule for Fetch.
!(let* (((Guest $old $left $before) &echo)
        ((Guest $new $right $after) &bump)
        ((Directions $model $first $last) (routes:directions $left () "Plan"))
        ($instance (derive:prove &m $left () "Plan" $model $last &job 60000))
        ($result (derive:replay &m $right () "Plan" $model &job $instance 60000)))
   (case $result
     (((CheckedInstance $fields $sort) (RouteSurvives $sort))
      ($bad $bad))))
