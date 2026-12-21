;; Proof-producing backward search by forward transitions, after
;; ngeiswei/chaining, experimental/backward-via-forward, 45de84d76d.
;; A rule is (rule NAME CONCLUSION PREMISES). Each match opens a fresh
;; instance. Keep the remaining obligations together so substitutions
;; to a shared variable reach all its occurrences.
!(import! &self lang)
!(import! &self (library lib_transform))

;; Read an explicit Space of Nil-style declarations. Only a result
;; arrow is curried. A premise which is itself an arrow stays one term.
(= (nc:rule $name $type $premises)
   (if (== (get-metatype $type) Expression)
       (if (== $type ()) (rule $name $type $premises)
           (let ($head $args) (decons-atom $type)
             (if (== $head ->)
                 (nc:arrow $name $args $premises)
                 (rule $name $type $premises))))
       (rule $name $type $premises)))
(= (nc:arrow $name $args $premises)
   (if (== $args ()) (Malformed $name)
       (let ($first $more) (decons-atom $args)
         (if (== $more ())
             (nc:rule $name $first $premises)
             (nc:arrow $name $more (nc:append $premises ($first)))))))
(= (nc:project $source)
   (let* (($entries (collapse (match $source (: $name $type) (nc:rule $name $type ()))))
          ($bad (collapse (let (Malformed $label) (superpose $entries) $label)))
          ($names (collapse (unique (let (rule $n $_c $_ps) (superpose $entries) $n)))))
     (if (and (== $bad ()) (and (== (size-atom $entries) (size-atom $names))
              (foldl-atom $names True $ok $n (and $ok (== (get-metatype $n) Symbol)))))
         (let* (($rb (new-space))
                ($_loaded (collapse (let $entry (superpose $entries) (add-atom $rb $entry)))))
           $rb)
         (MalformedRules (if (== $bad ()) InvalidRuleNames $bad)))))

(= (nc:p2)
   (let* (($source (new-space))
          ($_a (add-atom $source (: ax1 (imp $p (imp $q $p)))))
          ($_b (add-atom $source (: ax2 (imp (imp $p (imp $q $r))
                                             (imp (imp $p $q) (imp $p $r))))))
          ($_c (add-atom $source (: ax3 (imp (imp (notp $p) (notp $q)) (imp $q $p)))))
          ($_d (add-atom $source (: mp (-> (imp $a $b) (-> $a $b))))))
      (nc:project $source)))

; Planning depends only on the lengths, arities and resource charges of
; available steps. A lemma costs its entire unfolded proof. Each of the
; remaining H-1+A premises needs at least one node.
(= (nc:control-source)
   r#"
:- chr_constraint budget/3, action/3, permit/9.
unique @ budget(D,H,Q) \ budget(D,H,Q) <=> true.
expand @ budget(D,H,Q), action(L,A,C) ==> H > 0, C =< Q, H+A+L =< D+1 |
   E is D-L, K is H-1+A, U is Q-C, permit(D,H,Q,L,A,C,E,K,U), budget(E,K,U).
"#)
(= (nc:prepare)
   (let $language (lang:load CHR)
     (Plan $language (lang:compile $language (nc:control-source)))))

; Price declarations are local to a search. A missing price costs zero.
(= (nc:price $prices $name)
   (foldl-atom $prices 0 $cost $entry
     (let ($key $value) $entry (if (== $key $name) $value $cost))))
(= (nc:cost $prices $steps)
   (foldl-atom $steps 0 $total $op (+ $total (nc:price $prices $op))))

; The book contains only proof syntax. Replay it in the current rule
; base with a fresh conclusion. The result is a schema that can be used
; at different instances. The original ground query supplies no axiom.
(= (nc:edges $rb $prices $book)
   (let* (($edges (new-space))
          ($_rules (collapse (match $rb (rule $name $target $ps)
             (let* (($a (size-atom $ps)) ($c (nc:price $prices $name)))
                (add-atom $edges (Edge 1 $a $c $target $ps ($name)))))))
          ($_lemmas (collapse (match $book (Trace $steps)
             (let* (((Claim $_tree $target) (nc:claim $rb $steps))
                    ($n (size-atom $steps))
                    ($c (nc:cost $prices $steps)))
                (add-atom $edges (Edge $n 0 $c $target () $steps)))))))
     $edges))

; Compile away the join with the arithmetic controller before expanding
; a single proof state. All variables of one rule share one fresh scope.
(= (nc:compile $edges $table $size $prices $quota)
   (let* (($moves (new-space))
          ($_rows (collapse (transform $table
            (, (permit $d $h $q $length $a $cost $e $k $u)
               (read $edges (Edge $length $a $cost $g $ps $trace)))
            (Move $d $h $q $g $e $k $u $ps $trace) $moves))))
      (Control $moves $size $prices $quota)))
(= (nc:plan (Plan $lang $program) $edges $size $prices $quota $fuel)
   (let* (($source (new-space set))
          ($out (new-space))
          ($_start (add-atom $source (budget $size 1 $quota)))
          ($_shape (collapse (match $edges (Edge $l $a $c $_g $_ps $_trace)
                                 (add-atom $source (action $l $a $c)))))
          ($status (lang:run $lang $source $out $fuel $program)))
     (case $status
       (((LangCompleteV1 $_facts) (nc:compile $edges $out $size $prices $quota))
        ($other (ControlIncomplete $other))))))
(= (nc:priced? $rb $prices)
   (let $keys (collapse (unique
        (let ($name $value) (superpose $prices)
           (if (and (== (get-metatype $name) Symbol) (langdef:natural-budget? $value))
              (match $rb (rule $name $_t $_ps) $name) (empty)))))
     (== (size-atom $keys) (size-atom $prices))))
(= (nc:controller $plan $rb $book $size $prices $quota $fuel)
   (if (and (and (langdef:natural-budget? $size) (langdef:natural-budget? $quota))
            (nc:priced? $rb $prices))
       (let* (($signature (nc:snapshot $rb)) ($edges (nc:edges $rb $prices $book)))
          (case (nc:plan $plan $edges $size $prices $quota $fuel)
             (((Control $moves $d $weights $q) (Table $signature (Control $moves $d $weights $q)))
              ($other $other))))
       InvalidPolicy))

(= (nc:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $tail) (decons-atom $xs) (cons-atom $x (nc:append $tail $ys)))))
(= (nc:step $rb (Work $d $h $goals $proof))
   (let ($g $rest) (decons-atom $goals)
     (match $rb (rule $name $g $ps)
       (let $a (size-atom $ps)
         (if (<= (+ $h $a) $d)
             (Work (- $d 1) (+ (- $h 1) $a) (nc:append $ps $rest) (cons-atom $name $proof))
             (empty))))))
(= (nc:walk $rb (Work $d $h $goals $proof))
   (if (== $goals ()) (Trace $proof)
       (if (< $d $h) (empty)
           (let $next (nc:step $rb (Work $d $h $goals $proof))
              (nc:walk $rb $next)))))
(= (nc:search $rb $size $goal)
   (nc:walk $rb (Work $size 1 ($goal) ())))

; Check in the opposite direction. Pop a proved tree for each premise.
; Neither the search budget nor a permit table supplies any logical fact.
(= (nc:pop $ps $stack $conclusion)
   (if (== $ps ()) (Applied () $stack $conclusion)
       (if (== $stack ()) (empty)
           (let* ((($p $more) (decons-atom $ps))
                  (((Claim $tree $p) $tail) (decons-atom $stack))
                  ((Applied $trees $rest $c) (nc:pop $more $tail $conclusion)))
              (Applied (cons-atom (Claim $tree $p) $trees) $rest $c)))))
(= (nc:read $rb $steps $stack)
   (if (== $steps ())
       (let ($single) $stack $single)
       (let ($name $more) (decons-atom $steps)
         (match $rb (rule $name $conclusion $ps)
           (let (Applied $children $rest $c) (nc:pop $ps $stack $conclusion)
             (nc:read $rb $more (cons-atom (Claim (Node $name $children) $c) $rest)))))))
(= (nc:claim $rb $steps)
   (if (foldl-atom $steps True $ok $name
         (and $ok (== (get-metatype $name) Symbol)))
       (nc:read $rb $steps ())
       (empty)))
(= (nc:check $rb $goal (Trace $steps))
   (let (Claim $tree $goal) (nc:claim $rb $steps) (Checked $tree)))
(= (nc:prove $rb $size $goal)
   (let $trace (nc:search $rb $size $goal)
     (nc:check $rb $goal $trace)))

; Each layer answers existence. An alpha-variant of the whole open
; goal list at the same remaining budgets has the same continuations.
; Keep one prefix under that key. The enumerator above keeps all traces.
; A finite rule catalogue can join against the full CHR table once.
; For edges discovered during search, specialize the same transition
; at the current demand. A generator may keep a private lemma index.
(= (nc:permit $d $h $q $l $a $c)
   (if (and (> $h 0) (and (<= $c $q) (<= (+ (+ $h $a) $l) (+ $d 1))))
       (Next (- $d $l) (+ (- $h 1) $a) (- $q $c))
       (empty)))
(= (nc:enqueue $next $e $k $u $ps $tail $trace $past)
   (let* (($more (nc:append $ps $tail)) ($path (cons-atom $trace $past)))
      (add-atom $next ((Need $e $k $u $more) $path))))
; Stop a generated layer at its first solved state. Discarding an answer
; to the generator after it has published a successor keeps scanning the
; layer until a solution is present. No sibling is opened after success.
(= (nc:generate $next (Generate $fn $data) $layer)
   (once
      (match $layer ((Need $d $h $q $goals) $past)
         (let* ((($g $tail) (decons-atom $goals))
                ((Move $e $k $u $ps $trace) ($fn $data $d $h $q $g))
                ($_saved (nc:enqueue $next $e $k $u $ps $tail $trace $past)))
            (if (== $k 0) solved (empty))))))
(= (nc:advance $moves $layer)
   (let* (($next (new-space map replace))
          ($_fire (if (== (get-metatype $moves) Expression)
                   (collapse (nc:generate $next $moves $layer))
                   (collapse
                     (match $layer ((Need $d $h $q $goals) $past)
                       (let ($g $tail) (decons-atom $goals)
                          (match $moves (Move $d $h $q $g $e $k $u $ps $trace)
                             (let* (($more (nc:append $ps $tail))
                                    ($path (cons-atom $trace $past)))
                                (add-atom $next ((Need $e $k $u $more) $path))))))))))
     $next))
(= (nc:flatten $segments)
   (if (== $segments ()) ()
       (let ($s $more) (decons-atom $segments) (nc:append $s (nc:flatten $more)))))
(= (nc:layers $moves $layer)
   (if (== (count-atoms $layer) 0) Miss
       (case (collapse (once (match $layer ((Need $_d 0 $_q ()) $path) $path)))
          ((() (let $next (nc:advance $moves $layer) (nc:layers $moves $next)))
           (($segments) (Path (nc:flatten $segments) (size-atom $segments)))))))
; A control is a snapshot. Recheck both the unfolded cost and every
; inference against the supplied live rules before publishing the answer.
(= (nc:snapshot $rb)
   (collapse (match $rb (rule $name $g $ps) (rule $name $g $ps))))
(= (nc:current? $rb $signature)
   (let $now (nc:snapshot $rb)
     (and (== (size-atom $now) (size-atom $signature))
          (foldl-atom $signature True $ok $row
             (let (rule $name $_g $_ps) $row
                (and $ok (== (collapse (match $rb (rule $name $g $ps)
                                        (=alpha $row (rule $name $g $ps)))) (True))))))))
(= (nc:forward $rb (Table $signature $control) $goal)
   (if (nc:current? $rb $signature) (nc:run $rb $control $goal) StaleControl))
(= (nc:forward $rb (ControlIncomplete $why) $goal) (ControlIncomplete $why))
(= (nc:forward $rb InvalidPolicy $goal) InvalidPolicy)
(= (nc:run $rb (Control $moves $size $prices $quota) $goal)
   (let* (($front (new-space map replace))
          ($_start (add-atom $front ((Need $size 1 $quota ($goal)) ())))
          ($result (nc:layers $moves $front)))
      (case $result
        ((Miss (NoProofWithin $size $quota))
         ((Path $steps $rounds)
             (if (and (<= (size-atom $steps) $size) (<= (nc:cost $prices $steps) $quota))
                 (case (collapse (nc:check $rb $goal (Trace $steps)))
                    ((($proof) (Solved (Trace $steps) $proof $rounds))
                     ($_stale (Rejected $result))))
                 (Rejected $result)))))))

; Store a reverse preorder trace for each compound subproof. The same
; proof is retained once in a set. No prior variable frame is retained.
(= (nc:remember $book (Node $op $children))
   (let $steps (foldl-atom $children ($op) $prior $child
      (let (Claim $tree $_type) $child
        (let $prefix (nc:remember $book $tree) (nc:append $prefix $prior))))
     (if (== $children ()) $steps
         (let $_save (add-atom $book (Trace $steps)) $steps))))
(= (nc:learn $book (Solved $_trace (Checked $tree) $_rounds))
   (let $_saved (nc:remember $book $tree) (count-atoms $book)))
