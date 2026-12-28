; A signature is a telescope, not a set of equations. Read only the
; types of the selected heads, in the order in which they become
; available. A constructor and a defined name have different uses.
!(import! &self relay (reverse))
!(import-as! &self mathematics math)
!(import-as! &self equations eqs)
!(import! &self pattern)
!(import! &self judgment)
!(import! &self principle)
!(import! &self family-equations (tel:take tel:drop tel:slice))

; Induction is an application of an operation belonging to its family.
; A layout fixes the argument boundaries and all constructor labels.
(= (interface:operation $args)
   (case $args
     ((($name $prefix $motive $rows $is $t)
       (case ((scope:view $name) (scope:view $prefix) (scope:view $rows) (scope:view $is))
         ((((Leaf $F) (Children $params) (Children $cases) (Children $indices))
           (let* (($arms (map-atom (cdr-atom $cases) $row
                       (let (Children ($tag $ctor $body)) (scope:view $row)
                          (let (Leaf $label) (scope:view $ctor) (Arm $label $body)))))
                  ($labels (map-atom $arms (Arm $k $b) $k))
                  ($methods (map-atom $arms (Arm $k $b) $b))
                  ($tail (eqs:append (cdr-atom $indices) (cons-atom $t ())))
                  ($values (eqs:append (cdr-atom $params)
                     (cons-atom $motive (eqs:append $methods $tail)))))
             (Operands $F $labels $values)))
          ($bad InvalidScope))))
      ($bad InvalidScope))))

(= (interface:restore-operation $out $F (Layout $p $labels $n $level) $args)
   (let* (($k (size-atom $labels)) ($i (+ (+ $p 1) $k)) ($major (+ $i $n)))
     (if (<= (size-atom $args) $major) InvalidArity
       (let* (($ps (eqs:node $out Params (tel:take $args $p)))
              ($P (index-atom $args $p))
              ($methods (map-atom (range-atom 0 $k) $j
                   (eqs:node $out Case ((eqs:symbol $out (index-atom $labels $j))
                       (index-atom $args (+ (+ $p 1) $j))))))
              ($bs (eqs:node $out Cases $methods))
              ($is (eqs:node $out Indices (tel:slice $args $i $major)))
              ($term (eqs:node $out IndG ((eqs:symbol $out $F) $ps $P $bs $is (index-atom $args $major)))))
          (interface:apply $out $term (tel:drop $args (+ $major 1)))))))


(= (interface:expose $compute $name)
   (case $compute
     ((All True)
      ((Uses $names) (foldl-atom $names False $hit $key (or $hit (== $name $key))))
      ($other False))))

(= (interface:heads $declarations $compute)
   (foldl-atom (cdr-atom $declarations) () $prior (: $name $spec)
      (case $spec
        (((Inductive $n $kind $constructors)
          (if (== $name Nat) $prior
            (foldl-atom (cdr-atom $constructors)
              (cons-atom (quote (Slot $name (Family $n) $kind)) $prior)
              $acc ($tag $type)
              (cons-atom (quote (Slot $tag (Constructor $name) $type)) $acc))))
         ((Definition $type $value)
            (let $role (if (interface:expose $compute $name) (quote (Visible $value)) Definition)
              (cons-atom (quote (Slot $name $role $type)) $prior)))
         ((Opaque $type $value)
            (cons-atom (quote (Slot $name Opaque $type)) $prior))
         ($other $prior)))))

; Bound variables are not module references even if the spelling
; in the source was a declared name.
(= (interface:names $site $prior)
   (case (scope:view $site)
     (((Leaf $name) (cons-atom $name $prior))
      ((Children $parts)
        (foldl-atom $parts (interface:notice $parts $prior) $acc $child (interface:names $child $acc)))
      ($other $prior))))

(= (interface:notice $parts $prior)
   (if (== $parts ()) $prior
     (case (scope:view (car-atom $parts))
       (((Leaf IndG)
         (case (interface:operation (cdr-atom $parts))
           (((Operands $F $order $values) (cons-atom (Eliminate $F $order) $prior))
            ($bad $prior))))
        ((Leaf Sort)
         (case (scope:view (index-atom $parts 1))
           (((Leaf $i) (cons-atom (Level $i) $prior)) ($bad $prior))))
        ($other $prior)))))

(= (interface:place $entries $operations)
   (let (Plan $rev $pending)
       (foldl-atom $entries (Plan () $operations) $state (Entry $slot $needs)
          (let* (((Plan $old $todo) $state)
                 ($used (filter-atom $todo (Slot $key $role $type)
                   (foldl-atom $needs False $found $name (or $found (== $key $name)))))
                 ($before (foldl-atom $used $old $rev $op (cons-atom $op $rev))))
             (Plan (cons-atom $slot $before) (filter-atom $todo $op
                     (foldl-atom $used True $keep $entry (and $keep (not (== $op $entry))))))))
      (Slots (eqs:append (reverse $rev) $pending))))

(= (interface:principles $m $seen $entries)
   (let $ops (unique-atom (filter-atom $seen $x
               (case $x (((Eliminate $F $order) True) ($other False)))))
     (if (== $ops ()) (Slots (map-atom $entries (Entry $slot $needs) $slot))
       (let $level (foldl-atom $seen 0 $l $x
           (case $x (((Level $i) (if (> (+ $i 1) $l) (+ $i 1) $l)) ($other $l))))
         (case (foldl-atom $ops (Slots ()) $state (Eliminate $F $order)
           (case $state
             (((Slots $old)
               (case (principle:ordered $m $F $level $order)
                 (((Principle $name $layout (Has $term $T))
                   (Slots (eqs:append $old
                     (cons-atom (quote (Slot (Eliminate $F $order) $layout $T)) ()))))
                  ($bad $bad))))
              ($bad $bad))))
           (((Slots $operations) (interface:place $entries $operations))
            ($bad $bad)))))))

(= (interface:dependencies $type $role $prior)
   (interface:names (Contextual 0 $type)
     (case $role
       (((Visible $value) (interface:names (Contextual 0 $value) $prior))
        ($other $prior)))))

; A proof is relative to an ordered telescope. Its recipient can have
; a different order. No later slot may supply a name to an earlier
; type or exposed body. Local binders are not declaration names.
(= (interface:respects $order)
   (let $result
     (foldl-atom $order (Before ()) $state (Slot $key $role $type)
        (case $state
          (((Before $earlier)
             (let $needs (interface:dependencies $type $role $earlier)
               (if (foldl-atom $needs False $found $name (or $found (== $name $key)))
                   ForwardReference (Before $needs))))
           ($bad $state))))
     (not (== $result ForwardReference))))

; Compare whole rows, including multiplicity, before interpreting a
; proposed order. On a mismatch keep the recipient's layout; a bare
; type attempt may still need a separate computational interface.
(= (interface:layout $slots $mode)
   (case $mode
     (((Replay (Translation $id $order $src $dst $proof))
        (interface:order $slots $order))
      ($other $slots))))

(= (interface:order $slots $order)
   (if (or (== $slots $order) (not (== (get-metatype $order) Expression)))
       $slots
       (if (and (== (size-atom $slots) (size-atom $order))
                (== (sort-atom $slots) (sort-atom $order)))
           (if (interface:respects $order) $order $slots)
           $slots)))

(= (interface:select $m $all $t $a $compute $mode)
   (interface:select-names $m $all
     (interface:names (Contextual 0 $t) (interface:names (Contextual 0 $a) ()))
     $compute $mode))

(= (interface:select-names $m $all $names $compute $mode)
   (let (Need $seen $slots)
       (foldl-atom (interface:heads $all $compute) (Need $names ()) $state (Slot $key $role $type)
          (let (Need $wanted $chosen) $state
            (if (foldl-atom $wanted False $hit $name (or $hit (== $key $name)))
                (let $deps (interface:dependencies $type $role ())
                  (Need (eqs:append $deps $wanted)
                    (cons-atom (quote (Entry (Slot $key $role $type) $deps)) $chosen)))
                $state)))
     (case (interface:principles $m $seen $slots)
       (((Slots $rows) (Slots (interface:layout $rows $mode)))
        ($bad $bad)))))

; Slots are nearest first. A local index remains a local index.
(= (interface:index $env $name)
   (foldl-atom (range-atom 0 (size-atom $env)) Absent $slot $k
     (let (Slot $label $role $type) (index-atom $env $k)
        (if (== $name $label) (At $k $role) $slot))))
(= (interface:reference $role)
   (case $role ((Opaque True) (Definition True) ((Visible $body) True) ($other False))))

(= (interface:invoke $out $local $index $args)
   (foldl-atom $args (scope:make $out (Bound (+ $local $index))) $f $x
      (eqs:node $out App ($f $x))))

(= (interface:under $out $child $local)
   (foldl-atom (range-atom $local (pattern:width $child)) $out $site $_
     (eqs:deeper $site)))

(= (interface:encode-head $env $out $local $head $args)
   (if (== $head Ref)
     (case $args
       ((() InvalidReference)
        ($xs (let ($name $rest) (decons-atom $xs)
           (case (scope:view $name)
             (((Leaf $key)
               (case (interface:index $env $key)
                 (((At $index $role)
                   (if (interface:reference $role)
                       (interface:invoke $out $local $index $rest) InvalidReference))
                  ($other InvalidReference))))
              ($other InvalidReference)))))))
     (case (interface:index $env $head)
       (((At $index $role)
          (if (interface:reference $role) InvalidReference
              (interface:invoke $out $local $index $args)))
        ($other (eqs:node $out $head $args))))))

(= (interface:encode $env $out $src)
   (case (scope:view $src)
     (((Bound $i) (scope:make $out (Bound $i)))
      ((Leaf $x)
       (case (interface:index $env $x)
         (((At $index $role)
            (if (interface:reference $role) (eqs:symbol $out $x)
                (interface:invoke $out (pattern:width $src) $index ())))
          ($other (eqs:symbol $out $x)))))
      ((Children $xs) (interface:encode-node $env $out (pattern:width $src) $xs))
      ($bad InvalidScope))))

(= (interface:encode-node $env $out $local $xs)
   (if (== $xs ()) InvalidScope
     (let ($op $args) (decons-atom $xs)
       (case (scope:view $op)
         (((Leaf quote) quote)
          ((Leaf IndG)
            (case (interface:operation $args)
              (((Operands $F $order $values)
                 (interface:encode-fields $env $out $local (Eliminate $F $order) $values))
               ($bad InvalidScope))))
          ((Leaf $head) (interface:encode-fields $env $out $local $head $args))
          ($other InvalidScope))))))

(= (interface:encode-fields $env $out $local $head $args)
   (let* (($fields (map-atom $args $x
                    (interface:encode $env (interface:under $out $x $local) $x)))
          ($bad (filter-atom $fields $v
                  (case $v (((Contextual $n $body) False) ($other True))))))
     (if (== $bad ()) (interface:encode-head $env $out $local $head $fields)
         (car-atom $bad))))

(= (interface:prepare $slots)
   (foldl-atom $slots (Frame () (eqs:root) ()) $frame (Slot $label $role $type)
     (case $frame
       (((Frame $env $site $domains)
         (case (interface:encode $env $site (Contextual 0 $type))
           (((Contextual $n $domain)
             (Frame (cons-atom (quote (Slot $label $role $type)) $env) (eqs:deeper $site)
                (cons-atom (Contextual $n $domain) $domains)))
            ($bad (Outside $label $bad)))))
        ($bad $bad)))))

(= (interface:wrap (Frame $env $site $domains) $op $term)
   (case (interface:encode $env $site (Contextual 0 $term))
     (((Contextual $n $body)
       (case (foldl-atom $domains (Contextual $n $body) $acc $domain
               (eqs:node $domain $op ($domain $acc)))
         (((Contextual 0 $t) (Closed $t))
          ($bad (Outside wrapping)))))
      ($other (Outside $other)))))

; Decode only at the identical telescope. Changing an assumption is
; not a translation of the client that asked the original question.
(= (interface:peel (Frame $env $site $domains) $op $term)
   (foldl-atom (reverse $domains) (Contextual 0 $term) $cut $domain
      (case (scope:view $cut)
        (((Children ($head $arg $body))
           (if (and (== (scope:view $head) (Leaf $op)) (== $arg $domain))
               $body ChangedInterface))
         ($other ChangedInterface)))))

; Keep arguments in application order until we know whether the
; operator is an ordinary term or a slot of the declaration frame.
(= (interface:apply $out $f $args)
   (foldl-atom $args $f $acc $x (eqs:node $out App ($acc $x))))

(= (interface:restore-head $env $out $i $args)
   (let $local (pattern:width $out)
     (if (< $i $local)
         (interface:apply $out (scope:make $out (Bound $i)) $args)
         (let (Slot $label $role $type) (index-atom $env (- $i $local))
           (case $label
             (((Eliminate $F $order) (interface:restore-operation $out $F $role $args))
              ($name
                (if (interface:reference $role)
                   (eqs:node $out Ref (cons-atom (eqs:symbol $out $label) $args))
                   (if (== $args ()) (eqs:symbol $out $label) (eqs:node $out $label $args))))))))))

(= (interface:restore $env $out $src $args)
   (case (scope:view $src)
     (((Bound $i) (interface:restore-head $env $out $i $args))
      ((Leaf $label) (interface:apply $out (eqs:symbol $out $label) $args))
      ((Children $xs)
       (case $xs
         ((($op $f $x)
           (if (== (scope:view $op) (Leaf App))
               (interface:restore $env $out $f
                 (cons-atom (interface:restore $env $out $x ()) $args))
               (interface:restore-node $env $out $src $xs $args)))
          ($other (interface:restore-node $env $out $src $xs $args)))))
      ($other InvalidScope))))

(= (interface:restore-node $env $out $src $xs $args)
   (let* (($n (pattern:width $src))
          ($parts (map-atom $xs $child
            (interface:restore $env (interface:under $out $child $n) $child ()))))
     (interface:apply $out (scope:make $out (Children $parts)) $args)))

(= (interface:pack $frame (Has $t $a))
   (case (interface:wrap $frame Lam $t)
     (((Closed $value)
       (case (interface:wrap $frame Pi $a)
         (((Closed $type) (quote (Has $value $type)))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:unpack $frame $t $a)
   (let (Frame $env $site $domains) $frame
     (case ((interface:peel $frame Lam $t) (interface:peel $frame Pi $a))
       ((((Contextual $n $body) (Contextual $k $family))
         (case ((interface:restore $env (eqs:root) (Contextual $n $body) ())
                (interface:restore $env (eqs:root) (Contextual $k $family) ()))
           ((((Contextual 0 $value) (Contextual 0 $type)) (quote (Has $value $type)))
            ($bad (Outside scope)))))
        ($bad (Outside interface))))))

; Read the named source at the receiver first. Both sides of an
; equation use one list of slots, even if they mention different names.
; The proof concerns the closed interface. No implementation equation
; is assumed for an opaque name or an induction operation.
(= (interface:written $m $source $budget)
   (interface:read-written $m $source Discover $budget))
(= (interface:replay-written $m $source $packet $budget)
   (interface:read-written $m $source (Replay $packet) $budget))

(= (interface:read-written $m $source $action $budget)
   (case (scope:generalize ($source $action))
     (((Contextual 0 ($question $mode))
       (case (judgment:read-written $m $question Inspect $budget)
         (((Reading $key $expanded)
           (case (module:query $m (quote (type:declarations)))
             (((Answers ($all))
               (case (interface:written-slots $m $all $expanded)
                 (((Slots $slots)
                   (case (interface:prepare $slots)
                     (((Frame $env $site $domains)
                       (case (interface:pack-written (Frame $env $site $domains) $expanded)
                         (((Closed $goal)
                           (interface:article $m (quote (Reading $key $question $expanded $slots $goal))
                              $mode $budget))
                          ($bad $bad))))
                      ($bad $bad))))
                  ($bad $bad))))
              ($bad (Outside declarations)))))
          ($bad $bad))))
      ($open (Outside open)))))

(= (interface:written-slots $m $all (Has $t $a))
   (interface:select $m $all $t $a Types Select))
(= (interface:written-slots $m $all (Agrees $a $x $y))
   (interface:select-names $m $all
     (interface:names (Contextual 0 $x)
       (interface:names (Contextual 0 $y) (interface:names (Contextual 0 $a) ())))
     Types Select))

(= (interface:pack-written $frame (Has $t $a))
   (case (interface:pack $frame (quote (Has $t $a)))
     (((Has $value $type) (quote (Closed (Has $value $type))))
      ($bad $bad))))
(= (interface:pack-written $frame (Agrees $a $x $y))
   (case (interface:pack $frame (quote (Has $x $a)))
     (((Has $left $type)
       (case (interface:wrap $frame Lam $y)
         (((Closed $right) (quote (Closed (Agrees $type $left $right))))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:article $m $claim $mode $budget)
   (case $mode
     ((Discover (interface:prove-written $m $claim Discover $budget))
      ((Replay (WrittenInterface $proposed $proof))
       (if (== $proposed $claim)
         (interface:prove-written $m $claim (Replay $proof) $budget)
         (Rejected interface)))
      ($bad (Rejected packet)))))

(= (interface:prove-written $m $claim $action $budget)
   (let (Reading $key $source $expanded $slots $goal) $claim
     (case (judgment:read-written $m $goal $action $budget)
       (((Written $signature $closed $terms $proof)
         (if (== $signature $key)
           (quote (WrittenInterface $claim $proof))
           ChangedSignature))
        ((SourceRefused $refusal) (InterfaceRefused $refusal))
        ($other $other)))))

(= (interface:abstract $m $question)
   (case (interface:read $m (math:reviewer $m) (module:query $m (quote (type:declarations))) $question Select)
     (((Ready $key $slots $frame $pair) (quote (Abstract $key $slots $pair)))
      ($other $other))))
(= (interface:translate $m $question $budget)
   (interface:request $m $question Discover $budget))
(= (interface:translate-one $m $question $budget)
   (interface:request $m $question Select $budget))
(= (interface:translate-one $m $question All $budget)
   (interface:request $m $question SelectAll $budget))
(= (interface:translate-one $m $question (Using $names) $budget)
   (if (== (get-metatype $names) Expression)
      (interface:request $m $question (Using $names) $budget)
      (Outside definitions)))
(= (interface:replay $m $question $packet $budget)
   (interface:request $m $question (Replay $packet) $budget))

; Pin both the reviewed program and its interpreter. Do not retain
; an answer, and never evaluate the arguments as Space equations.
(= (interface:runner $m $question $packet $budget)
   (case (interface:replay $m $question $packet $budget)
     (((Translation $key $slots $src (Has $t $a) $proof)
       (let* (($review (math:reviewer $m)) ($f (quote (Ann $a $t))))
         (Ready (fn args (interface:run $review $f args)))))
      ($bad $bad))))

(= (interface:run $review $f $args)
   (if (== (get-metatype $args) Expression)
      (let $term (foldl-atom $args $f $g $x (quote (App $g $x)))
        (App $review (quote (type:normal $term))))
      (Outside arguments)))

; Review once at the immutable origin, then propose that same article
; at any number of revisions. A closure is not evidence: each receiver
; rebuilds its own problem and replays the proof, never a normal result.
(= (interface:carrier $origin $question $packet $budget)
   (case (interface:replay $origin $question $packet $budget)
     (((Translation $key $slots $src $res $article)
       (Ready (fn target
         (case (math:stamp target)
           (((Signature $next)
             (interface:replay target $src
               (quote (Translation $next $slots $src $res $article)) $budget))
            ($bad (TargetRefused $bad)))))))
      ($bad (OriginRefused $bad)))))

(= (interface:carry $origin $target $question $packet $budget)
   (case (interface:carrier $origin $question $packet $budget)
     (((Ready $send) (App $send $target))
      ($bad $bad))))

(= (interface:request $m $question $mode $budget)
   (case (scope:generalize $mode)
     (((Contextual 0 $action)
       (let* (($review (math:reviewer $m))
              ($source (module:query $m (quote (type:declarations)))))
         (case (interface:read $m $review $source $question $action)
           (((Ready $key $slots $frame $problem)
              (let $proposal (interface:route $key $slots $question $frame $problem $action $budget)
                (interface:deliver $review $key $slots $question $frame $action $proposal)))
            ($bad $bad)))))
      ($open (Outside open)))))

(= (interface:read $m $review $source $question $mode)
   (case (scope:generalize $question)
     (((Contextual 0 (Has $t $a))
       (case (App $review (quote (type:check $t $a)))
         (((Judged $key $goal (Checked $type))
           (case $source
             (((Answers ($all))
                (case (interface:select $m $all $t $a Types $mode)
                  (((Slots $slots) (interface:close $m $review $key $slots $question $mode $all))
                   ($bad $bad))))
              ($bad (Outside declarations)))))
          ($bad (SourceRefused $bad)))))
      ((Contextual 0 $other) (Outside question))
      ($open (Outside open)))))

(= (interface:close $m $review $key $slots $question $mode $all)
   (case (interface:prepare $slots)
     (((Frame $env $site $domains)
       (let $frame (Frame $env $site $domains)
         (case (interface:pack $frame $question)
           (((Has $value $type)
             (case (App $review (quote (type:check $value $type)))
               (((Judged $id $ask (Checked $formed))
                 (if (== $id $key)
                   (Ready $key $slots $frame (Has $value $type))
                   ChangedSignature))
                ((Judged $id $ask (Rejected $why $q))
                 (if (== $id $key)
                   (interface:compute $m $key $slots $frame $value $type $question $mode $all
                     (Judged $id $ask (Rejected $why $q)))
                   ChangedSignature))
                ($bad (InterfaceRefused $bad)))))
            ($bad $bad)))))
      ($bad $bad))))

; A focused proof may have several incomparable sets of sufficient
; assumptions. Replay the chosen one. Only the names are proposals;
; the receiver reconstructs every slot and supplies its own bodies.
(= (interface:focus $mode)
   (case $mode
     ((Select True)
      ((Using $names) True)
      ((Replay (Translation $id $used $src $res (Focused $proof))) True)
      ($other False))))

(= (interface:visible $slots)
   (foldl-atom $slots () $names $slot
     (case $slot
       (((Slot $name (Visible $value) $type) (cons-atom $name $names))
        ($other $names)))))

(= (interface:demand $m $t $a $mode)
   (case $mode
     ((Select
       (case (module:query $m (quote (type:uses $t $a)))
         (((Answers ((Uses $names))) (Uses $names))
          ($bad (DemandRefused $bad)))))
      ((Using $names) (Uses $names))
      ((Replay (Translation $id $slots $src $dst (Focused $proof)))
         (if (== (get-metatype $slots) Expression)
            (Uses (interface:visible $slots))
            (DemandRefused slots)))
      ($other All))))

; Only a refused type-only abstraction can require an implementation.
; Resolve newly needed bodies and their dependencies in declaration
; order. An operation becomes available just before its first use.
(= (interface:compute $m $key $slots $frame $value $type $question $mode $all $error)
   (if (foldl-atom $slots False $yes (Slot $k $role $T) (or $yes (== $role Definition)))
       (let (Has $t $a) $question
         (case (let $use (interface:demand $m $t $a $mode)
                 (case $use (((DemandRefused $why) $use)
                             ($ok (interface:select $m $all $t $a $ok $mode)))))
           (((Slots $more)
             (case (interface:prepare $more)
               (((Frame $env $root $ds)
                  (let $full (Frame $env $root $ds)
                    (case (interface:pack $full $question)
                      (((Has $v $u) (interface:local $m $key $more $full $v $u $question $mode $error))
                       ($bad $bad)))))
                ($bad $bad))))
            ($bad $bad))))
       (interface:local $m $key $slots $frame $value $type $question $mode $error)))

; The extra premise of a computational interface is reconstructed at
; the receiver. Under a binder, equation variables are distinct from
; both declaration slots and the client's own lambda arguments.
(= (interface:accept $n $site)
   (if (== $n 0) $site
      (case (scope:view $site)
        (((Children ($op $body))
            (if (== (scope:view $op) (Leaf Lam))
                (eqs:node $site Accept
                   (cons-atom (eqs:abs $site (interface:accept (- $n 1) $body)) ()))
                InvalidBinder))
          ($other InvalidBinder)))))

(= (interface:rows $env $site $laws $count)
   (let $depth (foldl-atom (range-atom 0 $count) (eqs:symbol $site FirstRow)
                 $prev $i (eqs:node $site AfterRow (cons-atom $prev ())))
      (foldl-atom (reverse $laws) (eqs:symbol $site EndRows)
         $tail (Law $label $n $rule $query)
         (let* (($body (interface:encode $env $site (Contextual 0 $rule)))
                ($step (eqs:node $site AtIndices ($depth (interface:accept $n $body)))))
            (eqs:node $site Row ($step $tail))))))

(= (interface:enter $m $env $site $slot $cut $wanted)
   (let (Slot $label $role $T) $slot
     (case $label
       (((Eliminate $F $order)
          (let (Layout $p $labels $n $level) $role
            (case (principle:slice $m $F $level $order $wanted)
              (((Equations $type $laws)
                 (if (== $type $T)
                   (eqs:node $site Operation
                     ((interface:rows $env $site $laws $n) (eqs:abs $site $cut)))
                   ChangedSignature))
               ($bad $bad)))))
        ($ordinary
          (let $body (case $role
               (((Visible $value)
                  (let* (($inside (eqs:deeper $site))
                         ($ref (scope:make $inside (Bound 0)))
                         ($term (interface:encode (cons-atom $slot $env) $inside (Contextual 0 $value))))
                    (eqs:node $inside LocalBody ($ref $term $cut))))
                ($other $cut)))
            (eqs:node $site Parameter (cons-atom (eqs:abs $site $body) ()))))))))

(= (interface:book $m (Frame $env $root $domains) $wanted)
   (let (Scope $tail $cut)
        (foldl-atom $domains (Scope $env (eqs:symbol $root EmptyInterface))
          $state $site
          (case $state
            (((Scope $remaining (Contextual $n $body))
              (let ($slot $prev) (decons-atom $remaining)
                (Scope $prev (interface:enter $m $prev $site $slot (Contextual $n $body) $wanted))))
             ($bad $bad))))
     $cut))

; Checking a method applies the motive to the constructor built
; from its fields. A subject-dependent motive can therefore introduce
; a constructor which occurs nowhere as a value in the written claim.
; Count the indices and the subject, then test the last binder by
; scope, not spelling. Unknown motives conservatively retain the rows.
(= (interface:method-uses $parts $prior)
   (case $parts
     ((($op $F $ps $motive $cases $indices $subject)
       (if (== (scope:view $op) (Leaf IndG))
         (case (interface:operation (cdr-atom $parts))
           (((Operands $name $labels $args)
             (let* (((Children $is) (scope:view $indices))
                    ($body (interface:peel-slots (size-atom $is) $motive)))
               (if (case $body
                     (((Contextual $k $t) (pattern:mentions $body (- $k 1)))
                      ($unknown True)))
                   (eqs:append $labels $prior) $prior)))
            ($bad $prior)))
         $prior))
      ($other $prior))))

; A case label names a method, not an occurrence of its constructor.
; Keep the bodies (including under binders) and both sides of Has.
; This is a strategy for finding one proof, not an absence test.
(= (interface:uses $site $prior)
   (case (scope:view $site)
     (((Leaf $name) (cons-atom $name $prior))
      ((Children $xs)
        (let $parts (if (== (size-atom $xs) 3)
                (if (== (scope:view (car-atom $xs)) (Leaf Case)) (cdr-atom (cdr-atom $xs)) $xs)
                $xs)
           (foldl-atom $parts (interface:method-uses $xs $prior)
             $acc $child (interface:uses $child $acc))))
      ($other $prior))))

; Opening a recursive field can also introduce a name from its
; declared index. The generated induction type itself mentions
; every constructor as a method position; do not count it twice.
(= (interface:wanted $slots $question $mode)
   (if (interface:focus $mode)
       (unique-atom
         (foldl-atom $slots (interface:uses (Contextual 0 $question) ())
            $seen (Slot $label $role $T)
            (case $role
               (((Layout $p $labels $n $level) $seen)
                ((Visible $value) (interface:uses (Contextual 0 $value)
                                   (interface:names (Contextual 0 $T) $seen)))
                ($other (interface:names (Contextual 0 $T) $seen))))))
       All))

(= (interface:local $m $key $slots $frame $value $type $question $mode $error)
   (if (foldl-atom $slots False $found (Slot $label $role $T)
          (case $role (((Layout $p $labels $n $level) True) ((Visible $v) True) ($other $found))))
     (case (interface:book $m $frame (interface:wanted $slots $question $mode))
       (((Contextual 0 $book) (Ready $key $slots $frame (Under $book $value $type)))
        ($bad $bad)))
     (InterfaceRefused $error)))

(= (interface:focused $claim $action $budget)
   (case (judgment:derive ScopedEquations $claim $action $budget)
     (((Derived ScopedEquations $goal $proof)
        (quote (Derived ScopedEquations $goal (Focused $proof))))
      ($other $other))))

(= (interface:solve $problem $action $budget)
   (case $problem
     (((Has $value $type)
        (judgment:route $value $type (if (== $action SelectAll) SelectShared $action) $budget))
      ((Under $book $value $type)
         (let $claim (quote (under $book $value $type))
           (case $action
             ((SelectShared (interface:focused $claim SelectShared $budget))
              ((Replay $target (Focused $proof))
                 (interface:focused $claim (Replay $target $proof) $budget))
              (SelectAll (judgment:derive ScopedEquations $claim SelectShared $budget))
              ($other (judgment:derive ScopedEquations $claim $action $budget))))))
      ($bad (Outside question)))))

(= (interface:exact-names $slots $names)
   (if (== (get-metatype $names) Expression)
       (let $actual (interface:visible $slots)
         (and (== (size-atom $actual) (size-atom $names))
              (== (size-atom (intersection-atom $actual $names)) (size-atom $actual))))
       False))

(= (interface:policy $key $slots $question $frame $mode)
   (case $mode
      ((Discover Discover)
       (Select SelectShared)
       (SelectAll SelectAll)
       ((Using $names)
          (if (interface:exact-names $slots $names) SelectShared (Outside definitions)))
       ((Replay (Translation $stamp $selected $source (Has $u $b) $article))
         (if (== $stamp $key)
           (if (and (== $selected $slots) (== $source $question))
             (case (interface:pack $frame (quote (Has $u $b)))
               (((Has $value $type) (Replay (Has $value $type) $article))
                ($bad (Rejected target))))
             (Rejected source))
           ChangedSignature))
       ($other (Outside packet)))))

(= (interface:route $key $slots $question $frame $problem $mode $budget)
   (let $policy (interface:policy $key $slots $question $frame $mode)
     (case $policy
       (((Rejected $why) $policy) (ChangedSignature $policy) ((Outside $why) $policy)
        ($action (interface:solve $problem $action $budget))))))

(= (interface:deliver $review $key $slots $question $frame $mode $found)
   (case $found
     (((Derived ExplicitPaths (translate $from $before $u $b) $article)
       (interface:restore-result $review $key $slots $question $frame $mode $u $b $article))
      ((Derived ScopedEquations (under $rules $from $before $u $b) $article)
       (interface:restore-result $review $key $slots $question $frame $mode $u $b $article))
      ($bad $bad))))

(= (interface:restore-result $review $key $slots $question $frame $mode $u $b $article)
       (case (interface:unpack $frame $u $b)
         (((Has $t $a)
           (let $target (quote (Has $t $a))
             (if (== (interface:pack $frame $target) (quote (Has $u $b)))
                 (interface:finish $review $key $slots $question $target $article $mode)
                 (Rejected readback))))
          ($bad $bad))))

; Direction matters: neither validating a goal in isolation nor
; abstracting a name with the same arity authenticates the packet.
(= (interface:finish $review $key $slots $question (Has $t $a) $article $mode)
   (let $packet (quote (Translation $key $slots $question (Has $t $a) $article))
     (if (case $mode (((Replay $given) (== $given $packet)) ($other True)))
       (case (App $review (quote (type:check $t $a)))
         (((Judged $id $ask (Checked $type)) (if (== $id $key) $packet ChangedSignature))
          ($bad (TargetRefused $bad))))
       (Rejected target))))

; One selection per distinct closed pair. The table lives for this
; invocation, at one module and allowance. Neither stamps, named
; questions nor delivery checks are taken from a sibling request.
(= (interface:batch $m $questions $budget)
   (let* (($review (math:reviewer $m))
          ($source (module:query $m (quote (type:declarations))))
          ((Batch $seen $answers $rows)
            (foldl-atom $questions (Batch () () ()) $st $question
              (interface:collect $review $st $question
                (interface:read $m $review $source $question Select) $budget))))
      (Translations (Selections (size-atom $seen)) (reverse $rows))))

(= (interface:collect $review (Batch $seen $answers $rows) $question $read $budget)
   (case $read
     (((Ready $key $slots $frame $pair)
       (let* (($idx (foldl-atom (range-atom 0 (size-atom $seen)) New $k $i
                     (if (== (index-atom $seen $i) $pair) $i $k)))
              ($answer (if (== $idx New) (interface:solve $pair SelectShared $budget)
                                         (index-atom $answers $idx)))
              ($row (interface:deliver $review $key $slots $question $frame Select $answer))
              ($next (cons-atom $row $rows)))
         (if (== $idx New)
             (Batch (cons-atom $pair $seen) (cons-atom $answer $answers) $next)
             (Batch $seen $answers $next))))
      ($bad (Batch $seen $answers (cons-atom $bad $rows))))))
