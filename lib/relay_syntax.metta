; Structural induction from the operator declarations of an installed
; theory. No inference from the guest is an assumption of this program.
!(import! &self theory)
!(import! &self article)
!(import! &self relay (reverse))
!(import-as! &self family-equations ind)
!(import! &self family-equations (tel:fresh))

(= (syntax:member $x $xs)
   (foldl-atom $xs False $hit $y (or $hit (== $x $y))))

(= (syntax:spine $ty)
   (case $ty
     (((Arrow $a $b)
       (let (Body $args $sort) (syntax:spine $b) (Body (cons-atom $a $args) $sort)))
      ($atom (Body () $atom)))))

(= (syntax:field $cuts $row)
   (let* (($head (index-atom $row 1)) ($position (index-atom $row 2))
          ($ty (index-atom $row 3)) ((Body $locals $sort) (syntax:spine $ty))
          ($base (if (== $cuts ()) Inherit
                     (if (syntax:member (quote ($head $position)) $cuts) Reset Inherit))))
     (Port $position $base $locals $sort $ty)))

(= (syntax:position $names $x)
   (foldl-atom (range-atom 0 (size-atom $names)) -1 $p $i
     (if (== (index-atom $names $i) $x) $i $p)))

; A function-valued parameter can carry a proof under local binders
; without declaring a reduction context. If a body is declared, its
; domain must still agree with the first arrow.
(= (syntax:valid-type $sorts $ty)
   (let (Body $locals $sort) (syntax:spine $ty)
     (foldl-atom $locals (syntax:member $sort $sorts) $ok $s
        (and $ok (syntax:member $s $sorts)))))

(= (syntax:valid-field $row)
   (case $row
     (((congruence $op $i $ty) True)
      ((congruence $op $i (Arrow $a $b) (body $a)) True)
      ($other False))))

(= (syntax:valid $sorts $ops)
   (let $names (map-atom $ops (result-sort $op $s) $op)
     (and (== (size-atom $names) (size-atom (unique-atom $names)))
       (and (not (== $sorts ())) (not (syntax:member "FieldStage" $sorts))))))

; Sort fields ahead of their declaration, preserving source order within
; each group. Sorting by the supplied ordinal would hide swapped fields.
(= (syntax:tagged $rows $kind)
   (map-atom (range-atom 0 (size-atom $rows)) $i
     (let* (($row (index-atom $rows $i)) ($key (index-atom $row 1)))
       (quote ($key $kind $i)))))

(= (syntax:collect $values $state ($key $kind $i))
   (case $state
     (((Fields $last $args $groups)
       (if (or (== $args ()) (== $key $last))
         (if (== $kind 0)
           (let $row (index-atom $values $i)
             (if (and (== (index-atom $row 2) (size-atom $args)) (syntax:valid-field $row))
                (Fields $key (union-atom $args (quote ($row))) $groups) Invalid))
           (Fields () () (cons-atom (quote ($i $args)) $groups)))
         Invalid))
      ($bad Invalid))))

(= (syntax:groups $ops $args)
   (let $items (union-atom (syntax:tagged $ops 1) (syntax:tagged $args 0))
     (foldl-atom (ind:sort $items) (Fields () () ()) $st $row
       (syntax:collect $args $st $row))))

; Carry only keys and positions into the sort. Term size plays no
; part in constructor order. Restore that order by declaration rank.
(= (syntax:ordered $ops $groups $resets)
   (let $order (map-atom (range-atom 0 (size-atom $groups)) $j
                   (let ($i $rows) (index-atom $groups $j) (quote ($i $j))))
     (map-atom (ind:sort $order) ($i $j)
        (let* (((result-sort $op $type) (index-atom $ops $i))
               ($rows (index-atom (index-atom $groups $j) 1)))
          (Constructor $op $type (map-atom $rows $r (syntax:field $resets $r)))))))

; A supplied vocabulary is data, never an executable rule block.
; Accept just result and field declarations. All names will be printed
; by the quoted atom writer; the generated rule names are internal.
(= (syntax:text? $x)
   (if (== (get-metatype $x) Grounded)
     (and (== (get-type $x) (Typed String)) (not (== $x ""))) False))

(= (syntax:row? $row)
   (case $row
     (((result-sort $op $s) (and (syntax:text? $op) (syntax:text? $s)))
      ((congruence $op $i $ty) (and (syntax:text? $op) (theory:budget $i)))
      ((congruence $op $i $ty (body $s)) (and (syntax:text? $op) (theory:budget $i)))
      ($bad False))))

(= (syntax:identity $name)
   (case $name
     (((Vocabulary $rows) (FieldsOf (sha256 (source:write atoms (Source (Record $name))))))
      ($installed $installed))))

(= (syntax:source $name)
   (if (theory:installed $name)
     (Fields (theory:forms $name))
     (case $name
       (((Vocabulary $rows)
         (if (and (theory:closed $rows) (== (get-metatype $rows) Expression))
           (if (foldl-atom $rows True $ok $row (and $ok (syntax:row? $row)))
             (Fields (union-atom (quote ((step one) (native-binder lam)))
                       (union-atom $rows (quote ((object-signature))))))
             (Outside declarations))
           (Outside declarations)))
        ($bad (Outside theory))))))

; A port is selected by its constructor and ordinal, never by its sort
; alone. Every reset must name a real field exactly once.
(= (syntax:describe $name $resets)
   (if (not (and (theory:closed $resets) (== (get-metatype $resets) Expression)))
     (Outside resets)
     (case (syntax:source $name)
       (((Fields $forms) (syntax:layers (syntax:identity $name) $resets $forms))
        ($bad $bad)))))

(= (syntax:known-keys $keys $resets)
   (or (== $resets ())
     (and (== (size-atom (unique-atom $resets)) (size-atom $resets))
          (== (size-atom (unique-atom (union-atom $keys $resets)))
              (size-atom (unique-atom $keys))))))

(= (syntax:layers $name $resets $forms)
   (let* (($ops (filter-atom $forms $r (== (car-atom $r) result-sort)))
          ($args (filter-atom $forms $r (== (car-atom $r) congruence)))
          ($keys (if (== $resets ()) () (map-atom $args $r
             (let* (($op (index-atom $r 1)) ($i (index-atom $r 2))) (quote ($op $i))))))
          ($results (map-atom $ops (result-sort $op $s) $s))
          ($sorts (unique-atom (foldl-atom $args $results $seen $row
             (let (Body $locals $sort) (syntax:spine (index-atom $row 3))
               (union-atom $seen (cons-atom $sort $locals))))))
          ($known (syntax:known-keys $keys $resets)))
     (if (not $known)
         (Outside resets)
       (if (and (foldl-atom $sorts True $ok $s (and $ok (syntax:text? $s)))
                (syntax:valid $sorts $ops))
         (case (syntax:groups $ops $args)
           (((Fields () () $groups)
             (let* (($header (filter-atom $forms $r
                       (syntax:member (car-atom $r)
                         (quote (step native-binder result-sort congruence object-signature)))))
                    ($layers (syntax:ordered $ops $groups $resets)))
               (Signature $name $sorts $layers $header)))
            ($bad (Outside signature))))
         (Outside signature)))))

; Only generated names are formatted into rules. Object sorts and
; constructor labels pass through the same writer as the header.
(= (syntax:render $atom) (source:write metta (Source (Record $atom))))
(= (syntax:lines $xs) (foldl-atom $xs "" $prior $x (str:concat $prior $x)))

(= (syntax:modes $i $ty)
   (format-args "(mode local{} (in $st $t) (out) (sorts \"FieldStage\" {}))\n(mode visit{} (in $st $t) (out) (sorts \"FieldStage\" {}))\n(mode root{} (in $t) (out) (sorts {}))\n"
                ($i $ty $i $ty $i $ty)))

(= (syntax:entries $i $ty)
   (format-args "(infer Start{} (($t {})) (fresh ($st \"FieldStage\") (visit{} $st $t)) --- (root{} $t))\n(infer Read{} (($st \"FieldStage\") ($t {})) (local{} $st $t) --- (visit{} $st $t))\n"
                ($i $ty $i $i $i $ty $i $i)))

; One fresh stage hides ambient locals. New binders at the port are
; then introduced in that stage, so the body may still use them.
(= (syntax:port $sorts (Port $i $base $locals $sort $ty))
   (let* (($reset (== $base Reset))
          ($stage (if $reset (format-args "$inner{}" ($i)) "$st"))
          ($var (format-args "$a{}" ($i)))
          ($formal (format-args " ({} {})" ($var (syntax:render $ty))))
          ($js (range-atom 0 (size-atom $locals)))
          ($bs (syntax:lines (map-atom $js $j (format-args " $b{}_{}" ($i $j)))))
          ($xs (syntax:lines (map-atom $js $j (format-args " x{}_{}" ($i $j)))))
          ($body (if (== $js ()) $var (format-args "(@apply {}{})" ($var $bs))))
          ($pat (if (== $js ()) $var (format-args "(@apply {}{})" ($var $xs))))
          ($visit (format-args "(visit{} {} {})" ((syntax:position $sorts $sort) $stage $body)))
          ($under (foldl-atom (reverse $js) $visit $p $j
             (let* (($s (index-atom $locals $j)) ($b (format-args "$b{}_{}" ($i $j))))
               (format-args "(fresh ({} {}) (with (local{} {} {}) {}))"
                  ($b (syntax:render $s) (syntax:position $sorts $s) $stage $b $p)))))
          ($premise (if $reset (format-args "(fresh ({} \"FieldStage\") {})" ($stage $under)) $under))
          ($arg (foldl-atom (reverse $js) $pat $p $j (format-args "(x{}_{}. {})" ($i $j $p)))))
      (Part $formal (str:concat " " $premise) (str:concat " " $arg))))

(= (syntax:column $parts $i)
   (syntax:lines (map-atom $parts $part (index-atom $part $i))))

(= (syntax:rule $sorts $j (Constructor $op $sort $fields))
   (let $parts (map-atom $fields $f (syntax:port $sorts $f))
     (format-args "(infer Node{} (($st \"FieldStage\"){}){} --- (visit{} $st ({}{})))\n"
        ($j (syntax:column $parts 1) (syntax:column $parts 2)
            (syntax:position $sorts $sort) (syntax:render $op) (syntax:column $parts 3)))))

(= (syntax:compile (Signature $name $sorts $ctors $header))
   (let* (($is (range-atom 0 (size-atom $sorts)))
          ($js (range-atom 0 (size-atom $ctors)))
          ($head (source:write metta (cons-atom Source (map-atom $header $h (quote (Record $h))))))
          ($modes (syntax:lines (map-atom $is $i (syntax:modes $i (syntax:render (index-atom $sorts $i))))))
          ($families (syntax:lines (map-atom $is $i (format-args "(family local{} local{})\n" ($i $i)))))
          ($entry (syntax:lines (map-atom $is $i (syntax:entries $i (syntax:render (index-atom $sorts $i))))))
          ($rules (syntax:lines (map-atom $js $j (syntax:rule $sorts $j (index-atom $ctors $j)))))
          ($program (format-args "{}{}{}{}{}" ($head $modes $families $entry $rules)))
          ($labels (foldl-atom (reverse $sorts) $ctors $labels $s
                        (cons-atom (Root $s) (cons-atom (Variable $s) $labels)))))
     (Scheme $name $sorts $labels $program)))

(= (syntax:scheme $name $resets)
   (case (syntax:describe $name $resets)
     (((Signature $n $ss $cs $hs) (syntax:compile (quote (Signature $n $ss $cs $hs))))
      ($bad $bad))))

; Reconstruct the question and its rulebook locally. Neither a scheme
; supplied as data nor an asserted verdict is authority to fold a term.
(= (syntax:prove $name $resets $sort $t $budget)
   (syntax:request $name $resets $sort $t $budget Prove))
(= (syntax:replay $name $resets $sort $t $article $budget)
   (syntax:request $name $resets $sort $t $budget (quote (Replay $article))))
(= (syntax:fold $name $resets $sort $t $method $budget)
   (syntax:request $name $resets $sort $t $budget (Fold $method)))

(= (syntax:entry $name $resets $sort)
   (if (not (theory:closed (quote ($name $resets $sort)))) (Outside open)
     (syntax:choose (syntax:scheme $name $resets) $sort)))

(= (syntax:choose $scheme $sort)
     (case $scheme
       (((Scheme $n $sorts $labels $program)
         (let $i (syntax:position $sorts $sort)
           (if (< $i 0) (Outside sort)
             (let $head (str:string->symbol (format-args "root{}" ($i)))
               (quote (Entry $n $head $labels $program))))))
        ($bad $bad))))

; A single prepared scheme can check all the input and output sorts of
; a service. Each term still needs a derivation and conclusion replay.
(= (syntax:checker $name $resets)
   (let $scheme (syntax:scheme $name $resets)
     (case $scheme
       (((Scheme $n $sorts $labels $program)
          (Ready (fn request (syntax:verify $scheme request))))
        ($bad $bad)))))

(= (syntax:verify $scheme $request)
   (case $request
     (((For $sort $t $budget) (syntax:verify-term $scheme $sort $t $budget Written))
      ((Image $sort $t $budget) (syntax:verify-term $scheme $sort $t $budget Native))
      ($bad (Outside request)))))

; Check the supplied fields against the receiving signature. A previous
; check may already have covered the inputs of a synthesized answer.
(= (syntax:ports $verify $kind $head $sorts $args $start $budget)
   (foldl-atom (range-atom $start (size-atom $args)) Ok $status $i
     (if (== $status Ok)
       (let* (($sort (index-atom $sorts $i)) ($t (index-atom $args $i)))
         (case ($verify (quote ($kind $sort $t $budget)))
           (((Rejected scope) (Rejected (Scope $head $i $sort)))
            ((Pending $why) (Pending (Scope $head $i $sort $why)))
            ($other $other))))
       $status)))

; A goal asks whether a closed judgment follows. Its public head, arity
; and operand sorts all come from the original page. Internal judgments
; of a compiled presentation are never additional entry points.
(= (syntax:goals $name)
   (if (not (theory:closed $name)) (Outside open)
     (if (not (theory:installed $name)) (Outside theory)
       (case (syntax:checker $name ())
         (((Ready $verify)
           (let $modes (theory:records (theory:modes $name))
             (Ready (fn request (syntax:goal $name $modes $verify request)))))
          ($bad $bad))))))

(= (syntax:goal $name $modes $verify $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       (((For $claim $budget) (syntax:prepare $name $modes $verify $claim $budget False))
        ((Infer $inputs $budget) (syntax:prepare $name $modes $verify $inputs $budget True))
        ($bad (Outside request))))))

(= (syntax:prepare $name $modes $verify $claim $budget $infer)
   (case (theory:preflight $claim $budget)
     ((Ok
       (case (theory:question-mode $modes $claim $infer)
         ((False (Outside judgment))
          ($row
           (let* (($call (theory:question-for $name $claim $row))
                  ($sorts (cdr-atom (index-atom $row 4)))
                  (($head $args) (decons-atom $call)))
             (case (syntax:ports $verify Image $head $sorts $args 0 $budget)
               ((Ok (syntax:emit $name $call $infer (- (size-atom $sorts) (size-atom $args))))
                ($bad $bad))))))))
      ($bad $bad))))

; Only the receiver's declared output positions get logical variables.
; A returned tuple is a candidate for the original closed question.
(= (syntax:emit $name $call $infer $n)
   (if $infer
     (let* (($slots (tel:fresh $n))
            ($all (union-atom $call $slots))
            ($reply (cons-atom answer $slots))
            ($record (quote (Source (Record (goal $all (@ $reply))))))
            ($text (source:write metta $record)))
       (if (=alpha (source:read metta $text) $record) (Goal $name $text) (Outside command)))
     (case (theory:command-text "" (quote (goal $call (@ (accepted)))))
       (((Command $text) (Goal $name $text))
        ($bad $bad)))))

; A function-valued judgment port is itself a field. Open its
; telescope at a fresh stage and check the body under its own locals.
; Only the receiver's checker uses this rule, not the fold labels.
(= (syntax:boundary (Scheme $n $sorts $labels $program) $ty)
   (case $ty
     (((Arrow $a $b)
       (if (syntax:valid-type $sorts $ty)
         (let* (((Body $locals $sort) (syntax:spine $ty))
                ((Part $formal $premise $arg)
                  (syntax:port $sorts (Port 0 Reset $locals $sort $ty)))
                ($text (format-args "(mode boundary (in $f) (out) (sorts {}))\n(infer Boundary ({}){} --- (boundary{}))\n"
                          ((syntax:render $ty) $formal $premise $arg)))
                ($all (str:concat $program $text)))
           (quote (Entry $n boundary $labels $all)))
         (Outside sort)))
      ($plain (syntax:choose (Scheme $n $sorts $labels $program) $ty)))))

; A checked Transform reading is already in the generated grammar.
; Do not reinterpret its constructor labels as source notation.
(= (syntax:verify-term $scheme $sort $t $budget $notation)
   (case (theory:preflight $t $budget)
     ((Ok
       (let $code (if (== $notation Native) $t (theory:lower $t))
         (case (syntax:use-image (syntax:boundary $scheme $sort) $code $budget Prove)
           (((Admitted $proof) Ok)
            ((NotDerived $who) (Rejected scope))
            ($other $other)))))
      ($bad $bad))))

(= (syntax:use $entry $t $budget $action)
   (syntax:use-image $entry (theory:lower $t) $budget $action))

(= (syntax:use-image $entry $code $budget $action)
   (case $entry
     (((Entry $n $head $labels $program)
       (syntax:answer $n $labels $program (quote ($head $code)) $budget $action))
      ($bad $bad))))

(= (syntax:request $name $resets $sort $t $budget $action)
   (case (theory:preflight $t $budget)
     ((Ok (syntax:use (syntax:entry $name $resets $sort) $t $budget $action))
      ($bad $bad))))

; Capture the generated rules, never a successful derivation. Every
; request still has its own scope check, level bound and replay.
(= (syntax:folder $name $resets $sort $method)
   (let $entry (syntax:entry $name $resets $sort)
     (case $entry
       (((Entry $n $head $labels $program)
         (Ready (fn request (syntax:invoke $entry $method request))))
        ($bad $bad)))))

(= (syntax:invoke $entry $method $request)
   (case $request
     (((For $t $budget)
        (case (theory:preflight $t $budget)
          ((Ok (syntax:use $entry $t $budget (Fold $method)))
           ($bad $bad))))
      ($bad (Outside request)))))

(= (syntax:answer $n $labels $program $goal $budget $action)
   (case $action
     (((Replay $proof)
       (if (theory:closed $proof)
         (theory:inspect $n $program $goal $proof $budget Check) (Outside open)))
      ($operation
       (case (theory:result $n $goal
               (theory:run-command $program (quote (derive $goal)) $budget))
         (((Derived $name $claim $proof)
            (case (theory:inspect $n $program $goal $proof $budget Check)
              (((Checked $who)
                (case $operation
                  ((Prove (quote (Admitted $proof)))
                   (Watch (syntax:watch-result $labels (syntax:reduce $labels $proof syntax:needs)))
                   ((Fold $method) (Folded (syntax:reduce $labels $proof $method)))
                   ($bad (Outside operation)))))
               ($failure $failure))))
          ($other $other)))))))

; Bottom-up over the freshly discovered, replayed proof DAG. Each
; hypothesis gets one result, but the premise vector still contains
; one entry per field (even when two fields share a proof). Methods
; are intended to be pure. The output is a value, not a certificate.
(= (syntax:reduce $labels $article $method)
   (article:walk $article syntax:step (Methods $labels $method)))

; A reset consumes a fresh stage name before its own binders.
; Do not present that administrative name as a guest variable.
(= (syntax:binders $ports $start)
   (let (At $end $names)
     (foldl-atom $ports (At $start ()) $state (Port $i $base $locals $sort $ty)
       (let* (((At $next $prev) $state)
              ($first (if (== $base Reset) (+ $next 1) $next))
              ($last (+ $first (size-atom $locals)))
              ($new (map-atom (range-atom $first $last) $j
                     (str:string->symbol (format-args "@{}" ($j))))))
         (At $last (union-atom $prev $new))))
     $names))

(= (syntax:step (Methods $labels $method) $row $args)
   (if (== (car-atom $row) assumption) Local
     (let $label (index-atom $labels (index-atom $row 2))
       (case $label
         (((Root $s) (car-atom $args))
          ((Variable $s)
           (let (arguments $st $x) (index-atom (index-atom $row 1) 2)
             ($method (Variable $s $st $x) ())))
          ((Constructor $name $s $ports)
           (let* (((fresh $start $count) (index-atom $row 3))
                  ($names (syntax:binders $ports $start)))
             ($method (Constructor $name $s $ports $names) $args))))))))

; One unrestricted derivation records every position at which the
; child uses an inherited variable. A watch answers only scope changes
; at a fixed signature. It never grants permission to reuse an article.
(= (syntax:watch $name $sort $t $budget)
   (syntax:request $name () $sort $t $budget Watch))

(= (syntax:needs (Variable $s $stage $x) ()) (Needs ($x) ()))
(= (syntax:needs (Constructor $op $s $ports $names) $kids)
   (let (At $end $all $keys)
     (foldl-atom $ports (At 0 () ()) $prev (Port $i $base $locals $type $field)
       (let* (((At $first $reads $blocked) $prev)
              ((Needs $xs $below) (index-atom $kids $i))
              ($last (+ $first (size-atom $locals)))
              ($own (map-atom (range-atom $first $last) $j (index-atom $names $j)))
              ($outer (filter-atom $xs $x (not (syntax:member $x $own))))
              ($more (if (== $outer ()) $below (cons-atom (quote ($op $i)) $below))))
         (At $last (unique-atom (union-atom $reads $outer))
                   (unique-atom (union-atom $blocked $more)))))
     (Needs $all $keys)))

(= (syntax:keys $labels)
   (foldl-atom $labels () $keys $label
     (case $label
       (((Constructor $op $s $ports)
         (union-atom $keys (map-atom $ports (Port $i $base $locals $type $field)
                               (quote ($op $i)))))
        ($other $keys)))))

(= (syntax:watch-result $labels (Needs $free $deps))
   (if (not (== $free ())) (Outside locals)
     (let $keys (syntax:keys $labels)
       (Watching $deps (fn resets (syntax:reconsider $keys $deps resets))))))

(= (syntax:valid-resets $keys $resets)
   (if (and (theory:closed $resets) (== (get-metatype $resets) Expression))
       (syntax:known-keys $keys $resets) False))

(= (syntax:reconsider $keys $deps $resets)
   (if (not (syntax:valid-resets $keys $resets))
     (Outside resets)
     (let $blocked (filter-atom $resets $key (syntax:member $key $deps))
       (if (== $blocked ()) InScope (Captures $blocked)))))

; A finite table of sufficient witnesses for closed bodies. Each entry
; may use only earlier entries. Arrows introduce unused binders. A sort
; absent from this table may still admit a term using local variables.
(= (syntax:sorts $seeds)
   (map-atom $seeds (Seed $sort $op $inputs) $sort))

(= (syntax:seed $seeds (Constructor $op $sort $ports))
   (let $have (syntax:sorts $seeds)
     (if (syntax:member $sort $have) $seeds
       (let $inputs (map-atom $ports $p (index-atom $p 4))
         (if (foldl-atom $inputs True $ok $s (and $ok (syntax:member $s $have)))
           (cons-atom (Seed $sort $op $inputs) $seeds) $seeds)))))

(= (syntax:basis $sorts $ctors $seeds)
   (if (== (size-atom $seeds) (size-atom $sorts)) (reverse $seeds)
     (let $next (foldl-atom $ctors $seeds $prior $c (syntax:seed $prior $c))
       (if (== $next $seeds) (reverse $seeds)
         (syntax:basis $sorts $ctors $next)))))

; For existence alone the local context is a set of sorts. Keep it
; in declaration order even when binders are repeated or shadowed.
(= (syntax:question $sorts $env (Port $i $base $locals $s $ty))
   (let $all (if (== $base Reset) $locals (union-atom $locals $env))
     (Body $s (filter-atom $sorts $k (syntax:member $k $all)))))

(= (syntax:requirements $sorts (Constructor $op $s $ports))
   (let $hidden (filter-atom $ports $p (== (index-atom $p 2) Reset))
     (NeedsBodies $op (map-atom $hidden $p (syntax:question $sorts () $p)))))

(= (syntax:ways $sorts $ctors $ground (Body $s $env))
   (if (syntax:member $s $env) (quote ((Way Local ())))
     (if (syntax:member $s $ground) (quote ((Way Ground ())))
       (let $choices (filter-atom $ctors $c (== (index-atom $c 2) $s))
         (map-atom $choices (Constructor $op $result $ports)
            (Way $op (map-atom $ports $p (syntax:question $sorts $env $p))))))))

; Expand just the questions reachable from the selected reset fields.
; Each question is expanded once, including a cycle without a base case.
(= (syntax:questions $sorts $ctors $ground $front $seen $rows)
   (if (== $front ()) $rows
     (let* (($next (map-atom $front $q (Alternatives $q (syntax:ways $sorts $ctors $ground $q))))
            ($known (union-atom $seen $front))
            ($children (foldl-atom $next () $all (Alternatives $q $ways)
                (foldl-atom $ways $all $prev (Way $how $needs) (union-atom $prev $needs))))
            ($new (filter-atom (unique-atom $children) $q (not (syntax:member $q $known)))))
       (syntax:questions $sorts $ctors $ground $new $known (union-atom $next $rows)))))

; A positive entry can cite only earlier entries. At quiescence
; every alternative for every remaining question lacks a premise.
(= (syntax:possible $have $questions)
   (foldl-atom $questions True $ok $q (and $ok (syntax:member $q $have))))

(= (syntax:settle $rows $have $made)
   (let (Round $ready $proofs $left)
     (foldl-atom $rows (Round $have $made ()) $state $row
       (let* (((Round $prev $steps $later) $state)
              ((Alternatives $q $ways) $row)
              ($found (foldl-atom $ways None $choice (Way $how $needs)
                         (if (== $choice None)
                           (if (syntax:possible $prev $needs) (Built $q $how $needs) None)
                           $choice))))
         (if (== $found None) (Round $prev $steps (cons-atom $row $later))
           (Round (cons-atom $q $prev) (cons-atom $found $steps) $later))))
     (if (== $have $ready)
       (Settled (reverse $proofs) (map-atom $left $row (index-atom $row 1)))
       (syntax:settle (reverse $left) $ready $proofs))))

(= (syntax:resolve $sorts $ctors $basis $requirements)
   (let* (($roots (unique-atom (foldl-atom $requirements () $all (NeedsBodies $op $qs)
                     (union-atom $all $qs))))
          ($rows (syntax:questions $sorts $ctors (syntax:sorts $basis) $roots () ()))
          ((Settled $made $blocked) (syntax:settle $rows () ())))
     (Bodies $basis $made $blocked)))

(= (syntax:bodies $name $resets)
   (case (syntax:describe $name $resets)
     (((Signature $n $sorts $ctors $header)
       (syntax:resolve $sorts $ctors (syntax:basis $sorts $ctors ())
          (map-atom $ctors $c (syntax:requirements $sorts $c))))
      ($bad $bad))))

(= (syntax:covered $have (Constructor $op $sort $ports))
   (foldl-atom $ports True $ok (Port $i $base $locals $s $ty)
     (and $ok (or (== $base Inherit) (syntax:member $s $have)))))

(= (syntax:decide $sorts $ctors $basis $added)
   (let* (($heads (map-atom $added $key (car-atom $key)))
          ($affected (filter-atom $ctors $c (syntax:member (index-atom $c 1) $heads)))
          ($have (syntax:sorts $basis)))
     (if (foldl-atom $affected True $ok $c (and $ok (syntax:covered $have $c)))
       (LosesScopes $added $basis)
       (let* (($goals (map-atom $affected $c (syntax:requirements $sorts $c)))
              ($result (syntax:resolve $sorts $ctors $basis $goals))
              ((Bodies $seeds $made $blocked) $result)
              ($solved (map-atom $made $row (index-atom $row 1)))
              ($live (map-atom (filter-atom $goals $g (syntax:possible $solved (index-atom $g 2)))
                         $g (index-atom $g 1)))
              ($lost (filter-atom $added $key (syntax:member (car-atom $key) $live))))
         (if (== $lost ()) PreservesScopes (LosesScopes $lost $result))))))

; A single newly reset port on a usable constructor suffices. Other
; ports which already reset must have bodies; inherited ports can all
; refer to distinct outer variables of the corresponding sorts.
(= (syntax:revision $name $old $new)
   (case (syntax:describe $name $old)
     (((Signature $n $sorts $ctors $header)
       ; Only the reset set changes. Its keys refer to the same signature.
       (if (not (syntax:valid-resets (syntax:keys $ctors) $new)) (Outside resets)
         (let $added (filter-atom $new $key (not (syntax:member $key $old)))
           (if (== $added ()) PreservesScopes
             (syntax:decide $sorts $ctors (syntax:basis $sorts $ctors ()) $added)))))
      ($bad $bad))))
