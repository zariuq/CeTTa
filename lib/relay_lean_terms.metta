; An untrusted writer of closed Lean declarations. Only a checker can
; establish their judgments. The caller fixes the logic and the target.
!(import! &self json)
!(import! &self str)
!(import! &self relay (reverse))
!(import-as! &self equations eqs)
!(import! &self family)
!(import! &self principle)
!(import! &self family-equations (tel:apply tel:fresh tel:cut tel:spine tel:take tel:split))

; A stream of expressions. The identifier of a completed node is its
; position in the table. Children must already have been written.
(= (out:line $fields) (json:stringify (JsonObject $fields)))
; Within one export every child already has an index. Share identical
; expression records, including bound indices. The receiving checker
; still judges each use under its own binders.
(= (out:payload $tag $a $b)
   (case $tag
     (("bvar" $a) ("sort" $a)
      ("app" (JsonObject ((JsonPair "fn" $a) (JsonPair "arg" $b))))
      ("const" (JsonObject ((JsonPair "name" $a) (JsonPair "us" (JsonArray $b)))))
      ($_ (JsonObject ((JsonPair "binderInfo" "default") (JsonPair "name" 0)
                       (JsonPair "type" $a) (JsonPair "body" $b)))))))
(= (out:emit (Rows $text $i $nodes) $tag $a $b)
   (case (match $nodes (Expr $a $b $tag $index) $index)
     ((Empty
       (let* (($value (out:payload $tag $a $b))
              ($next (out:line ((JsonPair "ie" $i) (JsonPair $tag $value))))
              ($_ (add-atom $nodes (quote (Expr $a $b $tag $i)))))
         (Written (Rows (cons-atom $next $text) (+ $i 1) $nodes) $i)))
      ($prior (Written (Rows $text $i $nodes) $prior)))))
(= (out:bind $state $tag $domain $body) (out:emit $state $tag $domain $body))
(= (out:app $s $f $arg) (out:emit $s "app" $f $arg))
(= (out:const $s $name $levels) (out:emit $s "const" $name $levels))
(= (out:theorem (Rows $lines $i $nodes) $name $type $proof)
   (let $line (out:line ((JsonPair "thm" (JsonObject (
          (JsonPair "all" (JsonArray ($name))) (JsonPair "levelParams" (JsonArray ()))
          (JsonPair "name" $name) (JsonPair "type" $type) (JsonPair "value" $proof))))))
     (Rows (cons-atom $line $lines) $i $nodes)))
(= (out:render (Rows $lines $i $nodes))
   (str:join "\n" (reverse (cons-atom "" $lines))))

; Read the receiver's declaration names. Name zero denotes the root.
(= (out:record $names (Prefix $last $idx $one) $row)
   (let* (($id (json:get $row "in"))
          ($expr (json:get $row "ie"))
          ($level (json:get $row "il")))
      (if (not (== $id JsonNull))
        (let* (($str (json:get $row "str"))
               ($name (if (== $str JsonNull) Unused
                       (let* (($pre (json:get $str "pre"))
                              ($word (json:get $str "str")))
                         (if (== $pre 0) $word
                           (case (match $names (Entry $pre $x) $x)
                             ((Unused Unused) (Empty Unused)
                              ($p (str:join "." ($p $word)))))))))
               ($_ (add-atom $names (Entry $id $name))))
          (Prefix $id $idx $one))
        (if (not (== $expr JsonNull)) (Prefix $last (+ $expr 1) $one)
          (if (== (json:get $row "succ") 0) (Prefix $last $idx $level)
            (Prefix $last $idx $one))))))
(= (out:layout $names $data)
   (foldl-atom (str:split "\n" $data) (Prefix 0 0 none) $s $line
     (if (== $line "") $s (out:record $names $s (json:parse $line)))))
(= (out:name $names $name) (match $names (Entry $id $name) $id))

; Each specification binds an object-language symbol or declaration to
; an existing name, instantiated universes and any leading type arguments.
(= (out:lookup $env $key) (match $env (Term $key $id) $id))
(= (out:define $env $key (Written $next $value))
   (case (out:lookup $env $key)
     ((Empty (let $_ (add-atom $env (Term $key $value)) $next))
      ($_ (empty)))))
(= (out:alias $names $env $s (Link $key $name $us $params))
   (let $id (out:name $names $name)
     (out:define $env $key
       (foldl-atom $params (out:const $s $id $us) (Written $p $f) $arg
         (out:app $p $f (out:lookup $env $arg))))))

; A local definition is a scoped term over the earlier links. It can
; be shared by all proof occurrences without adding a receiver axiom.
(= (out:install $names $env $s $one $links)
   (foldl-atom $links $s $prior $item
     (case $item
       (((Link $key $name $levels $args)
          (let $us (map-atom $levels $u (if (== $u One) $one $u))
            (out:alias $names $env $prior (Link $key $name $us $args))))
        ((Universe $level $image)
          (let* (($id (if (== $image One) $one $image))
                 (True (case (match $env (Level $level $_old) seen) ((seen False) (Empty True))))
                 ($_ (add-atom $env (Level $level $id)))) $prior))
        ((Local $name $type $value)
          (let* (($row (out:write $env () $prior (Contextual 0 $value) (Contextual 0 $type)))
                 ($new (out:define $env (Reference $name) $row))
                 ($_ (add-atom $env (quote (Signature $name $type)))))
             $new))
        ($_ (empty))))))
(= (out:reserve $names (Prefix $last $idx $one) $sequence)
   (foldl-atom $sequence (Book $last (Rows () $idx (new-space))) (Book $id (Rows $text $n $nodes)) $decl
     (let* (($word (index-atom $decl 1))
            (True (case (out:name $names $word) ((Empty True) ($_ False))))
            ($m (+ 1 $id))
            ($_ (add-atom $names (Entry $m $word)))
            ($line (out:line ((JsonPair "in" $m)
              (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" $word))))))))
        (Book $m (Rows (cons-atom $line $text) $n $nodes)))))

; A link such as (TypeOf Refl) needs the type of its argument first.
; Reconstruct the enclosing telescope and ask the source module itself.
; The resulting carrier is still checked by the receiving kernel.
(= (out:argument-type $env $scope $arg)
   (let* (($m (match $env (Module $module) $module))
          ((Contextual 0 $term)
            (foldl-atom $scope $arg $body $A (eqs:node $A Lam ($A $body))))
          ((Answers ((Typed $T))) (module:query $m (quote (type:infer $term))))
          ((Telescope $_ $result) (tel:split (size-atom $scope) (Contextual 0 $T))))
      $result))

(= (out:operator $env $scope $state $head $args)
   (case (out:lookup $env $head)
     ((Empty
       (let* ((($x) $args)
              ($fn (out:lookup $env (TypeOf $head)))
              ($A (out:argument-type $env $scope $x)))
          (out:apply $env $scope (Written $state $fn) ($A $x))))
      ($fn (out:apply $env $scope (Written $state $fn) $args)))))

; A local function can take a lambda with implicit domains. Specialize
; its declared product at exactly the preceding arguments.
(= (out:reference $env $scope $state $name $args)
   (let* (($fn (out:lookup $env (Reference $name)))
          ($walk (range-atom 0 (size-atom $args))))
     (foldl-atom $walk (Written $state $fn) (Written $s $f) $i
       (let* (($arg (index-atom $args $i))
              ($expected (case (scope:view $arg)
                (((Children ($op $_body))
                   (if (== (scope:view $op) (Leaf Lam))
                      (out:formal $env $name $args $i) none))
                 ($_ none))))
              ((Written $next $x) (out:write $env $scope $s $arg $expected)))
         (out:app $next $f $x)))))

(= (out:formal $env $name $args $i)
   (let* (($sig (match $env (Signature $name $T) $T))
          ((Telescope $types $_) (tel:split (+ $i 1) (Contextual 0 $sig)))
          ((Contextual $k $_term) (index-atom $args $i))
          ($xs (tel:fresh $k))
          ($before (map-atom (tel:take $args $i) $t (tel:apply $t $xs))))
      (tel:cut $xs (tel:apply (index-atom $types $i) $before))))

(= (out:apply $env $scope $state $terms)
   (foldl-atom $terms $state (Written $s $fn) $x
      (let (Written $next $a) (out:write $env $scope $s $x none) (out:app $next $fn $a))))
(= (out:binder $env $scope $state $tag $A $body $expected)
   (let* (((Written $prior $ty) (out:write $env $scope $state $A none))
          ((Written $after $b) (out:write $env (cons-atom $A $scope) $prior $body $expected)))
     (out:bind $after $tag $ty $b)))
; Preserve an annotation as an application of the typed identity.
; The receiver must check its type as well as its value.
(= (out:annotate $env $scope $state $A $x)
   (let* (((Written $s1 $type) (out:write $env $scope $state $A none))
          ((Written $s2 $i) (out:emit $s1 "bvar" 0 none))
          ((Written $s3 $id) (out:bind $s2 "lam" $type $i))
          ((Written $s4 $value) (out:write $env $scope $s3 $x $A)))
      (out:app $s4 $id $value)))

; An expanded definition may occur under many unrelated binders.
; Only a closed annotation is independent of every enclosing domain.
(= (out:annotation $env $scope $state $term $A $x)
   (case (let* (($cache (match $env (Annotations $table) $table))
                 ((Contextual 0 $closed) (scope:generalize (scope:fresh $term))))
           (Closed $cache $closed))
     (((Closed $cache $closed)
       (case (match $cache (Entry $closed $id) $id)
         ((Empty
            (let* (((Children ($_op $type $value)) (scope:view (Contextual 0 $closed)))
                   ((Written $s $i) (out:annotate $env () $state $type $value))
                   ($_ (add-atom $cache (quote (Entry $closed $i)))))
              (Written $s $i)))
          ($i (Written $state $i)))))
      ($_ (out:annotate $env $scope $state $A $x)))))

(= (out:write $env $scope $state $term $expected)
   (case (scope:view $term)
     (((Bound $i) (out:emit $state "bvar" $i none))
      ((Leaf $sym) (Written $state (out:lookup $env $sym)))
      ((Children $children)
        (let ($op $args) (decons-atom $children)
          (case ((scope:view $op) $args)
            ((((Leaf Sort) ($x))
              (let* (((Leaf $level) (scope:view $x))
                     ($id (match $env (Level $level $id) $id)))
                (out:emit $state "sort" $id none)))
             (((Leaf Pi) ($x $y)) (out:binder $env $scope $state "forallE" $x $y none))
             (((Leaf Lam) ($x $y)) (out:binder $env $scope $state "lam" $x $y none))
             (((Leaf Lam) ($x))
              (let* (((Children ($pi $A $B)) (scope:view $expected))
                     ((Leaf Pi) (scope:view $pi)))
                (out:binder $env $scope $state "lam" $A $x $B)))
             (((Leaf Ann) ($A $x)) (out:annotation $env $scope $state $term $A $x))
             (((Leaf App) ($x $y))
              (out:apply $env $scope (out:write $env $scope $state $x none) ($y)))
             (((Leaf Ref) $xs)
              (let* ((($f $rest) (decons-atom $xs)) ((Leaf $name) (scope:view $f)))
                (out:reference $env $scope $state $name $rest)))
             (((Leaf J) ($A $x $motive $base $y $eq))
               (let $full (out:identity-motive $A $x $motive)
                  (out:apply $env $scope (Written $state (out:lookup $env J)) ($A $x $full $base $y $eq))))
             (((Leaf IndG) ($family $params $motive $cases $indices $major))
              (out:induction $env $scope $state $family $params $motive $cases $indices $major))
             (((Leaf $head) $xs)
              (out:operator $env $scope $state $head $xs)))))))))

; Only the declaration supplies omitted lambda domains. An explicit
; annotation must agree. Keep the final body for choosing the result
; level of a recursor.
(= (out:lambdas $domains $site)
   (if (== $domains ()) (Typed $site $site)
     (let* ((($A $more) (decons-atom $domains))
            ((Children $parts) (scope:view $site))
            (($lam $args) (decons-atom $parts))
            ((Leaf Lam) (scope:view $lam))
            ($body (case $args
              ((($b) $b) (($ann $b) (if (== $ann $A) $b (empty))))))
            ((Typed $under $end) (out:lambdas $more $body))
            ($full (scope:make $site (Children ($lam $A $under)))))
       (Typed $full $end))))

; J binds a value and an equality whose right endpoint is that value.
(= (out:identity-motive $A $x $motive)
   (let* (((Contextual $k $_) $A)
          ($xs (tel:fresh $k))
          (($y) (tel:fresh 1))
          ($T (tel:apply $A $xs)) ($u (tel:apply $x $xs))
          ($eq (tel:cut (eqs:append $xs (quote ($y))) (quote (Id $T $u $y))))
          ((Typed $typed $_body) (out:lambdas ($A $eq) $motive)))
      $typed))

(= (out:components $site $tag)
   (let* (((Children $parts) (scope:view $site))
          (($op $args) (decons-atom $parts))
          (True (== (scope:view $op) (Leaf $tag))))
      $args))

; A product over these ordinary data types has the result level of
; its codomain. A variable result has no fixed receiver link here.
(= (out:result $site)
   (case (scope:view $site)
     (((Leaf $name) $name)
      ((Children $parts)
        (let (Leaf $head) (scope:view (car-atom $parts))
          (if (== $head Pi)
            (let ($_pi $_A $B) $parts (out:result $B))
            $head)))
      ($_ (empty)))))

; Use the ordinary induction principle of the declaration for the
; domains of the motive and methods. Its result level is used only
; to form the telescope. The receiver link fixes the actual level.
(= (out:rule (Principle $F (Layout $p $labels $width $_level) (Has $_term $T)))
   (let (Telescope $args $_result) (tel:spine (Contextual 0 $T))
     (quote (Rule $F $p $labels $width $args))))

; Specialize a product at the arguments already supplied. The method
; for a recursive field receives a hypothesis at that field's index.
(= (out:specialize $domains $xs $actual $body)
   (let* (($product (index-atom $domains (size-atom $actual)))
          ($T (tel:cut $xs (tel:apply $product $actual)))
          ((Telescope $args $_end) (tel:spine $T)))
     (out:lambdas $args $body)))

(= (out:method $domains $xs $before $i $label $case)
   (let* ((($ctor $body) (out:components $case Case))
          (True (== (scope:view $ctor) (Leaf $label)))
          ; A method may use the motive but no previous method.
          ; An escaping variable fails when closing the telescope.
          ($actual (eqs:append $before (tel:fresh $i)))
          ((Typed $typed $_end) (out:specialize $domains $xs $actual $body)))
     $typed))

(= (out:induction $env $scope $state $family $params $motive $cases $indices $major)
   (let* (((Leaf $data) (scope:view $family))
          ((Scheme $n $labels $width $domains)
            (match $env (Rule $data $p $ls $w $ts) (Scheme $p $ls $w $ts)))
          ($pars (out:components $params Params))
          ($is (out:components $indices Indices))
          ($arms (out:components $cases Cases))
          (True (== (size-atom $arms) (size-atom $labels)))
          (True (== $n (size-atom $pars)))
          (True (== $width (size-atom $is)))
          ((Contextual $k $_) $family)
          ($xs (tel:fresh $k))
          ($ps (map-atom $pars $arg (tel:apply $arg $xs)))
          ((Typed $typed $body) (out:specialize $domains $xs $ps $motive))
          ($result (out:result $body))
          ($rule (out:lookup $env (Elim $data $result)))
          ($before (eqs:append $ps (cons-atom (tel:apply $typed $xs) ())))
          ($methods (map-atom (range-atom 0 (size-atom $labels)) $i
                     (out:method $domains $xs $before $i (index-atom $labels $i) (index-atom $arms $i))))
          (True (== (size-atom $methods) (size-atom $labels)))
          ($start (eqs:append $pars (cons-atom $typed $methods)))
          ($end (eqs:append $is ($major))))
      (out:apply $env $scope (Written $state $rule) (eqs:append $start $end))))

(= (out:proposition $goal $p)
   (let* (($header "{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"answer\"}}\n")
          ($target (Contextual 0 $goal))
          ($env (new-space))
          ($_ (add-atom $env (Level 0 0)))
          ((Written $s1 $type) (out:write $env () (Rows () 0 (new-space)) $target none))
          ((Written $s2 $value) (out:write $env () $s1 (Contextual 0 $p) $target)))
      (str:concat $header (out:render (out:theorem $s2 1 $type $value)))))

; The caller selects a proposition by receiver name or supplies its
; closed term separately from the proof. Only the kernel checks it.
(= (out:statement $env $names $state $target)
   (case $target
     (((Statement $term) (out:write $env () $state (Contextual 0 $term) none))
      ($name (out:const $state (out:name $names $name) ())))))
(= (out:publish $env $names $state (Claim $name $target $key $p))
   (let* (($id (out:name $names $name))
          ((Written $s1 $type) (out:statement $env $names $state $target))
          ($expected (case $target (((Statement $t) (Contextual 0 $t)) ($_ none))))
          ((Written $s2 $value) (out:write $env () $s1 (Contextual 0 $p) $expected))
          ($s3 (out:theorem $s2 $id $type $value)))
      (if (== $key End) $s3
        (out:alias $names $env $s3 (Link (Reference $key) $name () ())))))
(= (out:extend $data $links $recursors $series)
   (out:over none $data $links $recursors $series))
(= (out:over $module $data $links $recursors $series)
   (case (scope:generalize (quote (Article $links $recursors $series)))
     (((Contextual 0 $_)
       (case (out:build $module $data $links $recursors $series)
         ((Empty (Residual unsupported-term)) ($reply $reply))))
      ($_ (Residual open-article)))))
; Resolve named targets before the proof can supply any names.
(= (out:target $names (Claim $_name $target $_key $_p))
   (case $target
     (((Statement $_term) True)
      ($word (case (out:name $names $word) ((Empty False) ($_ True)))))))
(= (out:build $module $data $links $recursors $series)
   (let* (($env (new-space))
          ($_source (add-atom $env (Module $module)))
          ($names (new-space))
          ((Prefix $last $idx $one) (out:layout $names $data))
          (True (foldl-atom $series True $ok $c (and $ok (out:target $names $c))))
          ((Book $_ $state) (out:reserve $names (Prefix $last $idx $one) $series))
          ($rules (map-atom $recursors $r (let $rule (out:rule $r) (add-atom $env $rule))))
          (True (== (size-atom $recursors) (size-atom $rules)))
          ($initial (out:install $names $env $state $one $links))
          ; Start sharing only after the interpretation has been installed.
          ($cache (new-space))
          ($_cache (add-atom $env (Annotations $cache)))
          ($final (foldl-atom $series $initial $s $claim
                    (out:publish $env $names $s $claim))))
     (str:concat $data (out:render $final))))

; The receiving definitions are a separate input, identified before
; reading their text. The sender cannot extend a different document.
(= (out:receiver $file $expected)
   (case (document:info $file)
     (((Document $id $bytes)
       (if (== (Document $id $bytes) $expected) (document:text $file) different-receiver))
      (not-document receiver-required)
      ($_ different-receiver))))

; Only transparent declarations and the checked induction principles
; of the selected families are interpreted here. An opaque dependency
; needs a separate proof or interpretation.
(= (out:dependencies $m $text $links $t $T $target)
   (let* ((True (== (get-metatype $target) Grounded))
          ((Answers ($all)) (module:query $m (quote (type:declarations))))
          ((Basis $_keys $source) (family:basis-for $all (quote (Has $t $T))))
          ((Selected $defs $data)
           (foldl-atom (reverse (cdr-atom $source)) (Selected () (Nat))
                       (Selected $prior $families) $row
             (case $row
               (((Record (: $name (Definition $type $value)))
                  (Selected (cons-atom (quote (Local $name $type $value)) $prior) $families))
                ((Record (: $key (Inductive $_p $_k $_ctors)))
                  (Selected $prior (cons-atom $key $families)))
                ($_ (empty))))))
          ($rules (map-atom $data $family (principle:derive $m $family 0)))
          ; The second declaration has exactly the first proof as
          ; its witness. The receiver must convert both statements.
          ($series (quote ((Claim "expanded" (Statement $T) supplied $t)
                           (Claim "preserved" $target End (Ref supplied))))))
     (out:over $m $text (eqs:append $links $defs) $rules $series)))

(= (out:from-module $m $text $links (Has $t $T) $target)
   (case (module:query $m (quote (type:check $t $T)))
     (((Answers ((Checked $_type)))
        (case (out:dependencies $m $text $links $t $T $target)
          ((Empty (Residual unsupported-dependency)) ($doc $doc))))
      ((Answers ($verdict)) $verdict)
      ($_ (Residual unadmitted-source)))))
