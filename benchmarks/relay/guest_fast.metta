; Opt-in Relay-only fast candidate for GSLT inference elaboration and emission.
;
; Substituted into an in-memory/temporary copy of lib/relay/gslt_source.metta
; by benchmarks/relay/guest_cost.py for apples-to-apples comparison against the
; shared compiler. Preserves named binders, lexical scope, authority boundaries,
; exact output text, and exact refusal diagnostics and error priority order.
;
; Core mechanism:
; 1. Replaces effectful (answers:values (reify (gslt:carrier-annotations ...)))
;    in plain inference elaboration (which leaves the VM's root local-scope fast
;    path) with a pure, deterministic single-pass bidirectional checker and
;    direct text emitter (fast:elab-emit), fusing nullary resolution,
;    explicit-application handling, sort checking, and string rendering while
;    discarding dead FreeSort annotation lists.
; 2. Precompiles static per-language constructor and judgment-port tables once
;    per transform-calculus call with regime-adaptive list vs hash lookup.
; 3. Falls back to the exact shared gslt:read-inference-value /
;    gslt:write-judgment-call path on any non-plain feature (indexed families,
;    bare collection carriers, literal scopes, mlambda, subst, coll, tpi,
;    non-variable invoke heads, non-identity port orders, dependent telescopes)
;    or any ill-typed/ambiguous argument so every refusal matches identically.
; 4. Short-circuits SortScope on plain string base sorts (where SortScope is an
;    exact identity) and avoids building an unused TermIndex in
;    gslt:transform-language-at when equations, rewrites, and bare carriers are
;    all absent.

(= (fast:is-str $x) (== (compiler:type $x) String))
(= (fast:is-expr $x) (== (get-metatype $x) Expression))

; Exact identity shortcut for SortScope on plain string base sorts.
(= (fast:sort-scope-type $edit $t)
   (case $t
     (((tbase $s) (if (fast:is-expr $s) (gslt:edit-type $edit 0 $t) $t))
      ((tarrow $a $b) (tarrow (fast:sort-scope-type $edit $a) (fast:sort-scope-type $edit $b)))
      ((tcoll $k $e) (tcoll $k (fast:sort-scope-type $edit $e)))
      ((tmulti $a) (tmulti (fast:sort-scope-type $edit $a)))
      ((tfamily $h $as) (tfamily $h (fast:sort-scope-types $edit $as)))
      ((tpi $n $a $b) (gslt:edit-type $edit 0 $t))
      ($other $t))))

(= (fast:sort-scope-types $edit $ts)
   (case $ts
     ((LNil LNil)
      ((LCons $t $rest) (LCons (fast:sort-scope-type $edit $t) (fast:sort-scope-types $edit $rest))))))

(= (gslt:edit-annotation $edit $type)
   (case $edit
     (((SortScope $_) (fast:sort-scope-type $edit $type))
      ((ReadNotation $definitions) (gslt:edit-type $edit 0 $type))
      ((RenameSort $old $new $family $bound) (gslt:edit-type $edit 0 $type))
      ((Interpretation $_2 $_3 $_4 $_5 $_6 $_7) (gslt:edit-type $edit 0 $type))
      ($other $type))))

; Closed string-list helpers avoiding per-step (Key ...) wrapper allocation.
(= (fast:mem-str $x $xs)
   (case $xs
     ((LNil False)
      ((LCons $y $ys) (if (== $x $y) True (fast:mem-str $x $ys))))))

(= (fast:ctx-lookup $ctx $name)
   (case $ctx
     ((LNil none)
      ((LCons ($n $t) $rest) (if (== $n $name) (some $t) (fast:ctx-lookup $rest $name))))))

(= (fast:ctx-has $ctx $name)
   (case $ctx
     ((LNil False)
      ((LCons ($n $_) $rest) (if (== $n $name) True (fast:ctx-has $rest $name))))))

(= (fast:unused-name $name $scope)
   (if (fast:mem-str $name $scope)
     (fast:unused-name (format-args "{}_" ($name)) $scope)
     $name))

(= (fast:unused-opening $name $ctx $open-names)
   (if (or (fast:mem-str $name $open-names) (fast:ctx-has $ctx $name))
     (fast:unused-opening (format-args "{}_" ($name)) $ctx $open-names)
     $name))

(= (fast:binder-name $hint $scope)
   (case $hint
     (((some $name)
       (if (gslt:display-name $name)
         (fast:unused-name $name $scope)
         (fast:binder-name none $scope)))
      (none
       (fast:unused-name (format-args "x{}" ((gslt:length $scope))) $scope)))))

(= (fast:opening-name $hint $ctx $open-names)
   (if (gslt:display-name $hint)
     (fast:unused-opening $hint $ctx $open-names)
     (fast:unused-opening (format-args "x{}" ((+ (gslt:length $ctx) (gslt:length $open-names)))) $ctx $open-names)))

; Precompiled judgment port descriptors: compute arity and port order once.
(= (fast:is-identity-order $i $xs)
   (case $xs
     ((LNil True)
      ((LCons $k $rest) (if (== $k $i) (fast:is-identity-order (+ $i 1) $rest) False)))))

(= (fast:compile-port (JudgmentPorts $name $tel $in $out $obs))
   (let* (($arity (+ (gslt:length $in) (gslt:length $out)))
          ($plain-obs (gslt:plain-observation $obs))
          ($fast-types
            (case $tel
              (((PortTelescope LNil $ts)
                (if (fast:is-identity-order 0 (gslt:append $in $out)) (some $ts) none))
               ($_ none)))))
     (FastPort $name $arity $plain-obs $fast-types)))

(= (fast:compile-ports-list $ports)
   (case $ports
     ((LNil LNil)
      ((LCons $p $rest) (LCons (fast:compile-port $p) (fast:compile-ports-list $rest))))))

(= (fast:compile-ports-pairs $ports)
   (case $ports
     ((LNil LNil)
      ((LCons (JudgmentPorts $name $tel $in $out $obs) $rest)
       (LCons ($name (fast:compile-port (JudgmentPorts $name $tel $in $out $obs)))
              (fast:compile-ports-pairs $rest))))))

(= (fast:port-list-find $head $ps)
   (case $ps
     ((LNil none)
      ((LCons (FastPort $n $a $po $ft) $rest)
       (if (== $head $n) (some (FastPort $n $a $po $ft)) (fast:port-list-find $head $rest))))))

(= (fast:port-lookup $pmap $head)
   (case $pmap
     (((PortList $ps) (fast:port-list-find $head $ps))
      ((PortHash $map)
       (if (fast:is-str $head)
         (case (gslt:text-map-get $map $head) (((LCons $p $_) (some $p)) (LNil none)))
         none)))))

; Precompiled constructor descriptors: pre-extract parameter types once.
(= (fast:param-types-opt $params)
   (case $params
     ((LNil (some LNil))
      ((LCons $p $rest)
       (case (gslt:parameter-type $p)
         (((some $t)
           (case (fast:param-types-opt $rest)
             (((some $ts) (some (LCons $t $ts)))
              (none none))))
          (none none)))))))

(= (fast:compile-ctor-list $terms)
   (case $terms
     ((LNil LNil)
      ((LCons (grule $l $c $p $a $r) $rest)
       (LCons (FastCtor $l (tbase $c) (fast:param-types-opt $p)) (fast:compile-ctor-list $rest))))))

(= (fast:compile-ctor-pairs $terms)
   (case $terms
     ((LNil LNil)
      ((LCons (grule $l $c $p $a $r) $rest)
       (LCons ($l (FastCtor $l (tbase $c) (fast:param-types-opt $p))) (fast:compile-ctor-pairs $rest))))))

(= (fast:ctor-list-find $label $cs)
   (case $cs
     ((LNil LNil)
      ((LCons (FastCtor $l $ct $pt) $rest)
       (if (== $label $l)
         (LCons (FastCtor $l $ct $pt) (fast:ctor-list-find $label $rest))
         (fast:ctor-list-find $label $rest))))))

(= (fast:ctor-lookup $cmap $label)
   (case $cmap
     (((CtorList $cs) (fast:ctor-list-find $label $cs))
      ((CtorHash $map) (gslt:text-map-get $map $label)))))

(= (fast:lang-raw-types (language $_ $types $_2 $_3 $_4)) $types)

(= (fast:build-env $lang $ports)
   (let* (($terms (gslt:language-terms $lang))
          ($idx0 (gslt:language-term-index $lang))
          ($sorts (gslt:language-types $lang))
          ($plain (and (not (gslt:has-indexed $idx0))
                       (and (not (gslt:has-collection-operation $idx0))
                            (== (literal:scopes (fast:lang-raw-types $lang)) LNil))))
          ($cmap (if $plain
                   (if (> (gslt:length $terms) 24)
                     (CtorHash (gslt:str-map-build (fast:compile-ctor-pairs $terms)))
                     (CtorList (fast:compile-ctor-list $terms)))
                   (CtorList LNil)))
          ($pmap (if (> (gslt:length $ports) 32)
                   (PortHash (gslt:str-map-build (fast:compile-ports-pairs $ports)))
                   (PortList (fast:compile-ports-list $ports))))
          ($prep (if $plain none (some (gslt:prepare-language $lang)))))
     (FastEnv $lang $cmap $sorts $pmap $ports $plain $prep)))

(= (fast:env-prep (FastEnv $lang $_1 $_2 $_3 $_4 $_5 $prep))
   (case $prep (((some $p) $p) (none (gslt:prepare-language $lang)))))

; Fast type rendering and sort checking without intermediate form/token trees.
; Any non-string unreduced type-tree (e.g. tfamily in a non-scheme theory)
; returns Fallback so the enclosing inference delegates to baseline verbatim.
(= (fast:type-str-res $scope $t)
   (case $t
     (((tbase $s)
       (if (fast:is-expr $s)
         (let $tree (gslt:type-tree $scope $t)
           (case (gslt:bad-in $tree)
             (((some $bad) (Err $bad))
              (none (let $rendered (gslt:transform-text $tree)
                      (if (fast:is-str $rendered) (Ok $rendered) Fallback))))))
         (Ok (repr $s))))
      ((tarrow $a $b)
       (case (fast:type-str-res $scope $a)
         (((Ok $sa)
           (case (fast:type-str-res $scope $b)
             (((Ok $sb) (Ok (format-args "(Arrow {} {})" ($sa $sb))))
              ($err $err))))
          ($err $err))))
      ((tcoll $k $e)
       (case (fast:type-str-res $scope $e)
         (((Ok $se) (Ok (format-args "({} {})" ((gslt:collection-type-name $k) $se))))
          ($err $err))))
      ((tmulti $a)
       (case (fast:type-str-res $scope $a)
         (((Ok $sa) (Ok (format-args "(Multi {})" ($sa))))
          ($err $err))))
      ($other
       (let $tree (gslt:type-tree $scope $t)
         (case (gslt:bad-in $tree)
           (((some $bad) (Err $bad))
            (none (let $rendered (gslt:transform-text $tree)
                    (if (fast:is-str $rendered) (Ok $rendered) Fallback))))))))))

(= (fast:ctx-first-undeclared $sorts $ctx)
   (case $ctx
     ((LNil none)
      ((LCons ($_ $t) $rest)
       (case (fast:type-sorts-ok $sorts $t)
         (((some $bad) (some $bad))
          (none (fast:ctx-first-undeclared $sorts $rest))))))))

(= (fast:type-sorts-ok $sorts $t)
   (case $t
     (((tbase $s)
       (if (fast:is-expr $s)
         (fast:first-undeclared $sorts (gslt:base-sorts $t))
         (if (fast:mem-str $s $sorts) none (some $s))))
      ((tarrow $a $b)
       (case (fast:type-sorts-ok $sorts $a)
         ((none (fast:type-sorts-ok $sorts $b)) ($bad $bad))))
      ((tcoll $_ $e) (fast:type-sorts-ok $sorts $e))
      ((tmulti $a) (fast:type-sorts-ok $sorts $a))
      ($other (fast:first-undeclared $sorts (gslt:base-sorts $t))))))

(= (fast:first-undeclared $sorts $xs)
   (case $xs
     ((LNil none)
      ((LCons $s $rest)
       (if (gslt:member $s $sorts) (fast:first-undeclared $sorts $rest) (some $s))))))

(= (fast:has-dup $ctx $seen)
   (case $ctx
     ((LNil False)
      ((LCons ($n $_) $rest)
       (if (fast:mem-str $n $seen) True (fast:has-dup $rest (LCons $n $seen)))))))

(= (fast:ctx-sorts-and-render $sorts $ctx)
   (case $ctx
     ((LNil (Ok ()))
      ((LCons ($n $t) $rest)
       (case (fast:type-sorts-ok $sorts $t)
         (((some $bad-sort) (ErrSort $bad-sort))
          (none
           (case (fast:type-str-res LNil $t)
             (((Ok $ts)
               (case (fast:ctx-sorts-and-render $sorts $rest)
                 (((Ok $tail) (Ok (cons-atom (format-args "(${} {})" ($n $ts)) $tail)))
                  ($err $err))))
              ((Err $bad)
               (case (fast:ctx-first-undeclared $sorts $rest)
                 (((some $bad-sort) (ErrSort $bad-sort))
                  (none (Err $bad)))))
              (Fallback Fallback))))))))))

(= (fast:bound-has-type $bound $index $expected)
   (case (gslt:nth $bound $index)
     (((some $ty)
       (if (== $ty $expected)
         (case $ty
           (((tbase $s)
             (if (fast:is-expr $s)
               (gslt:same-type (gslt:lift-type 0 (+ $index 1) $ty) $expected)
               True))
            ($_ (gslt:same-type (gslt:lift-type 0 (+ $index 1) $ty) $expected))))
         (gslt:same-type (gslt:lift-type 0 (+ $index 1) $ty) $expected)))
      (none False))))

(= (fast:arrow-ports $ty $args)
   (case $args
     ((LNil (some (AppPorts LNil $ty)))
      ((LCons $_ $rest)
       (case $ty
         (((tarrow $d $c)
           (case (fast:arrow-ports $c $rest)
             (((some (AppPorts $ps $res)) (some (AppPorts (LCons $d $ps) $res)))
              (none none))))
          ($_2 none)))))))

; Fused single-pass bidirectional checker & emitter for plain inference patterns.
; Returns (Ok $text) or Fallback (delegating to the exact baseline checker).
(= (fast:elab-emit $cmap $ctx $bound $scope $expected $p)
   (case $p
     (((fvar $name)
       (case (fast:ctx-lookup $ctx $name)
         (((some $actual)
           (if (if (== $actual $expected) True (gslt:same-type $actual $expected))
             (Ok (format-args "${}" ($name)))
             Fallback))
          (none
           (if (fast:is-str $name)
             (case (fast:ctor-lookup $cmap $name)
               (((LCons (FastCtor $_l $ct (some LNil)) LNil)
                 (if (== $expected $ct)
                   (Ok (format-args "({})" ((repr $name))))
                   Fallback))
                ($_ Fallback)))
             Fallback)))))
      ((bvar $i)
       (if (fast:bound-has-type $bound $i $expected)
         (case (gslt:nth $scope $i)
           (((some $tok) (Ok $tok))
            (none Fallback)))
         Fallback))
      ((apply $label $args)
       (if (or (== $label invoke) (== $label open-body))
         (case $args
           (((LCons $fn (LCons $a1 $more))
             (let $ops (LCons $a1 $more)
               (case $fn
                 (((fvar $x)
                   (case (fast:ctx-lookup $ctx $x)
                     (((some $fty)
                       (case (fast:arrow-ports $fty $ops)
                         (((some (AppPorts $ptys $res))
                           (if (if (== $res $expected) True (gslt:same-type $res $expected))
                             (case (fast:elab-args $cmap $ctx $bound $scope $ptys $ops)
                               (((Ok $strs) (Ok (format-args "(@apply ${} {})" ($x (str:join " " $strs)))))
                                ($fb $fb)))
                             Fallback))
                          (none Fallback))))
                      (none Fallback))))
                  ((bvar $i)
                   (case (gslt:bound-type $bound $i)
                     (((some $fty)
                       (case (fast:arrow-ports $fty $ops)
                         (((some (AppPorts $ptys $res))
                           (if (if (== $res $expected) True (gslt:same-type $res $expected))
                             (case (gslt:nth $scope $i)
                               (((some $ftok)
                                 (case (fast:elab-args $cmap $ctx $bound $scope $ptys $ops)
                                   (((Ok $strs) (Ok (format-args "(@apply {} {})" ($ftok (str:join " " $strs)))))
                                    ($fb $fb))))
                                (none Fallback)))
                             Fallback))
                          (none Fallback))))
                      (none Fallback))))
                  ($_ Fallback)))))
            ($_ Fallback)))
         (if (fast:is-str $label)
           (case (fast:ctor-lookup $cmap $label)
             (((LCons (FastCtor $_l $ct (some $ptys)) LNil)
               (if (== $expected $ct)
                 (case $args
                   ((LNil (if (== $ptys LNil) (Ok (format-args "({})" ((repr $label)))) Fallback))
                    ($_ (case (fast:elab-args $cmap $ctx $bound $scope $ptys $args)
                          (((Ok $strs) (Ok (format-args "({} {})" ((repr $label) (str:join " " $strs)))))
                           ($fb $fb))))))
                 Fallback))
              ($_ Fallback)))
           Fallback)))
      ((lambda $hint $body)
       (case $expected
         (((tarrow $d $c)
           (case $d
             (((tmulti $_) Fallback)
              ($_2
               (let* (($c2 (case $c (((tbase $s) (if (fast:is-expr $s) (gslt:lift-type 0 1 $c) $c))
                                     ($_3 (gslt:lift-type 0 1 $c)))))
                      ($bname (fast:binder-name $hint $scope)))
                 (case (fast:elab-emit $cmap $ctx (LCons $d $bound) (LCons $bname $scope) $c2 $body)
                   (((Ok $bstr) (Ok (format-args "({}. {})" ($bname $bstr))))
                    ($fb $fb))))))))
          ($_ Fallback))))
      ($other Fallback))))

(= (fast:elab-args $cmap $ctx $bound $scope $ptys $args)
   (case $ptys
     ((LNil (case $args ((LNil (Ok ())) ($_ Fallback))))
      ((LCons $t $ts)
       (case $args
         (((LCons $a $as)
           (case (fast:elab-emit $cmap $ctx $bound $scope $t $a)
             (((Ok $s)
               (case (fast:elab-args $cmap $ctx $bound $scope $ts $as)
                 (((Ok $rest) (Ok (cons-atom $s $rest)))
                  ($fb $fb))))
              ($fb $fb))))
          ($_ Fallback)))))))

(= (fast:fallback-value $env $ctx $open-scope $open-ports $type $raw)
   (let* (($prep (fast:env-prep $env))
          ($p0 (gslt:inference-pattern (gslt:language-terms $prep) $ctx $raw))
          ($resolved (if $open-ports (gslt:open-port-blocks $type $p0) $p0))
          ($form (gslt:read-inference-value unique $prep $ctx $open-scope $type $resolved)))
     (case (gslt:bad-in $form)
       (((some $bad) (Err $bad))
        (none (Ok (gslt:transform-text $form)))))))

(= (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope $open-ports $type $raw)
   (if $plain
     (case (fast:elab-emit $cmap $ctx $bound $scope $type $raw)
       (((Ok $s) (Ok $s))
        (Fallback (fast:fallback-value $env $ctx $open-scope $open-ports $type $raw))))
     (fast:fallback-value $env $ctx $open-scope $open-ports $type $raw)))

(= (fast:reserved-premise? $name)
   (case $name
     (("fresh" True) ("with" True) ("each" True) ("reset" True) ("empty" True)
      ("check" True) ("read" True) ("absent" True) ("prove" True) ("by" True) ("=" True)
      ($_ False))))

(= (fast:same-len $xs $ys)
   (case $xs
     ((LNil (case $ys ((LNil True) ($_ False))))
      ((LCons $_ $xt) (case $ys (((LCons $_2 $yt) (fast:same-len $xt $yt)) ($_3 False)))))))

(= (fast:emit-args-plain $env $cmap $plain $ctx $open-scope $bound $scope $types $args)
   (case $types
     ((LNil (Ok ()))
      ((LCons $t $ts)
       (let (LCons $a $as) $args
         (case (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope True $t $a)
           (((Ok $s)
             (case (fast:emit-args-plain $env $cmap $plain $ctx $open-scope $bound $scope $ts $as)
               (((Ok $rest) (Ok (cons-atom $s $rest)))
                ($err $err))))
            ($err $err))))))))

(= (fast:emit-call $env $ctx $open-scope $bound $scope $read $quote-res $call)
   (let (FastEnv $lang $cmap $_2 $pmap $ports $plain $_6) $env
     (case $call
       (((judgment $head $arguments)
         (case (fast:port-lookup $pmap $head)
           (((some (FastPort $name $arity $plain-obs $fast-types))
             (if (or $read $plain-obs)
               (case $fast-types
                 (((some $types)
                   (if (fast:same-len $types $arguments)
                     (case (fast:emit-args-plain $env $cmap $plain $ctx $open-scope $bound $scope $types $arguments)
                       (((Ok $fields)
                         (let $htok (if (and $quote-res (fast:reserved-premise? $head)) (repr $head) $head)
                           (if (== $fields ())
                             (Ok (format-args "({})" ($htok)))
                             (Ok (format-args "({} {})" ($htok (str:join " " $fields)))))))
                        ($err $err)))
                     (Err (gslt:bad "an inference call has the wrong number of arguments" $head))))
                  (none
                   (if (== $arity (gslt:length $arguments))
                     (let $form (gslt:write-judgment-call (fast:env-prep $env) $ports $ctx $open-scope $read $call)
                       (let $f2 (if $quote-res (gslt:premise-call $form) $form)
                         (case (gslt:bad-in $f2)
                           (((some $bad) (Err $bad))
                            (none (Ok (gslt:transform-text $f2)))))))
                     (Err (gslt:bad "an inference call has the wrong number of arguments" $head))))))
               (Err (gslt:bad "a computed judgment is defined by its declared computation" $head))))
            (none (Err (gslt:bad "an inference calls an undeclared judgment" $head))))))
        ($other
         (let $form (gslt:write-judgment-call (fast:env-prep $env) $ports $ctx $open-scope $read $call)
           (let $f2 (if $quote-res (gslt:premise-call $form) $form)
             (case (gslt:bad-in $f2)
               (((some $bad) (Err $bad))
                (none (Ok (gslt:transform-text $f2))))))))))))

(= (fast:emit-premise $env $ctx $open-scope $open-names $bound $scope $premise)
   (let (FastEnv $lang $cmap $sorts $_2 $_3 $plain $_4) $env
     (case $premise
       (((opening $hint $type $body)
         (case (fast:type-sorts-ok $sorts $type)
           (((some $_bad) (Err (gslt:bad "a fresh variable has an undeclared sort" ($hint $type))))
            (none
             (let* (($name (fast:opening-name $hint $ctx $open-names))
                    ($tok (format-args "${}" ($name)))
                    ($next-open (LCons (Opening $name $type) $open-scope)))
               (case (fast:type-str-res $scope $type)
                 (((Ok $tstr)
                   (let $binding (format-args "({} {})" ($tok $tstr))
                     (case (fast:emit-premises $env $ctx $next-open (LCons $name $open-names) (LCons $type $bound) (LCons $tok $scope) $body)
                       (((Ok $inside)
                         (if (== $inside ())
                           (Ok (format-args "(fresh {})" ($binding)))
                           (Ok (format-args "(fresh {} {})" ($binding (str:join " " $inside))))))
                        ($err $err)))))
                  ($err $err))))))))
        ((assuming $fact $body)
         (case (fast:emit-call $env $ctx $open-scope $bound $scope True False $fact)
           (((Ok $given)
             (case (fast:emit-premises $env $ctx $open-scope $open-names $bound $scope $body)
               (((Ok $inside)
                 (if (== $inside ())
                   (Ok (format-args "(with {})" ($given)))
                   (Ok (format-args "(with {} {})" ($given (str:join " " $inside))))))
                ($err $err))))
            ($err $err))))
        ((proving $op $a $b $lhs $rhs)
         (case (fast:type-sorts-ok $sorts $a)
           (((some $_bad) (Err (gslt:bad "a claim has an undeclared sort" ($a $b))))
            (none
             (case (fast:type-sorts-ok $sorts $b)
               (((some $_bad2) (Err (gslt:bad "a claim has an undeclared sort" ($a $b))))
                (none
                 (if (== $op "/=")
                   (case (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope False $a $lhs)
                     (((Ok $lstr)
                       (case (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope False $b $rhs)
                         (((Ok $rstr) (Ok (format-args "(check (apart {} {}))" ($lstr $rstr))))
                          ($err $err))))
                      ($err $err)))
                   (case (fast:type-str-res $scope $a)
                     (((Ok $in)
                       (case (fast:type-str-res $scope $b)
                         (((Ok $out)
                           (case (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope False $a $lhs)
                             (((Ok $lstr)
                               (case (fast:emit-arg $env $cmap $plain $ctx $open-scope $bound $scope False $b $rhs)
                                 (((Ok $rstr)
                                   (let $ss (if (== $a $b) $in (format-args "(sorts {} {})" ($in $out)))
                                     (Ok (format-args "(prove {} {} {} {})" ($ss $lstr $op $rstr)))))
                                  ($err $err))))
                              ($err $err))))
                          ($err $err))))
                      ($err $err)))))))))))
        ($call (fast:emit-call $env $ctx $open-scope $bound $scope True True $call))))))

(= (fast:fallback-inference $env $quote-name $decl)
   (let* (((FastEnv $lang $_1 $_2 $_3 $ports $_4 $_5) $env)
          ($raw (gslt:write-inference $lang $ports $decl))
          ($form (if $quote-name
                   (case $raw
                     (((form (LCons (token "infer") (LCons (token $label) $tail)))
                       (form (LCons (token "infer") (LCons (token (repr $label)) $tail))))
                      ($other $other)))
                   $raw)))
     (case (gslt:bad-in $form)
       (((some $bad) (Err $bad))
        (none (Ok (gslt:transform-text $form)))))))

(= (fast:emit-premises $env $ctx $open-scope $open-names $bound $scope $ps)
   (case $ps
     ((LNil (Ok ()))
      ((LCons $p $rest)
       (case (fast:emit-premise $env $ctx $open-scope $open-names $bound $scope $p)
         (((Ok $s)
           (case (fast:emit-premises $env $ctx $open-scope $open-names $bound $scope $rest)
             (((Ok $tail) (Ok (cons-atom $s $tail)))
              ($err $err))))
          ($err $err)))))))

(= (fast:emit-inference $env $quote-name $decl)
   (case $decl
     (((dinference $name $context $premises $conclusion)
       (let (FastEnv $_1 $_2 $sorts $_3 $_4 $_5 $_6) $env
         (if (fast:has-dup $context LNil)
           (Err (gslt:bad "an inference declares a name twice" $name))
           (case (fast:ctx-sorts-and-render $sorts $context)
             (((ErrSort $sort) (Err (gslt:bad "an inference has a name of an undeclared sort" ($name $sort))))
              ((Err $bad) (Err $bad))
              (Fallback (fast:fallback-inference $env $quote-name $decl))
              ((Ok $param-strs)
               (case (fast:emit-premises $env $context LNil LNil LNil LNil $premises)
                 (((Ok $prem-strs)
                   (case (fast:emit-call $env $context LNil LNil LNil False False $conclusion)
                     (((Ok $head-str)
                       (let* (($label (if $quote-name (repr $name) $name))
                              ($pblock (if (== $param-strs ()) "" (format-args " ({})" ((str:join " " $param-strs)))))
                              ($calls (if (== $prem-strs ()) "" (format-args " {}" ((str:join " " $prem-strs))))))
                         (Ok (format-args "(infer {}{}{} --- {})" ($label $pblock $calls $head-str)))))
                      (Fallback (fast:fallback-inference $env $quote-name $decl))
                      ($err $err))))
                  (Fallback (fast:fallback-inference $env $quote-name $decl))
                  ($err $err)))))))))
      ($other
       (case (gslt:bad-in $other)
         (((some $bad) (Err $bad))
          (none (Err (gslt:bad "malformed inference declaration" $other)))))))))

(= (fast:emit-inferences $env $quote-name $rules)
   (case $rules
     ((LNil (Ok ()))
      ((LCons (item $_o $_l $body) $rest)
       (case (fast:emit-inference $env $quote-name $body)
         (((Ok $line)
           (case (fast:emit-inferences $env $quote-name $rest)
             (((Ok $tail) (Ok (cons-atom $line $tail)))
              ($err $err))))
          ($err $err))))
      ((LCons $other $rest)
       (case (gslt:bad-in $other)
         (((some $bad) (Err $bad))
          (none (Err (gslt:bad "malformed inference item" $other)))))))))

(= (fast:render-forms $xs)
   (case $xs
     ((LNil ())
      ((LCons $f $rest)
       (let $tail (fast:render-forms $rest)
         (cons-atom (gslt:transform-text $f) $tail))))))

(= (fast:join-lines $lines)
   (if (== $lines ()) "" (str:concat (str:join "\n" $lines) "\n")))

(= (gslt:transform-language-at (language $name $types $terms $equations $rules) $formations $support)
   (let* (($lang (gslt:supported (language $name $types $terms $equations $rules) $support))
          ($need-index (or (not (== $equations LNil))
                           (or (not (== $rules LNil))
                               (gslt:has-collection-operation (gslt:language-term-index $lang)))))
          ($opened (if $need-index (gslt:open-prepared-language $lang) $lang))
          ($idx (gslt:language-term-index $opened)))
     (case (gslt:transform-algebras $idx $terms (gslt:transform-result-sorts $formations $terms ""))
       (((Algebras $body)
         (case (gslt:transform-equations $opened $formations $equations $body)
           (((Equations $declared) (gslt:transform-rules $opened $rules $declared 0 0))
            ($refused $refused))))
        ($refused $refused)))))

(= (gslt:transform-calculus $lang $ports $items $rules $family-names $projected $support)
   (case (gslt:judgment-clauses $lang $ports $items $rules)
     (((JudgmentClauses $reading $formations $ordinary $marked)
       (let* (($signature (gslt:object-signature $items))
              ($modes (gslt:write-judgment-modes $lang $projected $ports))
              ($families (gslt:write-judgment-families $family-names)))
         (case (gslt:bad-in ($signature $modes $families))
           (((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
            (none
             (if (and (== $ordinary LNil) (== $marked LNil))
               (case (gslt:transform-language-at $reading $formations $support)
                 (((Compiled $rewrites $frames $text)
                   (let* (($m-lines (fast:render-forms $modes))
                          ($f-lines (fast:render-forms $families))
                          ($all (union-atom $m-lines $f-lines)))
                     (Compiled $rewrites $frames
                               (gslt:format "{}{}\n{}" $text (repr $signature) (fast:join-lines $all)))))
                  ($refused $refused)))
               (let $env (fast:build-env $reading $ports)
                 (case (fast:emit-inferences $env False $ordinary)
                   (((Err (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
                    ((Ok $rule-lines)
                     (case (fast:emit-inferences $env True $marked)
                       (((Err (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
                        ((Ok $law-lines)
                         (case (gslt:transform-language-at $reading $formations $support)
                           (((Compiled $rewrites $frames $text)
                             (let* (($m-lines (fast:render-forms $modes))
                                    ($f-lines (fast:render-forms $families))
                                    ($all (union-atom (union-atom $m-lines $f-lines)
                                                      (union-atom $rule-lines $law-lines))))
                               (Compiled (+ $rewrites (+ (gslt:length $ordinary) (gslt:length $marked)))
                                         $frames
                                         (gslt:format "{}{}\n{}" $text (repr $signature) (fast:join-lines $all)))))
                            ($refused $refused))))))))))))))))
      ($refused $refused))))
