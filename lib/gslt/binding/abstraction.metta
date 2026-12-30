; ---- eta-long abstraction slots (CoreReduction.etaLong): an argument at a parameter opens the
; parameter's telescope, a metavariable there under as many binders, and an application of a
; metavariable that stands for an abstraction applies it under its binders ----
(= (gslt:slot-depth $param)
   (case $param
     (((pabs $o $n (tbase $b)) 1)
      ((pabs $o $n $t) (gslt:telescope-depth $t))
      ($other 0))))
; An implicit body of a dependent operation receives its binders from
; the declared field. Keep the method as a whole function in the
; enclosing rule so explicit calls can supply their own arguments.
(= (gslt:field-depth $param $argument)
   (case ($param $argument)
     ((((pabs $o $n (tpi $label $domain $body)) (fvar $x)) 0)
      ($other (gslt:slot-depth $param)))))
(= (gslt:pred $n) (if (> $n 0) (- $n 1) 0))
(= (gslt:wrap-binders $n $p) (if (> $n 0) (lambda none (gslt:wrap-binders (- $n 1) $p)) $p))
(= (gslt:nest-binders LNil $body) $body)
(= (gslt:nest-binders (LCons $n $ns) $body) (lambda (some $n) (gslt:nest-binders $ns $body)))
(= (gslt:expand-binders $k $names $body)
   (if (== $names LNil) (gslt:wrap-binders $k $body) (gslt:nest-binders $names $body)))
(= (gslt:params-of $label $terms)
   (let $head (case $label (((instantiated $name $sorts) $name) ($other $label)))
     (case (gslt:rule-of $head $terms) (((some (grule $l $c $p $a $r)) $p) (none LNil)))))
(= (gslt:multi-opens $k $ns $depth)
   (and (and (> $k 0) (<= $k $depth)) (or (== $ns LNil) (== (gslt:length $ns) $k))))
(= (gslt:port-types (PortTelescope LNil $types)) $types)
(= (gslt:port-types (PortTelescope (LCons $name $names) $types)) (gslt:indexed-types $types))
(= (gslt:port-instance (PortTelescope LNil $types) $arguments) $types)
(= (gslt:port-instance (PortTelescope (LCons $name $names) $types) $arguments)
   (gslt:indexed-types (gslt:instantiate-sorts (LCons $name $names) $arguments $types)))

; A declared judgment, like a constructor, can expect an ordinary
; telescope at a field. In that position ^[a,b] abbreviates ^a.^b.
; The depth stops at a variadic arrow. Leave a real block intact.
; Open the written fields before substituting them into later sorts.
(= (gslt:open-port-blocks $type $term)
   (case $term
     (((lambda $name $body)
       (case (gslt:open-abstraction-sort LNil single $type)
         (((Opened $_ $result) (lambda $name (gslt:open-port-blocks $result $body)))
          (none $term))))
      ((mlambda $k $names $body)
       (case (gslt:open-abstraction-sort LNil (multi $k) $type)
         (((Opened $_2 $result) (mlambda $k $names (gslt:open-port-blocks $result $body)))
          (none (if (gslt:multi-opens $k $names (gslt:telescope-depth $type))
                    (gslt:open-port-blocks $type (gslt:expand-binders $k $names $body))
                    $term)))))
      ($_3 $term))))
(= (gslt:port-patterns $tel $args) (gslt:open-port-list (gslt:port-types $tel) $args))
(= (gslt:open-port-list LNil $args) $args)
(= (gslt:open-port-list (LCons $_ $_2) LNil) LNil)
(= (gslt:open-port-list (LCons $type $types) (LCons $arg $args))
   (LCons (gslt:open-port-blocks $type $arg) (gslt:open-port-list $types $args)))

; A formal may be captured at several sites. The binders available
; everywhere are determined by the shallowest of those sites.
(= (gslt:slot-depths $terms $here $field $p)
   (case $p
     (((fvar $n) (LCons (slot $n $here $field) LNil))
      ; An explicit application already lists its arguments. Record
      ; that fact here, so a later test using a bare function cannot
      ; supply extra binders to this occurrence.
      ((apply invoke (LCons (fvar $n) $args))
       (LCons (slot $n 0 0) (gslt:slot-args $terms $here LNil $args)))
      ((apply open-body (LCons (fvar $n) $args)) (gslt:slot-args $terms $here LNil $args))
      ((apply $l $args) (gslt:slot-args $terms $here (gslt:params-of $l $terms) $args))
      ((lambda $o $b) (gslt:slot-depths $terms (+ $here 1) (gslt:pred $field) $b))
      ((mlambda $k $ns $b)
       (gslt:slot-depths $terms (+ $here $k) (if (gslt:multi-opens $k $ns $field) (- $field $k) 0) $b))
      ((subst $b $v) (gslt:append (gslt:slot-depths $terms (+ $here 1) 0 $b) (gslt:slot-depths $terms $here 0 $v)))
      ((coll $k $elems $rest) (gslt:slot-args $terms $here LNil $elems))
      ($other LNil))))
(= (gslt:slot-args $terms $here $params LNil) LNil)
(= (gslt:slot-args $terms $here LNil (LCons $a $as))
   (gslt:append (gslt:slot-depths $terms $here 0 $a) (gslt:slot-args $terms $here LNil $as)))
(= (gslt:slot-args $terms $here (LCons $p $ps) (LCons $a $as))
   (gslt:append (gslt:slot-depths $terms $here (gslt:field-depth $p $a) $a) (gslt:slot-args $terms $here $ps $as)))
(= (gslt:under-slots (slots $sites $here $types) $n) (slots $sites (+ $here $n) $types))
(= (gslt:eta $terms $x $depth $p)
   (case $p
     ; a name that is declared as a function is the whole abstraction
     (((fvar $n) (gslt:wrap-binders (- $depth (gslt:declared-depth $x $n)) $p))
      ((apply invoke $args) (apply invoke (gslt:eta-scope $terms $x invoke $args)))
      ((apply open-body $args) (apply open-body (gslt:eta-scope $terms $x open-body $args)))
      ((apply $l $args) (apply $l (gslt:eta-args $terms $x (gslt:params-of $l $terms) $args)))
      ((lambda $o $b) (lambda $o (gslt:eta $terms (gslt:under-slots $x 1) (gslt:pred $depth) $b)))
      ((mlambda $k $ns $b)
       (if (gslt:multi-opens $k $ns $depth)
           (let $body (gslt:eta $terms (gslt:under-slots $x $k) (- $depth $k) $b)
             (gslt:expand-binders $k $ns $body))
           (mlambda $k $ns (gslt:eta $terms (gslt:under-slots $x $k) 0 $b))))
      ((subst $b $v) (subst (gslt:eta $terms (gslt:under-slots $x 1) 0 $b) (gslt:eta $terms $x 0 $v)))
      ((coll $k $elems $rest) (coll $k (gslt:eta-list $terms $x $elems) $rest))
      ($other $other))))
(= (gslt:declared-depth (slots $sites $here $types) $name)
   (case (gslt:lookup-type $types $name) (((some $type) (gslt:telescope-depth $type)) (none 0))))
(= (gslt:eta-args $terms $x $params LNil) LNil)
(= (gslt:eta-args $terms $x LNil (LCons $a $as)) (LCons (gslt:eta $terms $x 0 $a) (gslt:eta-args $terms $x LNil $as)))
(= (gslt:eta-args $terms $x (LCons $p $ps) (LCons $a $as))
   (LCons (case $p
            (((psimple $n (tcoll $kind $e))
              (case $a (((coll $k2 $elems $tail) (coll $kind (gslt:eta-list $terms $x $elems) $tail))
                        ($o (gslt:eta $terms $x 0 $a)))))
             ($o (gslt:eta $terms $x (gslt:field-depth $p $a) $a))))
     (gslt:eta-args $terms $x $ps $as)))
; An operation with an inferred function argument obtains that argument's
; telescope from its field. An explicitly declared formal has its own type.
; Substitution opens only the binders missing at the use.
(= (gslt:opening-width LNil $name $role $here) none)
; A step or path on a captured body answers below the body's
; binders. Its answer can in turn be another premise's source.
; Resolve the places only when a substitution needs this information.
(= (gslt:opening-width (from-calls $terms $left $ps $types $sites) $name $role $here)
   (let $ordinary (gslt:opening-width $sites $name $role $here)
     (if (or (not (== $role open-body)) (not (== $ordinary (some 0)))) $ordinary
         (let* (($parts (place:parts $ps $ps))
                ($lhs (gslt:eta $terms (slots $sites 0 $types) 0 $left))
                ($known (place:pattern answer (place:side left) LNil $lhs))
                ($seen (place:settled LNil (gslt:dedup (place:subjects $parts)) $parts
                         (gslt:append $known (place:derived LNil LNil $parts)))))
           (case (place:decisive LNil $name $seen)
             (((some $slots) (some (- (gslt:length $slots) $here))) (none $ordinary)))))))
(= (gslt:opening-width (LCons (slot $n $depth $field) $rest) $name $role $here)
   (let $other (gslt:opening-width $rest $name $role $here)
     (if (== $n $name)
         (let $width (if (== $role open-body) (- (+ $depth $field) $here) $field)
           (some (case $other ((none $width) ((some $d) (if (< $width $d) $width $d))))))
         $other)))
(= (gslt:application-depth (slots $sites $here $types) $role $name)
   (if (and (== $role invoke) (not (gslt:is-none (gslt:lookup-type $types $name)))) 0
       (gslt:get-or (gslt:opening-width $sites $name $role $here) 0)))
(= (gslt:eta-scope $terms $x $role LNil) LNil)
(= (gslt:eta-scope $terms $x $role (LCons $a $as))
   (LCons (case $a (((fvar $n) (gslt:wrap-binders (gslt:application-depth $x $role $n) $a))
                    ($o (gslt:eta $terms $x 0 $a))))
     (gslt:eta-list $terms $x $as)))
(= (gslt:eta-list $terms $x LNil) LNil)
(= (gslt:eta-list $terms $x (LCons $p $ps)) (LCons (gslt:eta $terms $x 0 $p) (gslt:eta-list $terms $x $ps)))
(= (gslt:eta-premise $terms $x $pr)
   (case $pr
     (((fresh $n $t) (fresh $n (gslt:eta $terms $x 0 $t)))
      ((step $s $t) (step (gslt:eta $terms $x 0 $s) (gslt:eta $terms $x 0 $t)))
      ((path $s $t) (path (gslt:eta $terms $x 0 $s) (gslt:eta $terms $x 0 $t)))
      ((scoped $bs $ty $s $t)
       (let $in (gslt:under-slots $x (gslt:length $bs))
         (scoped $bs $ty (gslt:eta $terms $in 0 $s) (gslt:eta $terms $in 0 $t))))
      ((scoped-path $bs $from $to $s $t)
       (let $in (gslt:under-slots $x (gslt:length $bs))
         (scoped-path $bs $from $to (gslt:eta $terms $in 0 $s) (gslt:eta $terms $in 0 $t))))
      ((query $r $args) (query $r (gslt:eta-list $terms $x $args)))
      ((allof $c $n $body) (allof $c $n (gslt:eta-premise $terms $x $body)))
      ($other $other))))
(= (gslt:eta-premises $terms $x LNil) LNil)
(= (gslt:eta-premises $terms $x (LCons $p $ps)) (LCons (gslt:eta-premise $terms $x $p) (gslt:eta-premises $terms $x $ps)))
; The left side of a rewrite, or either side of an equation, says how
; many binders a name has. For a name that does not stand there the calls
; say it, then the result, and last the freshness tests.
(= (gslt:eta-decl $terms $decl)
   (case $decl
     (((equation $n $c $ps $l $r $b)
       (let $x (slots (gslt:further-slots (gslt:append (gslt:slot-depths $terms 0 0 $l) (gslt:slot-depths $terms 0 0 $r))
                        (gslt:further-slots (gslt:premise-slots $terms call $ps) (gslt:premise-slots $terms test $ps))) 0 $c)
         (equation $n $c (gslt:eta-premises $terms $x $ps) (gslt:eta $terms $x 0 $l) (gslt:eta $terms $x 0 $r) $b)))
      ((rewrite $n $c $ps $l $r $b)
       (let* (($sites (gslt:further-slots (gslt:slot-depths $terms 0 0 $l)
                         (gslt:further-slots (gslt:premise-slots $terms call $ps)
                           (gslt:further-slots (gslt:slot-depths $terms 0 0 $r) (gslt:premise-slots $terms test $ps)))))
              ($x (slots (if (== $ps LNil) $sites (from-calls $terms $l $ps $c $sites)) 0 $c)))
         (rewrite $n $c (gslt:eta-premises $terms $x $ps) (gslt:eta $terms $x 0 $l) (gslt:eta $terms $x 0 $r) $b)))
      ($other $other))))
(= (gslt:further-slots $slots $more)
   (gslt:append $slots (gslt:slots-without (gslt:slot-names $slots) $more)))
(= (gslt:slot-names LNil) LNil)
(= (gslt:slot-names (LCons (slot $name $_ $_2) $slots)) (LCons $name (gslt:slot-names $slots)))
(= (gslt:slots-without $names LNil) LNil)
(= (gslt:slots-without $names (LCons (slot $name $depth $field) $slots))
   (let $rest (gslt:slots-without $names $slots)
     (if (gslt:member $name $names) $rest (LCons (slot $name $depth $field) $rest))))
(= (gslt:premise-slots $terms $role LNil) LNil)
(= (gslt:premise-slots $terms $role (LCons $premise $premises))
   (gslt:append
     (case $premise
       (((fresh $_ $t) (if (== $role test) (gslt:slot-depths $terms 0 0 $t) LNil))
        ((allof $_ $member $body) (gslt:slots-without (LCons $member LNil) (gslt:premise-slots $terms $role (LCons $body LNil))))
        ($_ (if (== $role test) LNil (gslt:call-slots $terms $premise)))))
     (gslt:premise-slots $terms $role $premises)))
(= (gslt:call-slots $terms $premise)
   (case $premise
     (((step $s $t) (gslt:slot-args $terms 0 LNil (LCons $s (LCons $t LNil))))
      ((path $s $t) (gslt:slot-args $terms 0 LNil (LCons $s (LCons $t LNil))))
      ((scoped $bs $_ $s $t) (gslt:slot-args $terms (gslt:length $bs) LNil (LCons $s (LCons $t LNil))))
      ((scoped-path $bs $_ $_2 $s $t) (gslt:slot-args $terms (gslt:length $bs) LNil (LCons $s (LCons $t LNil))))
      ((query $_ $args) (gslt:slot-args $terms 0 LNil $args))
      ($_3 LNil))))
; a declaration's patterns, each by a pattern function F: (gslt:map-decl F TERMS DECLARATION)
(= (gslt:apply-step $step $terms $p)
   (case $step
     ((substitutions (gslt:explicit-subst $p))
      (values (place:mark-values $p))
      (rekind (gslt:rekind notation $terms none $p))
      ((rekind $_) (gslt:rekind notation $terms none $p))
      (select (gslt:rekind select $terms none $p)))))
(= (gslt:step-list $step $terms LNil) LNil)
(= (gslt:step-list $step $terms (LCons $p $ps)) (LCons (gslt:apply-step $step $terms $p) (gslt:step-list $step $terms $ps)))
(= (gslt:step-premise $step $terms $pr)
   (case $pr
     (((fresh $x (place:kept $t)) (fresh $x $t))
      ((fresh $x $t) (fresh $x (gslt:apply-step $step $terms $t)))
      ((step $s $t) (step (gslt:apply-step $step $terms $s) (gslt:apply-step $step $terms $t)))
      ((path $s $t) (path (gslt:apply-step $step $terms $s) (gslt:apply-step $step $terms $t)))
      ((scoped $bs $ty $s $t) (scoped $bs $ty (gslt:apply-step $step $terms $s) (gslt:apply-step $step $terms $t)))
      ((scoped-path $bs $from $to $s $t)
       (scoped-path $bs $from $to (gslt:apply-step $step $terms $s) (gslt:apply-step $step $terms $t)))
      ((query $r $args)
       (let $telescope (case $step (((rekind $calls) (gslt:lookup-type $calls $r)) ($_ none)))
         (query $r (gslt:step-list $step $terms
            (case $telescope (((some $tel) (gslt:port-patterns $tel $args)) (none $args)))))))
      ((allof $c $x $body) (allof $c $x (gslt:step-premise $step $terms $body)))
      ($other $other))))
(= (gslt:step-premises $step $terms LNil) LNil)
(= (gslt:step-premises $step $terms (LCons $p $ps)) (LCons (gslt:step-premise $step $terms $p) (gslt:step-premises $step $terms $ps)))
(= (gslt:step-decl $step $terms $decl)
   (case $decl
     (((equation $n $c $ps $l $r $b)
       (equation $n $c (gslt:step-premises $step $terms $ps) (gslt:apply-step $step $terms $l) (gslt:apply-step $step $terms $r) $b))
      ((rewrite $n $c $ps $l $r $b)
       (rewrite $n $c (gslt:step-premises $step $terms $ps) (gslt:apply-step $step $terms $l) (gslt:apply-step $step $terms $r) $b))
      ($other $other))))
; Retain named collection carriers while elaborating binders and
; substitutions. A rule without an application stays as it is.
(= (gslt:open-decl $terms $decl)
   (let* (($long (gslt:eta-decl $terms $decl)) ($open (gslt:step-decl substitutions $terms $long)))
     (if (== $open $long) $open
         (let $marked (gslt:step-decl values $terms $long)
           (if (== $marked $long) $open
               (gslt:step-decl substitutions $terms (place:with-values $marked $open)))))))
; Only constructor signatures introduce implicit sorts. A context
; ranges over that vocabulary, including sorts supplied by other arms.
(= (gslt:context-sorts $types LNil) ok)
(= (gslt:context-sorts $types (LCons ($x $t) $rest))
   (case (gslt:undeclared (gslt:base-sorts $t) $types)
     ((LNil (gslt:context-sorts $types $rest))
      ((LCons $s $_) (unknown $x $s)))))
(= (gslt:represent-decls $types $terms $decls)
   (let $calls (gslt:declared-calls $types)
     (gslt:represent-decls-in (if (== $calls LNil) rekind (rekind $calls))
         (gslt:unwrap-types $types) $terms $decls)))
(= (gslt:represent-decls-in $step $types $terms LNil) LNil)
(= (gslt:represent-decls-in $step $types $terms (LCons ($kind $name $ctx $ps $l $r $b) $rest))
   (case (gslt:context-sorts $types $ctx)
     ((ok (LCons (gslt:step-decl $step $terms (gslt:open-decl $terms ($kind $name $ctx $ps $l $r $b)))
            (gslt:represent-decls-in $step $types $terms $rest)))
      ((unknown $x $s) (gslt:bad "undeclared context sort" ($name $x $s))))))

; Inserting a carrier adds edges to the paths of its members. Match
; corresponding occurrences in order, including their binder names.
(= (gslt:place-site $name $use $before $after)
   (case ($before $after)
     ((((LCons (site $x $side $from $scope) $more)
        (LCons (site $x $side $to $scope) $rest))
       (case $use
         (((occurrence $x $side $from $args) (occurrence $x $side $to $args))
          ($_ (gslt:place-site $name $use $more $rest)))))
      ($_2 (gslt:bad "a collection choice lost a declared occurrence" ($name $use))))))

(= (gslt:place-sites $name LNil $before $after) LNil)
(= (gslt:place-sites $name (LCons $use $uses) $before $after)
   (LCons (gslt:place-site $name $use $before $after) (gslt:place-sites $name $uses $before $after)))
(= (gslt:endpoint-sites $l $r)
   (gslt:append (gslt:sites left LNil LNil $l) (gslt:sites right LNil LNil $r)))
(= (gslt:place-selection $decl $formed)
   (case $formed
     ((($kind $name $types $ps $from $to (spec $deps $uses))
       (let ($kind $name $types $_premises $l $r $_binding) $decl
         ($kind $name $types $ps $from $to
           (spec $deps (gslt:place-sites $name $uses (gslt:endpoint-sites $l $r) (gslt:endpoint-sites $from $to))))))
      ($_ $formed))))

; Each rule occurrence can have several readings. Choices are local to
; the rule, including calls under binders. Never collapse across rows.
(= (gslt:declaration-forms $terms $decls)
   (gslt:declarations-by gslt:select-declaration $terms $decls))
(= (gslt:select-declaration $terms $decl) (gslt:step-decl select $terms $decl))
(= (gslt:declarations-by $read $env LNil) LNil)
(= (gslt:declarations-by $read $env (LCons $decl $more))
   (let $cases (gslt:dedup (gslt:tuple-list (collapse (gslt:place-selection $decl ($read $env $decl)))))
     (case $cases
       ((LNil (gslt:bad "no collection formation for the declaration" $decl))
        ($forms (gslt:append $forms (gslt:declarations-by $read $env $more)))))))
(= (gslt:has-collection-operation LNil) False)
(= (gslt:has-collection-operation (LCons $rule $more))
   (if (== (gslt:bare-carrier $rule) none) (gslt:has-collection-operation $more) True))
(= (gslt:has-collection-operation (TermIndex $map $has $bare $list))
   (not (== $bare LNil)))
(= (gslt:has-collection-operation (TermIndexRef $id $has $bare $nonstr $sigs))
   (not (== $bare LNil)))
(= (gslt:form-declarations (language $name $types $terms $laws $rules))
   (if (gslt:has-collection-operation $terms)
       (let $idx (gslt:open-term-index $terms)
         (gslt:finish-term-index $idx
           (collapse (language $name $types $terms (gslt:declaration-forms $idx $laws) (gslt:declaration-forms $idx $rules)))))
       (language $name $types $terms $laws $rules)))

; the kind and element sort a collection literal is read at, at an expected sort
(= (gslt:bare-element-type (grule $l $c $p $a $r) $kind $expected)
   (case $expected
     (((tbase $category)
       (case (gslt:bare-carrier (grule $l $c $p $a $r))
         (((some ($actual $element)) (if (and (== $c $category) (== $actual $kind)) (some $element) none))
          (none none))))
      ($other none))))
(= (gslt:operation-elements LNil) LNil)
(= (gslt:operation-elements (LCons (Operation $label $e) $rs))
   (LCons $e (gslt:operation-elements $rs)))
(= (gslt:collection-sort $terms $kind $expected)
   (case $expected
     (((tcoll $actual $element) (some ($actual $element)))
      ((tbase $category)
       (case (gslt:dedup (gslt:operation-elements (gslt:collection-operations $kind (some $expected) $terms)))
         (((LCons $element LNil) (some ($kind $element))) ($ambiguous none))))
      ($other none))))
