; ---- Layer: a purse beside every term of a sort, from which the rewrites take and to which they put back ----
; From a theory that rewrites the terms of a sort S the block
;
;   Layer Paid . Account ::= S "|" R:Coins { Comm: coin.R ~> R; }
;
; makes the theory that rewrites these terms beside a purse. Its head declares the constructor of the pair and names what
; is below in the purse. Then come rewrites of the purse, each with the name of a rewrite of the theory: they say what this
; one takes from the purse, what it asks of it, and what it leaves there. A rewrite that the layer does not name leaves the
; purse as it is. A condition that is a step gets what the one before has left:
;
;   Comm . CONTEXT |- L ~> M;         becomes  Comm . CONTEXT, R:Coins |- L | coin.R ~> M | R;
;   ParCong : if P ~> Q then L ~> M;  becomes  ParCong . R:Coins, R':Coins | P | R ~> Q | R' |- L | R ~> M | R';
;
; The equations stay as they are. What comes out is a theory like any other, and a second layer can stand over it. Beside
; a purse a term has the steps of the theory, and what has fired takes from the purse and puts back, one after the other.
; The mathematical admission test and its typed step correspondence are in LayeredAtSorts.lean.
;
;   block (layer:block PAIR NOTATION TOLLS), TOLLS the rewrites of the purse, (brewrites REWRITES), also as texts
;   layer (layer:pair LABEL SORT PURSE TOGETHER HELD): the constructor, the name S, the type of the purse, the name of
;         the sort of pairs, and the name of the rest
;   names (layer:names DECLARED OTHER PARAMETERS) of a rewrite: its context, its other names, its sort parameters
;   toll  (layer:toll TAKES LEAVES ASKS TOLD): what a rewrite does with the purse, and the declarations that come with it

(= (layer:declared $pair)
   (case $pair
     (((grule $label $together (LCons (psimple $term (tbase $sort)) (LCons (psimple $held $purse) LNil)) $algebra $form)
       (if (str:starts-with $held "argument:") (gslt:bad "the head of a layer names what is below in the purse, R:Coins" $label)
           (layer:pair $label $sort $purse $together $held)))
      ((grule $other $c $ps $a $r) (gslt:bad "the head of a layer declares a term of a sort and what stands beside it" $other)))))

; (Ok VALUE) or what is wrong, all of it at once
(= (layer:apply $inst $value $pair $notation $tolls)
   (case (layer:declared $pair)
     (((layer:pair $label $sort $purse $together $held)
       (let* (($layer (layer:pair $label $sort $purse $together $held))
              ($words (case $notation (((some $items) (LCons ($label $items) LNil)) (none LNil)))))
         (case (layer:without-sort $layer $value)
           (((some $missing) (gslt:bad "a layer speaks of a sort that the theory does not have" ($label $missing)))
            (none
              (case (gslt:apply-block $inst $value (bterms (LCons $pair LNil) LNil LNil $words LNil LNil))
                (((Ok $larger)
                  (case (layer:read $layer $larger $tolls) (((Ok $read) (layer:over $layer $larger $read)) ($unread $unread))))
                 ($issue $issue))))))))
      ($bad $bad))))
(= (layer:without-sort (layer:pair $label $sort $purse $together $held) (gvalue $items $exports $instances $binary $notation))
   (layer:first-missing (LCons $sort (gslt:base-sorts $purse)) (layer:known-sorts $items)))
; The declared sorts, and those that the constructors have without a declaration
(= (layer:known-sorts LNil) LNil)
(= (layer:known-sorts (LCons (item $origin $label $body) $items))
   (let $rest (layer:known-sorts $items)
     (case $body
       (((dsort $name $carrier) (LCons $name $rest))
        ((dterm (grule $constructor $category $params $algebra $form)) (LCons $category (gslt:append (gslt:collect-fields gslt:base-sorts (gslt:argument-types $params)) $rest)))
        ($other $rest)))))
(= (layer:first-missing LNil $sorts) none)
(= (layer:first-missing (LCons $name $names) $sorts) (if (gslt:member $name $sorts) (layer:first-missing $names $sorts) (some $name)))
; A theory that is asked for as an argument holds all its rewrites. One with a layer over it does not, so the theories
; below are not remembered (gslt:instance-of).
(= (layer:over $layer (gvalue $items $exports $instances $binary $notation) $tolls)
   (let* (((Notation $marked $sites $written $order) $notation)
          ($terms (gslt:index-terms (gslt:term-rules (gslt:items-of-kind term $items))))
          ($standing (layer:standing $terms (literal:carriers $marked $items) $sites))
          ($wrong (gslt:append (layer:wrong-items $layer $standing $items) (layer:wrong-tolls $layer $terms $items $tolls))))
     (case $wrong
       ((LNil
         (let $paid (layer:beside-each $layer $tolls (layer:framed $layer $standing $tolls $items))
           (Ok (gvalue $paid $exports LNil $binary $notation))))
        ($some (gslt:all-bad $some))))))

; ---- the rewrites of the purse ----
; They speak of the names of the rewrite that they go with, also of those that it does not declare. Their two sides are read
; at the sort of the purse: until the paid rewrites are made, they stand once more in the first condition, a step at this
; sort.
(= (layer:read $layer (gvalue $items $exports $instances $binary $notation) $tolls)
   (let $scope (layer:scope $layer $items)
     (case (case $tolls
             (((brewrites $rewrites) (let $scoped (layer:scoped-each $scope $rewrites) (Ok (brewrites $scoped))))
              ((note:btext $label $owner $n $texts)
               (written:read-block (gvalue $items $exports $instances $binary $notation) $label $owner $n $texts $scope))))
       (((Ok (brewrites $read)) (let $resolved (gslt:resolve-decls (gslt:value-nullaries $items) $read) (Ok $resolved)))
        ($bad $bad)))))
(= (layer:scoped-each $scope LNil) LNil)
(= (layer:scoped-each $scope (LCons $toll $tolls)) (LCons (layer:scoped $scope $toll) (layer:scoped-each $scope $tolls)))
(= (layer:scoped (layer:scope (layer:pair $label $sort $purse $together $held) $items) (rewrite $name $own $asks $takes $leaves $vars))
   (let (layer:names $declared $other $parameters) (layer:names-of (layer:called $name $items))
     (rewrite $name (gslt:append $own (gslt:append $declared (LCons ($held $purse) (layer:unknown $other))))
       (LCons (scoped LNil $purse $takes $leaves) (clause:unmarked $asks)) $takes $leaves (if (== $vars none) $parameters $vars))))
(= (layer:unknown LNil) LNil)
(= (layer:unknown (LCons $name $names)) (LCons ($name layer:unknown) (layer:unknown $names)))
; The rewrites with a name
(= (layer:called $name LNil) LNil)
(= (layer:called $name (LCons (item $origin $label $body) $items))
   (let $rest (layer:called $name $items)
     (case $body
       (((drewrite (rewrite $other $c $ps $l $r $b)) (if (== $other $name) (LCons (rewrite $other $c $ps $l $r $b) $rest) $rest))
        ($none $rest)))))
(= (layer:names-of $rewrites)
   (case $rewrites
     (((LCons (rewrite $name $context $premises $left $right $parameters) $more)
       (layer:names $context (layer:other-names $context $premises $left $right) $parameters))
      (LNil (layer:names LNil LNil none)))))
(= (layer:other-names $context $premises $left $right)
   (gslt:filter-out
     (gslt:dedup (gslt:append (gslt:names $left) (gslt:append (gslt:names $right) (gslt:names-of-premises $premises))))
     (gslt:context-names $context)))

(= (layer:wrong $why $what) (LCons (gslt:bad $why $what) LNil))
(= (layer:wrong-tolls $layer $terms $items LNil) LNil)
(= (layer:wrong-tolls $layer $terms $items (LCons $toll $tolls))
   (gslt:append (layer:wrong-toll $layer $terms $items $toll $tolls) (layer:wrong-tolls $layer $terms $items $tolls)))
(= (layer:wrong-toll $layer $terms $items (rewrite $name $context $premises $l $r $vars) $tolls)
   (case (layer:called $name $items)
     ((LNil (layer:wrong "a layer names a rewrite that the theory does not have" $name))
      ((LCons $rewrite LNil)
       (if (not (== (layer:named $name $tolls) LNil)) (layer:wrong "a layer names a rewrite twice" $name)
           (layer:wrong-texts $layer $terms $rewrite $context $premises $vars)))
      ($several (layer:wrong "a layer names a rewrite, and the theory has several with this name" $name)))))
(= (layer:named $name LNil) LNil)
(= (layer:named $name (LCons (rewrite $other $c $ps $l $r $b) $tolls))
   (if (== $other $name) (LCons (rewrite $other $c $ps $l $r $b) LNil) (layer:named $name $tolls)))
; What is taken from the purse and asked of it speaks of the left side of the rewrite below, because the conditions of this
; one come afterwards.
(= (layer:wrong-texts (layer:pair $label $sort $purse $together $held) $terms (rewrite $name $given $ps $left $right $parameters)
     $context $premises $vars)
   (let* (((LCons (scoped LNil $at $takes $leaves) $asks) $premises) ($other (layer:other-names $given $ps $left $right))
          ($known (gslt:names $left)))
     (if (not (== $vars $parameters)) (layer:wrong "a rewrite of a purse has sort parameters of its own" $name)
         (gslt:append (layer:wrong-names $name (LCons ($held $purse) $given) $other $context)
           (gslt:append (layer:wrong-side $terms $name $held $takes $known "a layer takes what the left side of the rewrite does not have")
             (gslt:append (layer:wrong-asks $name (LCons $held $known) $asks)
               (layer:wrong-side $terms $name $held $leaves (gslt:append (gslt:context-names $given) $other)
                 "a layer leaves what the rewrite does not have")))))))
; A name has for the purse the sort that it has in the rewrite.
(= (layer:wrong-names $name $given $other LNil) LNil)
(= (layer:wrong-names $name $given $other (LCons ($x $type) $context))
   (gslt:append
     (case (gslt:lookup-type $given $x)
       (((some $known) (if (== $known $type) LNil (layer:wrong "a layer gives a name another sort than the rewrite" ($name $x))))
        (none (if (gslt:member $x $other) LNil (layer:wrong "a layer declares a name that the rewrite does not have" ($name $x))))))
     (layer:wrong-names $name $given $other $context)))
; What stands around the rest of the purse consists of constructors and of names that the rewrite has.
(= (layer:wrong-side $terms $name $held $side $names $why)
   (case (layer:unfit $terms $side)
     (((some $part) (layer:wrong "a purse is built from constructors and variables" ($name (gslt:show $part))))
      (none
        (if (not (== (layer:times $held (gslt:names $side)) 1))
            (layer:wrong "the rest of the purse stands once on each side" ($name (gslt:show $side)))
            (layer:unheard $name $why (gslt:filter-out (gslt:names $side) (LCons $held $names))))))))
(= (layer:unheard $name $why $names) (case $names ((LNil LNil) ((LCons $x $more) (layer:wrong $why ($name $x))))))
; The first part that is neither of them, (some PART) or none
(= (layer:unfit $terms $term)
   (case $term
     (((fvar $x) none)
      ((apply $label $arguments)
       (if (== (gslt:rules-of-label (case $label (((instantiated $name $types) $name) ($plain $plain))) $terms) LNil) (some $term)
           (layer:unfit-among $terms $arguments)))
      ($other (some $term)))))
(= (layer:unfit-among $terms LNil) none)
(= (layer:unfit-among $terms (LCons $term $rest))
   (case (layer:unfit $terms $term) (((some $part) (some $part)) (none (layer:unfit-among $terms $rest)))))
(= (layer:times $name LNil) 0)
(= (layer:times $name (LCons $x $xs)) (let $more (layer:times $name $xs) (if (== $x $name) (+ $more 1) $more)))
(= (layer:wrong-asks $name $known LNil) LNil)
(= (layer:wrong-asks $name $known (LCons $ask $asks))
   (gslt:append
     (if (case $ask (((query $relation $arguments) True) ((fresh $x $term) True) ($other False)))
         (layer:unheard $name "a condition of a layer has a name that the left side of the rewrite does not have"
           (gslt:filter-out (gslt:names-of-premise $ask) $known))
         (layer:wrong "a condition of a layer asks a judgment or a freshness" $name))
     (layer:wrong-asks $name $known $asks)))

; ---- the theory below ----
; It steps at the sort S only, because nothing else can stand beside a purse, and nothing but its rewrites asks for a step
; at S, because it would find none any more. No other constructor makes a pair, and no equation is about pairs.
(= (layer:wrong-items $layer $standing LNil) LNil)
(= (layer:wrong-items $layer $standing (LCons (item $origin $label $body) $items))
   (gslt:append
     (case $body
       (((dterm $rule) (layer:wrong-constructor $layer $rule))
        ((dequation $equation) (layer:wrong-equation $layer $standing $origin $equation))
        ((drewrite $rewrite) (layer:wrong-rewrite $layer $standing $origin $rewrite))
        ((djudgment $name $ports $inputs $op)
         (if (layer:motion $op)
             (let ($vars $types) (case $ports (((scheme $vs $ts) ($vs $ts)) ((PortTelescope $ns $ts2) (LNil $ts2))))
               (if (layer:among $layer $vars $types) (layer:wrong "a judgment below a layer asks for steps" $name) LNil))
             LNil))
        ((dinference $name2 $context $premises $goal)
         (if (layer:asks $layer (case $context (((scheme $vs2 $fs) $vs2) ($plain LNil))) $premises)
             (layer:wrong "an inference below a layer asks for steps" $name2) LNil))
        ($other LNil)))
     (layer:wrong-items $layer $standing $items)))
(= (layer:wrong-constructor (layer:pair $label $sort $purse $together $held) (grule $other $category $ps $tag $form))
   (if (== $other $label) LNil
       (if (or (== $category $together) (case $tag (((scheme $vars $type) (gslt:member $category $vars)) ($plain False))))
           (layer:wrong "a constructor below a layer makes a term of the sort of its pairs" ($other $together)) LNil)))
(= (layer:wrong-equation (layer:pair $label $sort $purse $together $held) $standing $origin (equation $name $context $premises $left $right $parameters))
   (let* (($vars (written:parameters $parameters))
          ($sorts (gslt:append (layer:sorts $standing $origin $context $left) (layer:sorts $standing $origin $context $right))))
     (gslt:append
       (if (layer:steps-among $premises) (layer:wrong "an equation below a layer asks for steps" $name) LNil)
       (if (== $sorts LNil) (layer:wrong "nothing tells at which sort an equation below a layer holds" $name)
           (if (layer:at-one-of $together $vars $sorts) (layer:wrong "an equation below a layer is about pairs" ($name $together)) LNil)))))
(= (layer:at-one-of $sort $vars LNil) False)
(= (layer:at-one-of $sort $vars (LCons $type $types))
   (if (case $type (((tbase $name) (or (== $name $sort) (gslt:member $name $vars))) ($other False))) True (layer:at-one-of $sort $vars $types)))
(= (layer:among (layer:pair $label $sort $purse $together $held) $vars $types) (layer:at-one-of $sort $vars $types))
(= (layer:motion $op) (or (== $op "~>") (== $op "~>*")))
; Whether one of these premises asks for a step at the sort S
(= (layer:asks $layer $vars LNil) False)
(= (layer:asks $layer $vars (LCons $premise $premises))
   (if (case $premise
         (((proving $sign $a $b $l $r) (if (layer:motion $sign) (layer:among $layer $vars (LCons $a (LCons $b LNil))) False))
          ((step $s $t) True)
          ((path $s2 $t2) True)
          ((scoped $binders $at $s3 $t3) (layer:among $layer $vars (LCons $at LNil)))
          ((scoped-path $binders2 $from $to $s4 $t4) (layer:among $layer $vars (LCons $from (LCons $to LNil))))
          ((opening $x $type $body) (layer:asks $layer $vars $body))
          ((assuming $fact $body2) (layer:asks $layer $vars $body2))
          ((allof $collection $member $body3) (layer:asks $layer $vars (LCons $body3 LNil)))
          ($other False)))
       True (layer:asks $layer $vars $premises)))

; The sorts at which a side can stand by itself, LNil if nothing tells it. STANDING is (layer:standing TERMS CARRIERS SITES).
(= (layer:sorts (layer:standing $terms $carriers $sites) $origin $context $side)
   (case $side
     (((coll $kind $elements $rest)
       (case (gslt:lookup-type $sites $origin) (((some $modes) (gslt:dedup (layer:carried $kind $modes $carriers))) (none LNil))))
      ((apply invoke (LCons (fvar $f) $arguments))
       (case (gslt:lookup-type $context $f) (((some $function) (gslt:option-list (layer:result $function $arguments))) (none LNil))))
      ((apply (instantiated $label $types) $arguments2) (gslt:dedup (gslt:categories-at $label $arguments2 $terms)))
      ((apply $label2 $arguments3) (gslt:dedup (gslt:categories-at $label2 $arguments3 $terms)))
      ((fvar $x) (gslt:option-list (gslt:lookup-type $context $x)))
      ((subst $body $value) (layer:sorts (layer:standing $terms $carriers $sites) $origin $context $body))
      ($other LNil))))
(= (layer:result $type $arguments)
   (case ($arguments $type)
     (((LNil $result) (some $result))
      (((LCons $a $more) (tarrow $domain $codomain)) (layer:result $codomain $more))
      ($other none))))
; A bare collection at such a place is one of the constructors that own it without a sort from outside (literal:owners).
(= (layer:carried $kind $modes LNil) LNil)
(= (layer:carried $kind $modes (LCons (CarrierDecl $origin $name $result $own $element $marked) $carriers))
   (let $rest (layer:carried $kind $modes $carriers)
     (if (== $own $kind)
         (case (gslt:lookup-type $modes $origin) (((some marked) (LCons (tbase $result) $rest)) ((some implicit) (LCons (tbase $result) $rest)) ($other $rest)))
         $rest)))
; Include the quantified member itself. Although it is bound inside
; the premise, it cannot be one of the names used to thread a purse.
(= (layer:locals LNil) LNil)
(= (layer:locals (LCons $first $rest))
   (case $first
     (((allof $collection $member $body) (LCons $member (layer:locals (LCons $body $rest))))
      ($other (layer:locals $rest)))))
(= (layer:wrong-rewrite (layer:pair $label $sort $purse $together $held) $standing $origin (rewrite $name $context $premises $left $right $parameters))
   (gslt:append
     (case (layer:purses-among $held (gslt:append (layer:locals $premises)
             (gslt:append (gslt:context-names $context) (layer:other-names $context $premises $left $right))))
       ((LNil LNil) ((LCons $x $more) (layer:wrong "a rewrite below a layer has a name of the purse" ($name $x)))))
     (gslt:append
       (case (layer:sorts $standing $origin $context $left)
         ((LNil (layer:wrong "nothing tells at which sort a rewrite below a layer steps" $name))
          ($sorts (layer:elsewhere "a rewrite below a layer steps at another sort" $name $sort $sorts))))
       (layer:wrong-conditions $sort $name $standing $origin $context $premises))))
(= (layer:elsewhere $why $name $sort LNil) LNil)
(= (layer:elsewhere $why $name $sort (LCons $type $types))
   (if (== $type (tbase $sort)) (layer:elsewhere $why $name $sort $types) (layer:wrong $why ($name (gslt:show-type $type) $sort))))
(= (layer:wrong-conditions $sort $name $standing $origin $context LNil) LNil)
(= (layer:wrong-conditions $sort $name $standing $origin $context (LCons $premise $premises))
   (gslt:append
     (case $premise
       (((step $s $t)
         (layer:elsewhere "a condition below a layer steps at another sort" $name $sort
           (gslt:append (layer:sorts $standing $origin $context $s) (layer:sorts $standing $origin $context $t))))
        ((scoped $binders $at $s2 $t2) (layer:elsewhere "a condition below a layer steps at another sort" $name $sort (LCons $at LNil)))
        ((path $s3 $t3) (layer:wrong "a condition that is a path hands no purse on" $name))
        ((scoped-path $binders2 $from $to $s4 $t4) (layer:wrong "a condition that is a path hands no purse on" $name))
        ((allof $collection $member $body)
         (if (layer:steps-within $body) (layer:wrong "a condition that asks a step of each member hands no purse on" ($name $collection)) LNil))
        ($other LNil)))
     (layer:wrong-conditions $sort $name $standing $origin $context $premises)))
(= (layer:steps-among LNil) False)
(= (layer:steps-among (LCons $first $later))
   (if (layer:steps-within $first) True (layer:steps-among $later)))
(= (layer:steps-within $premise)
   (case $premise
     (((step $s $t) True) ((scoped $bs $at $s2 $t2) True) ((path $s3 $t3) True) ((scoped-path $bs2 $from $to $s4 $t4) True)
      ((proving $sign $a $b $l $r) (layer:motion $sign))
      ((opening $x $type $inside) (layer:steps-among $inside))
      ((assuming $fact $later) (layer:steps-among $later))
      ((allof $collection $member $body) (layer:steps-within $body))
      ($other False))))
; R, R', R'' and so on are the names of the purse after so many steps.
(= (layer:held $held $i) (if (== $i 0) $held (str:concat (layer:held $held (- $i 1)) "'")))
(= (layer:purses-among $held LNil) LNil)
(= (layer:purses-among $held (LCons $name $names))
   (let $rest (layer:purses-among $held $names) (if (layer:is-purse $held $name) (LCons $name $rest) $rest)))
(= (layer:is-purse $held $name)
   (if (== $name $held) True
       (if (str:ends-with $name "'") (layer:is-purse $held (str:char-slice $name 0 (- (str:char-length $name) 1))) False)))

; A flattened bag with a unit lets the unchanged members travel with a
; contraction. At the level of ground firings this is the equivalence in
; Machines.Step.PaidContexts. It preserves the successive payments of
; subgoals. The number of context frames in a derivation is not observable
; here. Keep the explicit contexts when an equation, a price, or a guard
; can see the boundary of the chosen part.
(= (layer:framed (layer:pair $pair $sort $purse $together $held) $standing $tolls $items)
   (case (layer:bags $sort $items)
     (((LCons ($label (tbase $sort) (algebra True (some $unit))) LNil)
       (case (layer:congruence $label $items)
         (((some $name)
           (if (or (not (== (layer:named $name $tolls) LNil))
                   (not (layer:one $name $items))) $items
               (if (layer:part-equation $label $unit $sort $standing $items) $items
                   (case (layer:carry $label $unit $name $held $tolls $items) ((none $items) ($passed $passed))))))
          (none $items))))
      ($other $items))))
(= (layer:one $name $items)
   (case (layer:called $name $items) (((LCons $only LNil) True) ($other False))))
; A bare bag must have only one interpretation at this sort.
(= (layer:bags $sort LNil) LNil)
(= (layer:bags $sort (LCons (item $origin $l $body) $items))
   (let $more (layer:bags $sort $items)
     (case $body
       (((dterm (grule $label $sort (LCons (psimple $x (tcoll bag $element)) LNil) $laws $form))
         (LCons ($label $element $laws) $more))
        ($other $more)))))
(= (layer:members $label $term)
   (case $term
     (((apply $label (LCons (coll bag $elements $rest) LNil)) (layer:bag-of $elements $rest))
      ((coll bag $elements2 $rest2) (layer:bag-of $elements2 $rest2))
      ($other none))))
; A premise s ~> s has no authority to lift an arbitrary s ~> t.
; The three names must be distinct, as in Soup.LanguageSteps.Congruence.
(= (layer:congruence $label LNil) none)
(= (layer:congruence $label (LCons (item $origin $l $body) $items))
   (let $found
     (case $body
       (((drewrite (rewrite $name $context (LCons (step (fvar $s) (fvar $t)) LNil) $left $right $vars))
         (case ((layer:members $label $left) (layer:members $label $right))
           ((((layer:bag-of (LCons (fvar $s) LNil) (some $tail))
              (layer:bag-of (LCons (fvar $t) LNil) (some $tail)))
             (if (or (== $s $t) (or (== $s $tail) (== $t $tail))) none (some $name)))
            ($else none))))
        ($other none)))
     (if (== $found none) (layer:congruence $label $items) $found)))
; A constructor other than the bag or unit contributes a single member.
(= (layer:single $label $unit $term)
   (case $term
     (((apply invoke $args) False)
      ((apply (instantiated $op $types) $fields) (and (not (== $op $label)) (not (== $op $unit))))
      ((apply $constructor $arguments) (and (not (== $constructor $label)) (not (== $constructor $unit))))
      ($other False))))
(= (layer:part-equation $label $unit $sort $standing LNil) False)
(= (layer:part-equation $label $unit $sort $standing (LCons (item $origin $l $body) $items))
   (if (case $body
         (((dequation (equation $name $context $premises $left $right $parameters))
           (if (layer:at-one-of $sort (written:parameters $parameters)
                 (gslt:append (layer:sorts $standing $origin $context $left) (layer:sorts $standing $origin $context $right)))
               (not (and (layer:single $label $unit $left) (layer:single $label $unit $right))) False))
          ($other False)))
       True (layer:part-equation $label $unit $sort $standing $items)))
; All rules must support the same change. The original items remain
; available until that has been established.
(= (layer:carry $label $unit $congruence $held $tolls LNil) LNil)
(= (layer:carry $label $unit $congruence $held $tolls (LCons (item $origin $l $body) $items))
   (let $rest (layer:carry $label $unit $congruence $held $tolls $items)
     (if (== $rest none) none
         (case $body
           (((drewrite (rewrite $name $context $premises $left $right $vars))
             (if (== $name $congruence) $rest
                 (case (layer:pass $label $unit $held (layer:named $name $tolls) (rewrite $name $context $premises $left $right $vars))
                   ((none none) ($rewrite (LCons (item $origin $l (drewrite $rewrite)) $rest))))))
            ($other (LCons (item $origin $l $body) $rest)))))))
(= (layer:parts $label $term)
   (case (layer:members $label $term)
     ((none (layer:bag-of (LCons $term LNil) none)) ($given $given))))
(= (layer:singles $label $unit LNil) True)
(= (layer:singles $label $unit (LCons $x $xs))
   (if (layer:single $label $unit $x) (layer:singles $label $unit $xs) False))
(= (layer:bagged $label $members $rest) (apply $label (LCons (coll bag $members (some $rest)) LNil)))
(= (layer:pass $label $unit $held $toll (rewrite $name $context $premises $left $right $vars))
   (let* (((layer:bag-of $given $before) (layer:parts $label $left))
          ((layer:bag-of $made $after) (layer:parts $label $right)))
     (if (or (not (== $before $after)) (or (== $given LNil) (not (layer:singles $label $unit $given)))) none
         (case $before
           (((some $tail)
             (let* (((layer:toll $take $leave $ask $told) (layer:toll-of $held $toll))
                    ($used (gslt:append (gslt:names-list $given) (gslt:names-list $made)))
                    ($priced (gslt:append (gslt:names $take) (gslt:names $leave)))
                    ($tested (gslt:names-of-premises (gslt:append $premises $ask))))
               (if (gslt:member $tail (gslt:append $used (gslt:append $priced $tested))) none
                   (rewrite $name $context $premises $left $right $vars))))
            (none
              (let* (($names (gslt:append (gslt:context-names $context) (layer:other-names $context $premises $left $right)))
                     ($other (layer:new-name $held "rest" $names)))
                (rewrite $name $context $premises (layer:bagged $label $given $other) (layer:bagged $label $made $other) $vars))))))))
(= (layer:new-name $held $name $names)
   (if (layer:is-purse $held $name) (layer:new-name $held "others" $names)
       (if (gslt:member $name $names) (layer:new-name $held (str:concat $name "'") $names) $name)))

; ---- the rewrites beside a purse ----
(= (layer:beside-each $layer $tolls LNil) LNil)
(= (layer:beside-each $layer $tolls (LCons (item $origin $label $body) $items))
   (let $rest (layer:beside-each $layer $tolls $items)
     (case $body
       (((drewrite $rewrite) (LCons (item $origin $label (drewrite (layer:beside $layer $tolls $rewrite))) $rest))
        ($other (LCons (item $origin $label $body) $rest))))))
(= (layer:beside $layer $tolls (rewrite $name $context $premises $left $right $parameters))
   (let* (((layer:pair $label $sort $purse $together $held) $layer) ($last (layer:steps $premises))
          ((layer:toll $takes $leaves $asks $told) (layer:toll-of $held (layer:named $name $tolls)))
          ($more (layer:told (layer:other-names $context $premises $left $right) $told)))
     (rewrite $name (gslt:append $context (gslt:append $more (layer:purses $held $purse 0 $last)))
       (gslt:append $asks (layer:handed-on $layer 0 $premises))
       (layer:paired $label $left $takes) (layer:paired $label $right (layer:with-rest $held (layer:held $held $last) $leaves)) $parameters)))
(= (layer:toll-of $held $tolls)
   (case $tolls
     (((LCons (rewrite $name $context (LCons (scoped LNil $purse $takes $leaves) $asks) $l $r $vars) $none) (layer:toll $takes $leaves $asks $context))
      (LNil (layer:toll (fvar $held) (fvar $held) LNil LNil)))))
; The declarations of names that the rewrite has and does not declare
(= (layer:told $names LNil) LNil)
(= (layer:told $names (LCons ($name $type) $context))
   (let $rest (layer:told $names $context)
     (if (if (== $type layer:unknown) False (gslt:member $name $names)) (LCons ($name $type) $rest) $rest)))
(= (layer:purses $held $purse $i $last)
   (LCons ((layer:held $held $i) $purse) (if (< $i $last) (layer:purses $held $purse (+ $i 1) $last) LNil)))
(= (layer:steps LNil) 0)
(= (layer:steps (LCons $premise $premises))
   (let $more (layer:steps $premises) (case $premise (((step $s $t) (+ $more 1)) ((scoped $bs $at $s2 $t2) (+ $more 1)) ($other $more)))))
(= (layer:paired $label $term $purse) (apply $label (LCons $term (LCons $purse LNil))))
(= (layer:with-rest $held $rest $side)
   (case $side (((fvar $x) (if (== $x $held) (fvar $rest) $side)) ((apply $label $arguments) (apply $label (layer:with-rests $held $rest $arguments))))))
(= (layer:with-rests $held $rest LNil) LNil)
(= (layer:with-rests $held $rest (LCons $side $sides)) (LCons (layer:with-rest $held $rest $side) (layer:with-rests $held $rest $sides)))
(= (layer:handed-on $layer $i LNil) LNil)
(= (layer:handed-on $layer $i (LCons $premise $premises))
   (let* (((layer:pair $label $sort $purse $together $held) $layer) ($before (fvar (layer:held $held $i))) ($after (fvar (layer:held $held (+ $i 1)))))
     (case $premise
       (((step $s $t)
         (LCons (step (layer:paired $label $s $before) (layer:paired $label $t $after)) (layer:handed-on $layer (+ $i 1) $premises)))
        ((scoped $binders $at $s2 $t2)
         (LCons (scoped $binders (tbase $together) (layer:paired $label $s2 $before) (layer:paired $label $t2 $after))
           (layer:handed-on $layer (+ $i 1) $premises)))
        ($other (LCons $other (layer:handed-on $layer $i $premises)))))))
