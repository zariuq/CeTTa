; Proofs about the terms of the kernel in lean_kernel.metta: the lets of a declaration, and
; what an inductive block needs to be admitted. The kernel states each question with terms
; of its own. They are read here as terms of the search, and nothing of the kernel is
; changed. The answer has the form that the kernel asks for, with (By P) for a proof.
!(import! &self "lean_export.metta")

; ---- The terms of the kernel as terms of the search. BOUNDS are the values of the
; loose variables, innermost first. The free variables of a node are kept beside
; them, so that its support is known.
(= (lean:from-kernel $e) (lean:of-node $e ()))

(= (lean:of-node $e $bounds)
   (case (kernel:form $e)
     (((Bound $i) (index-atom $bounds $i))
      ((Local $n $a) (let $t (lean:from-kernel $a) (lean:variable $n $t)))
      ((Sort $l) (Sort (lean:level-in $l)))
      ((Const $c $ls)
       (lean:constant (lean:get &lean:kernel-names $c) (lean:each lean:level-in $ls)))
      ((Nat $n) (NatValue $n))
      ((Str $codes) (StrValue (str:from-codepoints $codes)))
      ((Bytes $xs) (ByteValue $xs))
      ($_ (let* (((Marks $k $_n $_u $_z) (kernel:marks $e))
                 ((Split $own $_outer) (lean:split $k $bounds))
                 ($env (append $own (lean:the &lean:node-variables $e))))
            (lean:suspend (Node $e $k) $env))))))

(= (lean:make &lean:node-variables $e)
   (lean:each (|-> ($free) (let (Free $_n $x) $free (lean:from-kernel $x))) (lean:scope-of $e)))

; The variables of a node and of their types. A shared node has
; the same free locals on every visit. Cache the scope before turning
; it into search terms, so a diamond is visited once per node. Loose
; de Bruijn indices are resolved separately by lean:of-node.
(= (lean:scope-of $e)
   (let (Marks $_k $n $_p $_z) (kernel:marks $e)
     (if (== $n 0) () (lean:the &lean:node-scopes $e))))

(= (lean:make &lean:node-scopes $e)
   (case (kernel:form $e)
     (((Local $m $a) (let $outer (lean:scope-of $a) (cons-atom (Free $m $e) $outer)))
      ($form (let (Parts $_kind $_under $a $b) (kernel:parts $form)
               (kernel:join (lean:scope-of $a) (lean:scope-of $b)))))))

; A let is read with its value in place.
(= (lean:open-kernel $e $k $env)
   (let (Split $bounds $_variables) (lean:split $k $env)
     (case (kernel:form $e)
       (((App $f $a)
         (case (kernel:form $f)
           (((Proj $s $i)
             (Proj (lean:get &lean:kernel-names $s) $i (lean:of-node $a $bounds)))
            ($_ (App (lean:of-node $f $bounds) (lean:of-node $a $bounds))))))
        ((Lam $a $b)
         (Lam (lean:of-node $a $bounds) (|-> ($x) (lean:of-node $b (cons-atom $x $bounds)))))
        ((Pi $a $b)
         (Pi (lean:of-node $a $bounds) (|-> ($x) (lean:of-node $b (cons-atom $x $bounds)))))
        ((Let $t $b)
         (let* (((Typed $_a $v) (kernel:form $t)) ($x (lean:of-node $v $bounds)))
           (lean:of-node $b (cons-atom $x $bounds))))))))

(= (lean:level-in $l)
   (case $l
     ((Zero (lean:zero))
      ((Param $i) (lean:param $i))
      ((Succ $a) (lean:succ (lean:level-in $a)))
      ((Max $a $b) (lean:max (lean:level-in $a) (lean:level-in $b)))
      ((IMax $a $b) (lean:imax (lean:level-in $a) (lean:level-in $b))))))

; ---- What the lets of a declaration claim.
(= (lean:prove-claims $claims $budget)
   (lean:each (|-> ($claim) (lean:prove-claim $claim $budget)) $claims))

(= (lean:prove-claim (Claim $_around $v $t) $budget)
   (By (lean:prove $budget "annotation" (lean:from-kernel $v) (lean:from-kernel $t))))

; ---- The form in which a block reads a type: a product whose end cannot be reduced, and
; whose domains have no annotations. The result is the equation from E to that form, in
; the sort of E.
(= (lean:telescope $e)
   (case (lean:force $e)
     (((Pi $a $b)
       (let* (((Plain $_a $s $p) (lean:plain $a))
              ((Typed (Sort $u) $i) (lean:head (Typed $s $p)))
              ($x (lean:variable (lean:support $e) $a))
              ((Typed (Sort $v) $j) (lean:head (lean:telescope ($b $x)))))
         (Typed (Sort (lean:imax $u $v)) (lean:save ("Pi") ($i (Under ($x) $j))))))
      ($_ (if (== (lean:motion $e) Stuck) (lean:infer $e)
              (let* (((Reduced $v $t $p) (lean:ask (Whnf $e))) ($next (lean:telescope $v)))
                (lean:join (Typed $t $p) $next)))))))

; The annotations that Lean drops from the types of fields and parameters.
(= (lean:plain $e)
   (let (Spine $_f $head $args) (lean:spine $e ())
     (case $head
       (((Global ($name) $_us $_t $_r)
         (if (lean:annotates $name (size-atom $args))
             (let* (((Reduced $v $t $p) (lean:reduce $e)) ((Plain $w $r $q) (lean:plain $v))
                    ((Typed $_sort $i) (lean:join (Typed $t $p) (Typed $r $q))))
               (Plain $w $t $i))
             (lean:as-it-is $e)))
        ($_ (lean:as-it-is $e))))))

(= (lean:as-it-is $e) (let (Typed $t $p) (lean:infer $e) (Plain $e $t $p)))

(= (lean:annotates $name $arity)
   (or (and (is-member $name ("optParam" "autoParam")) (== $arity 2))
       (and (is-member $name ("outParam" "semiOutParam")) (== $arity 1))))

; ---- A block. First the form of each of its types.
(= (lean:prove-families $types $budget)
   (lean:each (|-> ($type) (lean:prove-family-type $type $budget)) $types))

(= (lean:prove-family-type (Type $_c (Constant $_name $_ps $t) $_ks $_says) $budget)
   (let* (($_ (lean:allow $budget "type"))
          ((Typed $_s $p) (lean:head (lean:telescope (lean:from-kernel $t)))))
     (By $p)))

; Then, for each constructor, its fields and its result, and for each container its
; parameters and its type.
(= (lean:prove-block (Block $_types $_records $_recs $_xs $_inner $_level $own $others $ctors
                            (Positions $_motive $_minor $free) $_claims) $budget)
   (let* (($formers (lean:each lean:former (append $own $others)))
          ($typings (lean:each (|-> ($family) (lean:prove-container $family $budget)) $others))
          ($proofs (lean:each
                     (|-> ($ctor) (lean:prove-constructor $ctor $formers $free $budget)) $ctors)))
     (Fields $proofs $typings)))

; A family as the search sees it: its variable H and the type of that.
(= (lean:former (Family $h $_e $_ni $_l))
   (let* (((Local $_n $x) (kernel:form $h)) ($v (lean:from-kernel $h)) ($t (lean:from-kernel $x)))
     (Former $v $t)))

(= (lean:prove-container (Family $h $e $_ni $_l) $budget)
   (let* (((Spine $_f $head $es) (lean:spine (lean:from-kernel $e) ()))
          ((Global $_c $_ls $t $_role) $head) ($_ (lean:allow $budget "container"))
          ($ks (lean:prove-indices $t $es)) ((Local $_n $x) (kernel:form $h))
          ($p (lean:as-type (lean:from-kernel $x))))
     (Typed $ks (By $p))))

(= (lean:prove-constructor (Constructor $f $_g $_nf $t $claims) $formers $free $budget)
   (let* (($_ (lean:allow $budget "constructor")) ((Former $_h $x) (index-atom $formers $f))
          ($is (lean:each lean:prove-same $claims)) ($type (lean:from-kernel $t))
          ((Fields-of $target $fields) (lean:prove-fields $type $formers $free $budget))
          ((Spine $_f $_head $es) (lean:spine $target ())) ($ks (lean:prove-indices $x $es)))
     (Fields $is $fields $ks)))

(= (lean:prove-same (Same $a $c $_outer))
   (let (Typed $_t $p) (lean:head (lean:compare (lean:from-kernel $a) (lean:from-kernel $c)))
     (By $p)))

; T is what is left of the type, and N the next level.
(= (lean:prove-fields $t $formers $n $budget)
   (case (lean:force $t)
     (((Pi $d $rest)
       (let* (($_ (lean:allow $budget "field")) ((Plain $a $s $p) (lean:plain $d))
              ((Typed $k $q) (lean:head (Typed $s $p))) ($i (lean:from-there $a $d $k $q))
              ((Typed $_k $j) (lean:fit (lean:telescope $a) $k)) ($x (lean:variable $n $a))
              ($m (+ $n 1)) ($use (lean:use $a $formers $m 0))
              ((Fields-of $target $fields) (lean:prove-fields ($rest $x) $formers $m $budget)))
         (Fields-of $target (cons-atom (Field (By $i) (By $j) $use) $fields))))
      ($_ (Fields-of $t ())))))

(= (lean:from-there $a $d $k $q)
   (if (== $a $d) $q (let (Typed $_k $p) (lean:backwards (Typed $k $q)) $p)))

; How a field of type E is read: the family whose variable is at the end of the product that
; (lean:telescope E) proves it to be. COUNT binders of it are open, the next one at level N.
(= (lean:use $e $formers $n $count)
   (case (lean:force $e)
     (((Pi $a $b)
       (let* (((Plain $c $_s $_p) (lean:plain $a)) ($x (lean:variable $n $c)))
         (lean:use ($b $x) $formers (+ $n 1) (+ $count 1))))
      ($_ (if (== (lean:motion $e) Stuck) (lean:use-at-end $e $formers $count)
              (let (Reduced $v $_t $_p) (lean:ask (Whnf $e))
                (lean:use $v $formers $n $count)))))))

(= (lean:use-at-end $e $formers $count)
   (let (Spine $_f $head $es) (lean:spine $e ())
     (case (collapse (lean:family-number $formers 0 $head))
       ((((Number $f $x)) (let $ks (lean:prove-indices $x $es) (At $f $count $ks)))
        ($_ None)))))

(= (lean:family-number $formers $i $h)
   (let* ((($former $others) (decons-atom $formers)) ((Former $v $x) $former))
     (if (== $v $h) (Number $i $x) (lean:family-number $others (+ $i 1) $h))))

; The arguments ES of a product T, in order.
(= (lean:prove-indices $t $es)
   (if (== $es ()) ()
       (let* ((($e $others) (decons-atom $es)) ((Pi $a $b) (lean:force $t))
              ((Typed $_t $p) (lean:check $e $a)) ($ps (lean:prove-indices ($b $e) $others)))
         (cons-atom (By $p) $ps))))
