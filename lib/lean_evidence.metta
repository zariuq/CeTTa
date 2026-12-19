; Evidence-producing evaluation of Lean expressions. A Lam or Pi body is
; a function of its bound term. A variable is a step of the evidence that
; carries its level and its type, so a judgment is about terms alone and
; needs no telescope. Only publication turns a variable into an index.
;
; Inference returns (Typed type proof). A proof is the address of a step.
; A result becomes evidence only after independent replay.
!(import! &self json)
!(import! &self "lean_arithmetic.metta")
!(import! &self "proof/Scoped.metta")
!(import! &self "proof/Lean.metta")
!(import! &self "proof/Maxima.metta")
!(import! &self "proof/Environment.metta")

; ---- Lists. Apply a function to every element, first to last.
(= (lean:each $f $xs)
   (if (== $xs ()) ()
       (let* ((($x $others) (decons-atom $xs)) ($y ($f $x)) ($ys (lean:each $f $others)))
         (cons-atom $y $ys))))

(= (lean:every $f $xs)
   (if (== $xs ()) true
       (let* ((($x $others) (decons-atom $xs)) (true ($f $x))) (lean:every $f $others))))

; ---- Tables. A table is a space with one row for each key. The state with the
; name of the table holds that space, so a table is started afresh by giving its
; name a new space. Each table has a space of its own: a change in one leaves the
; index of every other alone.
(= (lean:get $table $key)
   (let $rows (get-state $table) (match $rows (row $key $data) $data)))

(= (lean:add $table $key $data)
   (let $rows (get-state $table) (add-atom $rows (row $key $data))))

; Write a key that has no row yet.
(= (lean:put $table $key $data)
   (let () (collapse (lean:get $table $key)) (lean:add $table $key $data)))

(= (lean:renew $tables)
   (if (== $tables ()) true
       (let* ((($table $others) (decons-atom $tables)) ($rows (new-space))
              ($_ (change-state! $table $rows)))
         (lean:renew $others))))

; Most tables remember a function: the row of a key holds (lean:make TABLE KEY),
; which is computed when it is first asked for. Without a result there is no row.
(= (lean:the $table $key)
   (case (collapse (lean:get $table $key))
     ((($known) $known)
      (() (let* (($new (lean:make $table $key)) ($_ (lean:add $table $key $new))) $new)))))

; The tables of a proof: its terms, its steps and the questions it has answered.
; A fact outlives its declaration, since constants are never withdrawn and a step
; names everything it depends on.
(= (lean:new-proof)
   (let $_ (lean:renew (&lean:terms &lean:readings &lean:forms &lean:replaced &lean:addresses
                        &lean:steps &lean:mentions &lean:variables &lean:answers &lean:refused
                        &lean:published))
     (change-state! &lean:next 0)))

; One supply of numbers serves the terms and the steps.
(= (lean:number)
   (let* (($n (get-state &lean:next)) ($after (+ $n 1)) ($_ (change-state! &lean:next $after)))
     $n))

; ---- Terms. A suspended term is an expression together with the values it reads
; and nothing else. It is written once and named by a number. So equal readings
; are one term, and a key that mentions terms stays small however much they share.
; The other field of a name is the support of the term, the first level above all
; its variables.
(= (lean:suspend $code $env) (lean:the &lean:terms (Of $code $env)))

(= (lean:make &lean:terms (Of $code $env))
   (let* (($k (lean:supports $env)) ($id (lean:number))
          ($_ (lean:add &lean:readings $id (Of $code $env))))
     (Delayed $k $id)))

; What a term looks like. Each is opened once.
(= (lean:force $e)
   (case $e
     (((Delayed $_k $_id) (lean:the &lean:forms $e))
      ($_ $e))))

(= (lean:make &lean:forms (Delayed $_k $id))
   (let (Of $code $env) (lean:get &lean:readings $id)
     (lean:force (lean:open-term $code $env))))

; The type of a function whose body has the type T at X, a variable of level N. The
; program makes this product itself, so it is named without a reading to open.
(= (lean:function-type $a (Local $n $_step) $t)
   (lean:product $n (Pi $a (|-> ($x) (lean:replace $n ($x) $t)))))

(= (lean:product $k $form)
   (let* (($id (lean:number)) ($term (Delayed $k $id)) ($_r (lean:add &lean:readings $id $form))
          ($_f (lean:add &lean:forms $term $form)))
     $term))

(= (lean:support $e)
   (case $e
     (((Delayed $k $_id) $k)
      ((Local $i $_step) (+ $i 1))
      ((App $f $x) (max (lean:support $f) (lean:support $x)))
      ((Proj $_r $_i $s) (lean:support $s))
      ($_ 0))))

(= (lean:supports $xs)
   (if (== $xs ()) 0
       (let ($x $more) (decons-atom $xs) (max (lean:support $x) (lean:supports $more)))))

; Two terms are identical when they are one expression, however each is written.
; Their parts are compared as questions, so a shared part is compared once.
(= (lean:identical $a $b) (if (== $a $b) true (lean:ask (Identical $a $b))))

; Both bodies are opened at one stand-in for a variable, at a level N that neither
; term mentions. No step assumes it, since nothing is proved about it.
(= (lean:identical-parts $n $a $b)
   (if (== $a $b) true
       (case (Pair $a $b)
         (((Pair (Proj $r $i $p) (Proj $s $j $q))
           (if (and (== $r $s) (== $i $j)) (lean:identical $p $q) false))
          ((Pair (App $f $x) (App $h $y))
           (if (lean:identical $f $h) (lean:identical $x $y) false))
          ((Pair (Lam $c $p) (Lam $d $q)) (lean:identical-under $n $c $d $p $q))
          ((Pair (Pi $c $p) (Pi $d $q)) (lean:identical-under $n $c $d $p $q))
          ($_ false)))))

(= (lean:identical-under $n $c $d $p $q)
   (if (lean:identical $c $d) (let $x (Local $n ()) (lean:identical ($p $x) ($q $x))) false))

; Replace the variables from level N on, all at once. Anything below that level
; stays as it is. Under a binder the argument joins the replacement, which leaves
; that argument untouched even if it is open.
(= (lean:replace $n $xs $e)
   (case $e
     (((Local $i $_step) (if (< $i $n) $e (index-atom $xs (- $i $n))))
      ((Delayed $k $id) (if (<= $k $n) $e (lean:the &lean:replaced (Put $n $xs $id))))
      ((App $f $x) (App (lean:replace $n $xs $f) (lean:replace $n $xs $x)))
      ((Proj $r $i $s) (Proj $r $i (lean:replace $n $xs $s)))
      ($_ $e))))

(= (lean:make &lean:replaced (Put $n $xs $id))
   (case (lean:get &lean:readings $id)
     (((Of $code $env) (lean:suspend $code (lean:replace-all $n $xs $env)))
      ((Pi $a $b)
       (lean:product (max $n (lean:supports $xs))
         (Pi (lean:replace $n $xs $a)
             (|-> ($x) (lean:replace $n (append $xs ($x))
                         ($b (Local (+ $n (size-atom $xs)) ()))))))))))

(= (lean:replace-all $n $xs $es)
   (if (== $es ()) ()
       (let* ((($e $others) (decons-atom $es)) ($new (lean:replace $n $xs $e))
              ($rest (lean:replace-all $n $xs $others)))
         (cons-atom $new $rest))))

; ---- Steps. A step holds data and references to its premises. It is found by its
; content while searching and by its address afterwards. A premise is an address,
; or one of these.
;   (Under XS P)    P below binders for the variables XS, innermost first
;   (Own PS)        premises about a function, read at the scope of the function
;   (Closed P)      P without variables, read at the empty scope
;   (Roles KEYS PS) premises with keys
(= (lean:save $args $premises) (lean:the &lean:addresses (Step $args $premises)))

(= (lean:make &lean:addresses $step)
   (let* (($address (lean:number)) ($_ (lean:add &lean:steps $address $step))) $address))

; A variable is the step that assumes it. Open a binder at the first level
; its scopes do not mention. Equal scopes then open to equal terms,
; wherever they occur.
(= (lean:variable $n $a) (Local $n (lean:save (Assume $n $a) ())))

(= (lean:type-of (Local $_n $address))
   (let (Step (Assume $_m $a) $_premises) (lean:get &lean:steps $address) $a))

; The variables that a step mentions are those of its premises, except the ones
; bound on the way.
(= (lean:make &lean:mentions $address)
   (let (Step $args $premises) (lean:get &lean:steps $address)
     (case $args
       (((Assume $n $_a) ((Local $n $address)))
        ($_ (lean:mentioned-by $premises))))))

(= (lean:mentioned-by $premises)
   (if (== $premises ()) ()
       (let* ((($p $others) (decons-atom $premises)) ($xs (lean:mentioned $p))
              ($ys (lean:mentioned-by $others)))
         (unique-atom (append $xs $ys)))))

(= (lean:mentioned $premise)
   (case $premise
     (((Under $xs $p) (subtraction-atom (lean:mentioned $p) $xs))
      ((Own $ps) (lean:mentioned-by $ps))
      ((Closed $_p) ())
      ((Roles $_keys $ps) (lean:mentioned-by $ps))
      ($_ (lean:the &lean:mentions $premise)))))

; ---- Publication. Print exactly the steps that the answer rests on, premises
; first, each with the next free address. The reader takes a step at one scope. So
; a step is printed once, at the smallest scope that it can be read at: the
; innermost variable there is one that it mentions. From a scope with k more
; variables ["Weak",k,j] refers to line j of this graph, and ["Earlier",k,g,j] to line j
; of graph g, one that was printed before in this file. A step without premises is as
; short as that itself, so it is printed where it is used. A scope lists its
; variables, innermost first.
(= (lean:publish $root)
   (let* (($_tables (lean:renew (&lean:printed &lean:lines))) ($_first (change-state! &lean:line 0))
          ($_root (lean:printed () $root)) ($lines (get-state &lean:lines))
          ($rows (collapse (match $lines (row $n $line) ($n (JsonArray $line)))))
          ($next (+ (get-state &lean:graph) 1)) ($_graph (change-state! &lean:graph $next)))
     (JsonArray (unkey-atom (msort $rows)))))

; The address of a premise in print.
(= (lean:printed $scope $premise)
   (case $premise
     (((Under $xs $p) (lean:printed (append $xs $scope) $p))
      ((Closed $p) (lean:printed () $p))
      ((Roles $keys $ps)
       (let $places (lean:printed-all $scope $ps) (JsonObject (lean:keyed $keys $places))))
      ($_ (lean:the &lean:printed (At $scope $premise))))))

(= (lean:printed-all $scope $premises)
   (if (== $premises ()) ()
       (let* ((($p $others) (decons-atom $premises)) ($place (lean:printed $scope $p))
              ($rest (lean:printed-all $scope $others)))
         (cons-atom $place $rest))))

(= (lean:keyed $keys $places)
   (if (== $keys ()) ()
       (let* ((($key $ks) (decons-atom $keys)) (($place $ps) (decons-atom $places))
              ($text (str:symbol->string $key)) ($rest (lean:keyed $ks $ps)))
         (cons-atom (JsonPair $text $place) $rest))))

(= (lean:make &lean:printed (At $scope $address))
   (let (Step $args $premises) (lean:get &lean:steps $address)
     (if (== $premises ()) (lean:print (lean:short-line $scope $address $args))
         (let* (($k (lean:unmentioned $scope (lean:the &lean:mentions $address)))
                ((Line $g $j) (lean:the &lean:published (At (lean:without $k $scope) $address))))
           (if (< $g (get-state &lean:graph)) (lean:print ("Earlier" $k $g $j))
               (if (== $k 0) $j (lean:print ("Weak" $k $j))))))))

; Where a step stands, at its own scope. If nowhere, print it now.
(= (lean:make &lean:published (At $scope $address))
   (let* (((Step $args $premises) (lean:get &lean:steps $address)) ($g (get-state &lean:graph))
          ($places (lean:premises $scope $premises)) ($n (lean:print (append $args $places))))
     (Line $g $n)))

(= (lean:short-line $scope $address $args)
   (case $args
     (((Assume $n $_a) (let $i (proof:index $scope (Local $n $address)) ("Var" $i)))
      ($_ $args))))

(= (lean:print $line)
   (let* (($n (get-state &lean:line)) ($after (+ $n 1)) ($_next (change-state! &lean:line $after))
          ($_line (lean:add &lean:lines $n $line)))
     $n))

; Premises about a function come first, after the number of variables that their
; scope leaves out.
(= (lean:premises $scope $premises)
   (if (== $premises ()) ()
       (case (car-atom $premises)
         (((Own $ps)
           (let* (($k (lean:unmentioned $scope (lean:mentioned-by $ps)))
                  ($own (lean:printed-all (lean:without $k $scope) $ps))
                  ($rest (lean:printed-all $scope (cdr-atom $premises))))
             (cons-atom $k (append $own $rest))))
          ($_ (lean:printed-all $scope $premises))))))

; How many of the innermost variables of a scope are not mentioned.
(= (lean:unmentioned $scope $mentioned)
   (if (== $mentioned ()) (size-atom $scope)
       (if (is-member (car-atom $scope) $mentioned) 0
           (+ 1 (lean:unmentioned (cdr-atom $scope) $mentioned)))))

(= (lean:without $k $scope)
   (if (== $k 0) $scope (lean:without (- $k 1) (cdr-atom $scope))))

; ---- Levels. Level values are kept intact in evidence. Simplification guides the
; evaluator. Replay independently validates equivalence and scope.
(= (lean:level-code $l)
   (case $l
     (((lean:zero) (JsonArray ("zero")))
      ((lean:param $i) (JsonArray ("param" $i)))
      ((lean:succ $u) (JsonArray ("succ" (lean:level-code $u))))
      ((lean:max $u $v) (JsonArray ("max" (lean:level-code $u) (lean:level-code $v))))
      ((lean:imax $u $v) (JsonArray ("imax" (lean:level-code $u) (lean:level-code $v)))))))

(= (lean:levels-code $ls) (JsonArray (lean:each (|-> ($l) (lean:level-code $l)) $ls)))

; Read the same guarded maxima as the staged program, using finite sets
; of summands here. Keep the original levels in the witness.
(= (lean:positive $u) (level:order (Below (lean:succ (lean:zero)) $u)))

(= (lean:level-eq $u $v)
   (if (== $u $v) true
       (let* (($a (Normal $u)) ($b (Normal $v)))
         (and (level:order (Below (Form $a) (Form $b)))
              (level:order (Below (Form $b) (Form $a)))))))

(= (lean:levels-eq $ls $ms)
   (if (== $ls $ms) true
       (if (or (== $ls ()) (== $ms ())) false
           (and (lean:level-eq (car-atom $ls) (car-atom $ms))
                (lean:levels-eq (cdr-atom $ls) (cdr-atom $ms))))))

; ---- Questions. Each is decided once. Only answers are kept, so a failed search
; leaves no row, including a failure at the work limit.
(= (lean:ask $question) (lean:the &lean:answers $question))

(= (lean:make &lean:answers $question)
   (let $_work (lean:charge 1) (lean:decide $question)))

(= (lean:decide $question)
   (case $question
     (((Identical $a $b)
       (lean:identical-parts (max (lean:support $a) (lean:support $b))
                             (lean:force $a) (lean:force $b)))
      ((TypeOf $a) (let $form (lean:force $a) (lean:congruent $a $a $form $form)))
      ((Has $a $t) (lean:inhabits $a $t))
      ((Compare $a $b) (lean:convert $a $b))
      ((Meet $a $b) (lean:meet $a $b))
      ((Unfold $a $b) (lean:unfold $a $b))
      ((Congruent $a $b) (lean:congruent $a $b (lean:force $a) (lean:force $b)))
      ((Stuck $a $b) (lean:stuck-eq $a $b))
      ((Reduce $e) (lean:contraction $e))
      ((Whnf $e) (lean:normalize $e))
      ((Function $fn $count) (lean:open-function $fn $count))
      ((Rule $rec $ctor $clause) (lean:open-rule $rec $ctor $clause))
      ((Determined $e) (lean:has-closed-form $e))
      ((Compute $name $args) (lean:compute $name $args))
      ((Evaluate $a) (lean:evaluate $a))
      ((Family $kind) (lean:prove-family $kind)))))

; Every question is paid for out of one allowance. If it runs out, that is noted in
; place of the phase that it was spent on.
(= (lean:charge $cost)
   (let $left (get-state &lean:left)
     (if (>= $left $cost) (let $rest (- $left $cost) (change-state! &lean:left $rest))
         (let* (($_none (change-state! &lean:left 0))
                ($_why (change-state! &lean:phase "work-limit")))
           (empty)))))

; Ask a question that may have no answer. A refusal is remembered as well,
; but only until the next allowance. While an attempt goes on it counts as
; refused, so that it cannot rest on itself. If the work runs out there is no
; result, not even None, and nothing to remember.
(= (lean:try $question)
   (case (collapse (lean:get &lean:answers $question))
     ((($known) (Some $known))
      (() (case (collapse (lean:get &lean:refused $question))
            ((() (let $_ (lean:add &lean:refused $question ())
                   (case (collapse (lean:ask $question))
                     ((($answer) (Some $answer))
                      (() (if (> (get-state &lean:left) 0) None (lean:forget $question)))))))
             ($_ None)))))))

(= (lean:forget $question)
   (let* (($refused (get-state &lean:refused)) ($_ (remove-atom $refused (row $question ()))))
     (empty)))

; The same with a share of the allowance. If that runs out, the question is
; Unsettled.
(= (lean:attempt $share $question)
   (let* (($left (get-state &lean:left)) (true (> $left 0)) ($phase (get-state &lean:phase))
          ($lent (min $share $left)) ($_lend (change-state! &lean:left $lent))
          ($answer (collapse (lean:try $question))) ($unused (get-state &lean:left))
          ($after (- $left (- $lent $unused))) ($_back (change-state! &lean:left $after))
          ($_phase (change-state! &lean:phase $phase)))
     (if (== $answer ()) Unsettled (car-atom $answer))))

; ---- Types and equations. Inference compares a term with itself.
(= (lean:infer $a) (lean:ask (TypeOf $a)))

(= (lean:compare $a $b) (if (== $a $b) (lean:infer $a) (lean:ask (Compare $a $b))))

(= (lean:check $a $t) (lean:ask (Has $a $t)))

; An expected product gives the type to use beneath the binder. This
; avoids constructing a second product and comparing the two later.
(= (lean:inhabits $a $t)
   (case (Pair (lean:force $a) (lean:force $t))
     (((Pair (Lam $dom $body) (Pi $want $codomain))
       (if (lean:identical $dom $want)
           (let* (((Typed (Sort $_u) $p) (lean:head (lean:infer $dom)))
                  ($x (lean:variable (max (lean:support $a) (lean:support $t)) $dom))
                  ((Typed $_type $q) (lean:check ($body $x) ($codomain $x))))
             (Typed $t (lean:save ("Lam") ($p (Under ($x) $q)))))
           (lean:fit (lean:infer $a) $t)))
      ($_ (lean:fit (lean:infer $a) $t)))))

; Transport the actual typing along a proved conversion. Both endpoints
; can be different from their normal forms.
(= (lean:fit (Typed $a $p) $t)
   (if (lean:identical $a $t) (Typed $t $p)
       (let (Typed (Sort $_u) $q) (lean:head (lean:compare $a $t))
         (Typed $t (lean:save ("Conv") ($q $p))))))

; Join a = b and b = c in the type of the first equation.
(= (lean:join (Typed $t $p) $next)
   (let (Typed $_t $q) (lean:fit $next $t) (Typed $t (lean:save ("Trans") ($p $q)))))

(= (lean:backwards (Typed $t $p)) (Typed $t (lean:save ("Symm") ($p))))

; (Reduced W T P) is the equation P from some term to W, in the type T of that term.
; From a = w and w = v to a = v.
(= (lean:go-on (Reduced $_w $t $p) (Reduced $v $s $q))
   (let (Typed $_t $r) (lean:join (Typed $t $p) (Typed $s $q)) (Reduced $v $t $r)))

; Reduce a type only when the caller looks at its head. No descent under an
; unrelated binder is needed for that.
(= (lean:exposed (Typed $a $p))
   (if (== (lean:motion $a) Stuck) (Typed $a $p)
       (let* (((Reduced $w $t $q) (lean:ask (Whnf $a)))
              ((Typed (Sort $_u) $r) (lean:head (Typed $t $q))))
         (Typed $w (lean:save ("Conv") ($r $p))))))

(= (lean:head (Typed $a $p))
   (let $form (lean:force $a)
     (case $form
       (((Pi $_d $_b) (Typed $form $p))
        ((Sort $_u) (Typed $form $p))
        ($_ (let (Typed $t $q) (lean:exposed (Typed $a $p)) (Typed (lean:force $t) $q)))))))

; ---- Evaluation. A reduction is one equation from its first term to its last,
; shared by every term whose type or value it exposes. The rest of it is a
; question of its own. Stop at a literal, which stays compact until a comparison
; asks for its constructors.
(= (lean:normalize $e)
   (let* (((Reduced $v $t $p) (lean:reduce $e)) ($motion (lean:motion $v)))
     (if (or (== $motion Stuck) (== $motion Literal)) (Reduced $v $t $p)
         (lean:go-on (Reduced $v $t $p) (lean:ask (Whnf $v))))))

; One reduction of a term. A definition is replaced by its value, which stays
; suspended. A theorem or an opaque constant has a type and no equation.
(= (lean:reduce $e) (lean:ask (Reduce $e)))

(= (lean:contraction $e)
   (case (lean:force $e)
     (((Global $_c $_slot $ls $t (Definition $i $_h $v))
       (let $levels (lean:levels-code $ls)
         (Reduced $v $t (lean:save ("DefEq" $i 0 $levels) ()))))
      ((NatValue $n) (lean:expand-number $n))
      ((StrValue $s) (lean:expand-string $s))
      ((Proj $tn $i $s) (lean:project $tn $i $s))
      ((App $_f $_x)
       (let (Spine $f $head $args) (lean:spine $e ()) (lean:contract $f $head $args)))
      ($_ (empty)))))

; Replay checks the installed declarations and computes the expansion.
(= (lean:expand-number $n)
   (let* (($t (lean:constant ("Nat") ())) ($v (lean:successor-form $n))
          ($digits (str:number->string $n)))
     (Reduced $v $t (lean:save ("NatExpand" $digits) ()))))

; A string is its list of characters, built from the last one. The code points are
; Unicode scalar values, so a multibyte character contributes exactly one cons.
(= (lean:expand-string $s)
   (let* (($char (lean:constant ("Char") ())) ($t (lean:constant ("String") ()))
          ($nil (App (lean:constant ("List" "nil") ((lean:zero))) $char))
          ($cons (App (lean:constant ("List" "cons") ((lean:zero))) $char))
          ($list (foldl-atom (reverse (str:codepoint-values $s)) $nil $tail $n
                   (App (App $cons (lean:character $n)) $tail)))
          ($of-list (lean:constant ("String" "ofList") ())))
     (Reduced (App $of-list $list) $t (lean:save ("StrExpand" $s) ()))))

(= (lean:character $n)
   (let* ((true (< $n 1114112)) (true (or (< $n 55296) (> $n 57343))))
     (App (lean:constant ("Char" "ofNat") ()) (NatValue $n))))

; The function of an application as a term, what it looks like, and the arguments.
(= (lean:spine $e $args)
   (let $form (lean:force $e)
     (case $form
       (((App $f $x) (lean:spine $f (cons-atom $x $args)))
        ($_ (Spine $e $form $args))))))

(= (lean:apps $f $xs)
   (if (== $xs ()) $f
       (let ($x $others) (decons-atom $xs) (lean:apps (App $f $x) $others))))

(= (lean:split $n $xs)
   (if (== $n 0) (Split () $xs)
       (let* ((($x $rest) (decons-atom $xs)) ($m (- $n 1))
              ((Split $front $tail) (lean:split $m $rest)))
         (Split (cons-atom $x $front) $tail))))

; The first reduction of a function applied to arguments.
(= (lean:contract $f $head $args)
   (case $head
     (((Lam $_a $_b) (lean:beta $f $args))
      ((Global $_name $_s $_us $_t (Recursor $_block $n $i $_form))
       (let* (($m (+ 1 (+ $n $i))) ((Split $front $others) (lean:split $m $args)))
         (lean:applied (lean:recurse $head $front) $others)))
      ((Global ("Nat" $name) $_s () $_t (Definition $_i $_h $_v))
       (if (lean:is-operation $name $args)
           (case (lean:try (Compute $name $args))
             (((Some $found) $found)
              (None (lean:applied (lean:reduce $f) $args))))
           (lean:applied (lean:reduce $f) $args)))
      ($_ (lean:applied (lean:reduce $f) $args)))))

; From f = h to f a1 .. an = h a1 .. an, and on from there if h is a lambda.
(= (lean:applied (Reduced $h $t $p) $args)
   (if (== $args ()) (Reduced $h $t $p)
       (let (Typed $s $q) (lean:apply-equation (Typed $t $p) $args)
         (case (lean:force $h)
           (((Lam $_a $_b) (lean:go-on (Reduced $h $s $q) (lean:beta $h $args)))
            ($_ (Reduced (lean:apps $h $args) $s $q)))))))

(= (lean:apply-equation $typed $args)
   (if (== $args ()) $typed
       (let* ((($x $others) (decons-atom $args))
              ((Typed (Pi $a $b) $p) (lean:head $typed)) ((Typed $_a $q) (lean:check $x $a)))
         (lean:apply-equation (Typed ($b $x) (lean:save ("App") ($p $q))) $others))))

; A function applied to arguments, as many as it has binders if there are so many:
;   ["Betas", k, d1 .. dn, b, i1 .. in]
; holds the proofs of the n domains and of the body, each below the binders before
; it, and those of the n arguments. The function is typed once, at new variables
; and at its own scope, for all its uses. Its scope leaves out k variables.
(= (lean:beta $fn $args)
   (let* (($m (size-atom $args))
          ((Opened $n $typing $type) (lean:ask (Function $fn $m)))
          ((Split $xs $others) (lean:split $n $args))
          ((Along $value $inputs) (lean:along $fn $xs))
          ($t (lean:replace (lean:support $fn) $xs $type))
          ($p (lean:save ("Betas") (cons-atom (Own $typing) $inputs))))
     (lean:applied (Reduced $value $t $p) $others)))

(= (lean:open-function $fn $count)
   (let* (($n (lean:support $fn))
          ((Binders $xs $typing $body) (lean:open-binders $fn $n $count () ()))
          ((Typed $t $p) (lean:infer $body)))
     (Opened (size-atom $xs) (append $typing ((Under $xs $p))) $t)))

; Open up to COUNT binders at the levels from N on. XS are the variables so far,
; innermost first, and TYPING the proofs of their types.
(= (lean:open-binders $e $n $count $xs $typing)
   (if (== $count 0) (Binders $xs $typing $e)
       (case (collapse (lean:binder $e))
         ((((Binder $a $b))
           (let* (((Typed (Sort $_u) $p) (lean:head (lean:infer $a))) ($x (lean:variable $n $a))
                  ($next (+ $n 1)) ($left (- $count 1)) ($proofs (append $typing ((Under $xs $p)))))
             (lean:open-binders ($b $x) $next $left (cons-atom $x $xs) $proofs)))
          (() (Binders $xs $typing $e))))))

(= (lean:binder $e)
   (case (lean:force $e)
     (((Lam $a $b) (Binder $a $b))
      ((Pi $a $b) (Binder $a $b)))))

; The body of a function or a product at arguments, and their proofs.
(= (lean:along $e $args)
   (if (== $args ()) (Along $e ())
       (let* ((($x $others) (decons-atom $args)) ((Binder $a $b) (lean:binder $e))
              ((Typed $_a $p) (lean:check $x $a)) ((Along $rest $ps) (lean:along ($b $x) $others)))
         (Along $rest (cons-atom $p $ps)))))

; The same without any proof.
(= (lean:at $e $args)
   (if (== $args ()) $e
       (let* ((($x $others) (decons-atom $args)) ((Binder $_a $b) (lean:binder $e)))
         (lean:at ($b $x) $others))))

; ---- Recursors. A recursor is applied to parameters, motives and minor premises, N
; in all, then to indices and the major premise. Only the major premise needs
; evaluation, until it shows a constructor.
(= (lean:recurse $rec $args)
   (let* (((Global $name $_slot $_ls $_t (Recursor $_block $n $i $_form)) $rec)
          ((Split $front $last) (lean:split (+ $n $i) $args)) ($major (car-atom $last))
          ((Spine $_f $head $cargs) (lean:spine $major ())))
     (case (lean:rule-for $name $head)
       ((($clause)
         (let* (((Split $fixed $_indices) (lean:split $n $front)) ($subject (lean:apps $rec $args)))
           (lean:use-rule $subject $rec $clause $fixed $head $cargs)))
        (() (let $equation (if (== (lean:motion $major) Stuck) (lean:other-form $rec $front $major)
                               (lean:ask (Whnf $major)))
              (lean:change-argument (lean:apps $rec $front) $major $equation)))))))

(= (lean:rule-for $recursor $head)
   (collapse (let (Global $name $_s $_us $_t $_role) $head
               (lean:get &lean:clauses (At $recursor $name)))))

; From x = v to f x = f v.
(= (lean:change-argument $fn $x (Reduced $v $t $p))
   (let* (((Typed (Pi $a $b) $i) (lean:head (lean:infer $fn)))
          ((Typed $_a $j) (lean:fit (Typed $t $p) $a)))
     (Reduced (App $fn $v) ($b $x) (lean:save ("App") ($i $j)))))

; A rule is a closed equation between two functions, of the recursor's first N
; arguments and the fields of a constructor. It is typed once, and both functions
; are applied. If the parts of the subject are written otherwise than in the rule,
; prove them equal first.
(= (lean:use-rule $subject $rec $clause $fixed $ctor $cargs)
   (let* (((Global $name $_s $_us $_t (ConstructorOf $_family $np $_nf)) $ctor)
          ((Split $_params $fields) (lean:split $np $cargs)) ($xs (append $fixed $fields))
          ((Equation $law $function $left $type $by-left $by-right)
           (lean:ask (Rule $rec $name $clause)))
          ((Along $value $inputs) (lean:along $function $xs))
          ($p (lean:save ("Betas") (cons-atom (Own $by-left) $inputs)))
          ($q (lean:save ("Betas") (cons-atom (Own $by-right) $inputs)))
          ($back (lean:save ("Symm") ($p))) ($across (lean:apply-law $law $inputs))
          ($onward (lean:save ("Trans") ($across $q))) ($r (lean:save ("Trans") ($back $onward)))
          ($a (lean:replace 0 $xs $left)) ($t (lean:replace 0 $xs $type)))
     (if (lean:identical $subject $a) (Reduced $value $t $r)
         (let* (($same (lean:congruent $subject $a (lean:force $subject) (lean:force $a)))
                ((Typed $s $j) (lean:join $same (Typed $t $r))))
           (Reduced $value $s $j)))))

(= (lean:apply-law $law $inputs)
   (if (== $inputs ()) $law
       (let ($p $others) (decons-atom $inputs)
         (lean:apply-law (lean:save ("App") ($law $p)) $others))))

(= (lean:open-rule $rec $ctor (Clause $number $rhs))
   (let* (((Global $name $_slot $ls $_t (Recursor $block $n $i $_form)) $rec)
          ((Declared $_0 $vars $_type $_role) (lean:get &lean:constants $name))
          ((Declared $_s $_vs $_ct (ConstructorOf $_family $np $nf))
           (lean:get &lean:constants $ctor))
          ($function (lean:right-side $name $vars $ls $rhs)) ($all (+ $n $nf))
          ((Binders $xs $typing $right) (lean:open-binders $function 0 $all () ()))
          ((Split $fixed $fields) (lean:split $n (reverse $xs)))
          ($left (lean:left-side $rec $i $fixed $ctor $np $fields))
          ((Typed $t $p) (lean:infer $left)) ((Typed $_same $q) (lean:check $right $t))
          ($levels (lean:levels-code $ls)) ($law (lean:save ("DefEq" $block $number $levels) ())))
     (Equation $law $function $left $t
       (append $typing ((Under $xs $p))) (append $typing ((Under $xs $q))))))

; The recursor at a constructor. Its type says what the major premise belongs to,
; and so the parameters and levels of the constructor, whatever the indices are. The
; type of the constructor says which indices they are.
(= (lean:left-side $rec $i $fixed $ctor $np $fields)
   (let* (((Global $_name $_s $_ls $type $_role) $rec)
          ((Binder $family $_b) (lean:skip $i (lean:at $type $fixed)))
          ($major (lean:apps (lean:constructor-at $family $ctor $np) $fields))
          ((Typed $t $_p) (lean:infer $major)) ((Spine $_f $_h $all) (lean:spine $t ()))
          ((Split $_params $indices) (lean:split $np $all)))
     (lean:apps $rec (append (append $fixed $indices) ($major)))))

; Pass N binders, whose variables do not matter.
(= (lean:skip $n $e)
   (let (Binder $a $b) (lean:binder $e)
     (if (== $n 0) (Binder $a $b) (lean:skip (- $n 1) ($b (Sort (lean:zero)))))))

; A constructor applied to the parameters of a type that it can belong to.
(= (lean:constructor-at $t $ctor $np)
   (let* (((Spine $_f (Global $_tn $_s $us $_ft $_role) $args) (lean:spine $t ()))
          ((Split $params $_indices) (lean:split $np $args)))
     (lean:apps (lean:constant $ctor $us) $params)))

(= (lean:declared-type $name $ls)
   (let (Global $_name $_slot $_ls $type $_role) (lean:force (lean:constant $name $ls)) $type))

; A stuck major premise can still be equal to a constructor, if its type has just
; one. Where rule K holds, the constructor without fields is the only candidate. An
; element of a structure is rebuilt from its projections.
(= (lean:other-form $rec $front $x)
   (let (Global $_name $_slot $_ls $_t (Recursor $_block $_n $_i $form)) $rec
     (case $form
       (((Only $ctor $np)
         (let* (((Typed $t $_p) (lean:exposed (lean:infer $x)))
                ($other (lean:constructor-at $t $ctor $np))
                ((Typed $s $q) (lean:compare $x $other)))
           (Reduced $other $s $q)))
        ((Single $ctor $np)
         (case (lean:settled $x)
           ((Proof (lean:other-proof $rec $ctor $np $front $x))
            ($_ (lean:expand $x)))))
        ($_ (empty))))))

; A recursion on a proof, such as one of accessibility, is held up by a theorem,
; which has no equation. But any two proofs of a proposition are equal, so another one
; can take its place: one in constructor form, or the one that the theorem was proved
; with. That waits until the declaration has failed.
(= (lean:other-proof $rec $ctor $np $front $x)
   (case (get-state &lean:proofs)
     ((Rebuilt
       (case (collapse (lean:constructor-form $rec $ctor $np $front $x))
         ((($form) $form)
          ($_ (lean:unfold-theorem $x)))))
      (Unfolded (lean:unfold-theorem $x))
      ($_ (let $_wanted (change-state! &lean:proofs Wanted) (empty))))))

(= (lean:unfold-theorem $x)
   (let* (((Spine $_f $head $args) (lean:spine $x ()))
          ((Global $_c $_s $_ls $_t (Theorem $us $value)) $head)
          ($y (lean:apps (lean:pending $us () $value) $args))
          ((Typed $t $p) (lean:irrelevant $x $y)))
     (Reduced $y $t $p)))

; The constructor form. A field of it is an index of the
; proposition, or a proof, and then the recursor itself yields it for a motive in
; Prop. If the proof has a normal form without variables, and nothing rests on an
; axiom or an opaque constant, the theorem has a constructor form as well and the
; recursion comes to an end. It can be long, and equal inputs usually decide a
; comparison without it. So it waits until the declaration has failed.
(= (lean:constructor-form $rec $ctor $np $front $x)
   (let* (((Global $name $_s $ls $_t (Recursor $_block $n $_i $_form)) $rec)
          (($u $us) (decons-atom $ls)) (false (== $u (lean:zero)))
          (true (lean:determined $x)) ((Split $_fixed $indices) (lean:split $n $front))
          ((Split $params $_others) (lean:split $np $front)) ($levels (cons-atom (lean:zero) $us))
          ($eliminator (lean:apps (lean:constant $name $levels) $params))
          ($type (lean:at (lean:declared-type $ctor $us) $params)) ($given (append $indices ($x)))
          ($form (lean:apps (lean:apps (lean:constant $ctor $us) $params)
                            (lean:field-values $eliminator $type $type 0 $given)))
          ((Typed $t $p) (lean:irrelevant $x $form)))
     (Reduced $form $t $p)))

; Whether a term has a normal form without variables. Evaluate it only as far as
; that takes.
(= (lean:determined $e)
   (if (== (lean:support $e) 0) true (lean:ask (Determined $e))))

(= (lean:has-closed-form $e)
   (let* (($w (if (== (lean:motion $e) Stuck) $e
                  (let (Reduced $v $_t $_p) (lean:ask (Whnf $e)) $v)))
          ((Spine $_f $head $args) (lean:spine $w ())))
     (case $head
       (((Global $_c $_s $_ls $_type $_role) (lean:all-determined $args))
        ($_ false)))))

(= (lean:all-determined $es)
   (if (== $es ()) true
       (let ($e $others) (decons-atom $es)
         (if (lean:determined $e) (lean:all-determined $others) false))))

; The fields of a proof, from number J on. GIVEN lists the indices and the proof. TYPE
; is the type of the constructor at the parameters, and REST the part from J on.
(= (lean:field-values $eliminator $type $rest $j $given)
   (case (lean:force $rest)
     (((Pi $_a $b)
       (let* (($value (lean:field-value $eliminator $type $j $given)) ($next (+ $j 1))
              ($others (lean:field-values $eliminator $type ($b $value) $next $given)))
         (cons-atom $value $others)))
      ($_ ()))))

(= (lean:field-value $eliminator $type $j $given)
   (case (lean:index-of-field $type $j (- (size-atom $given) 1))
     ((($place) (index-atom $given $place))
      ($_ (let* (((Typed $t $_p) (lean:infer $eliminator)) ((Binder $motives $b) (lean:binder $t))
                 ($motive (lean:suspend (Over (FieldType $j)) ($motives $eliminator $type)))
                 ((Binder $minors $_c) (lean:binder ($b $motive)))
                 ($minor (lean:suspend (Over (Argument $j)) ($minors))))
            (lean:apps $eliminator (append ($motive $minor) $given)))))))

; Where field J stands among the indices of the type that a constructor makes, if
; it does. The fields stand for themselves.
(= (lean:index-of-field $type $j $count)
   (let* (($n (lean:support $type)) ((Spine $_f $_h $args) (lean:spine (lean:result $type $n) ()))
          ((Split $_params $indices) (lean:split (- (size-atom $args) $count) $args)))
     (collapse (proof:index $indices (Local (+ $n $j) ())))))

(= (lean:result $t $n)
   (case (lean:force $t)
     (((Pi $_a $b) (lean:result ($b (Local $n ())) (+ $n 1)))
      ($_ $t))))

(= (lean:field-type $eliminator $type $rest $i $j $given)
   (let (Binder $a $b) (lean:binder $rest)
     (if (== $i $j) $a
         (let $next ($b (lean:field-value $eliminator $type $i $given))
           (lean:field-type $eliminator $type $next (+ $i 1) $j $given)))))

; A function over all the arguments of a product. The first value is the product. The
; others are kept for the body, and the arguments join them.
(= (lean:open-over $body $env)
   (let ($product $kept) (decons-atom $env)
     (case (lean:force $product)
       (((Pi $a $b)
         (Lam $a
              (|-> ($x) (lean:suspend (Over $body) (cons-atom ($b $x) (append $kept ($x)))))))
        ($_ (case $body
              (((Argument $j) (index-atom $kept $j))
               ((FieldType $j)
                (let* (((Split $first $given) (lean:split 2 $kept)) ($type (index-atom $first 1)))
                  (lean:field-type (index-atom $first 0) $type $type 0 $j $given))))))))))

; ---- Projections. The type of a field is found along the constructor's type. For a
; structure that might live in Prop, the field and all earlier fields used by the
; rest of that type must be propositions.
(= (lean:field-eq $tn $i $s $comparison)
   (let* (((Structure $ctor $np $ni $nf $_eta) (lean:get &lean:structures $tn)) (true (< $i $nf))
          ((Typed $t $r) (lean:exposed $comparison))
          ((Spine $_f (Global $tn $_slot $ls $former $_role) $args) (lean:spine $t ()))
          (true (== (size-atom $args) (+ $np $ni))) ((Sort $l) (lean:force (lean:at $former $args)))
          ((Typed $_sort $p) (lean:check $t (Sort $l))) ($guard (not (lean:positive $l)))
          ((Split $params $_indices) (lean:split $np $args))
          ($fields (lean:at (lean:declared-type $ctor $ls) $params))
          ((Earlier $a $ps) (lean:earlier-fields $guard $tn $s 0 $i $fields))
          ((Typed (Sort $k) $q) (lean:head (lean:infer $a)))
          (true (or (not $guard) (lean:level-eq $k (lean:zero)))))
     (Typed $a (lean:save ("ProjEq" $i) (append ($p $r) (append $ps ($q)))))))

; The type of field I, and the proofs that the earlier fields it needs are proofs.
(= (lean:earlier-fields $guard $tn $s $j $i $rest)
   (let (Binder $a $b) (lean:binder $rest)
     (if (== $j $i) (Earlier $a ())
         (let* (($ps (if (and $guard (lean:uses-variable $a $b)) (lean:proposition $a) ()))
                ($next (+ $j 1)) ($later ($b (Proj $tn $j $s)))
                ((Earlier $type $qs) (lean:earlier-fields $guard $tn $s $next $i $later)))
           (Earlier $type (append $ps $qs))))))

(= (lean:proposition $a)
   (let (Typed $_t $p) (lean:check $a (Sort (lean:zero))) ($p)))

; Whether a body mentions its variable: its support rises when it is opened at a
; stand-in on the first level that is free. The reader checks the occurrence too.
(= (lean:uses-variable $a $b)
   (let $n (max (lean:support $a) (lean:support ($b (Sort (lean:zero)))))
     (== (lean:support ($b (Local $n ()))) (+ $n 1))))

(= (lean:project $tn $i $s)
   (let* (((Structure $ctor $np $_ni $nf $_eta) (lean:get &lean:structures $tn))
          ((Spine $_f $head $args) (lean:spine $s ())))
     (case $head
       (((Global $ctor $_slot $_us $ctype $_role)
         (let* ((true (== (size-atom $args) (+ $np $nf)))
                ((Typed $t $p) (lean:infer (Proj $tn $i $s))) ($v (index-atom $args (+ $np $i)))
                ((Typed $_v $q) (lean:check $v $t)) ((Along $_rest $ps) (lean:along $ctype $args)))
           (Reduced $v $t (lean:save ("ProjBeta") (append ($p $q) $ps)))))
        ($_ (let* (((Reduced $w $t $p) (lean:ask (Whnf $s)))
                   ((Typed $a $q) (lean:field-eq $tn $i $s (Typed $t $p))))
              (Reduced (Proj $tn $i $w) $a $q)))))))

; ---- Congruence. Two terms of one form are equal if their parts are. An
; application checks the argument against the domain only when it has exposed the
; type of the function, which gives the type of the whole.
(= (lean:congruent $a $b $left $right)
   (case (Pair $left $right)
     (((Pair (Local $_n $step) (Local $_m $other))
       (let true (== $step $other) (Typed (lean:type-of $left) $step)))
      ((Pair (Sort $u) (Sort $v))
       (let* ((true (lean:level-eq $u $v)) ($l (lean:level-code $u)) ($m (lean:level-code $v)))
         (Typed (Sort (lean:succ $u)) (lean:save ("SortEq" $l $m) ()))))
      ((Pair (Global $c $slot $ls $t $_r) (Global $d $_slot $ms $_t $_s))
       (let* ((true (== $c $d)) (true (lean:levels-eq $ls $ms))
              ($l (lean:levels-code $ls)) ($m (lean:levels-code $ms))
              ($data (if (and (== $ls ()) (> $slot 0)) ("CitedConstant" $slot)
                         ("ConstEq" (JsonArray $c) $l $m))))
         (Typed $t (lean:save $data ()))))
      ((Pair (NatValue $n) (NatValue $n))
       (let $digits (str:number->string $n)
         (Typed (lean:constant ("Nat") ()) (lean:save ("NatLit" $digits) ()))))
      ((Pair (StrValue $s) (StrValue $s))
       (Typed (lean:constant ("String") ()) (lean:save ("StrLit" $s) ())))
      ((Pair (Proj $tn $i $x) (Proj $tn $i $y)) (lean:field-eq $tn $i $x (lean:compare $x $y)))
      ((Pair (App $f $x) (App $h $y))
       (let* (((Typed (Pi $c $d) $p) (lean:head (lean:functions-eq $f $h)))
              ((Typed $_c $q) (if (== $x $y) (lean:check $x $c)
                                  (lean:fit (lean:compare $x $y) $c))))
         (Typed ($d $x) (lean:save ("App") ($p $q)))))
      ((Pair (Lam $c $p) (Lam $d $q))
       (let* (((Below $x $_u $i $body) (lean:below $a $b $c $d $p $q)) ((Typed $t $j) $body))
         (Typed (lean:function-type $c $x $t) (lean:save ("Lam") ($i (Under ($x) $j))))))
      ((Pair (Pi $c $p) (Pi $d $q))
       (let* (((Below $x $u $i $body) (lean:below $a $b $c $d $p $q))
              ((Typed (Sort $v) $j) (lean:head $body)))
         (Typed (Sort (lean:imax $u $v)) (lean:save ("Pi") ($i (Under ($x) $j))))))
      ($_ (empty)))))

; The domains C and D of the binders A and B, and the bodies at a new variable.
(= (lean:below $a $b $c $d $p $q)
   (let* (((Typed (Sort $u) $i) (lean:head (lean:compare $c $d)))
          ($x (lean:variable (max (lean:support $a) (lean:support $b)) $c)))
     (Below $x $u $i (lean:compare ($p $x) ($q $x)))))

; The heads of two applications decide how they are compared. The function
; parts on the way to the heads follow, argument by argument.
(= (lean:functions-eq $f $h)
   (if (== $f $h) (lean:infer $f)
       (let* (($a (lean:force $f)) ($b (lean:force $h)))
         (case (Pair $a $b)
           (((Pair (App $_f $_x) (App $_h $_y)) (lean:congruent $f $h $a $b))
            ((Pair (Global $c $_i $_ls $_t $_l) (Global $c $_j $_ms $_u $_r))
             (lean:congruent $f $h $a $b))
            ($_ (lean:compare $f $h)))))))

; Eta. A function is the lambda that applies it, and an element of a
; structure is the constructor applied to its projections.
(= (lean:expand $x)
   (let (Typed $t $p) (lean:exposed (lean:infer $x))
     (case (lean:force $t)
       (((Pi $a $_b)
         (let* (((Typed $_t $q) (lean:backwards (Typed $t (lean:save ("Eta") ($p)))))
                ($lambda (lean:suspend Applied ($a $x))))
           (Reduced $lambda $t $q)))
        ($_ (lean:rebuild $x $t $p))))))

(= (lean:rebuild $x $t $p)
   (let* (((Spine $_f (Global $tn $_s $_ls $_ft $_role) $_args) (lean:spine $t ()))
          ((Structure $ctor $np 0 $nf true) (lean:get &lean:structures $tn))
          ($rebuilt (lean:apps (lean:constructor-at $t $ctor $np) (lean:projections $tn $x $nf ())))
          ((Typed $_t $q) (lean:check $rebuilt $t)))
     (Reduced $rebuilt $t (lean:save ("StructEta") ($p $q)))))

(= (lean:projections $tn $s $n $rest)
   (if (== $n 0) $rest
       (let $k (- $n 1) (lean:projections $tn $s $k (cons-atom (Proj $tn $k $s) $rest)))))

; A lambda, or a constructor of a structure with all its arguments.
(= (lean:canonical $e)
   (case (lean:force $e)
     (((Lam $_a $_b) true)
      ((App $_f $_x)
       (let (Spine $_g $head $args) (lean:spine $e ())
         (case (collapse (let* (((Global $name $_i $_ls $_t (ConstructorOf $tn $_p $_n)) $head)
                                ((Structure $name $np 0 $nf true) (lean:get &lean:structures $tn)))
                           (== (size-atom $args) (+ $np $nf))))
           (((true) true)
            ($_ false)))))
      ($_ false))))

; Neither side can move. If just one of them is canonical, write the other
; in the same form. Then compare part by part.
(= (lean:stuck-eq $a $b)
   (case (Pair (lean:canonical $a) (lean:canonical $b))
     (((Pair true false) (lean:backwards (lean:onward (lean:expand $b) $a)))
      ((Pair false true) (lean:onward (lean:expand $a) $b))
      ($_ (lean:congruent $a $b (lean:force $a) (lean:force $b))))))

; ---- Conversion. If two terms are written alike, one reflexive derivation supplies
; both endpoints. Otherwise the type decides whether to look any further.
(= (lean:convert $a $b)
   (if (lean:identical $a $b) (lean:infer $a)
       (case (lean:settled $a)
         ((Proof (lean:irrelevant $a $b))
          (Unit (lean:same-unit $a $b))
          ($_ (lean:meet $a $b))))))

; The type alone can settle a comparison. Two proofs of one proposition are
; equal, and so are two elements of a structure without fields.
(= (lean:settled $a)
   (case (lean:force $a)
     (((Sort $_u) Data)
      ((Pi $_a $_b) Data)
      ($_ (let* (((Typed $t $p) (lean:infer $a))
                 ((Typed (Sort $l) $_q) (lean:head (lean:infer $t))))
            (if (lean:level-eq $l (lean:zero)) Proof
                (let* (((Typed $s $_r) (lean:exposed (Typed $t $p)))
                       ((Spine $_f $head $_args) (lean:spine $s ())))
                  (case (collapse (let (Global $tn $_i $_ls $_ft $_role) $head
                                    (lean:get &lean:structures $tn)))
                    ((((Structure $_ctor $_np 0 0 true)) Unit)
                     ($_ Data))))))))))

; Equal propositions are insufficient. Prove that the common type is
; in Prop and that each of the two terms inhabits it.
(= (lean:irrelevant $a $b)
   (let* (((Typed $t $i) (lean:infer $a)) ((Typed $_s $p) (lean:check $t (Sort (lean:zero))))
          ((Typed $_u $j) (lean:check $b $t)))
     (Typed $t (lean:save ("ProofIrrel") ($p $i $j)))))

; Both are the constructor.
(= (lean:same-unit $a $b)
   (let* (((Typed $t $p) (lean:exposed (lean:infer $a))) ((Typed $_t $q) (lean:check $b $t))
          ((Reduced $_c $_r $i) (lean:rebuild $a $t $p))
          ((Reduced $_d $_s $j) (lean:rebuild $b $t $q)))
     (lean:join (Typed $t $i) (lean:backwards (Typed $t $j)))))

; How a term can move. (Moves N): by itself, the higher N the sooner. Literal:
; by writing out one constructor, which waits until the other side of a
; comparison cannot move. Eta: only after a stuck element of a structure is
; rebuilt. Else Stuck. An application can saturate a recursor or supply an
; argument to a lambda. Otherwise it moves exactly when its head does,
; including a projection that returns a function. A projection does not wait
; for a definition on the other side: it may lead to that very definition, as
; x / y leads to Nat.div x y through its instance.
(= (lean:motion $e)
   (case (lean:force $e)
     (((Global $_c $_slot $_us $_t (Definition $_i $height $_v)) (Moves $height))
      ((NatValue $_n) Literal)
      ((StrValue $_text) Literal)
      ((Proj $tn $_i $s)
       (let* (((Structure $ctor $_np $_ni $_nf $_eta) (lean:get &lean:structures $tn))
              ((Spine $_f $head $_args) (lean:spine $s ())))
         (case $head
           (((Global $ctor $_slot $_us $_t $_role) (lean:at-once))
            ($_ (case (lean:motion-within $s)
                  (((Moves $_h) (lean:at-once))
                   ($motion $motion))))))))
      ((App $_f $_x)
       (let (Spine $_g $head $args) (lean:spine $e ())
         (case $head
           (((Lam $_d $_b) (lean:at-once))
            ((Global $name $_s $_ls $_type (Recursor $_block $n $i $form))
             (let $m (+ $n $i)
               (if (> (size-atom $args) $m)
                   (lean:motion-of-major $e $name $form (index-atom $args $m)) Stuck)))
            ($_ (lean:motion $head))))))
      ($_ Stuck))))

; Computation comes before any definition is unfolded.
(= (lean:at-once) (Moves 1000001))

; A literal in a place that demands a constructor is written out at once.
(= (lean:motion-within $e)
   (let $motion (lean:motion $e) (if (== $motion Literal) (lean:at-once) $motion)))

(= (lean:motion-of-major $e $recursor $form $major)
   (let (Spine $_f $head $_args) (lean:spine $major ())
     (case (lean:rule-for $recursor $head)
       ((() (let $motion (lean:motion-within $major)
              (if (not (== $motion Stuck)) $motion
                  (if (== $form None) Stuck
                      (if (== (lean:try (Reduce $e)) None) Stuck
                          (case $form (((Only $_c $_np) (lean:at-once)) ($_ Eta))))))))
        ($_ (lean:at-once))))))

; Go on from the equation a = w to a = b. The type is that of a, so it has
; been looked at.
(= (lean:onward (Reduced $w $t $p) $b)
   (if (lean:identical $w $b) (Typed $t $p)
       (lean:join (Typed $t $p) (lean:ask (Meet $w $b)))))

; Two terms of data. Two uses of one definition are equal if their arguments are,
; and if their values are. Usually the arguments show it quickly. But an argument
; that is not used can take very long to compare. So the values get a small share of
; the work before the arguments get all that is left.
(= (lean:meet $a $b)
   (if (lean:same-definition $a $b)
       (case (lean:attempt 16 (Congruent $a $b))
         (((Some $found) $found)
          (None (lean:unfold $a $b))
          (Unsettled
           (case (lean:attempt 64 (Unfold $a $b))
             (((Some $found) $found)
              ($_ (case (lean:try (Congruent $a $b))
                    (((Some $found) $found)
                     (None (lean:unfold $a $b))))))))))
       (lean:unfold $a $b)))

(= (lean:same-definition $a $b)
   (case (Pair (lean:spine $a ()) (lean:spine $b ()))
     (((Pair (Spine $_f (Global $c $_i $_ls $_t (Definition $_k $_h $_v)) $xs)
             (Spine $_g (Global $c $_j $_ms $_u $_r) $ys))
       (== (size-atom $xs) (size-atom $ys)))
      ($_ false))))

; Choose the side to move deterministically, because trying every
; interleaving of reductions repeats the same comparisons. If both can move,
; the higher definition is unfolded, since it may lead to the other. If
; only one can, it goes as far as it gets.
(= (lean:unfold $a $b)
   (case (Pair (lean:motion $a) (lean:motion $b))
     (((Pair (Moves $m) (Moves $n))
       (if (< $m $n) (lean:backwards (lean:onward (lean:reduce $b) $a))
           (lean:onward (lean:reduce $a) $b)))
      ((Pair (Moves $_m) $_) (lean:onward (lean:ask (Whnf $a)) $b))
      ((Pair $_ (Moves $_n)) (lean:backwards (lean:onward (lean:ask (Whnf $b)) $a)))
      ((Pair Literal Literal) (empty))
      ((Pair Literal $_) (lean:onward (lean:reduce $a) $b))
      ((Pair $_ Literal) (lean:backwards (lean:onward (lean:reduce $b) $a)))
      ((Pair Stuck Stuck) (lean:stuck-eq $a $b))
      ((Pair $left $_)
       (case (lean:try (Stuck $a $b))
         (((Some $found) $found)
          (None (if (== $left Eta) (lean:onward (lean:reduce $a) $b)
                    (lean:backwards (lean:onward (lean:reduce $b) $a))))))))))
