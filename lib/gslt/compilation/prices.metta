; Prices decorate an already compiled program. A list entry is a transform
; name (or inferences) and one action. Matching actions act together.
;
;   (gslt:prices $compiled (gslt:tuple-list
;     ((inferences (purse 1)) ("Print" (right "printer")) ("Print" (bill 2)))))
;
; Supply (account ID TERM) for each initial atom of a request, (purse ID FUND)
; with FUND from gslt:fund, and any (right ID "printer"). Use one purse
; per closed ID. Different requests may use fresh names. A saved state
; continues with (topup ID CREDIT), with CREDIT from gslt:topup.
; External continuations return data or another request. A receiver
; published by the program itself must expose its clauses to this pass.
; A bill writes (bill ID NAME UNITS) on each firing. The balance belongs
; to the request, including subgoals, negative calls and their retries.
; A clause that fires pays even when a later premise fails. Head misses
; and the compiler's search administration do not fire that clause.

(= (gslt:prices $program LNil) $program)
(= (gslt:prices $program (LCons $one $rest))
   (case $program
     (((Compiled $rules $frames $text)
       (price:program $rules $frames $text (LCons $one $rest)))
      ((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($_ (gslt:invalid "a price needs compiled transforms" $program)))))

; A block of rank n holds 2^(n+1)-1 units. Spending one drops a leaf
; or replaces the root by its two children. Its rank is a Scott numeral,
; so the same product handles both cases, with no arithmetic in make.
; The greedy decomposition puts the smallest blocks first.
(= (price:natural $n)
   (if (== (get-type $n) Number) (and (>= $n 0) (== $n (trunc-math $n))) False))
(= (price:block $rank $tail) (gslt:format "(k. (@apply k {} {}))" $rank $tail))
(= (price:blocks $n $weight $rank $end)
   (let* (($larger (if (>= $weight (- $n $weight)) (Rest $n $end)
                      (price:blocks $n (+ $weight (+ $weight 1)) (gslt:format "(z. (s. (@apply s {})))" $rank) $end)))
          ((Rest $left $terms) $larger))
     (if (< $left $weight) $larger
         (let* (($smaller (- $left $weight)) ($more (price:block $rank $terms)))
           (if (< $smaller $weight) (Rest $smaller $more)
             (Rest (- $smaller $weight) (price:block $rank $more)))))))
(= (price:balance $n $end)
   (let (Rest 0 $blocks) (price:blocks $n 1 "(z. (s. z))" $end) $blocks))
(= (gslt:fund $n)
   (if (price:natural $n) (price:balance $n "empty")
       (gslt:invalid "a purse holds a natural number of units" $n)))
(= (gslt:topup $n)
   (if (price:natural $n) (gslt:format "(tail. {})" (price:balance $n "tail"))
       (gslt:invalid "a deposit adds a natural number of units" $n)))

; Compose a unit debit by repeated squaring. The returned power is
; floor(n / weight), the returned remainder n modulo weight. Both the
; transform and the initial balance are compact even for large amounts.
(= (price:repeat $n $weight)
   (if (> $weight (- $n $weight)) (Power (- $n $weight) "unit")
       (let* (((Power $left $power) (price:repeat $n (+ $weight $weight)))
              ($double (gslt:format "(@apply (g. (p. (@apply g (@apply g p)))) {})" $power)))
         (if (< $left $weight) (Power $left $double)
             (Power (- $left $weight) (gslt:format "(p. (@apply unit (@apply {} p)))" $double))))))
(= (price:pop $rank $tail)
   (gslt:format "(@apply {} {} (h. {}))" $rank $tail (price:block "h" (price:block "h" $tail))))
; The last unit must be a block. All earlier debits are inside its
; matching equation, so a partially affordable price takes nothing.
(= (price:debit $stem $units)
   (if (== $units 0) ""
       (let* (($rank (gslt:format "${}rank" $stem)) ($tail (gslt:format "${}tail" $stem))
              ($last (price:block $rank $tail))
              ($test (if (== $units 1) (gslt:format "(take (purse ${}id {}))" $stem $last)
                       (let* (((Power 0 $power) (price:repeat (- $units 1) 1))
                              ($unit (gslt:format "(p. (@apply p (r. (t. {}))))" (price:pop "r" "t"))))
                         (gslt:format "(take (purse ${}id ${}balance)) (tell (= (@apply (unit. {}) {} ${}balance) {}))"
                           $stem $stem $power $unit $stem $last)))))
         (gslt:format " {} (make (purse ${}id {}))"
           $test $stem (price:pop $rank $tail)))))
(= (price:credit $name)
   (gslt:format "(transform {} (take (topup $id $credit) (purse $id $balance)) (make (purse $id (@apply $credit $balance))))\n"
     (repr $name)))

; The inference selector reads request shapes, never a spelling convention
; for search helpers. A miss takes the same trial under another name.
(= (price:entry $clauses)
   (case $clauses
     ((($_take (image:node make (image:node run normal (image:node $mode $_body $_continuation))))
       (or (== $mode first-call) (== $mode under)))
      ($_ False))))
(= (price:inference $name $clauses)
   (case (car-atom $clauses)
     (((image:node take (image:node goal $call $_))
       (and (== (get-metatype $call) Expression) (not (price:entry $clauses))))
      ((image:node take (image:node under $_ $_2)) True)
      ((image:node take (image:node run $_observer (image:node dispatch $_ $_1 $_2 $_3))) True)
      ((image:node take (image:node try $label $_ $_2 (image:node under $_3 $_4))) (== $name $label))
      ($_ False))))

(= (price:valid-action $action)
   (case $action
     (((purse $n) (if (price:natural $n) (> $n 0) False))
      ((right $key) (== (get-type $key) String))
      ((bill $n) (if (price:natural $n) (> $n 0) False))
      ($_ False))))
(= (price:validate LNil $names $used) (Ok $used))
(= (price:validate (LCons $row $rest) $names $used)
   (case $row
     ((($target $action)
       (if (or (== $target inferences) (and (== (get-type $target) String) (gslt:member $target $names)))
           (if (price:valid-action $action)
               (price:validate $rest $names (or $used (== (car-atom $action) purse)))
               (gslt:invalid "a price needs a positive purse or bill amount or a named right" $row))
           (gslt:invalid "no such transform to price" $target)))
      ($_ (gslt:invalid "a price needs a transform and an action" $row)))))
(= (price:actions $stem $name $isInference LNil $units $bill $keys)
   (let* (($cost (price:debit $stem $units))
          ($permissions (gslt:list-to-tuple $keys))
          ($rights (map-atom $permissions $key
                     (gslt:format " (read (right ${}id {}))" $stem (repr $key))))
          ($record (if (== $bill 0) ""
                    (gslt:format " (make (bill ${}id {} {}))" $stem (repr $name) $bill))))
     (gslt:format "{}{}{}" (str:join "" $rights) $cost $record)))
(= (price:actions $stem $name $isInference (LCons ($target $action) $rest) $units $bill $keys)
   (if (or (== $target $name) (and (== $target inferences) $isInference))
       (case $action
         (((purse $n) (price:actions $stem $name $isInference $rest (+ $units $n) $bill $keys))
          ((bill $n) (price:actions $stem $name $isInference $rest $units (+ $bill $n) $keys))
          ((right $key) (price:actions $stem $name $isInference $rest $units $bill
                         (if (gslt:member $key $keys) $keys (LCons $key $keys))))))
       (price:actions $stem $name $isInference $rest $units $bill $keys)))

; A region that sees resources can turn an unaffordable firing into
; evidence of absence. Require a rigid head outside the reserved heads.
; In (x. (x ...)) the head is a witness, even though it has no dollar.
(= (price:binder $head)
   (if (== (get-metatype $head) Symbol)
       (let $name (repr $head)
         (if (str:ends-with $name ".")
             (some (str:char-slice $name 0 (- (str:char-length $name) 1)))
             (if (== $name "lam") (some "") none)))
       none))
(= (price:rigid $mark $bound $head)
   (if (== (get-metatype $head) Expression) False
       (let $key (str:concat $head "")
         (not (or (or (gslt:member $key $bound) (str:starts-with $key $mark))
                  (or (or (str:starts-with $key "^") (str:starts-with $key "\\"))
                      (gslt:member $key (gslt:tuple-list
                        ("purse" "right" "bill" "topup" "account" "coin"
                         "*" "@" "@apply" "@rest" "@text" "await" "whenever")))))))))
(= (price:scoped (Layout $stem $mark) $text)
   (gslt:format "(account ${}id {})" $stem $text))
; A binder is an occurrence witness in any, count and a projecting
; collect. In other clauses it belongs to the atom being selected.
(= (price:pattern (Layout $stem $mark) $bound $project $term)
   (let* (($layout (Layout $stem $mark))
          ($head (if (== (get-metatype $term) Expression) (image:head $term) $term)))
     (case (if $project (price:binder $head) none)
       (((some $x)
         (if (or (== $x "account") (not (== (size-atom $term) 3)))
             (gslt:bad "a region binder must leave the account head free" $head)
             (let $body (index-atom $term 2)
               (if (not (== (price:binder (image:head $body)) none))
                   (gslt:bad "a projected pattern needs one outer binder" (image:raw $term))
                   (case (price:pattern $layout (LCons $x $bound) False $body)
                     (((gslt:bad $why $where) (gslt:bad $why $where))
                      ($inner (gslt:format "({} {})" (repr $head) $inner))))))))
        (none (if (price:rigid $mark $bound $head)
                  (price:scoped $layout (image:raw $term))
                  (gslt:bad "a pattern can see the resources" (image:replace (image:raw $term) $mark "$"))))))))

; A receiver made by a transform must stay active. Its explicit binders
; surround the same scoped clauses. An uninspected body cannot be admitted.
(= (price:receiver $layout $bound $term)
   (let $head (image:head $term)
     (if (== $head clauses) (price:body $layout $bound "clauses" (image:fields $term))
         (case (price:binder $head)
           (((some $x)
             (if (or (== $x "account") (not (== (size-atom $term) 3)))
                 (gslt:bad "a receiver binder must leave the account head free" $head)
                 (case (price:receiver $layout (LCons $x $bound) (index-atom $term 2))
                   (((gslt:bad $why $where) (gslt:bad $why $where))
                    ($inner (gslt:format "({} {})" (repr $head) $inner))))))
            (none (gslt:bad "a priced receiver needs explicit clauses" (image:raw $term))))))))
(= (price:product $layout $bound $term)
   (let $head (image:head $term)
     (if (or (== $head await) (== $head whenever))
         (if (== (size-atom $term) 3)
             (case (price:receiver $layout $bound (index-atom $term 2))
               (((gslt:bad $why $where) (gslt:bad $why $where))
                ($receiver (gslt:format "({} {})" (repr $head) $receiver))))
             (gslt:bad "a priced receiver needs explicit clauses" (image:raw $term)))
         (let $written (image:raw $term)
           (if (or (price:has $written "(await ") (price:has $written "(whenever "))
               (gslt:bad "a published receiver needs its own product" $written)
               (price:scoped $layout $written))))))
(= (price:has $text $part)
   (case (str:find $text $part) (((TextNotFound $_) False) ($_ True))))
(= (price:form $head $args)
   (case (gslt:bad-in $args)
     (((some $bad) $bad)
      (none (gslt:format "({} {})" $head (str:join " " $args))))))
(= (price:clause $layout $bound $clause)
   (let* (($kind (image:head $clause)) ($args (image:fields $clause)))
     (case $kind
       ((make (price:form "make" (map-atom $args $x (price:product $layout $bound $x))))
        (count (let* ((($n $p) $args) ($number (repr $n)) ($pattern (price:pattern $layout $bound True $p)))
                 (price:form "count" ($number $pattern))))
        (collect (case $args
                   ((($p $rows) (let* (($pat (price:pattern $layout $bound True $p)) ($output (repr $rows)))
                                 (price:form "collect" ($pat $output))))
                    (($p) (let $pat (price:pattern $layout $bound False $p) (price:form "collect" ($pat)))))))
        ($_ (if (gslt:member $kind (gslt:tuple-list (take read absent any query)))
                (price:form (repr $kind) (map-atom $args $x (price:pattern $layout $bound (== $kind any) $x)))
                (if (gslt:member $kind (gslt:tuple-list (tell check fresh))) (image:raw $clause)
                    (gslt:bad "a price needs the clause's access to the space" $kind))))))))
(= (price:body $layout $bound $head $clauses)
   (price:form $head (map-atom $clauses $c (price:clause $layout $bound $c))))

(= (price:input $clause)
   (let $kind (image:head $clause)
     (and (or (== $kind take) (== $kind read)) (> (size-atom $clause) 2))))
; Resource tuples must have fixed positions. In particular a declaration
; that makes the account head an unordered collection would let the
; identifier match the body. Quoted constructor labels are distinct.
(= (price:header $kind $form)
   (if (or (or (== $form (image:node step one)) (== $form (image:node space multiset)))
           (== $kind normal-cancel))
       (image:raw $form)
       (if (gslt:member $kind (gslt:tuple-list (native-binder collection normal-carrier)))
           (let $name (index-atom $form 2)
             (if (gslt:member $name (gslt:tuple-list (account purse right bill topup)))
                 (gslt:bad "a declaration changes a resource head" $name)
                 (image:raw $form)))
           (gslt:bad "prices act on one-step multiset transforms" (image:raw $form)))))
(= (price:transform (Layout $stem $mark) $policy $form)
   (let $kind (image:head $form)
     (if (== $kind transform)
         (let* (($fields (image:fields $form)) (($label $clauses) (decons-atom $fields))
                ($name (image:label $mark $label))
                ($inputs (map-atom $clauses $c (price:input $c))))
           (if (not (gslt:member True (gslt:tuple-list $inputs)))
               (gslt:bad "a priced transform needs an account-bearing input" $name)
               (let* (($isInference (price:inference $label $clauses))
                      ($actions (price:actions $stem $name $isInference $policy 0 0 LNil))
                      ($inside (map-atom $clauses $c (price:clause (Layout $stem $mark) LNil $c))))
                 (case (gslt:bad-in $inside)
                   (((some (gslt:bad $why $where)) (gslt:bad $why ($name $where)))
                    (none (gslt:format "(transform {} {}{})" (image:raw $label) (str:join " " $inside) $actions)))))))
         (price:header $kind $form))))
(= (price:program $rules $frames $text $policy)
   (let* (($stem (image:unused (str:concat $text (repr $policy)) "price_"))
          ($mark (str:concat $stem "variable_"))
          ($forms (image:read $text $mark))
          ($entries (gslt:tuple-list (map-atom $forms $f
                    (if (== (image:head $f) transform) (image:label $mark (index-atom $f 2)) $f)))))
     (case (if (gslt:member (image:node step one) $entries) (price:validate $policy $entries False)
               (gslt:invalid "prices require a single firing per step" $rules))
       (((Ok $purse)
         (let $lines (map-atom $forms $f (price:transform (Layout $stem $mark) $policy $f))
           (case (gslt:bad-in $lines)
             (((some (gslt:bad $why $where)) (gslt:invalid $why $where))
              (none (let* (($body (image:replace (str:join "\n" $lines) $mark "$"))
                           ($extra (if $purse (price:credit (str:concat $stem "topup")) "")))
                      (Compiled (+ $rules (if $purse 1 0)) $frames (gslt:format "{}\n{}" $body $extra))))))))
        ($bad $bad)))))
