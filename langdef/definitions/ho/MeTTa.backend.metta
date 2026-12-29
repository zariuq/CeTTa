; Boundary between the typed operations of the definitions and MeTTa-IL.
; One store per document. Setup and the guest's observations are separate.
!(import! &self "../../../lib/metta_il.metta")
!(import! &self (library syntax))

; Bind at the Space where applications are resolved. An equation belongs
; to this document only. Its operands are evaluated in the calling space
; and its selected operation runs in the separate MeTTa-IL space.
(= (guest:load $path)
   (guest:instantiate (guest:plan (mil:load-module $path "Instructions" LNil))))

; The engine owes one completion envelope, even for an empty answer bag.
; Finish that computation before creating or mutating a document space.
; A checked image can serve several documents without sharing their edits.
(= (guest:plan $program)
   (case (collapse (mil:infer $program 5000 bindings ()))
     ((((MilCompleteV1 $rows $stats))
       (if (== $rows ()) (GuestIncomplete no-bindings)
           (let* (($methods (map-atom $rows $row (guest:method $row)))
                  ($keys (map-atom $methods $m (guest:key $m)))
                  ($n (size-atom $rows)))
             (if (and (== (size-atom $methods) $n)
                      (== (size-atom (unique-atom $keys)) $n))
                 (let $inactive (guest:inactive $program $keys)
                   (GuestImage $program $methods $inactive))
                 (GuestIncomplete ambiguous-methods)))))
      (($status) $status)
      ($other (GuestIncomplete $other)))))

(= (guest:key (Method $mode $word $ports $body))
   (let $n (size-atom $ports) (key $word $n)))

(= (guest:names $program $sort)
   (let $items (mil:program-ir $program)
     (collapse (let (mil:ctor $name $sort ()) (superpose $items) $name))))

; A method may disappear while its word remains in the signature.
; In a space with a host arithmetic primitive that word must stay data.
(= (guest:inactive $program $keys)
   (let* (($words (guest:names $program "Name"))
          ($tags (guest:names $program "Numeric")))
     (collapse
       (let* (($tag (superpose $tags)) ($op (guest:operator $tag)))
         (if (is-expr $op) (empty)
             (let $name (str:symbol->string $op)
               (if (and (is-member $name $words) (not (is-member (key $name 2) $keys)))
                   $op (empty))))))))

; The checked projection has already opened the binders. Number their
; positions only at this interface. The modes and slot references remain
; separate, so permutation and sharing are observable in the plan.
(= (guest:method (($mode) ($name) $ports $body))
   (let* (($modes (guest:modes $ports))
          ($action (guest:action $body)))
     (Method $mode $name $modes $action)))
(= (guest:modes ("end-ports")) ())
(= (guest:modes ("ValuePort" $tail)) (cons-atom strict (guest:modes $tail)))
(= (guest:modes ("SyntaxPort" $tail)) (cons-atom held (guest:modes $tail)))
(= (guest:modes ("DelayedPort" $tail)) (cons-atom delayed (guest:modes $tail)))
(= (guest:modes ("StepPort" $tail)) (cons-atom step (guest:modes $tail)))
(= (guest:action (cons $op $fields))
   (cons-atom $op (map-atom $fields $field (guest:field $field))))
(= (guest:field $field)
   (case $field
     ((("port-a") 0)
      (("NextPort" $i) (+ 1 (guest:field $i)))
      ($constant $constant))))

; Some evaluation profiles union a space equation's results with the
; builtin's. Test the actual dispatch law before using this representation.
(= (guest:exclusive)
   (let* (($s (new-space))
          ($_ (add-atom $s (= (+ $x $y) (owned $x $y)))))
     (== (collapse (eval (+ 1 2) $s)) ((owned 1 2)))))

(= (guest:instantiate $image)
   (case $image
     (((GuestImage $program $methods $inactive)
       (let* (((Method $mode $name $ports $action) (car-atom $methods))
              ($dialect (case $mode (("eager" petta) ("directed" he) ($other unknown))))
              ($code (new-space))
              ($index (new-space))
              ($id (mil:meta-prog-id (mil:program-meta $program)))
              ($env (GuestSpace $dialect $code $index $id))
              ($_ (add-atom $index (source $program))))
         (if (== $dialect unknown) (GuestUnbound $mode)
             (if (guest:exclusive)
                 (let $_m (map-atom $inactive $op
                            (let $_i (add-atom $index (binding $op 2 inactive))
                              (add-atom $code (= ($op $x $y) (quote ($op $x $y))))))
                   (guest:install $env $mode $methods))
                 (GuestIncomplete nonexclusive-builtins)))))
      ($other $other))))

(= (guest:install $env $mode ()) $env)
(= (guest:install (GuestSpace $d $code $index $id) $mode (cons (Method $m $name $ports $body) $more))
   (let* (($h (str:string->symbol $name))
          ($n (size-atom $ports))
          ($ok (if (and (== $m $mode) (== (guest:lookup $index $h $n) unbound))
                   (let $_ (add-atom $index (binding $h $n (Call $ports $body)))
                     (guest:bind $d $code $index &self $h $ports $body))
                   (GuestAmbiguous $h $n))))
     (if (== $ok true)
         (guest:install (GuestSpace $d $code $index $id) $mode $more)
         $ok)))

(= (guest:lookup $index $h $n)
   (if (or (is-var $h) (is-expr $h)) unbound
       (case (match $index (binding $h $n $call) $call)
         ((Empty unbound) ($method $method)))))

(= (guest:operator $tag)
   (case $tag
     (("sum-op" +) ("diff-op" -) ("product-op" *) ("quot-op" /) ("mod-op" %)
      ("less-op" <) ("equal-op" ==) ("greater-op" >) ("at-most-op" <=) ("at-least-op" >=)
      ($unknown (GuestUnbound $unknown)))))

(= (guest:bind $d $code $index $host $h $ports $body)
   (case (Call $ports $body)
     (((Call (strict strict) ("Compute" ($tag) 0 1))
       (let $op (guest:operator $tag)
         (if (is-expr $op) $op
             (guest:bind-number $code $host $h $d $op))))
      ((Call (strict strict) ("Compute" $n $a $b))
       (add-atom $code (= ($h $x $y) (eval (guest:general $d $index $h $x $y) $host))))
      ((Call $modes ("Compute" $n $a $b)) (GuestIncomplete (operand-demand $h $modes)))
      ((Call (strict) ("KindOf" 0))
       (add-atom $code (= ($h $x) (eval (guest:kind $code (quote $x)) $host))))
      ($other true))))

; PeTTa registers a function at a definition, never at a type declaration.
; A private document has its own definitions, even when the host only
; knows the symbol. Look up the current space on each unresolved name.
(: guest:kind (-> %Undefined% %Undefined% %Undefined%))
(= (guest:kind $space $atom)
   (let $t (get-metatype $atom)
     (if (== $t Symbol)
         (case (once (match $space (= $lhs $rhs)
                       (if (mil-core:is-nonempty-expr $lhs)
                           (if (== (car-atom $lhs) $atom) known (empty))
                           (empty))))
           ((known Grounded) (Empty Symbol)))
         $t)))

; Resolve the operation once. Its inputs are already values, including
; lists with callable heads. Deconstruct the service result at the caller
; and cross back to the host for error handling only on the error path.
; PeTTa equality also accepts closures and other non-numeric values.
(= (guest:bind-number $code $host $h $d $op)
   (if (== $d petta)
       (if (== $op ==)
           (add-atom $code (= ($h $x $y) (eval ($op (quote $x) (quote $y)) $host)))
           (add-atom $code (= ($h $x $y)
             (case (eval (mil:arith:eval $d $op (quote ($x $y))) $host)
               (((MilValV1 $value) $value)
                ((MilErrV1 $why $detail) (eval ($op (quote $x) (quote $y)) $host))
                ($status $status))))))
       (add-atom $code (= ($h $x $y)
         (case (eval (mil:arith:eval $d $op (quote ($x $y))) $host)
           (((MilValV1 $value) $value)
            ($issue (eval (guest:issue $d $op (quote $x) (quote $y) (quote $issue)) $host))))))))

; Re-enter the checked judgment for non-positional templates. Retain the
; original program even when another document rebinds the same symbol.
(= (guest:general $d $index $h $x $y)
   (let* (($p (match $index (source $prog) $prog))
          ($name (str:symbol->string $h))
          ($result (mil:infer $p 5000 applyPair (($name) ("port-a") ("NextPort" ("port-a"))))))
     (case $result
       (((MilCompleteV1 ($body) $stats)
         (let* ((("Compute" ($tag) $a $b) (guest:action $body))
                ($op (guest:operator $tag))
                ($left (guest:port $a $x $y))
                ($right (guest:port $b $x $y)))
           (if (is-expr $op) $op (guest:number $d $op ($left $right)))))
        ($other $other)))))
(= (guest:port 0 $x $y) $x)
(= (guest:port 1 $x $y) $y)

; Use the compiled document reader. Each form has its own variables.
; Comments outside strings disappear before anything reaches the space.
(= (guest:read $text) (syntax:read-in "sexpr" $text))
(= (guest:source $env $text)
   (guest:document $env $text (guest:read $text)))
(= (guest:document (GuestSpace $d $code $index $id) $text $raw)
   (if (mil-core:has-head $raw Syntax:Fault) (GuestIncomplete $raw)
       (let $forms (if (is-expr (str:find $text "&self")) $raw (guest:resolve $code $raw))
         (guest:forms (GuestSpace $d $code $index $id) $forms))))

; Resolve the reader's space token even in stored equation bodies. A
; string containing the token is data and variable identity is retained.
(: guest:resolve (-> %Undefined% Atom %Undefined%))
(= (guest:resolve $space $atom)
   (if (is-var $atom) (quote $atom)
       (if (is-expr $atom)
           (map-atom $atom $item (guest:resolve $space $item))
           (if (== $atom &self) $space (quote $atom)))))
(= (guest:forms $env ()) ())
(= (guest:forms (GuestSpace $d $code $index $id) (cons $h $tail))
   (let $env (GuestSpace $d $code $index $id)
     (if (== $h !)
         (let* ((($q $rest) (decons-atom $tail))
                ($bag (guest:observe $env $q))
                ($stop (if (and (== $d he) (not (== $bag ())))
                           (mil-core:has-head (car-atom $bag) Error) false))
                ($more (if $stop () (guest:forms $env $rest))))
           (cons-atom $bag $more))
         (let $_ (add-atom $code $h) (guest:forms $env $tail)))))

; HE's report and after rules act on one answer bag. Keep errors only
; when no alternative succeeds. A collected bag lives inside one answer.
(: guest:observe (-> %Undefined% Atom %Undefined%))
(= (guest:observe (GuestSpace $d $code $index $id) $q)
   (let $bag (collapse (guest:enter (GuestSpace $d $code $index $id) $q))
     (if (== $d petta) $bag
         (let $values (collapse (let $v (superpose $bag)
                                  (if (or (== $v Empty) (mil-core:has-head $v Error))
                                      (empty) (quote $v))))
           (if (== $values ())
               (collapse (let $v (superpose $bag)
                           (if (mil-core:has-head $v Error) (quote $v) (empty))))
               $values)))))

; Retain the whole application in one search frame. In particular a
; choice made in the head can bind variables read by the caller's tail.
(: guest:enter (-> %Undefined% Atom %Undefined%))
(= (guest:enter (GuestSpace $d $code $index $id) $form)
   (if (mil-core:is-nonempty-expr $form)
       (let* ((($h $args) (decons-atom $form))
              ($call (guest:lookup $index $h (size-atom $args))))
         (case $call
           (((Call (held) ("RereadCode" 0))
             ; EvalOf rereads its held operand once. A written quote
             ; therefore yields syntax. A caller can pass that syntax
             ; as an already bound value for execution.
             (let ($a) $args (eval $a $code)))
            ((Call (held) ("ReduceCode" 0))
             (let ($a) $args
               (if (mil-core:is-nonempty-expr $a)
                   (guest:reduce $code $a)
                   (eval $form $code))))
            ((Call (held) ("OneStep" 0)) (let ($a) $args (guest:one $code $index $a)))
            ((Call (held) ("Quoted" 0)) (quote $form))
            ((Call (held) ("HoldCode" 0)) (let ($a) $args (quote $a)))
            ((Call (delayed) ("Gather" 0))
             (let ($a) $args (guest:observe (GuestSpace $d $code $index $id) $a)))
            ((Call (held held) ("MakeCons" 0 1))
             (let ($a $b) $args (cons-atom $a $b)))
            ((Call (step held held) ("ContinueWith" 0 1 2))
             (let ($a $x $body) $args (eval (chain $a $x $body) $code)))
            ((Call (strict held delayed) ("LookupRows" 0 1 2))
             (let ($s $pat $out) $args (eval (match $s $pat $out) $code)))
            ((Call (strict held) ("InsertRow" 0 1))
             (let* ((($s $row) $args) ($added (eval (add-atom $s $row) $code)))
               (if (== $d he) () $added)))
            ((Call (strict held) ("EraseMatches" 0 1))
             (let ($s $row) $args (eval (remove-atom $s $row) $code)))
            ((Call (strict held) ("EraseOne" 0 1))
             (let* ((($s $row) $args) ($space (eval $s $code)))
               (guest:erase-one $space $row)))
            ($other (eval $form $code)))))
       (eval $form $code)))

; ReduceWritten evaluates operands once before making a single reduction.
; Quoting the assembled call passes those values to ReducePassed intact,
; including expressions with callable heads and each choice's bindings.
(: guest:arguments (-> %Undefined% Atom %Undefined%))
(= (guest:arguments $s ()) ())
(= (guest:arguments $s (cons $arg $rest))
   (let* (($value (eval $arg $s)) ($vs (guest:arguments $s $rest)))
     (cons-atom $value $vs)))
(: guest:reduce (-> %Undefined% Atom %Undefined%))
(= (guest:reduce $s (cons $head $args))
   (let* (($vs (guest:arguments $s $args))
          ($call (cons-atom $head $vs)))
     (eval (let $f (quote $call) (reduce $f)) $s)))

; A unifying take can pick an open head such as ($h 1) ahead of (tok 1).
; Select one occurrence by exact identity, using a fresh private handle
; as its name inside the transaction. Only the deletion is published.
(: guest:erase-one (-> %Undefined% Atom %Undefined%))
(= (guest:erase-one $space $row)
   (if (not (_minimal-space-contains-exact $space $row)) ()
       (let $slot (new-space)
         (transaction
           (if (__cetta_lib_space_replace_first $space $row $slot)
               (let $_ (remove-atom $space $slot 1) ())
               (GuestIncomplete exact-removal))))))

; One HE step exposes a user equation's result as syntax. Installed
; arithmetic equations are the implementation of a single operation.
(: guest:one (-> %Undefined% %Undefined% Atom %Undefined%))
(= (guest:one $code $index $form)
   (if (mil-core:is-nonempty-expr $form)
       (case (guest:lookup $index (car-atom $form) (- (size-atom $form) 1))
         (((Call (strict strict) ("Compute" $n $a $b)) (eval $form $code))
          (inactive (quote $form))
          ($other (case (match $code (= $form $rhs) (found $rhs))
                    (((found $body) (quote $body))
                     (Empty (quote $form)))))))
       (quote $form)))

(= (guest:number $d $op ($a $b))
   (case (mil:arith:eval $d $op (quote ($a $b)))
     (((MilValV1 $value) $value)
      ($issue (guest:issue $d $op $a $b $issue)))))

; Preserve the first failed operand of a strict primitive.
(= (guest:issue $d $op $a $b $answer)
   (if (mil-core:has-head $a Error) $a
       (if (mil-core:has-head $b Error) $b
           (case $answer
             (((MilErrV1 BadArgType $detail)
               (if (== $op ==) (mil-arith:dialect-bool $d (== $a $b))
                   (guest:bad-argument $d $op $a $b)))
              ((MilErrV1 DivisionByZero $args) (guest:division-zero $d $op $a $b))
              ($other $other))))))

(= (guest:division-zero he $op $a $b) (quote (Error ($op $a $b) DivisionByZero)))
(= (guest:division-zero petta $op $a $b) ($op $a $b))
(= (guest:bad-argument petta $op $a $b) ($op $a $b))
(= (guest:type $x) (if (is-space $x) SpaceType (get-type $x)))
(= (guest:bad-argument he $op $a $b)
   (let $type (guest:type $a)
     (if (== $type Number)
         (guest:bad-number $op $a $b 2 (guest:type $b))
         (guest:bad-number $op $a $b 1 $type))))
(= (guest:bad-number $op $a $b $index $type)
   (quote (Error ($op $a $b) (BadArgType $index Number $type))))
