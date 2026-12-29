; A computed premise has a fresh allowance for each path. The continuation
; after a successful exchange or proper step passes the remainder along
; that path. Constructor descent and the zero-step answer cost no steps.
; At the boundary, attempt the outgoing edge and mark it pending only if
; the edge can actually be made. A dead end remains a dead end.

(= (proof-bound:path $op)
   (gslt:member $op (gslt:tuple-list (convert representative join-at walk walk-raw path-to path-raw compatible-walk))))
(= (proof-bound:arguments $fields)
   (let $body (map-atom $fields $a (image:raw $a))
     (str:join " " $body)))
(= (proof-bound:call $term)
   (case $term
     (((image:node @ $call) (image:head $call))
      ($other none))))
(= (proof-bound:rewrite (PathBound $op $target $prefix) $units $term)
   (let $raw (image:raw $term)
     (if (and (== (get-metatype $term) Expression) (price:has $raw $prefix))
         (if (== (proof-bound:call $term) $op)
             (if (== $units none) "(@ (pending))"
                 (let $call (index-atom $term 2)
                   (gslt:format "(@ ({} {} {}))" $target $units (proof-bound:arguments (image:fields $call)))))
             (let* (($path (PathBound $op $target $prefix))
                    ($parts (map-atom $term $x (proof-bound:rewrite $path $units $x))))
               (gslt:format "({})" (str:join " " (cdr-atom $parts)))))
         $raw)))
(= (proof-bound:actions $path $units $clauses)
   (let $parts (map-atom $clauses $c (proof-bound:rewrite $path $units $c))
     (str:join " " $parts)))

(= (proof-bound:rule $stem $label $op $call $clauses)
   (let* (($args (proof-bound:arguments (image:fields $call)))
          ($target (str:concat $stem (repr $op)))
          ($prefix (gslt:format "(@ ({} " (repr $op)))
          ($original (proof-bound:arguments $clauses))
          ($r (gslt:format "${}block" $stem))
          ($t (gslt:format "${}tail" $stem)))
     (if (price:has $original $prefix)
         (let* (($path (PathBound $op $target $prefix))
                ($name (gslt:format "{}pending.{}" $stem $label))
                ($body (proof-bound:actions $path (price:pop $r $t) $clauses))
                ($cut (proof-bound:actions $path none $clauses)))
           (Line 1 0 (gslt:format "(transform {} (take ({} {} {})) {})\n(transform {} (take ({} spent {})) {})"
             (image:raw $label) $target (price:block $r $t) $args $body
             (repr $name) $target $args $cut)))
         (Line 0 0 (gslt:format "(transform {} (take ({} {} {})) {})"
                     (image:raw $label) $target $t $args $original)))))

; A local context adds an argument to the path. Separate entry
; patterns also preserve the public form without the context.
(= (proof-bound:slots $n)
   (if (== $n 0) "" (gslt:format " $a{}{}" $n (proof-bound:slots (- $n 1)))))
(= (proof-bound:ports $term)
   (if (== (image:head $term) transform)
       (let* (($fields (image:fields $term))
              (($label $body) (decons-atom $fields)))
         (case (car-atom $body)
           (((image:node take $call)
             (let $op (image:head $call)
               (if (proof-bound:path $op)
                   (LCons ($op (- (size-atom $call) 2)) LNil) LNil)))
            ($other LNil))))
       LNil))
(= (proof-bound:entry $stem $units LNil) "")
(= (proof-bound:entry $stem $units (LCons ($op $arity) $rest))
   (let* (($name (gslt:format "{}{}.{}" $stem (repr $op) $arity))
          ($slots (proof-bound:slots $arity)))
     (gslt:format "(transform {} (take ({}{})) (make ({}{} {}{})))\n{}"
       (repr $name) (repr $op) $slots $stem (repr $op) $units $slots (proof-bound:entry $stem $units $rest))))
