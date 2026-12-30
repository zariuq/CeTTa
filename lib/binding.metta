; Terms with binders, for programs that compute with them.
;
; (binding:scope BODY) binds one variable in BODY, which is written there as
; (idx N): N counts the scopes between the variable and its binder. Two
; terms that differ only in the names of their bound variables are the same
; expression, so == and matching compare them. A variable that is free for
; a while is a name, (binding:name LEVEL SORT).
;
; Every other expression is data. Nothing here knows a language.

!(import! &self (library str))

(= (binding:signature) (AbtSignatures (AbtSignature binding:scope (Fields body) (Bind1 body))))

; The body of a scope with TERM in the place of its variable. TERM can have
; variables of the scopes around it.
(= (binding:at (binding:scope $body) $term)
   (let $signature (binding:signature) (__cetta_abt_subst $signature 0 $term $body)))

; TERM as it is written under COUNT more scopes.
(= (binding:deeper $count $term)
   (let $signature (binding:signature) (__cetta_abt_shift $signature $count 0 $term)))

; The scope that binds NAME in TERM. binding:at gives TERM back.
(= (binding:close $name $term)
   (let* (($signature (binding:signature)) ($body (__cetta_abt_close $signature $name $term)))
     (binding:scope $body)))

; Whether TERM is free of NAME.
(= (binding:without $name $term)
   (let* (($signature (binding:signature)) ($body (__cetta_abt_close $signature $name $term)))
     (== (binding:key $body) (binding:key $term))))

; Whether every variable of TERM has its binder inside TERM.
(= (binding:closed $term)
   (let $signature (binding:signature) (__cetta_abt_scope_check $signature 0 $term)))

; Whether two terms are the same up to the names of their bound variables.
(= (binding:same $left $right) (== (binding:key $left) (binding:key $right)))

; Whether TERM can come from outside: no variable is loose and no name is open.
(= (binding:plain $term) (if (binding:closed $term) (not (binding:named $term)) False))
(= (binding:named $term)
   (case $term
     (((binding:name $level $sort) True)
      ($other (if (== (get-metatype $other) Expression) (binding:any-named $other) False)))))
(= (binding:any-named $terms)
   (if (== $terms ()) False
       (let ($first $rest) (decons-atom $terms)
         (if (binding:named $first) True (binding:any-named $rest)))))

; HE answers a call that no equation takes with the call. As an answer of a
; judgment it is none.
(= (binding:answered $function $result)
   (if (and (== (get-metatype $result) Expression) (not (== $result ())))
       (let ($head $rest) (decons-atom $result)
         (if (== (binding:key $head) (binding:key $function)) (empty) $result))
       $result))

; ---- terms with names ----
; Texts and transforms name a bound variable: (x. BODY) with x in BODY.
; binding:without-names makes scopes of such terms, binding:with-names writes
; scopes with the names v1, v2 and so on.
(= (binding:without-names $term) (binding:unnamed () $term))
(= (binding:unnamed $names $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) ()
           (let* ((($head $rest) (decons-atom $term)) ($name (binding:named-by $head $rest)))
             (if (== $name ()) (binding:all-unnamed $names $term)
                 (let* ((($body) $rest) ($now (cons-atom $name $names)) ($inner (binding:unnamed $now $body))) (binding:scope $inner)))))
       (binding:place $names 0 $term)))
(= (binding:all-unnamed $names $terms)
   (if (== $terms ()) ()
       (let* ((($first $rest) (decons-atom $terms)) ($here (binding:unnamed $names $first)) ($more (binding:all-unnamed $names $rest)))
         (cons-atom $here $more))))
; The variable that HEAD binds if it stands before one term, or ().
(= (binding:named-by $head $rest)
   (if (== (get-metatype $head) Symbol)
       (let* (($text (repr $head)) ($length (str:char-length $text)))
         (if (and (str:ends-with $text ".") (and (> $length 1) (== (size-atom $rest) 1)))
             (let $name (str:char-slice $text 0 (- $length 1)) (str:string->symbol $name)) ()))
       ()))
(= (binding:place $names $n $term)
   (if (== $names ()) $term
       (let ($name $more) (decons-atom $names) (if (== (binding:key $name) (binding:key $term)) (idx $n) (binding:place $more (+ $n 1) $term)))))
(= (binding:with-names $term) (binding:renamed 0 $term))
(= (binding:renamed $depth $term)
   (case $term
     (((binding:scope $body)
       (let* (($now (+ $depth 1)) ($name (binding:name-at $now)) ($text (str:concat $name ".")) ($head (str:string->symbol $text)) ($inner (binding:renamed $now $body)))
         ($head $inner)))
      ((idx $n) (let* (($at (- $depth $n)) ($name (binding:name-at $at))) (str:string->symbol $name)))
      ($other
       (if (== (get-metatype $other) Expression) (binding:all-renamed $depth $other) $other)))))
(= (binding:name-at $depth) (let $number (repr $depth) (str:concat "v" $number)))
(= (binding:all-renamed $depth $terms)
   (if (== $terms ()) ()
       (let* ((($first $rest) (decons-atom $terms)) ($here (binding:renamed $depth $first)) ($more (binding:all-renamed $depth $rest)))
         (cons-atom $here $more))))
