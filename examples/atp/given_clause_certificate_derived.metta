; The writer of given_clause_certificate.metta, derived from the language
; definition of the resolution input.
;
; The certificate writes each clause of the prover's form as a term of the
; definition (fo-resolution:literals-cons ...).  given_clause_certificate.metta
; does this with one equation per constructor.  Here nothing is written per
; constructor: the writer is the inverse of the fold of
; given_clause_tptp_derived.metta, which reads a term of the definition into
; the prover's form by the definition's rows and one image per constructor.
; To write a value at a sort, each constructor of that sort is tried: its
; image, read backwards against the value, gives the image of each field
; (img:arg I) or the field as written (img:raw I); each field is then
; written at its own sort, and a field of a builtin carrier is taken as it
; is.  A value no constructor's image fits, or that two fit, is not written.
; A variable of the certificate's named form is (gcc:var IDENTITY), which
; the image (img:variable (img:raw 1)) gives back as its identity.  A
; literal's image (img:literal SIGN ATOM WRITTEN) is read back as its sign
; and atom: the truth values and $distinct that the fold reads in the written
; atom have no inverse here, and the certificate's producer refuses a problem
; that holds them.
;
;   (gccd:written SORT VALUE)    the term of sort SORT whose image is VALUE,
;                                or (NotWritten SORT VALUE)
;   (gcc:certify-by derived ...) given_clause_certificate.metta's certificates
;                                with every term written here

!(import! &self ./given_clause_tptp_derived.metta)

(= (gcc:write-literals derived $named) (gccd:written "Literals" $named))
(= (gcc:write-term derived $term) (gccd:written "Term" $term))

(= (gccd:written $sort $value)
   (let $all (collapse (gccd:write $sort $value))
     (if (== (size-atom $all) 1) (car-atom $all) (NotWritten $sort $value))))

(= (gccd:write $sort $value)
   (case (match &self (gctd:carrier $sort $carrier) $carrier)
     ((CarrierBuiltinString (if (== (get-type $value) String) $value (empty)))
      (CarrierBuiltinInt (if (== (get-type $value) Number) $value (empty)))
      (CarrierAst (gccd:write-node $sort $value))
      ($other (empty)))))
(= (gccd:write-node $sort $value)
   (match &self (gctd:constructor $label $sort $sorts)
     (let $template (match &self (gctd:image $label $image) $image)
       (let $fields (gccd:unimage $template $value)
         (let $written (gccd:fields $sorts $fields 1) (cons-atom $label $written))))))

; The fields at their sorts: a field read as written is kept, a field's
; image is written at the field's sort.
(= (gccd:fields $sorts $fields $index)
   (if (== $sorts ()) ()
       (let ($sort $more) (decons-atom $sorts)
         (let $value (gccd:field $sort $fields $index)
           (let $next (+ $index 1)
             (let $rest (gccd:fields $more $fields $next) (cons-atom $value $rest)))))))
(= (gccd:field $sort $fields $index)
   (case (gccd:find $fields $index)
     (((Raw $value) $value)
      ((Image $value) (gccd:write $sort $value))
      ($none (empty)))))
(= (gccd:find $fields $index)
   (if (== $fields ()) Unbound
       (let ($first $rest) (decons-atom $fields)
         (case $first
           (((Raw $i $value) (if (== $i $index) (Raw $value) (gccd:find $rest $index)))
            ((Image $i $value) (if (== $i $index) (Image $value) (gccd:find $rest $index))))))))

; ------------------------------------------------- images read backwards --
(= (gccd:unimage (img:arg $index) $value) ((Image $index $value)))
(= (gccd:unimage (img:raw $index) $value) ((Raw $index $value)))
(= (gccd:unimage (img:nil) $value) (if (== $value ()) () (empty)))
(= (gccd:unimage (img:text $text) $value) (if (== $value $text) () (empty)))
(= (gccd:unimage (img:cons $head $tail) $value)
   (if (gccd:pair? $value)
       (let ($first $rest) (decons-atom $value)
         (let $a (gccd:unimage $head $first)
           (let $b (gccd:unimage $tail $rest) (gccd:concat $a $b))))
       (empty)))
(= (gccd:unimage (img:node $name $field) $value)
   (if (gccd:sized? $value 2)
       (let ($head $rest) (decons-atom $value)
         (if (== $head $name) (gccd:unimage $field (car-atom $rest)) (empty)))
       (empty)))
(= (gccd:unimage (img:node $name $left $right) $value)
   (if (gccd:sized? $value 3)
       (let ($head $rest) (decons-atom $value)
         (if (== $head $name)
             (let ($x $more) (decons-atom $rest)
               (let $a (gccd:unimage $left $x)
                 (let $b (gccd:unimage $right (car-atom $more)) (gccd:concat $a $b))))
             (empty)))
       (empty)))
; F applied to its arguments: the symbol alone when there are none.
(= (gccd:unimage (img:apply $function $arguments) $value)
   (if (== (get-metatype $value) Symbol)
       (let $a (gccd:unimage $function $value)
         (let $b (gccd:unimage $arguments ()) (gccd:concat $a $b)))
       (if (gccd:pair? $value)
           (let ($head $rest) (decons-atom $value)
             (if (== (get-metatype $head) Symbol)
                 (if (== $rest ()) (empty)
                     (let $a (gccd:unimage $function $head)
                       (let $b (gccd:unimage $arguments $rest) (gccd:concat $a $b))))
                 (empty)))
           (empty))))
; A name: a kind's text, then the symbol's own text.
(= (gccd:unimage (img:symbol $kind $text) $value)
   (if (== (get-metatype $value) Symbol)
       (let $spelling (str:symbol->string $value)
         (let $prefix (match &self (gctd:image $label (img:text $p)) $p)
           (if (str:starts-with $spelling $prefix)
               (let $own (str:codepoint-slice $spelling (str:codepoint-count $prefix) (str:codepoint-count $spelling))
                 (let $a (gccd:unimage $kind $prefix)
                   (let $b (gccd:unimage $text $own) (gccd:concat $a $b))))
               (empty))))
       (empty)))
(= (gccd:unimage (img:number $kind $text) $value)
   (if (gccd:sized? $value 2)
       (let ($head $rest) (decons-atom $value)
         (if (== $head tptp-number)
             (let $a (gccd:unimage $kind (fo-resolution:number-integer))
               (let $b (gccd:unimage $text (car-atom $rest)) (gccd:concat $a $b)))
             (empty)))
       (empty)))
(= (gccd:unimage (img:literal $sign $atom $written) $value)
   (if (gccd:sized? $value 2)
       (let ($head $rest) (decons-atom $value)
         (if (== $head $sign) (gccd:unimage $atom (car-atom $rest)) (empty)))
       (empty)))
(= (gccd:unimage (img:variable $identity) $value)
   (if (gccd:sized? $value 2)
       (let ($head $rest) (decons-atom $value)
         (if (== $head gcc:var) (gccd:unimage $identity (car-atom $rest)) (empty)))
       (empty)))

(= (gccd:pair? $value)
   (if (== (get-metatype $value) Expression) (if (== $value ()) False True) False))
(= (gccd:sized? $value $n)
   (if (== (get-metatype $value) Expression) (== (size-atom $value) $n) False))
(= (gccd:concat $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $rest) (decons-atom $xs) (let $zs (gccd:concat $rest $ys) (cons-atom $x $zs)))))
