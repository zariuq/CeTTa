; Which axioms a declaration of a file of Lean rests on.
;
; The receiver (Axioms TO) hears what the reader of such files says (lean_statements), and passes
; it on to the receiver TO: to Nobody, or to one that checks the file. What is published as C
; cites other declarations, and these rest on what they cite. A file has them in this order, so it
; is known what C rests on as soon as C is published.
;
; An axiom rests on itself and on what its type cites. What the file marks as unsafe or partial is
; proved by nothing either, so it stands beside the axioms. A declaration of types is one: its
; types, constructors and recursors all rest on the same.
!(import! &self "lean_statements.metta")

; The answer for the constant that is written like this, when the file is read:
;   (Rests NAME AXIOMS)   the constant NAME rests on these axioms
;   (NotDeclared NAME)    the file declares no such constant
(= (axioms:of $name)
   (case (collapse (let* (($c (axioms:constant)) ($spelled (statement:spelled $c)))
                     (if (== $spelled $name) $c (empty))))
     ((() (NotDeclared $name)) ((cons $c ()) (axioms:answer $c)))))
; The same for each constant of the file.
(= (axioms:all) (let $c (axioms:constant) (axioms:answer $c)))
(= (axioms:constant)
   (let ($c $what) (match &statement:constants (Stands $c $what) ($c $what))
     (if (== $what Unknown) (empty) $c)))
(= (axioms:answer $c)
   (let* (($d (case (statement:standing $c) (((cons $_kind (cons $d $_place)) $d) ($_ $c))))
          ($name (statement:spelled $c)) ($names (axioms:spelled (axioms:at (of in $d)))))
     (Rests $name (msort $names))))
(= (axioms:spelled $names)
   (case $names
     ((() ())
      ((cons (of in $c) $more)
       (let* (($name (statement:spelled $c)) ($others (axioms:spelled $more)))
         (cons $name $others))))))

; What is known of the names and of the entries so far:
;   (Rests X NAMES)   X is what a declaration is published as, or an entry that cites something,
;                     and NAMES are such names, each of them once
; and the name that was published last. What is said after it belongs to the same declaration.
!(bind! &axioms:known (new-space))
!(bind! &axioms:last (new-state none))
(= (statement:tell (Axioms $to) $sentence)
   (let $_told (statement:tell $to $sentence)
     (case $sentence
       (((begin) (remove-atom &axioms:known (Rests $_x $_names)))
        ((terms in $_first $_entries) true)
        ((terms $table $first $entries) (axioms:entries $table $first $entries))
        ((publish $c $s) (axioms:publish $c $s))
        ((signature $s) (axioms:more (axioms:at-all (axioms:at $s))))
        ((also $s) (axioms:more (axioms:at-all (axioms:at $s))))
        ((assumes $c $s $_ps $_t) (let $_issued (axioms:publish $c $s) (axioms:more ($c))))
        ($_ true)))))
(= (statement:computed (Axioms $to) $question $levels $variables)
   (statement:computed $to $question $levels $variables))

; S was made of entries that are older than some of the declarations it cites: so its names are
; looked up once more. A name that the file does not write is an entry of its own.
(= (axioms:publish $c $s)
   (let* (($names (axioms:at-all (axioms:at $s)))
          ($name (case $c (((of in $_n) $c) ($_ (let ($x) (axioms:at $c) $x)))))
          ($_last (change-state! &axioms:last $name)))
     (add-atom &axioms:known (Rests $name $names))))
; What was published last rests on these names too.
(= (axioms:more $names)
   (let* (($c (get-state &axioms:last)) ($before (axioms:at $c))
          ($all (axioms:both $before $names)))
     (if (== $all $before) true
         (let $_old (remove-atom &axioms:known (Rests $c $before))
           (add-atom &axioms:known (Rests $c $all))))))
(= (axioms:at-all $names)
   (case $names
     ((() ())
      ((cons $x $more)
       (let* (($these (axioms:at $x)) ($others (axioms:at-all $more)))
         (axioms:both $these $others))))))
(= (axioms:both $xs $ys)
   (if (== $xs ()) $ys (if (== $ys ()) $xs (unique-atom (union-atom $xs $ys)))))
; What X rests on. A name that is not published stands for itself, and an entry without such
; names is not kept.
(= (axioms:at $x)
   (case (collapse (match &axioms:known (Rests $x $names) $names))
     (((cons $names ()) $names) ($_ (case $x (((of in $_c) ($x)) ((of $_t $_n) ()) ($_ ($x))))))))

(= (axioms:entries $table $n $entries)
   (case $entries
     ((() true)
      ((cons $entry $more)
       (let* (($names (axioms:in $table $entry)) ($next (+ $n 1))
              ($_kept (if (== $names ()) true
                          (add-atom &axioms:known (Rests (of $table $n) $names)))))
         (axioms:entries $table $next $more))))))
; The names in an entry of this table. A number in the place of a part is an entry of the table.
(= (axioms:in $table $form)
   (case $form
     (((of $_table $_n) (axioms:at $form)) ((app "@tuple" "lean:str" $_p $_x) (axioms:at $form))
      ((cons app (cons "@tuple" (cons $_head $parts))) (axioms:in-all $table $parts))
      ((bound $_i) ()) ((name $_n) ()) ((integer $_i) ())
      ((cons $_head $parts) (axioms:in-all $table $parts))
      ($_ (if (== (get-type $form) Number) (axioms:at (of $table $form)) ())))))
(= (axioms:in-all $table $forms)
   (case $forms
     ((() ())
      ((cons $form $more)
       (let* (($these (axioms:in $table $form)) ($others (axioms:in-all $table $more)))
         (axioms:both $these $others))))))
