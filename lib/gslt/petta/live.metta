; A space as a module, and a module as a space.
;
; A dialect is a theory, and a space extends it by its atoms: (= L R) adds a
; rewrite, (=e A B) an equation between these two terms, and (: T TYPE) the judgment
; that T has this type. Every other atom is data. All of them stay atoms that a
; match can find.
;
; (live:document SPACE NAME) is what the reader of a .module file gives,
; (gslt:theory-document NAME VALUE LNil), so what is made from a file is made from
; a space too. Its terms have one sort, Atom. (: T TYPE) is an inference of
; type(T, TYPE), and (: C (-> A B)) says that C(x) has the type B if x has the
; type A. If a page cannot say an atom, the answer is (gslt:invalid WHY ATOM).
;
; (live:put SPACE DOCUMENT) adds the atoms of a document to a space and answers
; (Put COUNT STAYS). What no atom can say stays in the document, as
; (Stays KIND NAME WHY).
;
; (live:answers SPACE page (step T)) has the terms that T goes to in one step, and
; (live:answers SPACE page (type T)) its types, both modulo the equations. HE has
; each answer under quote.
;
; (live:language NAME DEFINITION) gives a name to the definition of a language, see
; ../../gslt_programs.metta, and (live:answers SPACE NAME CALL) has the values that
; CALL has in it. This is for PeTTa.
;
; Only the part of the space that a question reaches is read, and what is made from
; it is kept until one of these atoms is another one. So an atom that is added or
; removed changes the next answer of the questions that reach it, and of no other. A
; question sees the space as it is when it is asked. (live:forget SPACE) drops what is
; kept for a space.
!(import! &self (library gslt_programs))
!(import! &self (library lib_module))
!(import! &self (library langdef))
!(import! &self (library syntax))
!(bind! &live-programs (new-space))

; ---- the atoms of a space ----
; A match finds them by their kind and number of parts, so (= a) is data. They are
; read as forms, see below, an LCons list of them.
(: live:matching (-> Atom %Undefined% %Undefined%))
(= (live:matching $space LNil) LNil)
(= (live:matching $space (LCons $text $texts))
   (let* (($pattern (parse $text)) ($forms (collapse (match $space $pattern (live:form $pattern)))) ($more (live:matching $space $texts)))
     (gslt:append (live:listed $forms) $more)))
(: live:listed (-> Atom %Undefined%))
(= (live:listed $forms)
   (if (== (size-atom $forms) 0) LNil (let* ((($form $more) (decons-atom $forms)) ($rest (live:listed $more))) (LCons $form $rest))))
; A list as one expression, and sets as the operations on expressions have them.
(= (live:tuple LNil) ())
(= (live:tuple (LCons $first $rest)) (let $more (live:tuple $rest) (cons-atom $first $more)))
(= (live:set $list) (let $tuple (live:tuple $list) (unique-atom $tuple)))
(= (live:unique $list) (let $set (live:set $list) (live:listed $set)))
(= (live:without $list $gone)
   (if (or (== $list LNil) (== $gone LNil)) $list (let* (($a (live:tuple $list)) ($b (live:tuple $gone)) ($left (subtraction-atom $a $b))) (live:listed $left))))
; An equation has two members or more, so it is found by its first word. It is one in
; the extended profile: in the others =e and =% are words like any other.
(: live:equation-atoms (-> Atom %Undefined%))
(= (live:equation-atoms $space)
   (let $words ("=e" "=e>" "=e<")
     (case (langdef:capture-input-view $space)
       (((SourceInputViewV1 $view) (langdef:input-view-occurrences $view $words))
        ; A stack has no index.
        ($_ (collapse (let $atom (get-atoms $space) (if (live:begins? $atom $words) $atom (empty)))))))))
(: live:begins? (-> Atom %Undefined% %Undefined%))
(= (live:begins? $atom $words) (if (and (== (get-metatype $atom) Expression) (> (size-atom $atom) 0)) (let* (($first (repr (car-atom $atom))) ($others (subtraction-atom ($first) $words))) (== $others ())) False))
(: live:equation-forms (-> Atom %Undefined%))
(= (live:equation-forms $space) (let $atoms (live:equation-atoms $space) (live:each-form $atoms)))
(= (live:with-members LNil) LNil)
(= (live:with-members (LCons $form $forms))
   (let $more (live:with-members $forms) (case $form (((form (LCons $_ LNil)) $more) ((form (LCons $_1 (LCons $_2 LNil))) $more) ($_3 (LCons $form $more))))))
(= (live:extended?) (let $word (eq:norm &live-programs word) (== $word word)))

; ---- forms ----
; An atom as the translator has the forms of a program, see programs.metta. Its
; variables are $v1, $v2 and so on, because a space does not keep their names. A
; space or a state as a value has no text, so an atom that holds one has no form.
(: live:form (-> Atom %Undefined%))
(= (live:form $atom)
   (let* (($text (repr $atom)) ($back (if (== (gslt:dialect) petta) (catch (parse $text)) (parse $text))))
     (if (=alpha $atom $back)
         (if (== (str:find-index "$" $text) -1) (live:walked "" $atom)
             ; Alone, a variable has another name. So it is a word with a mark first.
             (let* (($mark (live:unused "v:" $text)) ($marked (str:join $mark (str:split "$" $text))) ($ground (parse $marked)) ($form (live:walked $mark $ground)))
               (live:numbered (gslt:dedup (petta:formals $form)) $form)))
         (gslt:bad "an atom that has no text" $text))))
(= (live:unused $mark $text) (if (== (str:find-index $mark $text) -1) $mark (live:unused (str:concat $mark ":") $text)))
(: live:walked (-> %Undefined% Atom %Undefined%))
(= (live:walked $mark $atom)
   (if (== (get-metatype $atom) Expression) (let $fields (live:each-walked $mark $atom) (form $fields))
       (let $text (repr $atom) (token (if (or (== $mark "") (== (str:find-index $mark $text) -1)) $text (str:join "$" (str:split $mark $text)))))))
(: live:each-walked (-> %Undefined% Atom %Undefined%))
(= (live:each-walked $mark $atoms)
   (if (== (size-atom $atoms) 0) LNil
       (let* ((($atom $more) (decons-atom $atoms)) ($first (live:walked $mark $atom)) ($rest (live:each-walked $mark $more))) (LCons $first $rest))))
(: live:each-form (-> Atom %Undefined%))
(= (live:each-form $atoms)
   (if (== (size-atom $atoms) 0) LNil
       (let* ((($atom $more) (decons-atom $atoms)) ($first (live:form $atom)) ($rest (live:each-form $more))) (LCons $first $rest))))
(= (live:numbered $names $form)
   (case $form
     (((token $text) (case (gslt:index-of $text $names 1) (((some $i) (token (gslt:format "$v{}" $i))) ($_ $form))))
      ((form $fields) (form (live:each-numbered $names $fields))))))
(= (live:each-numbered $names LNil) LNil)
(= (live:each-numbered $names (LCons $form $forms)) (LCons (live:numbered $names $form) (live:each-numbered $names $forms)))

; ---- what they say ----
; (Rewrite L R), (Equal A B) for the first member and each other one, (Applies C
; TYPES) for (: C (-> TYPE ...)), (Typed T TYPE), or what is wrong.
(= (live:said $form)
   (case $form
     (((gslt:bad $why $what) (LCons $form LNil))
      ((form (LCons (token "=") (LCons $l (LCons $r LNil)))) (live:if-terms (LCons $l (LCons $r LNil)) (LCons (Rewrite $l $r) LNil)))
      ((form (LCons (token ":") (LCons $t (LCons $type LNil)))) (live:if-terms (LCons $t (LCons $type LNil)) (LCons (live:typed $form $t $type) LNil)))
      ((form (LCons (token $kind) (LCons $first (LCons $second $more))))
       (if (gslt:member $kind (LCons "=e" (LCons "=e>" (LCons "=e<" LNil))))
           (if (== (petta:formals $form) LNil) (live:if-terms (LCons $first (LCons $second $more)) (live:equal-to $first (LCons $second $more)))
               (LCons (gslt:bad "an equation with variables: in a space they are names, and stand for no other term" (gslt:transform-text $form)) LNil))
           (LCons (live:no-place $form) LNil)))
      ($_ (LCons (live:no-place $form) LNil)))))
(= (live:no-place $form) (gslt:bad "a page has no place for an atom of this kind" (gslt:transform-text $form)))
(= (live:equal-to $first LNil) LNil)
(= (live:equal-to $first (LCons $other $others)) (LCons (Equal $first $other) (live:equal-to $first $others)))
(= (live:typed $form $t $type)
   (case ($t $type)
     ((((token $c) (form (LCons (token "->") $types)))
       (if (gslt:any-member $types (live:kinds-of-atoms)) (gslt:bad "a type for a kind of atoms belongs to the dialect" (gslt:transform-text $form)) (Applies $c $types)))
      ($_ (Typed $t $type)))))
(= (live:kinds-of-atoms)
   (LCons (token "Atom") (LCons (token "%Undefined%") (LCons (token "Expression") (LCons (token "Symbol") (LCons (token "Variable") (LCons (token "Grounded") LNil)))))))
; An expression with operands is a term if there is a word at its head.
(= (live:if-terms $forms $said) (case (live:no-terms $forms) (((some $form) (LCons (live:headless $form) LNil)) ($_ $said))))
(= (live:headless $form) (gslt:bad "an expression without a word at its head" (gslt:transform-text $form)))
(= (live:no-terms LNil) none)
(= (live:no-terms (LCons $form $forms)) (case (live:no-term $form) ((none (live:no-terms $forms)) ($found $found))))
(= (live:no-term $form)
   (case $form
     (((form LNil) none)
      ((form (LCons (token $word) $fields)) (if (petta:formal? $word) (some $form) (live:no-terms $fields)))
      ((form $_) (some $form))
      ($_1 none))))
(= (live:first-bad LNil) none)
(= (live:first-bad (LCons $said $rest)) (case $said (((gslt:bad $why $what) (some $said)) ($_ (live:first-bad $rest)))))

; ---- the words and their operands ----
; (WORD COUNT) for each place of a word, with COUNT -1 where it stands alone. A
; variable is no word. The expressions () and (w) have no operand, so they are
; constants of a page as they are written.
(= (live:words $form)
   (case $form
     (((token $text) (if (petta:formal? $text) LNil (LCons ($text -1) LNil)))
      ((form LNil) (LCons ("()" -1) LNil))
      ((form (LCons (token $word) $fields))
       (let $inside (gslt:collect-fields live:words $fields) (if (petta:formal? $word) $inside (LCons ($word (gslt:length $fields)) $inside))))
      ((form $fields2) (gslt:collect-fields live:words $fields2))
      ($_ LNil))))
(= (live:label $word $count) (if (== $count 0) (gslt:format "({})" $word) $word))
(= (live:counts-of $word LNil) LNil)
(= (live:counts-of $word (LCons ($other $count) $rest)) (let $more (live:counts-of $word $rest) (if (== $word $other) (LCons $count $more) $more)))
(= (live:at LNil $word) LNil)
(= (live:at (LCons $count $counts) $word) (LCons ($word $count) (live:at $counts $word)))
(= (live:words-said $said)
   (case $said
     (((Rewrite $l $r) (gslt:append (live:words $l) (live:words $r)))
      ((Applies $c $types) (LCons ($c (- (gslt:length $types) 1)) (gslt:collect-fields live:words $types)))
      ((Typed $t $type) (gslt:append (live:words $t) (live:words $type)))
      ((Equal (token $a) (token $b)) LNil)
      ((Equal $x $y) (gslt:append (live:words $x) (live:words $y)))
      ($_ LNil))))
; Words that are equal stand at the same places, and alone if there is no other. A
; function that also stands alone has its type there. PLACES has the counts by word.
(= (live:all-words $said $more)
   (let* (($first (live:unique (gslt:append (gslt:collect-fields live:words-said $said) $more))) ($equal (live:equal-words $said)))
     (if (== $equal LNil) $first
         (let* (($words (live:spread $equal $first)) ($alone (live:unique (gslt:append $words (live:alone-among $equal (gslt:str-map-build $words)))))) (live:spread $equal $alone)))))
(= (live:equal-words LNil) LNil)
(= (live:equal-words (LCons $said $rest)) (let $more (live:equal-words $rest) (case $said (((Equal (token $a) (token $b)) (LCons ($a $b) $more)) ($_ $more)))))
(= (live:spread $equal $words)
   (let $more (live:unique (live:shared $equal (gslt:str-map-build $words))) (if (== $more LNil) $words (live:spread $equal (gslt:append $words $more)))))
(= (live:shared LNil $places) LNil)
(= (live:shared (LCons ($a $b) $rest) $places)
   (let* (($x (gslt:str-map-get $places $a)) ($y (gslt:str-map-get $places $b)))
     (gslt:append (live:at (gslt:filter-out $x $y) $b) (gslt:append (live:at (gslt:filter-out $y $x) $a) (live:shared $rest $places)))))
(= (live:alone-among LNil $places) LNil)
(= (live:alone-among (LCons ($a $b) $rest) $places)
   (let $more (live:alone-among $rest $places) (if (== (gslt:str-map-get $places $a) LNil) (LCons ($a -1) (LCons ($b -1) $more)) $more)))
(= (live:arrows LNil $places) LNil)
(= (live:arrows (LCons $said $rest) $places)
   (let $more (live:arrows $rest $places)
     (case $said (((Applies $c $types) (if (gslt:member -1 (gslt:str-map-get $places $c)) (LCons ("->" (gslt:length $types)) $more) $more)) ($_ $more)))))
; What an equation of a page cannot say. The translator builds a word of an equation
; in one way, so it has one number of operands.
(= (live:unclear LNil $places) LNil)
(= (live:unclear (LCons $said $rest) $places)
   (gslt:append
     (case $said
       (((Equal (token $a) (token $b)) (if (> (gslt:length (gslt:filter-out (gslt:str-map-get $places $a) (LCons 0 LNil))) 1) (LCons (gslt:bad "an equation about a word that has two numbers of operands" $a) LNil) LNil))
        ((Equal (token $a2) $_) (live:only-alone $a2 $places))
        ((Equal $_1 (token $b2)) (live:only-alone $b2 $places))
        ($_2 LNil)))
     (live:unclear $rest $places)))
(= (live:only-alone $word $places) (if (== (gslt:filter-out (gslt:str-map-get $places $word) (LCons -1 LNil)) LNil) LNil (LCons (live:at-a-head $word) LNil)))
(= (live:at-a-head $word) (gslt:bad "a word that is equal to a term stands at the head of another one" $word))

; ---- the page ----
(: live:document (-> Atom %Undefined% %Undefined%))
(= (live:document $space $name)
   (let* (($atoms (live:matching $space (LCons "(= $l $r)" (LCons "(: $t $type)" (LCons "(:< $a $b)" LNil))))) ($more (if (live:extended?) (live:matching $space (LCons "(=% $l $r)" LNil)) LNil))
          ($here (live:here $space)) ($equations (if (live:extended?) (live:with-members (live:equation-forms $here)) LNil)))
     (live:page $name (gslt:append $atoms (gslt:append $equations $more)))))
(= (live:page $name $forms) (live:page-with $name $forms LNil))
; MORE has words of a question that stand alone.
(= (live:page-with $name $forms $more)
   (let* (($said (gslt:collect-fields live:said $forms)) ($words (live:all-words $said $more)) ($places (gslt:str-map-build $words)))
     (case (live:first-bad (gslt:append $said (live:unclear $said $places)))
       (((some $bad) (gslt:diagnostic $bad))
        ($_ (gslt:theory-document $name
              (gvalue (LCons (gslt:new-item 0 sort "Atom" (dsort "Atom" none))
                        (gslt:append (live:terms (live:unique (gslt:append $words (live:arrows $said $places)))) (LCons (live:type-judgment) (live:items 1 $places $said))))
                LNil (LCons (gslt:format "{}.{}" $name $name) LNil) LNil (Notation LNil LNil LNil LNil))
              LNil))))))
(= (live:type-judgment)
   (gslt:new-item 0 judgment "type" (djudgment "type" (PortTelescope LNil (LCons (tbase "Atom") (LCons (tbase "Atom") LNil))) 1 ordinary)))
(= (live:terms LNil) LNil)
(= (live:terms (LCons ($word $count) $rest))
   (let $label (live:label $word $count)
     (LCons (gslt:new-item 0 term $label (dterm (grule $label "Atom" (live:fields (live:places 1 $count)) none bare))) (live:terms $rest))))
(= (live:places $n $count) (if (> $n $count) LNil (LCons (gslt:format "x{}" $n) (live:places (+ $n 1) $count))))
(= (live:fields LNil) LNil)
(= (live:fields (LCons $x $xs)) (LCons (psimple $x (tbase "Atom")) (live:fields $xs)))
(= (live:items $place $places LNil) LNil)
(= (live:items $place $places (LCons $said $rest)) (gslt:append (live:item $place $places $said) (live:items (+ $place 1) $places $rest)))
(= (live:item $place $places $said)
   (case $said
     (((Rewrite $l $r)
       (let $name (gslt:format "Rewrite{}" $place)
         (LCons (gslt:new-item 0 rewrite $name (drewrite (rewrite $name (live:context (LCons $l (LCons $r LNil))) LNil (live:pattern $l) (live:pattern $r) none))) LNil)))
      ((Equal (token $a) (token $b)) (live:word-equations $place $a $b (gslt:str-map-get $places $a)))
      ((Equal $x $y) (LCons (live:equation (gslt:format "Equation{}" $place) LNil (live:pattern $x) (live:pattern $y)) LNil))
      ((Applies $c $types)
       (let* (($name (gslt:format "Type{}" $place)) ((LCons $result $back) (gslt:reverse $types)) ($domains (gslt:reverse $back))
              ($xs (live:places 1 (gslt:length $domains))) ($vars (live:variables $xs)))
         (LCons (live:inference $name (gslt:append (live:typed-atoms $xs) (live:context $types)) (live:asked-types $xs $domains)
                  (apply (live:label $c (gslt:length $domains)) $vars) (live:pattern $result))
           (if (gslt:member -1 (gslt:str-map-get $places $c)) (live:item-typed (gslt:format "Type{}alone" $place) (token $c) (form (LCons (token "->") $types))) LNil))))
      ((Typed $t $type) (live:item-typed (gslt:format "Type{}" $place) $t $type)))))
(= (live:item-typed $name $t $type) (LCons (live:inference $name (live:context (LCons $t (LCons $type LNil))) LNil (live:pattern $t) (live:pattern $type)) LNil))
(= (live:inference $name $context $premises $term $type)
   (gslt:new-item 0 inference $name (dinference $name $context $premises (judgment "type" (LCons $term (LCons $type LNil))))))
(= (live:equation $name $context $a $b) (gslt:new-item 0 equation $name (dequation (equation $name $context LNil $a $b none))))
(= (live:word-equations $place $a $b LNil) LNil)
(= (live:word-equations $place $a $b (LCons $count $counts))
   (let* (($xs (live:places 1 $count)) ($vars (live:variables $xs)))
     (LCons (live:equation (if (== $count -1) (gslt:format "Equation{}" $place) (gslt:format "Equation{}with{}" $place $count)) (live:typed-atoms $xs)
              (apply (live:label $a $count) $vars) (apply (live:label $b $count) $vars))
       (live:word-equations $place $a $b $counts))))
(= (live:asked-types LNil LNil) LNil)
(= (live:asked-types (LCons $x $xs) (LCons $type $types))
   (LCons (judgment "type" (LCons (fvar $x) (LCons (live:pattern $type) LNil))) (live:asked-types $xs $types)))
(= (live:variables LNil) LNil)
(= (live:variables (LCons $x $xs)) (LCons (fvar $x) (live:variables $xs)))
(= (live:typed-atoms LNil) LNil)
(= (live:typed-atoms (LCons $x $xs)) (LCons ($x (tbase "Atom")) (live:typed-atoms $xs)))
(= (live:context $forms) (live:typed-atoms (live:bare-names (gslt:dedup (gslt:collect-fields petta:formals $forms)))))
(= (live:bare-names LNil) LNil)
(= (live:bare-names (LCons $name $names)) (LCons (live:bare $name) (live:bare-names $names)))
(= (live:bare $name) (str:char-slice $name 1 (str:char-length $name)))
(= (live:pattern $form)
   (case $form
     (((token $text) (if (petta:formal? $text) (fvar (live:bare $text)) (apply $text LNil)))
      ((form (LCons (token $word) (LCons $first $more))) (apply $word (live:patterns (LCons $first $more))))
      ($_ (apply (gslt:transform-text $form) LNil)))))
(= (live:patterns LNil) LNil)
(= (live:patterns (LCons $form $forms)) (LCons (live:pattern $form) (live:patterns $forms)))

; ---- a document in a space ----
; The atoms are rewrites, equations and types of the dialect as well. A judgment
; of another name, a condition and a premise need functions, see
; ../../gslt_petta.metta. (: c (-> B)) comes back as (: (c) B), which says the same.
(: live:put (-> Atom %Undefined% %Undefined%))
(= (live:put $space $document)
   (case $document
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $language $page)
           (case (gslt:goals-of direct $language $page LNil)
             (((Goals $reading $ports $clauses $items $ordinary)
               (let* (($all (live:atoms-for $language $clauses)) ($texts (live:texts-among $all LNil)) ($_ (petta:define $space $texts)))
                 (Put (gslt:length $texts) (live:stays-among $all))))
              ($bad $bad))))
          ($bad2 $bad2))))
      ($bad3 (gslt:diagnostic $bad3)))))
; (Atom TEXT PLACE) or (Stays KIND NAME WHY) for each declaration. One atom can say
; something at several places of a word, and only one of them counts then.
(= (live:texts-among LNil $seen) LNil)
(= (live:texts-among (LCons $entry $rest) $seen)
   (case $entry
     (((Atom $text every) (LCons $text (live:texts-among $rest $seen)))
      ((Atom $text2 $place)
       (case (gslt:lookup-type $seen $text2)
         ((none (LCons $text2 (live:texts-among $rest (LCons ($text2 $place) $seen))))
          ((some $counted) (let $more (live:texts-among $rest $seen) (if (== $counted $place) (LCons $text2 $more) $more))))))
      ($_ (live:texts-among $rest $seen)))))
(= (live:stays-among LNil) LNil)
(= (live:stays-among (LCons $entry $rest)) (let $more (live:stays-among $rest) (case $entry (((Stays $kind $name $why) (LCons $entry $more)) ($_ $more)))))
(= (live:atoms-for (language $name $types $terms $equations $rewrites) $clauses)
   (let* (($sorts (gslt:language-types (language $name $types $terms $equations $rewrites))) ($others (live:odd-terms $terms))
          ($fine (gslt:filter-out (live:labels $terms) (live:names-staying $others))))
     (gslt:append (live:each-sort $sorts) (gslt:append $others
       (gslt:append (live:each-rewrite $fine $rewrites) (gslt:append (live:each-equation $fine $equations) (live:each-clause $fine $clauses)))))))
(= (live:each-sort LNil) LNil)
(= (live:each-sort (LCons $sort $rest))
   (let $more (live:each-sort $rest) (if (== $sort "Atom") $more (LCons (Stays sort $sort "every atom is a term of a space, whatever its sort") $more))))
(= (live:labels LNil) LNil)
(= (live:labels (LCons (grule $label $sort $fields $law $notation) $rest)) (LCons $label (live:labels $rest)))
(= (live:names-staying LNil) LNil)
(= (live:names-staying (LCons (Stays $kind $name $why) $rest)) (LCons $name (live:names-staying $rest)))
; The constructors whose terms are no atoms.
(= (live:odd-terms LNil) LNil)
(= (live:odd-terms (LCons (grule $label $sort $fields $law $notation) $rest))
   (let $more (live:odd-terms $rest)
     (if (live:plain-fields? $fields) (if (live:one-atom? $label) $more (LCons (Stays term $label "its name is not the text of one atom") $more))
         (LCons (Stays term $label "a field that binds a variable or holds several terms") $more))))
(= (live:plain-fields? LNil) True)
(= (live:plain-fields? (LCons $field $fields)) (case $field (((psimple $name (tbase $sort)) (live:plain-fields? $fields)) ($_ False))))
(= (live:one-atom? $label)
   (case (syntax:read $label)
     (((Syntax:Document $version $reader $forms) (if (== (size-atom $forms) 1) (let* (($atom (parse $label)) ($text (repr $atom))) (== $text $label)) False)) ($_ False))))
(= (live:each-rewrite $fine LNil) LNil)
(= (live:each-rewrite $fine (LCons (rewrite $name $context $conditions $l $r $binding) $rest))
   (LCons (if (== $conditions LNil) (live:atom-or-stays rewrite $name every "=" (LCons (live:shape $fine $l) (LCons (live:shape $fine $r) LNil)))
              (Stays rewrite $name "it has a condition"))
     (live:each-rewrite $fine $rest)))
(= (live:atom-or-stays $kind $name $place $word $forms)
   (case (gslt:bad-in $forms)
     (((some (gslt:bad $why $what)) (Stays $kind $name $why))
      ($_ (Atom (gslt:transform-text (form (LCons (token $word) $forms))) $place)))))
; A pattern as the form of an atom.
(= (live:shape $fine $pattern)
   (case $pattern
     (((fvar $name) (token (gslt:format "${}" $name)))
      ((apply $label $fields)
       (if (gslt:member $label $fine) (if (== $fields LNil) (token $label) (form (LCons (token $label) (live:shapes $fine $fields)))) (live:no-atom $label)))
      ($_ (live:no-atom $pattern)))))
(= (live:shapes $fine LNil) LNil)
(= (live:shapes $fine (LCons $pattern $patterns)) (LCons (live:shape $fine $pattern) (live:shapes $fine $patterns)))
(= (live:no-atom $what) (gslt:bad "one of its terms is no atom" $what))
; An equation of a space is between two atoms, and between two words at every
; place where they stand.
(= (live:each-equation $fine LNil) LNil)
(= (live:each-equation $fine (LCons (equation $name $context $conditions $l $r $binding) $rest))
   (LCons (if (and (== $conditions LNil) (live:extended?))
              (let* (($a (live:shape $fine $l)) ($b (live:shape $fine $r)))
                (if (== (petta:formals (form (LCons $a (LCons $b LNil)))) LNil) (live:atom-or-stays equation $name -1 "=e" (LCons $a (LCons $b LNil)))
                    (case ($a $b)
                      ((((form (LCons (token $f) $xs)) (form (LCons (token $g) $ys)))
                        (if (and (== (Key $xs) (Key $ys)) (live:different-variables? $xs LNil)) (live:atom-or-stays equation $name (gslt:length $xs) "=e" (LCons (token $f) (LCons (token $g) LNil)))
                            (live:scheme $name)))
                       (((gslt:bad $why $what) $_) (Stays equation $name $why))
                       (($_1 (gslt:bad $why2 $what2)) (Stays equation $name $why2))
                       ($_2 (live:scheme $name))))))
              (Stays equation $name (if (== $conditions LNil) "=e is a word like any other in this profile" "it has a condition")))
     (live:each-equation $fine $rest)))
(= (live:scheme $name) (Stays equation $name "an equation with variables: in a space they are names, and stand for no other term"))
(= (live:different-variables? LNil $seen) True)
(= (live:different-variables? (LCons $form $forms) $seen)
   (case $form (((token $text) (if (if (petta:formal? $text) (gslt:member $text $seen) True) False (live:different-variables? $forms (LCons $text $seen)))) ($_ False))))
; An inference of type(T, TYPE).
(= (live:each-clause $fine LNil) LNil)
(= (live:each-clause $fine (LCons (GoalClause $name $formals $goal $premises) $rest))
   (LCons
     (case $goal
       (((form (LCons (token "type") (LCons $t (LCons $type LNil))))
         (let* (($subject (live:unquoted $fine $t)) ($its (live:unquoted $fine $type)))
           (if (== $premises LNil) (live:atom-or-stays inference $name -1 ":" (LCons $subject (LCons $its LNil))) (live:arrow $fine $name $subject $its $premises))))
        ($_ (Stays inference $name "a judgment of its own, and only type stands for the word :"))))
     (live:each-clause $fine $rest)))
; type(x, A) and nothing else about the operands x of a word.
(= (live:arrow $fine $name $subject $type $premises)
   (let $domains (live:domains $fine $premises)
     (case ($subject $domains)
       ((((form (LCons (token $c) $xs)) (Domains $asked $types))
         (if (and (and (== (Key $xs) (Key $asked)) (live:different-variables? $xs LNil))
                  (not (gslt:any-member (petta:formals (form (LCons $type $types))) (petta:formals (form $xs)))))
             (live:atom-or-stays inference $name (gslt:length $xs) ":" (LCons (token $c) (LCons (form (LCons (token "->") (gslt:append $types (LCons $type LNil)))) LNil)))
             (Stays inference $name "an inference with premises")))
        ($_ (Stays inference $name "an inference with premises"))))))
(= (live:domains $fine LNil) (Domains LNil LNil))
(= (live:domains $fine (LCons $premise $rest))
   (case ($premise (live:domains $fine $rest))
     ((((form (LCons (token "type") (LCons $x (LCons $type LNil)))) (Domains $xs $types)) (Domains (LCons $x $xs) (LCons (live:unquoted $fine $type) $types)))
      ($_ none))))
; The term of a goal, whose constructors are quoted. FINE has those that are atoms,
; or it is any.
(= (live:unquoted $fine $form)
   (case $form
     (((token $text) (if (petta:formal? $text) $form (live:no-atom $text)))
      ((form (LCons (token $quoted) $fields))
       (if (str:starts-with $quoted "\"")
           (let $label (parse $quoted)
             (if (live:fine? $label $fine) (if (== $fields LNil) (token $label) (form (LCons (token $label) (live:each-unquoted $fine $fields)))) (live:no-atom $label)))
           (live:no-atom $quoted)))
      ($_ (live:no-atom $form)))))
(= (live:fine? $label $fine) (if (== $fine any) True (gslt:member $label $fine)))
(= (live:each-unquoted $fine LNil) LNil)
(= (live:each-unquoted $fine (LCons $form $forms)) (LCons (live:unquoted $fine $form) (live:each-unquoted $fine $forms)))

; ---- names for equal terms ----
; For a question, equal words have one name, and a word that is equal to a term
; stands for this term. Equal terms are the same term then, so a step or a type
; modulo the equations needs no search. (Names PAIRS) has a form for each WORD, and
; no word of a pair stands in the form of another one.
(= (live:names-from LNil $pairs) (Names $pairs))
(= (live:names-from (LCons $said $rest) $pairs)
   (case $said
     (((Equal $a $b)
       (let* (($x (live:named $pairs $a)) ($y (live:named $pairs $b)))
         (if (== (Key $x) (Key $y)) (live:names-from $rest $pairs)
             (case (live:new-name $x $y)
               (((Named $word $term) (live:names-from $rest (LCons ($word $term) (live:renamed-in (LCons ($word $term) LNil) $pairs)))) ($bad $bad))))))
      ($_ (live:names-from $rest $pairs)))))
(= (live:new-name $x $y)
   (case (gslt:bad-in ($x $y))
     (((some $bad) $bad)
      ($_ (case ($x $y)
            ((((token $word) $_1) (live:name-for $word $y))
             (($_2 (token $word2)) (live:name-for $word2 $x))
             ($_3 (gslt:bad "an equation between two terms, neither of which is a word" (gslt:transform-text (form (LCons $x (LCons $y LNil))))))))))))
(= (live:name-for $word $term)
   (if (gslt:member $word (live:only-words (live:words $term))) (gslt:bad "an equation that leads back to its word" (gslt:transform-text (form (LCons (token $word) (LCons $term LNil))))) (Named $word $term)))
(= (live:only-words LNil) LNil)
(= (live:only-words (LCons ($word $count) $rest)) (LCons $word (live:only-words $rest)))
(= (live:renamed-in $new LNil) LNil)
(= (live:renamed-in $new (LCons ($word $term) $pairs)) (LCons ($word (live:named $new $term)) (live:renamed-in $new $pairs)))
(= (live:named $pairs $form)
   (case $form
     (((token $text) (case (gslt:lookup-type $pairs $text) (((some $term) $term) ($_ $form))))
      ((form (LCons (token $word) $fields))
       (case (live:named $pairs (token $word)) (((token $name) (form (LCons (token $name) (live:each-named $pairs $fields)))) ($_1 (live:at-a-head $word)))))
      ((form $fields2) (form (live:each-named $pairs $fields2))))))
(= (live:each-named $pairs LNil) LNil)
(= (live:each-named $pairs (LCons $form $forms)) (LCons (live:named $pairs $form) (live:each-named $pairs $forms)))

; ---- what is kept ----
; Everything that was made for a question is in &live-programs with what it was made
; from. An atom that is added or removed is seen with the next question.
;
; What has to be the same for a reading to stay good. So far this is the number of
; changes of the whole space, whatever the WORDS.
(: live:version (-> Atom %Undefined% %Undefined%))
(= (live:version $space $words) (_minimal-space-revision $space))
(: live:here (-> Atom %Undefined%))
(= (live:here $space) (if (== (gslt:dialect) petta) (evalc (context-space) $space) $space))
; Nothing is kept for this space any more.
(: live:forget (-> Atom %Undefined%))
(= (live:forget $space)
   (let* (($here (live:here $space)) ($_ (collapse (match &live-programs (made $l $here $f $a $v $w $t $p) (remove-atom &live-programs (made $l $here $f $a $v $w $t $p)))))
          ($_1 (collapse (match &live-programs (equations $here $v1 $t1 $w1) (remove-atom &live-programs (equations $here $v1 $t1 $w1)))))
          ($_2 (collapse (match &live-programs (mentions $here $w2 $f2) (remove-atom &live-programs (mentions $here $w2 $f2))))))
     forgotten))

; (equations SPACE VERSION TEXT WHAT) says whether a space has equations: WHAT is none,
; some, or what is wrong with one. (mentions SPACE WORD FORM) has each of them once for
; every word in it, so a word finds its equations. They are read again if their TEXT
; is another one.
(: live:equations (-> Atom %Undefined%))
(= (live:equations $space)
   (if (live:extended?)
       (let* (($now (live:version $space ("=e" "=e>" "=e<"))) ($good (collapse (match &live-programs (equations $space $now $text $what) $what))))
         (if (== $good ()) (live:equations-now $space $now) (index-atom $good 0)))
       none))
(: live:equations-now (-> Atom %Undefined% %Undefined%))
(= (live:equations-now $space $now)
   (let $atoms (live:equation-atoms $space)
     (let* (($text (repr $atoms)) ($same (collapse (match &live-programs (equations $space $then $text $what) $what)))
            ($said (if (== $same ()) (live:read-equations $space $atoms) (index-atom $same 0)))
            ($_ (collapse (match &live-programs (equations $space $v $t $w) (remove-atom &live-programs (equations $space $v $t $w)))))
            ($_1 (add-atom &live-programs (equations $space $now $text $said))))
       $said)))
(: live:read-equations (-> Atom Atom %Undefined%))
(= (live:read-equations $space $atoms)
   (let* (($_ (collapse (match &live-programs (mentions $space $w $f) (remove-atom &live-programs (mentions $space $w $f))))) ($forms (live:with-members (live:each-form $atoms))))
     (if (== $forms LNil) none
         (case (live:first-bad $forms) (((some $bad) $bad) ($_1 (let $_2 (live:mention $space $forms) some)))))))
(= (live:mention $space LNil) mentioned)
(= (live:mention $space (LCons $form $forms))
   (let* (((form (LCons $_ $members)) $form) ($_1 (live:mention-by $space (live:unique (live:only-words (gslt:collect-fields live:words $members))) $form))) (live:mention $space $forms)))
(= (live:mention-by $space LNil $form) mentioned)
(= (live:mention-by $space (LCons $word $words) $form) (let $_ (add-atom &live-programs (mentions $space $word $form)) (live:mention-by $space $words $form)))
(= (live:mentions $space LNil) LNil)
(= (live:mentions $space (LCons $word $words))
   (let* (($found (collapse (match &live-programs (mentions $space $word $form) $form))) ($more (live:mentions $space $words))) (gslt:append (live:listed $found) $more)))

; ---- the part that a question reaches ----
; A type needs the types of all words in the term, and with each of them those of the
; words in its types. A step needs the rewrites about the word in front, and about
; those that equations bring in. A rewrite is for as many operands as it has, so a
; word counts with their number. One with a variable at its head is about every
; word, and a match finds it as an instance.
; (Reached WORDS FORMS) for the KIND "=" of steps or ":" of types.
(= (live:reached $kind $space $words)
   (let $equations (live:equations $space)
     (case $equations
       (((gslt:bad $why $what) $equations)
        ($_ (if (== $kind ":") (live:reached-types $space $words LNil LNil LNil)
                (let* (((Brought $in $brought) (live:all-brought $space $words $words LNil LNil)) ((LCons $front $_1) $words))
                  (Reached (gslt:append $words (live:without $brought $words)) (gslt:append (live:about-each $space "=" LNil (live:unique (LCons $front $brought))) $in)))))))))
(= (live:reached-types $space $todo $seen $in $forms)
   (let $new (live:without (live:unique $todo) $seen)
     (if (== $new LNil) (Reached $seen (gslt:append $forms $in))
         (let* (($found (live:about-each $space ":" $seen $new)) ($there (gslt:append $seen $new)) ((Brought $now $brought) (live:all-brought $space $there $new $in LNil)))
           (live:reached-types $space (gslt:append (gslt:collect-fields live:leads-to $found) $brought) $there $now (gslt:append $forms $found))))))
(= (live:about-each $space $kind $seen LNil) LNil)
(= (live:about-each $space $kind $seen (LCons ($word $count) $rest))
   (let $found (gslt:append (if (and (== $kind ":") (== $count -1)) (live:literal-fact $word) LNil) (live:matching $space (live:patterns-about $kind $seen $word $count)))
     (gslt:append $found (live:about-each $space $kind (LCons ($word $count) $seen) $rest))))
; The types of the word itself are read once, wherever it stands first.
(= (live:patterns-about $kind $seen $word $count)
   (let $call (live:call $word $count)
     (if (== $kind "=") (LCons (gslt:format "(= {} $result)" $call) (if (live:extended?) (LCons (gslt:format "(=% {} $result)" $call) LNil) LNil))
         (gslt:append (if (== (live:counts-of $word $seen) LNil) (live:type-patterns $word) LNil) (if (== $count -1) LNil (live:type-patterns $call))))))
(= (live:type-patterns $call) (LCons (gslt:format "(: {} $result)" $call) (LCons (gslt:format "(:< {} $result)" $call) LNil)))
(= (live:call $word $count) (if (== $count -1) $word (gslt:format "({}{})" $word (live:blanks 1 $count))))
(= (live:blanks $n $count) (if (> $n $count) "" (let $more (live:blanks (+ $n 1) $count) (gslt:format " $operand{}{}" $n $more))))
(= (live:leads-to $form) (case $form (((form (LCons $_ (LCons $_1 (LCons $last LNil)))) (live:words $last)) ($_2 LNil))))
; An equation comes in as soon as one of its members can be there, and brings the
; words of all of them. That can only be because of a NEW word. (Brought FORMS WORDS)
; has the equations that are IN now and the words that came with the new ones.
(= (live:all-brought $space $seen $new $in $brought)
   (let* (($asked (live:without (live:unique (live:mentions $space (live:unique (live:only-words $new)))) $in)) ((Brought $more $words) (live:brought $asked $seen)))
     (if (== $more LNil) (Brought $in $brought)
         (let $next (live:without (live:unique $words) $seen) (live:all-brought $space (gslt:append $seen $next) $next (gslt:append $in $more) (live:unique (gslt:append $brought $words)))))))
(= (live:brought LNil $seen) (Brought LNil LNil))
(= (live:brought (LCons $form $rest) $seen)
   (let* (((Brought $in $words) (live:brought $rest $seen)) ((form (LCons $_ $members)) $form) ($counts (gslt:dedup (live:counts-in $members $seen))))
     (if (== $counts LNil) (Brought $in $words) (Brought (LCons $form $in) (gslt:append (live:at-each $counts $members) $words)))))
(= (live:counts-in LNil $seen) LNil)
(= (live:counts-in (LCons $member $members) $seen)
   (gslt:append (case $member (((token $word) (live:counts-of $word $seen)) ($_ (if (gslt:all-member (live:words $member) $seen) (LCons -1 LNil) LNil))))
     (live:counts-in $members $seen)))
(= (live:at-each $counts LNil) LNil)
(= (live:at-each $counts (LCons $member $members))
   (gslt:append (case $member (((token $word) (live:at $counts $word)) ($_ (live:words $member)))) (live:at-each $counts $members)))

; ---- the program for a question ----
; (made LANGUAGE SPACE FRONT ASKS VERSION WORDS TEXT PROGRAM) says that PROGRAM was made
; from the atoms with this TEXT, which are what the WORDS reach while the space has
; this VERSION. For each FRONT of a question the last two stay, so a change that is
; taken back costs little. ASKS is a part of the question that is in the program.
;
; (REACH WITH SPACE WORDS) gives what the WORDS of a question reach, and (MAKE WITH SPACE
; WORDS FORMS ASKS) a program from it.
(= (live:program-for $language $space $front $asks $words $reach $make $with)
   (let* (($now (live:version $space $words)) ($set (live:set $words))
          ($good (collapse (match &live-programs (made $language $space $front $asks $now $known $text $program) (if (== (subtraction-atom $set $known) ()) $program (empty))))))
     (if (== $good ())
         (case ($reach $with $space $words)
           (((Reached $all $forms) (live:program-from $language $space $front $asks $now $all $forms $make $with)) ($bad (gslt:diagnostic $bad))))
         (index-atom $good 0))))
(= (live:program-from $language $space $front $asks $now $words $forms $make $with)
   (case (live:first-bad $forms)
     (((some $bad) (gslt:diagnostic $bad))
      ($_ (let* (($notes (if (== $with ":") (live:functions-alone (live:words-alone $words) $forms) LNil)) ($texts (live:tuple (LCons (repr $notes) (live:each-text $forms)))) ($text (str:join "\n" $texts))
                 ($same (collapse (match &live-programs (made $language $space $front $asks $then $known $text $program) $program)))
                 ($made (if (== $same ()) ($make $with $space $words $forms $asks) (index-atom $same 0))) ($set (live:set $words))
                 ($_1 (live:keep $language $space $front $asks $now $set $text $made)))
            $made)))))
(= (live:each-text LNil) LNil)
(= (live:each-text (LCons $form $forms)) (LCons (gslt:transform-text $form) (live:each-text $forms)))
(= (live:keep $language $space $front $asks $now $words $text $made)
   (let* (($_ (live:drop $language $space $front $asks $text))
          ($others (collapse (match &live-programs (made $language $space $front $a $v $w $t $p) (Other $a $t))))
          ; They stand in the order in which they were made.
          ($_1 (if (< (size-atom $others) 2) nothing (let (Other $a1 $t1) (index-atom $others 0) (live:drop $language $space $front $a1 $t1)))))
     (add-atom &live-programs (made $language $space $front $asks $now $words $text $made))))
(= (live:drop $language $space $front $asks $text)
   (collapse (match &live-programs (made $language $space $front $asks $then $known $text $program) (remove-atom &live-programs (made $language $space $front $asks $then $known $text $program)))))
; A document as a program, as gslt:to-metta has it for a file: (MeTTa COUNT EQUATIONS)
; with functions CALLED:step and CALLED:type, or what is wrong.
(= (live:compiled $called $document)
   (case $document
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $language $page) (let $dialect (gslt:dialect) (petta:program-called run LNil $dialect $called (gslt:goals-of direct $language $page LNil))))
          ($bad $bad))))
      ($bad2 (gslt:diagnostic $bad2)))))
; The same in a space of its own, (Program SPACE NAMES). NAMES are those of equal terms.
(= (live:program $document $names)
   (let $program (live:compiled "page" $document)
     (case $program
       (((MeTTa $count $equations) (let* (($room (live:room $equations)) ($_ (petta:define $room $equations))) (Program $room $names)))
        ($bad $bad)))))
; An empty space for a program with these TEXTS. HE answers a call that no equation
; takes with the call, and there a program asks binding:answered whether it is one.
; This function comes alone, because a library takes longer than a program. It says
; (superpose ()), because HE leaves (empty) as it is in a branch if the program is in
; a space of its own.
(= (live:room $texts)
   (let* (($room (new-space))
          ($_ (if (live:asks-library? $texts) (let $definitions (live:library) (module:install-definitions $room $definitions))
                  (if (== (gslt:dialect) petta) nothing (petta:define $room (LCons (live:answered) LNil))))))
     $room))
(= (live:answered)
   "(= (binding:answered $function $result) (if (== (get-metatype $result) Expression) (if (== (size-atom $result) 0) $result (let ($head $rest) (decons-atom $result) (if (== (repr $head) (repr $function)) (superpose ()) $result))) $result))")
(= (live:asks-library? LNil) False)
(= (live:asks-library? (LCons $text $texts))
   (let $others (str:join "" (str:split "(binding:answered " $text))
     (if (and (== (str:find-index "(binding:" $others) -1) (== (str:find-index "(collection:" $others) -1)) (live:asks-library? $texts) True)))
(= (live:library)
   (case (collapse (match &live-programs (library $text) $text))
     ((($known) $known)
      ($_ (let* (($root (system:runtime-root)) ($texts (fs:read-text (str:concat $root "/lib/binding.metta"))) ($more (fs:read-text (str:concat $root "/lib/collection.metta")))
                 ($lines (str:split "\n" (str:join "\n" ($texts $more)))) ($kept (collapse (let $line (superpose $lines) (if (str:starts-with $line "!") (empty) $line))))
                 ($all (str:join "\n" $kept)) ($_1 (add-atom &live-programs (library $all))))
            $all)))))

; ---- questions to a page ----
(: live:answers (-> Atom Atom Atom %Undefined%))
(= (live:answers $space $language $question)
   (let $here (live:here $space)
     (if (== $language page) (live:page-answers $here $question)
         (case (collapse (match &live-programs (language $language $definition) $definition))
           ((($known) (live:values $here $language $known $question)) ($_ (gslt:invalid "no language of this name" $language)))))))
(: live:page-answers (-> Atom Atom %Undefined%))
(= (live:page-answers $space $question)
   (case (live:form $question)
     (((gslt:bad $why $what) (gslt:invalid $why $what))
      ((form (LCons (token $judgment) (LCons $term LNil)))
       (let $kind (case $judgment (("step" "=") ("type" ":") ($_ none)))
         (if (== $kind none) (live:no-question $judgment)
             (if (not (== (petta:formals $term) LNil)) (gslt:invalid "a question with a variable" (gslt:transform-text $term))
                 (if (and (== $kind "=") (and (== (live:equations $space) none) (live:undirected? $space))) (live:own-steps $space (gslt:transform-text $term))
                     (case (live:no-term $term)
                       (((some $part) (gslt:diagnostic (live:headless $part)))
                        ($_1 (live:asked-of-page $space $kind $judgment (if (== $kind ":") (live:literals-as-one $space $term) $term))))))))))
      ($other (live:no-question (gslt:transform-text $other))))))
(= (live:no-question $what) (gslt:invalid "a page is asked (step TERM) or (type TERM)" $what))
; Without equations a step is what a match of a rewrite finds.
(: live:undirected? (-> Atom %Undefined%))
(= (live:undirected? $space) (if (live:extended?) (let $found (collapse (once (match $space (=% $l $r) found))) (== $found ())) True))
(: live:own-steps (-> Atom %Undefined% %Undefined%))
(= (live:own-steps $space $text) (let $term (parse $text) (match $space (= $term $result) (quote $result))))
(= (live:asked-of-page $space $kind $judgment $term)
   (let* (($words (live:unique (live:words $term))) ((LCons $front $_) $words)
          ($program (live:program-for page $space ($kind $front) "" $words live:reached live:page-program $kind)))
     (case $program
       (((Program $room $names) (live:asked $space $program $judgment $term))
        (Own (let* (((quote $result) (live:own-steps $space (gslt:transform-text $term)))) (live:preferred $space $result)))
        (Nothing (empty))
        ($bad $bad)))))
(= (live:any-equation? LNil) False)
(= (live:any-equation? (LCons $form $forms))
   (case $form (((form (LCons (token $kind) $_)) (if (or (== $kind "=") (== $kind ":")) (live:any-equation? $forms) True)) ($_1 True))))
(= (live:page-program $kind $space $words $forms $asks)
   (if (and (== $kind "=") (not (live:any-equation? $forms))) Own
       (let* (($said (gslt:collect-fields live:said $forms)) ($judgments (live:of-kind $kind $forms)))
         (case (live:first-bad $said)
           (((some $bad) (gslt:diagnostic $bad))
            ($_ (if (== $judgments LNil) Nothing
                    (case (live:names-from $said LNil)
                      (((Names $names)
                        (let* (($counted (live:each-named $names (live:counted-once $space $kind $words $names $judgments))) ($alone (live:functions-alone (live:each-named $names (live:words-alone $words)) $counted)))
                          (live:program (live:page-with "page" $counted $alone) $names)))
                       ($bad2 (gslt:diagnostic $bad2)))))))))))
; A function that also stands alone, as in (map f xs), has its own type there.
(= (live:words-alone LNil) LNil)
(= (live:words-alone (LCons ($word $count) $words)) (let $more (live:words-alone $words) (if (== $count -1) (LCons (token $word) $more) $more)))
(= (live:functions-alone $alone LNil) LNil)
(= (live:functions-alone $alone (LCons $form $forms))
   (let $more (live:functions-alone $alone $forms)
     (case $form (((form (LCons (token ":") (LCons (token $c) (LCons (form (LCons (token "->") $_)) LNil)))) (if (gslt:member (token $c) $alone) (LCons ($c -1) $more) $more)) ($_1 $more)))))
; An atom with a variable at its head was read for each of several equal words, and
; counts once. The word live:nobody finds these atoms.
(= (live:counted-once $space $kind $words LNil $forms) $forms)
(= (live:counted-once $space $kind $words (LCons ($word $term) $names) $forms)
   (live:counted-once $space $kind $words $names
     (case $term (((token $_) (live:less (live:open-about $space $kind $word (live:counts-of $word $words)) $forms)) ($_1 $forms)))))
(= (live:open-about $space $kind $word LNil) LNil)
(= (live:open-about $space $kind $word (LCons $count $counts))
   (let $open (live:matching $space (live:patterns-about $kind LNil "live:nobody" $count))
     (gslt:append (live:each-named (LCons ("live:nobody" (token $word)) LNil) $open) (live:open-about $space $kind $word $counts))))
(= (live:less LNil $forms) $forms)
(= (live:less (LCons $gone $more) $forms) (live:less $more (live:without-one $gone $forms)))
(= (live:without-one $gone LNil) LNil)
(= (live:without-one $gone (LCons $form $forms)) (if (== (Key $gone) (Key $form)) $forms (LCons $form (live:without-one $gone $forms))))
(= (live:of-kind $kind LNil) LNil)
(= (live:of-kind $kind (LCons $form $forms))
   (let $more (live:of-kind $kind $forms) (case $form (((form (LCons (token $word) $_)) (if (== $word $kind) (LCons $form $more) $more)) ($_1 $more)))))

; The values of an atom in a space: HE runs it to the end with `metta`, PeTTa with
; `evalc`, where `metta` is no function.
(: live:run (-> Atom Atom %Undefined%))
(= (live:run $atom $room)
   (if (== (gslt:dialect) petta) (evalc $atom $room) (metta $atom %Undefined% $room)))

; The answers of a program to a judgment about a term, as the space prefers them.
(= (live:asked $space (Program $room $names) $judgment $term)
   (let $named (if (== $names LNil) $term (live:named $names $term))
     (case (if (== $names LNil) none (gslt:bad-in $named))
       (((some $bad) (gslt:diagnostic $bad))
        ($_ (let* (($text (gslt:format "(page:{} {})" $judgment (gslt:transform-text (live:term $named)))) ($call (parse $text)) ($answer (live:run $call $room)) ($form (live:form $answer))
                   ($found (parse (gslt:transform-text (live:unquoted any $form)))))
              (live:preferred $space $found)))))))
(: live:preferred (-> Atom Atom %Undefined%))
(= (live:preferred $space $atom)
   (if (live:extended?) (let* (((quote $preferred) (eq:norm $space (quote $atom)))) (quote $preferred)) (quote $atom)))
; A number, a string and a truth value have the type that the dialect gives them. One
; that the space says nothing about is asked as live:TYPE, so that one program does
; for all of them.
(= (live:literal-type $word)
   (if (str:starts-with $word "\"") "String"
       (if (or (program:integer? $word) (program:other-number? $word)) "Number" (case $word (("True" "Bool") ("False" "Bool") ("true" "Bool") ("false" "Bool") ($_ none))))))
(= (live:literal-fact $word)
   (let $type (if (str:starts-with $word "live:") (str:byte-slice $word 5 (str:byte-length $word)) (live:literal-type $word))
     (if (== $type none) LNil (LCons (form (LCons (token ":") (LCons (token $word) (LCons (token $type) LNil)))) LNil))))
(= (live:literals-as-one $space $form)
   (case $form
     (((token $word)
       (let $type (live:literal-type $word)
         (if (== $type none) $form (if (live:says-nothing? $space $word) (token (gslt:format "live:{}" $type)) $form))))
      ((form LNil) $form)
      ((form (LCons $head $fields)) (form (LCons $head (live:each-as-one $space $fields)))))))
(= (live:each-as-one $space LNil) LNil)
(= (live:each-as-one $space (LCons $form $forms)) (LCons (live:literals-as-one $space $form) (live:each-as-one $space $forms)))
; The form of an atom as a term of a page.
(= (live:term $form)
   (case $form
     (((form (LCons (token $word) (LCons $first $more))) (form (LCons (live:quoted $word) (live:each-term (LCons $first $more)))))
      ($_ (form (LCons (live:quoted (gslt:transform-text $form)) LNil))))))
(= (live:each-term LNil) LNil)
(= (live:each-term (LCons $form $forms)) (LCons (live:term $form) (live:each-term $forms)))
(= (live:quoted $text) (token (repr $text)))
(= (live:says-nothing? $space $word)
   (if (== (live:mentions $space (LCons $word LNil)) LNil) (== (live:matching $space (LCons (gslt:format "(: {} $type)" $word) LNil)) LNil) False))

; ---- questions in a language ----
; The equations and types that a call reaches are the text of a program, into which
; the definition of the language is unfolded, see programs.metta. If the definition is
; all of PeTTa, the space gives the same values itself.
(: live:language (-> Atom %Undefined% %Undefined%))
(= (live:language $name $definition)
   (let* (($_ (collapse (match &live-programs (language $name $old) (remove-atom &live-programs (language $name $old)))))
          ($_1 (collapse (match &live-programs (made $name $s $f $a $v $w $t $p) (remove-atom &live-programs (made $name $s $f $a $v $w $t $p))))))
     (add-atom &live-programs (language $name $definition))))
(: live:values (-> Atom Atom %Undefined% Atom %Undefined%))
(= (live:values $space $language $definition $question)
   (case $definition
     (((Unfoldable $env $table $labels (Host $constants $own $same))
       (if (gslt:member Whole $same) (live:run $question $space)
           (case (live:form $question)
             (((gslt:bad $why $what) (gslt:invalid $why $what)) ($form (live:values-by $space $language $definition $labels $constants $question $form))))))
      ($bad $bad))))
; A call of a function with nothing but data is asked with the data as operands, so
; one program answers all such calls. Any other question is a part of its program.
(= (live:values-by $space $language $definition $labels $constants $question $form)
   (case (live:shape-of $space $question $form $labels $constants)
     (((Shape $equation $words $operands)
       (case (live:program-for $language $space $equation $equation $words live:reached-call live:call-program (Asks $definition $form))
         (((Program $room $_) (let $asked (cons-atom live:question $operands) (live:run $asked $room)))
          (Written (live:values-written $space $language $definition $form))
          ($bad $bad))))
      ($_1 (live:values-written $space $language $definition $form)))))
(= (live:values-written $space $language $definition $form)
   (let $equation (gslt:transform-text (petta:form2 "=" (form (LCons (token "live:question") LNil)) $form))
     (case (live:program-for $language $space "" $equation (live:tagged written (live:names-of $form)) live:reached-call live:call-program (Asks $definition $form))
       (((Program $room $_) (let $asked (parse "(live:question)") (live:run $asked $room)))
        ((gslt:invalid $why ("live:question" $what)) (gslt:invalid $why $what))
        ($bad $bad)))))
; (Shape EQUATION WORDS OPERANDS) if the operands look like data, about which the space
; has the last word. WORDS are the function and the names in the data.
(: live:shape-of (-> Atom Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (live:shape-of $space $question $form $labels $constants)
   (case $form
     (((form (LCons (token $function) $fields))
       (let* (((Split $names $literals) (live:split (live:only-words (gslt:collect-fields live:words $fields)))) ($data (gslt:dedup $names)) (($_ $operands) (decons-atom $question)))
         (if (and (and (== (petta:formals $form) LNil) (live:function? $space $function))
                  (and (and (live:plain-names? $data $constants) (live:has-literals? $literals $labels)) (live:all-inert? $operands)))
             (let* (($xs (live:operand-names 1 (gslt:length $fields))) ($asked (form (LCons (token "live:question") $xs))))
               (Shape (gslt:transform-text (petta:form2 "=" $asked (form (LCons (token $function) $xs)))) (LCons ($function said) (live:tagged data $data)) $operands))
             none)))
      ($_1 none))))
(: live:function? (-> Atom %Undefined% %Undefined%))
(= (live:function? $space $name)
   (let* (($word (parse $name)) ($call (cons $word $operands)) ($found (collapse (once (match $space (= $call $body) found))))) (not (== $found ()))))
(= (live:operand-names $n $count) (if (> $n $count) LNil (LCons (token (gslt:format "$v{}" $n)) (live:operand-names (+ $n 1) $count))))
(= (live:tagged $tag LNil) LNil)
(= (live:tagged $tag (LCons $name $names)) (LCons ($name $tag) (live:tagged $tag $names)))
; A space that is handed on is no data: the program can read and change it.
(= (live:plain-names? LNil $constants) True)
(= (live:plain-names? (LCons $name $names) $constants)
   (if (or (str:starts-with $name "&") (not (== (gslt:lookup-type $constants $name) none))) False (live:plain-names? $names $constants)))
(= (live:has-literals? LNil $labels) True)
(= (live:has-literals? (LCons $text $texts) $labels)
   (if (if (program:integer? $text) (gslt:member "Int" $labels) (or (not (program:other-number? $text)) (gslt:member "Float" $labels))) (live:has-literals? $texts $labels) False))
(: live:all-inert? (-> Atom %Undefined%))
(= (live:all-inert? $operands)
   (if (== (size-atom $operands) 0) True (let* ((($first $more) (decons-atom $operands))) (if (syntax:inert? $first) (live:all-inert? $more) False))))
; The names in a form. A number or a string is no name.
(= (live:names-of $form) (gslt:dedup (live:only-names (live:only-words (live:words $form)))))
(= (live:only-names $words) (let (Split $names $literals) (live:split $words) $names))
(= (live:split LNil) (Split LNil LNil))
(= (live:split (LCons $word $words))
   (let (Split $names $literals) (live:split $words)
     (case (live:literal-type $word) (("String" (Split $names (LCons $word $literals))) ("Number" (Split $names (LCons $word $literals))) ($_ (Split (LCons $word $names) $literals))))))
(= (live:call-program (Asks $definition $form) $space $words $forms $equation)
   (let* (($texts (live:tuple (LCons $equation (live:each-text $forms)))) ($program (gslt:unfolded-program $definition (str:join "\n" $texts))))
     (case $program
       (((PeTTa $count $written $data $stay)
         (let $room (live:room $written)
           (case (petta:called-data $room $data)
             ((none (let $_ (petta:define $room $written) (Program $room LNil))) ((some $word) (gslt:invalid "this space has a function where the program has data" $word))))))
        ($refused $refused)))))

; The names that a question can come to: all of them in the body of an equation or in
; a type, at a head or not, because the program can apply them later. (NAME said) has
; an equation or a type, and (NAME data) has none, which matters as much.
(= (live:reached-call (Asks $definition $question) $space $words)
   (case (live:closure $space $question (live:only-words $words) LNil LNil)
     (((Reached $known $forms)
       (if (live:data-is-said? $words $known) Written
           (case (live:unsaid $space $known $forms)
             (((some $form) (gslt:bad "the definition of this language has no place for an atom of this kind" (gslt:transform-text $form)))
              ($_ (case (live:changed $space $known (LCons $question $forms)) (((some $bad) $bad) ($_1 (Reached (gslt:append $words $known) $forms)))))))))
      ($bad2 $bad2))))
(= (live:data-is-said? LNil $known) False)
(= (live:data-is-said? (LCons ($name $tag) $words) $known) (if (and (== $tag data) (gslt:member ($name said) $known)) True (live:data-is-said? $words $known)))
(= (live:closure $space $question $todo $known $forms)
   (let $new (gslt:filter-out (gslt:dedup $todo) (live:only-words $known))
     (if (== $new LNil)
         ; A name that is read from the space matters only if something can be applied.
         (if (live:any-applies? (LCons $question (live:bodies $forms)))
             (case (live:names-read $space (LCons $question (live:bodies $forms)))
               (((gslt:bad $why $what) (gslt:bad $why $what))
                ($names (if (== (gslt:filter-out $names (live:only-words $known)) LNil) (Reached $known $forms) (live:closure $space $question $names $known $forms)))))
             (Reached $known $forms))
         (let (Found $tagged $found) (live:about-names $space $new)
           (live:closure $space $question (live:only-names (live:only-words (gslt:collect-fields live:leads-to $found))) (gslt:append $known $tagged) (gslt:append $forms $found))))))
(= (live:about-names $space LNil) (Found LNil LNil))
(= (live:about-names $space (LCons $name $names))
   (let* (((Found $tagged $found) (live:about-names $space $names)) ($here (live:about-name $space $name)))
     (Found (LCons ($name (if (== $here LNil) data said)) $tagged) (gslt:append $here $found))))
; An equation can have any number of operands.
(= (live:about-name $space $name)
   (let* (($word (parse $name)) ($call (cons $word $operands)) ($functions (collapse (match $space (= $call $body) (live:form (= $call $body)))))
          ($directed (if (live:extended?) (collapse (match $space (=% $call $body2) (live:form (=% $call $body2)))) ()))
          ($others (live:matching $space (LCons (gslt:format "(= {} $body)" $name) (LCons (gslt:format "(: {} $type)" $name) LNil)))))
     (gslt:append (live:listed $functions) (gslt:append (live:listed $directed) $others))))
; An atom about these names that a definition does not know.
(= (live:unsaid $space $known $forms)
   (case (live:of-kind "=%" $forms)
     (((LCons $form $_) (some $form))
      ($_1 (case (live:equations $space)
             (((gslt:bad $why $what) (some (token $what)))
              ($_2 (case (live:mentions $space (live:only-words $known)) (((LCons $equation $_3) (some $equation)) ($_4 none))))))))))

; ---- what a program applies, reads and changes ----
; FORMS are bodies. A program that applies nothing cannot call a name that it only
; hands on.
(= (live:bodies LNil) LNil)
(= (live:bodies (LCons $form $forms)) (LCons (file:runs-in $form) (live:bodies $forms)))
(= (live:any-applies? LNil) False)
(= (live:any-applies? (LCons $form $forms)) (if (live:applies? $form) True (live:any-applies? $forms)))
(= (live:applies? $form)
   (case $form
     (((token $word) (live:applying? $word))
      ((form LNil) False)
      ((form (LCons (token $head) $fields)) (if (or (petta:formal? $head) (live:applying? $head)) True (live:any-applies? $fields)))
      ($_ True))))
(= (live:applying? $word)
   (case $word
     (("map-atom" True) ("filter-atom" True) ("foldl-atom" True) ("foldl" True) ("maplist" True) ("|->" True) ("eval" True) ("evalc" True) ("metta" True)
      ("reduce" True) ("call" True) ("apply" True) ("forall" True) ("foldall" True) ("hyperpose" True) ($_ False))))
; The names in the atoms that these forms can read. If one can come from elsewhere,
; only the run knows which.
(= (live:names-read $space $forms)
   (let $named (live:each-named (live:spaces-in $space $forms) $forms)
     (case (live:first-unknown $named)
       (((some $word) (gslt:bad "a program that can apply a name which only the run knows" $word))
        ($_ (gslt:dedup (live:only-names (live:only-words (gslt:collect-fields live:words (live:matching $space (live:patterns-read (file:reads-of-each Named $named))))))))))))
(= (live:patterns-read LNil) LNil)
(= (live:patterns-read (LCons (Read $pattern) $reads)) (LCons (gslt:transform-text $pattern) (live:patterns-read $reads)))
(= (live:first-unknown LNil) none)
(= (live:first-unknown (LCons $form $forms)) (case (live:unknown-in $form) ((none (live:first-unknown $forms)) ($found $found))))
(= (live:unknown-in $form)
   (case $form
     (((form (LCons (token "match") (LCons $space (LCons $pattern $more)))) (if (or (not (== (Key $space) (Key (token "&self")))) (file:open? $pattern)) (some "match") (live:first-unknown $more)))
      ((form (LCons (token $word) $fields)) (if (live:bringing? $word) (some $word) (live:first-unknown $fields)))
      ((form $fields2) (live:first-unknown $fields2))
      ($_ none))))
(= (live:bringing? $word)
   (case $word (("get-atoms" True) ("get-state" True) ("get-type" True) ("get-metatype" True) ("str:string->symbol" True) ($_ (gslt:member $word (file:reading-words))))))
; The words for spaces, as files.metta has them: &self for this one.
(= (live:spaces-in $space $forms) (live:each-space $space (gslt:dedup (live:only-words (gslt:collect-fields live:words $forms)))))
(= (live:each-space $space LNil) LNil)
(= (live:each-space $space (LCons $word $words))
   (let $more (live:each-space $space $words)
     (if (not (str:starts-with $word "&")) $more
         (let* (($name (parse $word)) ($named (catch (evalc (context-space) $name)))) (LCons ($word (token (if (== $named $space) "&self" "&elsewhere"))) $more)))))
; What is asked is answered by the program as it was at the start. So one that changes
; an equation or a type of its own is refused, unless the space answers it itself.
(= (live:changed $space $known $forms)
   (let* (($items (file:items (live:each-named (live:spaces-in $space $forms) $forms))) ($later (if (file:imports-later? $items) (LCons (Changes Unknown) LNil) LNil))
          ($changes (gslt:append $later (file:settled False (file:changes-in (file:self $items) True (file:running-meant $items))))))
     (live:first-change (live:only-words $known) $changes)))
(= (live:first-change $names LNil) none)
(= (live:first-change $names (LCons $change $changes))
   (let $name (case $change (((Changes $word) $word) ((Retypes $word2) $word2) ($_ none)))
     (if (or (== $name Unknown) (gslt:member $name $names)) (some (gslt:bad "a program that changes an equation or a type of its own while it runs" $name)) (live:first-change $names $changes))))
