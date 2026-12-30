; A whole file: equations, types, other atoms, and questions !(...).
;
; A program is a space of equations, and it can read and change them while it
; runs. For a word whose equations change, the program's part of the judgments
; call and arity is what the space has at that moment. So the host answers every
; application of it, and its equations stay as they are written. An equation that
; the program can read stays as it is written too. Both need a language that the
; host runs as a whole, Whole in ../../gslt_programs.metta. In another one such a
; program is refused.
;
; A question is unfolded like the body of an equation. Other atoms stay as they
; are.
;
; If the host runs the whole language, nothing is refused for what the definition
; does not cover. Such an equation or question stays as it is written, with the
; reason, and the rest is unfolded.

; ---- the parts of a file ----
; (Equation FORM), (Type FORM), (Fact FORM) and (Asks FORM), in their order.
(= (file:items LNil) LNil)
(= (file:items (LCons $form $rest))
   (case ($form $rest)
     ((((token "!") (LCons $asked $more)) (LCons (Asks $asked) (file:items $more)))
      ($_ (LCons (file:item $form) (file:items $rest))))))
(= (file:item $form)
   (case $form
     (((form (LCons (token "=") (LCons $_ (LCons $_1 LNil)))) (Equation $form))
      ((form (LCons (token ":") (LCons (token $name) (LCons $_3 LNil)))) (if (petta:formal? $name) (Fact $form) (Type $form)))
      ($_4 (Fact $form)))))
; For a host that runs the whole language, (= ($h $x) B) is an atom like others, and
; so is an equation for a word that PeTTa keeps for itself.
(= (file:for-host $host $items) (let (Host $words $own $same) $host (if (gslt:member Whole $same) (file:each-for-host $host $items) $items)))
(= (file:each-for-host $host LNil) LNil)
(= (file:each-for-host $host (LCons $item $rest))
   (LCons
     (case $item (((Equation $form) (case (file:function-of $form) (((some $name) (if (program:taken-word? $host $name) (Fact $form) $item)) ($_ (Fact $form))))) ($_1 $item)))
     (file:each-for-host $host $rest)))
(= (file:function-of $form)
   (case $form
     (((form (LCons $_ (LCons (form (LCons (token $name) $_1)) $_2))) (if (petta:formal? $name) none (some $name)))
      ($_3 none))))
; (Otherwise WORD WHY) for a word that is called in another way than the definition
; says: every form with it stays.
(= (file:overridden $host $items)
   (let (Host $words $own $same) $host (if (gslt:member Whole $same) (gslt:dedup (file:each-overridden $host $items)) LNil)))
(= (file:each-overridden $host LNil) LNil)
(= (file:each-overridden $host (LCons $item $rest))
   (let $more (file:each-overridden $host $rest)
     (case (case $item (((Equation $form) (file:function-of $form)) ($_ none)))
       (((some $name) (if (program:taken-word? $host $name) (LCons (Otherwise $name "an equation for a word of the host") $more) $more)) ($_1 $more)))))
; A word of the host that the program hands on, and that the definition does not know.
(= (file:unsaid LNil) LNil)
(= (file:unsaid (LCons $entry $rest))
   (let $more (file:unsaid $rest) (case $entry (((Unsaid $word) (LCons (Otherwise $word "the definition does not say what this word of the host does") $more)) ($_ $more)))))
(= (file:other-types $host $types)
   (let (Host $words $own $same) $host (if (gslt:member Whole $same) (file:each-other-type $types) LNil)))
(= (file:each-other-type LNil) LNil)
(= (file:each-other-type (LCons $entry $rest))
   (let $more (file:each-other-type $rest) (case $entry (((gslt:bad $why $name) (LCons (Otherwise $name $why) $more)) ($_ $more)))))
(= (file:types-for $host $types)
   (let (Host $words $own $same) $host (if (gslt:member Whole $same) (file:without-bad $types) $types)))
(= (file:without-bad LNil) LNil)
(= (file:without-bad (LCons $entry $rest)) (let $more (file:without-bad $rest) (case $entry (((gslt:bad $why $what) $more) ($_ (LCons $entry $more))))))
; Its equations and types, and the rest.
(= (file:said LNil) LNil)
(= (file:said (LCons $item $rest))
   (let $more (file:said $rest) (case $item (((Equation $form) (LCons $form $more)) ((Type $form2) (LCons $form2 $more)) ($_ $more)))))
(= (file:others LNil) LNil)
(= (file:others (LCons $item $rest))
   (let $more (file:others $rest) (case $item (((Asks $form) (LCons $form $more)) ((Fact $form2) (LCons $form2 $more)) ($_ $more)))))
; (Held FORM WHY WORD) for a question that has to stay, see file:held-by.
(= (file:asked $changes LNil) LNil)
(= (file:asked $changes (LCons $item $rest))
   (let $more (file:asked $changes $rest)
     (case $item (((Asks $form) (LCons (case (file:held-by $changes $form) (((Because $why $word) (Held $form $why $word)) ($_1 $form))) $more)) ($_ $more)))))
; Everything that runs: the bodies and the rest.
(= (file:running $items) (gslt:append (file:bodies $items) (file:others $items)))
(= (file:bodies LNil) LNil)
(= (file:bodies (LCons $item $rest))
   (let $more (file:bodies $rest)
     (case $item (((Equation (form (LCons $_ (LCons $_1 (LCons $body LNil))))) (LCons $body $more)) ($_2 $more)))))

; ---- the program's own space ----
; Any space can be this one if &self is a value somewhere: SELF is Anywhere then,
; and otherwise Named.
(= (file:self $items) (if (file:any-hands-on? (file:running $items)) Anywhere Named))
(= (file:any-hands-on? LNil) False)
(= (file:any-hands-on? (LCons $form $forms)) (if (file:hands-on? $form) True (file:any-hands-on? $forms)))
(= (file:hands-on? $form)
   (case $form
     (((token $word) (== $word "&self"))
      ((form (LCons (token $asked) (LCons (token "&self") $rest))) (if (gslt:member $asked (file:words-of-spaces)) (file:any-hands-on? $rest) True))
      ((form $fields) (file:any-hands-on? $fields))
      ($_ False))))
(= (file:words-of-spaces)
   (gslt:append (file:changing-words) (gslt:tuple-list (quote ("match" "get-atoms" "import!")))))
(= (file:changing-words)
   (gslt:tuple-list (quote ("add-atom" "remove-atom" "add-atoms" "add-reduct" "add-atom-nodup" "remove-all-atom" "remove-all-atoms"))))
(= (file:own-space? $self $space)
   (case $space (((token "&self") True) ($_ (== $self Anywhere)))))

; ---- what it reads ----
; (Read KNOWN PATTERN) for each question to this space. KNOWN are the variables
; that have a value there.
(= (file:reads-of $self $form)
   (case $form (((form (LCons (token "=") (LCons $head (LCons $body LNil)))) (file:reads $self (petta:formals $head) $body)) ($_ (file:reads $self LNil $form)))))
(= (file:reads $self $known $form)
   (case $form
     (((form (LCons (token "match") (LCons $space (LCons $pattern (LCons $body LNil)))))
       (gslt:append (file:reads-with $self $known $space $pattern)
         (gslt:append (file:reads $self $known $space) (file:reads $self (gslt:append (petta:formals $pattern) $known) $body))))
      ((form (LCons (token "let") (LCons $pattern2 (LCons $value (LCons $body2 LNil)))))
       (gslt:append (file:reads $self $known $value) (file:reads $self (gslt:append (petta:formals $pattern2) $known) $body2)))
      ((form (LCons (token "case") (LCons $value2 (LCons (form $arms) LNil)))) (gslt:append (file:reads $self $known $value2) (file:reads-in-arms $self $known $arms)))
      ((form (LCons (token "get-atoms") (LCons $space2 LNil))) (file:reads-with $self $known $space2 (token "$any")))
      ((form (LCons (token "remove-atom") (LCons $space3 (LCons $atom LNil)))) (file:reads-with $self $known $space3 $atom))
      ; PeTTa translates with this function.
      ((form (LCons (token "add-translator-rule!") (LCons $name LNil)))
       (LCons (Read LNil (petta:form2 "=" (form (LCons $name (LCons (token "$any") LNil))) (token "$any2"))) LNil))
      ((form $fields) (file:reads-in $self $known $fields))
      ($_ LNil))))
; A conjunction asks each of its patterns.
(= (file:reads-with $self $known $space $pattern)
   (if (file:own-space? $self $space)
       (case $pattern (((form (LCons (token ",") $patterns)) (file:read-each $known $patterns)) ($_ (LCons (Read $known $pattern) LNil))))
       LNil))
(= (file:read-each $known LNil) LNil)
(= (file:read-each $known (LCons $pattern $patterns)) (LCons (Read $known $pattern) (file:read-each (gslt:append (petta:formals $pattern) $known) $patterns)))
(= (file:reads-in $self $known LNil) LNil)
(= (file:reads-in $self $known (LCons $field $fields)) (gslt:append (file:reads $self $known $field) (file:reads-in $self $known $fields)))
(= (file:reads-in-arms $self $known LNil) LNil)
(= (file:reads-in-arms $self $known (LCons $arm $arms))
   (gslt:append (case $arm (((form (LCons $pattern (LCons $body LNil))) (file:reads $self (gslt:append (petta:formals $pattern) $known) $body)) ($_ LNil)))
     (file:reads-in-arms $self $known $arms)))
; Whether one of them can be answered with this equation.
(= (file:any-may-match? LNil $form) False)
(= (file:any-may-match? (LCons (Read $known $pattern) $reads) $form)
   (if (file:may-match? $known $pattern $form) True (file:any-may-match? $reads $form)))
(= (file:may-match? $known $pattern $form)
   (case ($pattern $form)
     ((($_ none) False)
      (((token $a) $_1)
       (if (petta:formal? $a) (not (gslt:member $a $known)) (case $form (((token $b) (or (== $a $b) (petta:formal? $b))) ($_2 False)))))
      (($_3 (token $b2)) (petta:formal? $b2))
      (((form $xs) (form $ys)) (file:all-may-match? $known $xs $ys))
      ($_4 False))))
(= (file:all-may-match? $known $xs $ys)
   (case ($xs $ys)
     (((LNil LNil) True)
      (((LCons $x $more) (LCons $y $rest)) (if (file:may-match? $known $x $y) (file:all-may-match? $known $more $rest) False))
      ($_ False))))

; ---- what it changes ----
; (Changes WORD) for a word that gets or loses equations while the program runs,
; (Retypes WORD) for one that gets or loses a type, and Unknown for WORD if only a run
; knows which.
(= (file:changes $items)
   (let* (($running (file:running $items)) ($self (file:self $items)) ($equations (file:has-equations? $self $running)))
     (gslt:dedup (gslt:append (if (file:imports-later? $items) (LCons (Changes Unknown) LNil) LNil) (file:changes-in $self $equations $running)))))
; Whether it imports anything while it runs, not as a question of its own.
(= (file:imports-later? LNil) False)
(= (file:imports-later? (LCons $item $rest))
   (if (case $item
         (((Equation (form (LCons $_ (LCons $_1 (LCons $body LNil))))) (file:has-import? $body))
          ((Asks (form (LCons (token "import!") $fields))) (file:any-import? $fields))
          ((Asks $form) (file:has-import? $form))
          ($_2 False)))
       True (file:imports-later? $rest)))
(= (file:has-import? $form)
   (case $form (((form (LCons (token "import!") $_)) True) ((form $fields) (file:any-import? $fields)) ($_1 False))))
(= (file:any-import? LNil) False)
(= (file:any-import? (LCons $form $forms)) (if (file:has-import? $form) True (file:any-import? $forms)))
(= (file:changes-in $self $equations LNil) LNil)
(= (file:changes-in $self $equations (LCons $form $forms))
   (gslt:append
     (case $form
       (; It runs a text, whatever that defines.
        ((form (LCons (token "process_metta_string") $_4)) (LCons (Changes Unknown) LNil))
        ((form (LCons (token $word) (LCons $space (LCons $what LNil))))
         (gslt:append (if (if (gslt:member $word (file:changing-words)) (file:own-space? $self $space) False) (file:changed-with $equations $word $what) LNil)
           (file:changes-in $self $equations (LCons $space (LCons $what LNil)))))
        ((form $fields) (file:changes-in $self $equations $fields))
        ($_ LNil)))
     (file:changes-in $self $equations $forms)))
(= (file:changed-with $equations $word $what)
   (case ($word $what)
     ((("add-atoms" (form $atoms)) (file:changed-by-each $equations $atoms))
      (("add-atoms" $_) (file:changed-by $equations (token "$atom")))
      (("add-reduct" $_1) (file:changed-by $equations (token "$atom")))
      ($_2 (file:changed-by $equations $what)))))
(= (file:changed-by-each $equations LNil) LNil)
(= (file:changed-by-each $equations (LCons $atom $atoms)) (gslt:append (file:changed-by $equations $atom) (file:changed-by-each $equations $atoms)))
(= (file:changed-by $equations $atom)
   (case $atom
     (((form (LCons (token $relation) (LCons $head $_)))
       (if (petta:formal? $relation) (file:unknown $equations)
           (if (== $relation "=") (LCons (Changes (file:word-of $head)) LNil)
               (if (== $relation ":") (LCons (Retypes (file:word-of $head)) LNil) LNil))))
      ((token $text) (if (petta:formal? $text) (file:unknown $equations) LNil))
      ((form (LCons (token $word) LNil)) LNil)
      ((form LNil) LNil)
      ($_1 (file:unknown $equations)))))
(= (file:unknown $equations) (if $equations (LCons (Changes Unknown) LNil) LNil))
(= (file:word-of $head)
   (case $head
     (((form (LCons (token $name) $_)) (if (petta:formal? $name) Unknown $name))
      ((token $name2) (if (petta:formal? $name2) Unknown $name2))
      ($_1 Unknown))))
; Whether an equation can be a value: one stands in an expression, a text is
; read, or the program reads atoms of its own of any form.
(= (file:has-equations? $self LNil) False)
(= (file:has-equations? $self (LCons $form $forms))
   (if (case $form
         (((form (LCons (token $word) (LCons $space (LCons $atom $rest))))
           (if (and (gslt:member $word (file:words-of-spaces)) (file:is-equation? $atom)) (file:has-equations? $self $rest)
               (if (and (== $word "match") (file:own-space? $self $space)) (or (file:open? $atom) (file:has-equations? $self (LCons $atom $rest)))
                   (if (or (== $word "=") (gslt:member $word (file:reading-words))) True (file:has-equations? $self (LCons $space (LCons $atom $rest)))))))
          ((form (LCons (token $word2) $fields)) (if (or (== $word2 "=") (gslt:member $word2 (file:reading-words))) True (file:has-equations? $self $fields)))
          ((form $fields2) (file:has-equations? $self $fields2))
          ((token $text) (== $text "="))
          ($_ False)))
       True (file:has-equations? $self $forms)))
(= (file:reading-words) (gslt:tuple-list (quote ("parse" "sread" "get-atoms" "atom_to_term" "term_to_atom" "read_term" "str:string->term"))))
(= (file:is-equation? $form) (case $form (((form (LCons (token "=") $_)) True) ($_1 False))))
(= (file:open? $pattern)
   (case $pattern (((token $text) (petta:formal? $text)) ((form (LCons (token $head) $_)) (petta:formal? $head)) ($_1 False))))

; A word that gets a type may take its operands as they are written, and then this
; form has to stay. So has every form if any word can get a type or an equation.
(= (file:held-by $changes $form)
   (if (or (gslt:member (Changes Unknown) $changes) (gslt:member (Retypes Unknown) $changes)) (Because "only a run knows which words change" "any word")
       (file:retyped-in $changes $form)))
(= (file:retyped-in LNil $form) none)
(= (file:retyped-in (LCons $change $changes) $form)
   (case (case $change
           (((Retypes $word) (if (gslt:member $word (program:mentions $form)) (Because "a word gets a type while the program runs" $word) none))
            ((Otherwise $word2 $why) (if (file:says? $word2 $form) (Because $why $word2) none))
            ; A form of PeTTa that gets an equation is no longer what the definition says.
            ((Changes $word3) (if (if (== $word3 Unknown) False (program:host-word? $word3)) (if (file:says? $word3 $form) (Because "an equation for a word of the host" $word3) none) none))
            ($_ none)))
     ((none (file:retyped-in $changes $form)) ($found $found))))

(= (file:says? $word $form)
   (case $form (((token $text) (== $text $word)) ((form $fields) (file:any-says? $word $fields)) ($_ False))))
(= (file:any-says? $word LNil) False)
(= (file:any-says? $word (LCons $form $forms)) (if (file:says? $word $form) True (file:any-says? $word $forms)))

; ---- what is refused ----
; WORDS are those of the program: a change of any other one is nothing to it.
(= (file:refused $host $functions $items $changes)
   (let $words (gslt:append (host:function-names $functions) (gslt:collect-fields program:mentions (file:running $items)))
     (file:first-refused $host $words $changes)))
(= (file:first-refused $host $words LNil) none)
(= (file:first-refused $host $words (LCons $change $changes))
   (let (Host $constants $own $same) $host
     (case (case $change
             (((Retypes $name)
               (if (and (not (gslt:member Whole $same)) (or (== $name Unknown) (gslt:member $name $words)))
                   (some (gslt:bad "a program that gives a word of its own a new type while it runs" $name)) none))
              ((Changes $name2)
               (if (and (not (gslt:member Whole $same)) (and (not (== $name2 Unknown)) (program:taken-word? $host $name2))) (some (gslt:bad "an equation for a word of the host" $name2))
                   (if (and (not (gslt:member Whole $same)) (or (== $name2 Unknown) (gslt:member $name2 $words)))
                       (some (gslt:bad "a program that gives a word of its own new equations while it runs" $name2)) none)))
              ($_ none)))
       ((none (file:first-refused $host $words $changes)) ($bad $bad)))))
; Those with a name, for the functions of Words.
(= (file:named LNil) LNil)
(= (file:named (LCons $change $changes))
   (let $more (file:named $changes) (case $change (((Changes Unknown) $more) ((Changes $name) (LCons $change $more)) ($_ $more)))))

; ---- what stays ----
; FORMS are the unfolded equations, each beside the residual that it comes from.
; (Stays FORM NAME) is one that is as it was written because the program reads or
; changes it, and (StaysFor FORM NAME WHY WHAT) one that the definition does not cover.
(= (file:kept $host $items $changes $forms $residuals)
   (let* (($self (file:self $items)) ($first (file:each-covered $host $changes $forms $residuals))
          ($reads (gslt:append (file:reads-of-each $self (file:forms $first)) (file:reads-of-each $self (file:others $items)))))
     (file:each-kept $host $changes $reads $first $residuals)))
(= (file:each-covered $host $changes LNil LNil) LNil)
(= (file:each-covered $host $changes (LCons $form $forms) (LCons (Residual $name $inputs $tree (Origin $data $source)) $rest))
   (LCons
     (if (== $source none) (Unfolds $form $name)
         (case ($tree $form (file:held-by $changes $source))
           ((((AsWritten $why $what) $_ $_1) (StaysFor (file:plain $source) $name $why $what))
            (($_2 (gslt:bad $why2 $what2) $_3) (let (Host $words $own $same) $host (if (gslt:member Whole $same) (StaysFor (file:plain $source) $name $why2 $what2) (gslt:bad $why2 $what2))))
            (($_4 $_5 (Because $why3 $word)) (StaysFor (file:plain $source) $name $why3 $word))
            ($_6 (Unfolds $form $name)))))
     (file:each-covered $host $changes $forms $rest)))
; An equation that cannot be unfolded, as a residual.
(= (file:or-as-written $words $equations $done)
   (let (Words $functions $labels (Host $constants $own $same)) $words
     (if (gslt:member Whole $same) (file:each-or-as-written $equations $done) $done)))
(= (file:each-or-as-written LNil $done) $done)
(= (file:each-or-as-written (LCons (Written $name $patterns $body) $equations) (LCons $here $done))
   (LCons
     (case $here
       (((gslt:bad $why $what)
         (Residual $name (program:unknown (gslt:length $patterns) 1) (AsWritten $why $what) (Origin LNil (petta:form2 "=" (form (LCons (token $name) $patterns)) $body))))
        ($_ $here)))
     (file:each-or-as-written $equations $done)))
(= (file:reads-of-each $self LNil) LNil)
(= (file:reads-of-each $self (LCons $form $forms)) (gslt:append (file:reads-of $self $form) (file:reads-of-each $self $forms)))
(= (file:each-kept $host $changes $reads LNil LNil) LNil)
(= (file:each-kept $host $changes $reads (LCons $here $forms) (LCons (Residual $name $inputs $tree (Origin $data $source)) $rest))
   (LCons
     (case $here
       (((Unfolds $form $_)
         (if (== $source none) $here
             (if (gslt:member (Changes $name) $changes) (Stays (file:plain $source) $name)
                 (if (file:read-and-changed? $reads $form $source)
                     (let (Host $words $own $same) $host
                       (if (gslt:member Whole $same) (Stays (file:plain $source) $name) (gslt:bad "this reads an equation that the unfolding has changed" $name)))
                     $here))))
        ($_1 $here)))
     (file:each-kept $host $changes $reads $forms $rest)))
(= (file:read-and-changed? $reads $form $source)
   (if (file:same-equation? $source $form) False (or (file:any-may-match? $reads $form) (file:any-may-match? $reads $source))))
(= (file:same-equation? $source $form) (case (petta:match-term $source $form LNil) (((Names $_) True) ($_1 False))))
; The first of these equations that READS can be answered with and that the
; unfolding has changed.
(= (file:changed-for $reads LNil $residuals) none)
(= (file:changed-for $reads (LCons $kept $rest) (LCons (Residual $name $inputs $tree (Origin $data $source)) $residuals))
   (case $kept
     (((Unfolds $form $_) (if (if (== $source none) False (file:read-and-changed? $reads $form $source)) (some $name) (file:changed-for $reads $rest $residuals)))
      ($_1 (file:changed-for $reads $rest $residuals)))))
; Every $_ of a text had got a name of its own.
(= (file:plain $form)
   (case $form
     (((token $text) (if (str:starts-with $text "$_ ") (token "$_") $form))
      ((form $fields) (form (file:each-plain $fields)))
      ($_ $form))))
(= (file:each-plain LNil) LNil)
(= (file:each-plain (LCons $form $forms)) (LCons (file:plain $form) (file:each-plain $forms)))
(= (file:forms LNil) LNil)
(= (file:forms (LCons $kept $rest)) (LCons (case $kept (((Unfolds $form $_) $form) ((Stays $form2 $_1) $form2) ((StaysFor $form3 $_2 $_3 $_4) $form3) ($bad $bad))) (file:forms $rest)))
; The residuals of the equations that are unfolded in the end.
(= (file:unfolded-only LNil LNil) LNil)
(= (file:unfolded-only (LCons $here $kept) (LCons $residual $residuals))
   (let $more (file:unfolded-only $kept $residuals) (case $here (((Unfolds $_ $_1) (LCons $residual $more)) ($_2 $more)))))
(= (file:staying LNil) LNil)
(= (file:staying (LCons $kept $rest)) (let $more (file:staying $rest) (case $kept (((Stays $_ $name) (LCons (Function $name) $more)) ((StaysFor $_2 $name2 $why $what) (LCons (Equation $name2 $why $what) $more)) ($_1 $more)))))

; ---- its questions ----
; (Answered FORM RESIDUAL) for one that is unfolded.
(= (file:each-written $host $as LNil) LNil)
(= (file:each-written $host $as (LCons $question $rest))
   (LCons
     (case $question
       (((Remains $why $what) $question)
        ($_ (case (host:equation $as $question)
              (((form (LCons (token "=") (LCons $_1 (LCons $body LNil)))) (Answered (file:asking $body) $question))
               ((gslt:bad $why2 $what2) (let (Host $words $own $same) $host (if (gslt:member Whole $same) (Remains $why2 $what2) (gslt:bad $why2 $what2)))))))))
     (file:each-written $host $as $rest)))
; !7 is no question for the reader of a file.
(= (file:asking $body) (case $body (((token $_) (petta:form3 "let" (token "$_") (form LNil) $body)) ($_1 $body))))
(= (file:answered LNil) LNil)
(= (file:answered (LCons $question $rest)) (let $more (file:answered $rest) (case $question (((Answered $_ $residual) (LCons $residual $more)) ($_1 $more)))))
(= (file:remaining LNil) LNil)
(= (file:remaining (LCons $question $rest)) (let $more (file:remaining $rest) (case $question (((Remains $why $what) (LCons (Question $why $what) $more)) ($_ $more)))))

; ---- the file again ----
; Every part at its place. An equation that the definition adds for a function
; comes after the last one of that function.
(= (file:texts $items $kept $questions)
   (let (Split $written $added) (file:split (gslt:length (file:bodies $items)) $kept) (file:in-order $items $written $added $questions)))
(= (file:split $count $kept)
   (if (== $count 0) (Split LNil $kept)
       (let* (((LCons $first $rest) $kept) ((Split $written $added) (file:split (- $count 1) $rest))) (Split (LCons $first $written) $added))))
(= (file:in-order LNil $written $added $questions) LNil)
(= (file:in-order (LCons $item $rest) $written $added $questions)
   (case $item
     (((Equation $source)
       (let* (((LCons $kept $more) $written) ((LCons $form $_) (file:forms (LCons $kept LNil))) ($name (file:name-of $kept))
              ($now (if (gslt:member $name (file:names-of $more)) LNil (file:for-name $name $added))))
         (LCons (gslt:transform-text $form) (gslt:append (host:texts (file:forms $now)) (file:in-order $rest $more $added $questions)))))
      ((Asks $asked)
       (let* (((LCons $question $others) $questions) ($now2 (case $question (((Answered $form4 $_1) $form4) ($_2 (file:plain $asked))))) ($text (gslt:transform-text $now2)))
         (LCons (str:concat "!" $text) (file:in-order $rest $written $added $others))))
      ((Type $form2) (LCons (gslt:transform-text (file:plain $form2)) (file:in-order $rest $written $added $questions)))
      ((Fact $form3) (LCons (gslt:transform-text (file:plain $form3)) (file:in-order $rest $written $added $questions))))))
(= (file:name-of $kept) (case $kept (((Unfolds $_ $name) $name) ((Stays $_1 $name2) $name2) ((StaysFor $_2 $name3 $_3 $_4) $name3))))
(= (file:names-of LNil) LNil)
(= (file:names-of (LCons $kept $rest)) (LCons (file:name-of $kept) (file:names-of $rest)))
(= (file:for-name $name LNil) LNil)
(= (file:for-name $name (LCons $kept $rest)) (let $more (file:for-name $name $rest) (if (== (file:name-of $kept) $name) (LCons $kept $more) $more)))
