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

; ---- what a file imports ----
; (import! &self FILE) puts the forms of FILE in its place, each file once. A name is
; looked up from the file that asks for it, and (library NAME) in FOLDERS.
; (Read FORMS), or (gslt:bad REASON FILE).
;
; Of an imported file comes what the program can use: a function that no name in it
; leads to changes no answer (SpaceTheory.Reachable.unchanged in the Lean project),
; unless the program reads its equations or its type by a pattern. A word of the
; language can be asked without its name, as get-type by every declared type.
(= (file:with-imports $path $folders)
   (case (fs:try-canonical-path $path)
     (((FS:CanonicalPath $own)
       (case (file:taken-from $own $folders Program (LCons $own LNil))
         (((Spliced $forms $seen) (Read (file:used $forms))) ($bad $bad))))
      ($_ (gslt:bad "there is no such file" $path)))))
(= (file:taken-from $path $folders $where $seen)
   (case (fs:read-text-result $path 0 "raw")
     ((("ok" $text) (case (program:read $text) (((Read $forms) (file:spliced $path $folders $where $seen $forms)) ($bad $bad))))
      ($_ (gslt:bad "this file cannot be read" $path)))))
; (Spliced FORMS SEEN), and each form of an imported file is (Imported FORM). What its
; questions answer is not printed.
(= (file:spliced $path $folders $where $seen $forms)
   (case $forms
     (((LCons (token "!") (LCons $asked $more))
       (case (file:imported $path $folders $where $seen $asked)
         (((Spliced $there $seen1) (file:and-then $there (file:spliced $path $folders $where $seen1 $more)))
          ($bad $bad))))
      ((LCons $form $more2) (file:and-then (LCons (file:marked $where $form) LNil) (file:spliced $path $folders $where $seen $more2)))
      ($_ (Spliced LNil $seen)))))
(= (file:and-then $first $spliced) (case $spliced (((Spliced $rest $seen) (Spliced (gslt:append $first $rest) $seen)) ($bad $bad))))
(= (file:marked $where $form) (if (== $where Program) $form (Imported $form)))
(= (file:imported $path $folders $where $seen $asked)
   (case $asked
     (((form (LCons (token "import!") (LCons $space (LCons $file LNil))))
       (case (file:found $path $folders $file)
         (((some $own)
           (if (not (== $space (token "&self"))) (gslt:bad "an import into another space" (gslt:transform-text $asked))
               (case (if (gslt:member $own $seen) (Spliced LNil $seen) (file:taken-from $own $folders Library (LCons $own $seen)))
                 (((Spliced $forms $seen1) (Spliced (gslt:append $forms (if (== $where Program) (LCons (token "!") (LCons (token "True") LNil)) LNil)) $seen1))
                  ($bad $bad)))))
          ($_ (gslt:bad "an import of something else than a MeTTa file" (gslt:transform-text $file))))))
      ; What an imported file says of a rule is no question of the program.
      ((form (LCons (token "add-translator-rule!") $name)) (Spliced (if (== $where Program) (LCons (token "!") (LCons $asked LNil)) (LCons (Imported (form (LCons (token "@rule") $name))) LNil)) $seen))
      ($_1 (Spliced (LCons (file:marked $where (token "!"))
                      (LCons (file:marked $where (if (== $where Program) $asked (petta:form3 "let" (token "$_") $asked (petta:form0 "empty")))) LNil)) $seen)))))
(= (petta:form0 $word) (form (LCons (token $word) LNil)))
(= (file:found $path $folders $file)
   (case $file
     (((token $text) (file:from-file $path (if (str:starts-with $text "\"") (parse $text) $text)))
      ((form (LCons (token "library") (LCons (token $name) LNil))) (file:in-folders $folders $name))
      ($_ none))))
(= (file:from-file $path $name)
   (let $whole (if (str:ends-with $name ".metta") $name (str:concat $name ".metta"))
     (if (or (str:ends-with $name ".py") (str:ends-with $name ".pl")) none
         (case (fs:try-canonical-from-file $path $whole) (((FS:CanonicalPath $own) (some $own)) ($_ none))))))
(= (file:in-folders LNil $name) none)
(= (file:in-folders (LCons $folder $folders) $name)
   (case (file:from-file (str:concat $folder "/_.metta") $name) (((some $own) (some $own)) ($_ (file:in-folders $folders $name)))))
; The forms without the equations and types of imported functions that nothing leads
; to. Every name in a form can be called, also one that is handed on as data.
(= (file:used $forms)
   (let $entries (file:imported-functions $forms)
     (if (== $entries LNil) (file:those-used LNil $forms)
         (file:used-from $entries (gslt:dedup (gslt:append (file:words-among $entries) (gslt:collect-fields file:first-names $forms))) $forms))))
(= (file:words-among LNil) LNil)
(= (file:words-among (LCons ($name $_) $entries))
   (let $more (file:words-among $entries) (if (if (gslt:member $name (program:free-words)) False (program:host-word? $name)) (LCons $name $more) $more)))
; The forms of a program that its questions can come to. A program without a question is
; there for others, and all of it is asked for.
(= (file:asked-for $forms) (if (file:any-question? $forms) (file:used (file:as-imported $forms)) $forms))
(= (file:any-question? LNil) False)
(= (file:any-question? (LCons $form $forms)) (if (== $form (token "!")) True (file:any-question? $forms)))
(= (file:as-imported $forms)
   (case $forms
     (((LCons (token "!") (LCons $asked $more)) (LCons (token "!") (LCons $asked (file:as-imported $more))))
      ((LCons $form $rest) (LCons (Imported $form) (file:as-imported $rest))) ($_ LNil))))
; The functions of FORMS that are not in ASKED.
(= (file:left-out $forms $asked)
   (let* (($all (gslt:dedup (gslt:collect-fields file:defines $forms))) ($left (gslt:dedup (gslt:collect-fields file:defines $asked)))) (gslt:filter-out $all $left)))
; What is there can read more, and that can use and read still more.
(= (file:used-from $entries $names $forms)
   (let* (($used (file:led-to $entries $names LNil)) ($kept (file:those-used $used $forms)) ($items (file:items $kept)) ($reads (file:only-read (file:reads-of-each (file:self $items) (file:running-meant $items)))))
     (case (if (== $reads LNil) LNil (file:names-read $used $reads $forms)) ((LNil $kept) ($seen (file:used-from $entries (gslt:append $seen $used) $forms))))))
(= (file:names-read $used $reads LNil) LNil)
(= (file:names-read $used $reads (LCons $form $forms))
   (let $more (file:names-read $used $reads $forms)
     (case $form
       (((Imported $inside)
         (case (file:function-in $inside)
           (((some $name) (if (if (or (gslt:member $name $used) (gslt:member $name $more)) False (file:any-may-match? $reads $inside)) (LCons $name $more) $more)) ($_ $more))))
        ($_1 $more)))))
(= (file:function-in $form)
   (case $form
     (((form (LCons (token $relation) (LCons $head (LCons $_ LNil))))
       (if (or (== $relation "=") (== $relation ":"))
           (case $head (((form (LCons (token $name) $_1)) (if (petta:formal? $name) none (some $name))) ((token $name2) (if (petta:formal? $name2) none (some $name2))) ($_2 none))) none))
      ($_3 none))))
(= (file:imported-functions LNil) LNil)
(= (file:imported-functions (LCons $form $forms))
   (let $more (file:imported-functions $forms)
     (case $form
       (((Imported $inside) (case (file:function-in $inside) (((some $name) (LCons ($name (gslt:dedup (petta:words-in $inside))) $more)) ($_ $more)))) ($_1 $more)))))
; What an imported file says of its rules calls none of them.
(= (file:first-names $form)
   (case $form
     (((Imported (form (LCons (token "@rule") $_0))) LNil)
      ((Imported $inside) (if (== (file:function-in $inside) none) (petta:words-in $inside) LNil))
      ($_ (petta:words-in $form)))))
(= (petta:words-in $form)
   (case $form (((token $text) (if (petta:formal? $text) LNil (LCons $text LNil))) ((form $fields) (gslt:collect-fields petta:words-in $fields)) ($_ LNil))))
(= (file:led-to $entries $names $seen)
   (case $names
     (((LCons $name $more)
       (if (gslt:member $name $seen) (file:led-to $entries $more $seen) (file:led-to $entries (gslt:append (file:names-for $name $entries) $more) (LCons $name $seen))))
      ($_ $seen))))
(= (file:names-for $name LNil) LNil)
(= (file:names-for $name (LCons ($here $words) $rest)) (let $more (file:names-for $name $rest) (if (== $here $name) (gslt:append $words $more) $more)))
(= (file:those-used $names LNil) LNil)
(= (file:those-used $names (LCons $form $forms))
   (let $more (file:those-used $names $forms)
     (case $form
       (((Imported $inside) (case (file:function-in $inside) (((some $name) (if (gslt:member $name $names) (LCons $inside $more) $more)) ($_ (LCons $inside $more)))))
        ($_1 (LCons $form $more))))))

; ---- names that Relay has for itself ----
; A program can define a function whose name is a word of Relay, as the library of
; PeTTa for the words of HE does with unify. If the program only calls it, the function
; gets another name, own-unify. A name that is a value as well could be printed, and
; then the equation is refused, see program:taken-word?.
(= (file:with-own-names $host $forms)
   (let $names (file:only-called (file:names-of-relay $host (gslt:dedup (gslt:collect-fields file:defines $forms))) $forms)
     (if (== $names LNil) $forms (file:each-renamed $names $forms))))
(= (file:defines $form)
   (case $form (((form (LCons (token "=") (LCons (form (LCons (token $name) $_)) $_1))) (if (petta:formal? $name) LNil (LCons $name LNil))) ($_2 LNil))))
(= (file:names-of-relay $host LNil) LNil)
(= (file:names-of-relay $host (LCons $name $names))
   (let $more (file:names-of-relay $host $names) (if (if (relay:word? $name) (not (program:said-word? $host $name)) False) (LCons $name $more) $more)))
(= (file:only-called LNil $forms) LNil)
(= (file:only-called (LCons $name $names) $forms)
   (let $more (file:only-called $names $forms) (if (file:calls-only-each? $name $forms) (LCons $name $more) $more)))
(= (file:calls-only? $name $form)
   (case $form
     (((token $text) (not (== $text $name)))
      ((form (LCons (token "quote") $quoted)) (not (file:any-says? $name $quoted)))
      ((form (LCons (token ":") (LCons (token $_) $type))) (file:calls-only-each? $name $type))
      ((form (LCons (token $_1) $fields)) (file:calls-only-each? $name $fields))
      ((form $fields1) (file:calls-only-each? $name $fields1)))))
(= (file:calls-only-each? $name LNil) True)
(= (file:calls-only-each? $name (LCons $form $forms)) (if (file:calls-only? $name $form) (file:calls-only-each? $name $forms) False))
(= (file:renamed $names $form)
   (case $form (((token $text) (if (gslt:member $text $names) (token (str:concat "own-" $text)) $form)) ((form $fields) (form (file:each-renamed $names $fields))) ($_ $form))))
(= (file:each-renamed $names LNil) LNil)
(= (file:each-renamed $names (LCons $form $forms)) (LCons (file:renamed $names $form) (file:each-renamed $names $forms)))

; ---- functions whose answer is a program ----
; After (add-translator-rule! f) the answer of f is a program that takes the place of the
; call, as (for $x $all BODY) becomes (let $x (superpose $all) BODY). If f has one
; equation, with its answer under quote, this happens here: (Rule NAME PARAMETERS KINDS
; ANSWER). Every other answer is a value, and its value is the value itself, so the call
; is like others.
(= (file:expanded $forms)
   (let $names (file:rule-names $forms)
     (if (== $names LNil) $forms
         (let $rules (file:rules $names $forms) (file:each-expanded "0" 1 $rules (file:without-rules $names (file:rules-of $rules) $forms))))))
(= (file:rule-names LNil) LNil)
(= (file:rule-names (LCons $form $forms))
   (let $more (file:rule-names $forms)
     (case $form (((form (LCons (token "add-translator-rule!") (LCons (token $name) LNil))) (LCons $name $more)) ((form (LCons (token "@rule") (LCons (token $name2) LNil))) (LCons $name2 $more)) ($_ $more)))))
(= (file:rules LNil $forms) LNil)
(= (file:rules (LCons $name $names) $forms)
   (let $more (file:rules $names $forms)
     (case (file:equations-for $name $forms)
       (((LCons (form (LCons $_ (LCons (form (LCons $_1 $patterns)) (LCons (form (LCons (token "quote") (LCons $answer LNil))) LNil)))) LNil)
         (let $parameters (gslt:collect-fields petta:formals $patterns)
           (if (if (relay:all-names? $patterns) (== (gslt:length (gslt:dedup $parameters)) (gslt:length $parameters)) False)
               (LCons (Rule $name $parameters (file:kinds-for $name $forms) $answer) $more) $more)))
        ($_2 $more)))))
(= (file:equations-for $name LNil) LNil)
(= (file:equations-for $name (LCons $form $forms))
   (let $more (file:equations-for $name $forms)
     (case $form (((form (LCons (token "=") (LCons (form (LCons (token $here) $_)) $_1))) (if (== $here $name) (LCons $form $more) $more)) ($_2 $more)))))
(= (file:kinds-for $name LNil) LNil)
(= (file:kinds-for $name (LCons $form $forms))
   (case $form
     (((form (LCons (token ":") (LCons (token $here) (LCons (form (LCons (token "->") $types)) LNil)))) (if (== $here $name) (program:kinds-of-types $types) (file:kinds-for $name $forms)))
      ($_ (file:kinds-for $name $forms)))))
(= (file:rules-of LNil) LNil)
(= (file:rules-of (LCons (Rule $name $parameters $kinds $answer) $rest)) (LCons $name (file:rules-of $rest)))
; NAMES are those that are declared so, and the equations of DONE are not needed.
(= (file:without-rules $names $done LNil) LNil)
(= (file:without-rules $names $done (LCons $form $forms))
   (let $more (file:without-rules $names $done $forms)
     (case $form
       (((form (LCons (token "add-translator-rule!") (LCons (token $name) LNil))) (LCons (token "True") $more))
        ((form (LCons (token "@rule") $_2)) $more)
        ($_ (case (file:function-in $form) (((some $here) (if (gslt:member $here $done) $more (LCons $form $more))) ($_1 (LCons $form $more)))))))))
(= (file:each-expanded $at $n $rules LNil) LNil)
(= (file:each-expanded $at $n $rules (LCons $form $forms)) (LCons (file:expand (gslt:format "{}.{}" $at $n) $rules $form) (file:each-expanded $at (+ $n 1) $rules $forms)))
(= (file:expand $at $rules $form)
   (case $form
     (((form (LCons (token "quote") $_)) $form)
      ((form (LCons (token $word) $operands))
       (case (file:rule-for $word (gslt:length $operands) $rules)
         (((Rule $name $parameters $kinds $answer)
           (let* (($inner (file:each-expanded $at 1 $rules $operands)) ((Placed-in $pairs $before) (file:placed-in $at 1 $parameters $kinds $inner)) ($others (gslt:filter-out (gslt:dedup (petta:formals $answer)) $parameters))
                  ($own (file:names-at $at $others)) ($now (code:put (gslt:append $pairs $own) $answer)))
             (file:expand (gslt:format "{}.0" $at) (file:other-rules $name $rules) (file:let-before $before $now))))
          ($_1 (form (LCons (token $word) (file:each-expanded $at 1 $rules $operands)))))))
      ((form $fields) (form (file:each-expanded $at 1 $rules $fields)))
      ($_2 $form))))
(= (file:rule-for $word $count LNil) none)
(= (file:rule-for $word $count (LCons (Rule $name $parameters $kinds $answer) $rest))
   (if (if (== $name $word) (== (gslt:length $parameters) $count) False) (Rule $name $parameters $kinds $answer) (file:rule-for $word $count $rest)))
; The operands are ready before. A rule that its own answer uses would never come to an
; end, and stays a call.
(= (file:other-rules $name LNil) LNil)
(= (file:other-rules $name (LCons (Rule $here $parameters $kinds $answer) $rest))
   (let $more (file:other-rules $name $rest) (if (== $here $name) $more (LCons (Rule $here $parameters $kinds $answer) $more))))
; An operand of the type Atom goes in as it is written, and the value of any other one.
(= (file:placed-in $at $n LNil $kinds $operands) (Placed-in LNil LNil))
(= (file:placed-in $at $n (LCons $parameter $parameters) $kinds (LCons $operand $operands))
   (let* ((($kind $later) (case $kinds (((LCons $k $ks) ($k $ks)) ($_ (Evaluated LNil))))) ((Placed-in $pairs $before) (file:placed-in $at (+ $n 1) $parameters $later $operands)))
     (if (or (== $kind Written) (case $operand (((token $_1) True) ($_2 False)))) (Placed-in (LCons ($parameter $operand) $pairs) $before)
         (let $name (gslt:format "{} {}.{}_" $parameter $at $n) (Placed-in (LCons ($parameter (token $name)) $pairs) (LCons (Before $name $operand) $before))))))
(= (file:let-before LNil $form) $form)
(= (file:let-before (LCons (Before $name $operand) $rest) $form) (petta:form3 "let" (token $name) $operand (file:let-before $rest $form)))
(= (file:names-at $at LNil) LNil)
(= (file:names-at $at (LCons $name $names)) (LCons ($name (token (gslt:format "{} {}_" $name $at))) (file:names-at $at $names)))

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
   (let $more (file:said $rest) (case $item (((Equation $form) (LCons $form $more)) ((Added $form1) (LCons $form1 $more)) ((Type $form2) (LCons $form2 $more)) ($_ $more)))))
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
(= (file:running-meant $items) (file:bodies-only (file:meant (gslt:append (file:equations-only $items) (file:others $items)))))
(= (file:bodies-only LNil) LNil)
(= (file:bodies-only (LCons $form $forms)) (LCons (file:runs-in $form) (file:bodies-only $forms)))
(= (file:equations-only LNil) LNil)
(= (file:equations-only (LCons $item $rest)) (let $more (file:equations-only $rest) (case $item (((Equation $form) (LCons $form $more)) ((Added $form1) (LCons $form1 $more)) ($_ $more)))))
(= (file:bodies LNil) LNil)
(= (file:bodies (LCons $item $rest))
   (let $more (file:bodies $rest)
     (case $item (((Equation (form (LCons $_ (LCons $_1 (LCons $body LNil))))) (LCons $body $more)) ((Added (form (LCons $_3 (LCons $_4 (LCons $body1 LNil))))) (LCons $body1 $more)) ($_2 $more)))))

; ---- what a parameter can be ----
; The pattern of a match is often a parameter, as in (= (one $s $p) (once (match $s $p $p))).
; Then the calls of one say what it can be. FORMS is everything that runs; a function
; whose name stands anywhere else than at the head of such a call can be called with
; anything. (file:meant FORMS) has a copy of the match for each thing it can be, for
; questions about the program only.
(= (file:meant $forms) (file:each-meant $forms $forms))
(= (file:each-meant $all LNil) LNil)
(= (file:each-meant $all (LCons $form $forms)) (LCons (file:one-meant $all $form $form) (file:each-meant $all $forms)))
(= (file:one-meant $all $around $form)
   (case $form
     (((form (LCons (token $word) (LCons $space (LCons (token $name) $rest))))
       (if (if (petta:formal? $name) (or (== $word "match") (gslt:member $word (file:changing-words))) False)
           (let* (($can (file:can-be $all $around 6 (token $name))) ($then (file:all-meant $all $around $rest)))
             (form (LCons (token "superpose") (LCons (form (file:with-each $word $space $can $then)) LNil))))
           (form (LCons (token $word) (LCons (file:one-meant $all $around $space) (LCons (token $name) (file:all-meant $all $around $rest)))))))
      ((form $fields) (form (file:all-meant $all $around $fields)))
      ($_ $form))))
(= (file:all-meant $all $around LNil) LNil)
(= (file:all-meant $all $around (LCons $form $forms)) (LCons (file:one-meant $all $around $form) (file:all-meant $all $around $forms)))
(= (file:with-each $word $space LNil $rest) LNil)
(= (file:with-each $word $space (LCons $term $terms) $rest)
   (LCons (form (LCons (token $word) (LCons $space (LCons $term $rest)))) (file:with-each $word $space $terms $rest)))
; What TERM can be in the form AROUND it. A variable that is no parameter is anything.
(= (file:can-be $all $around $depth $term)
   (case (if (== $depth 0) none (file:parameter $around $term))
     (((At $name $count $i)
       (if (file:handed-on? $name $count $all) (LCons $term LNil) (file:can-be-each $all (- $depth 1) (file:handed-over $name $count $i $all))))
      ($_ (LCons $term LNil)))))
(= (file:can-be-each $all $depth LNil) LNil)
(= (file:can-be-each $all $depth (LCons (Over $term $around) $rest)) (gslt:append (file:can-be $all $around $depth $term) (file:can-be-each $all $depth $rest)))
; (At NAME COUNT I) if TERM is the operand I of the function that this equation is for.
(= (file:parameter $around $term)
   (case $around
     (((form (LCons (token "=") (LCons (form (LCons (token $name) $patterns)) $_)))
       (case (gslt:index-of $term $patterns 0) (((some $i) (At $name (gslt:length $patterns) $i)) ($_1 none))))
      ($_2 none))))
; (Over TERM AROUND) for each call: the operand, and the form that has the call.
(= (file:handed-over $name $count $i LNil) LNil)
(= (file:handed-over $name $count $i (LCons $form $forms)) (gslt:append (file:over-in $name $count $i $form (file:runs-in $form)) (file:handed-over $name $count $i $forms)))
(= (file:runs-in $form) (case $form (((form (LCons (token "=") (LCons $_ (LCons $body LNil)))) $body) ($_1 $form))))
(= (file:over-in $name $count $i $around $form)
   (case $form
     (((form (LCons (token $word) $fields))
       (gslt:append (if (if (== $word $name) (== (gslt:length $fields) $count) False) (let (some $term) (gslt:nth $fields $i) (LCons (Over $term $around) LNil)) LNil)
         (file:over-in-each $name $count $i $around $fields)))
      ((form $fields2) (file:over-in-each $name $count $i $around $fields2))
      ($_ LNil))))
(= (file:over-in-each $name $count $i $around LNil) LNil)
(= (file:over-in-each $name $count $i $around (LCons $form $forms)) (gslt:append (file:over-in $name $count $i $around $form) (file:over-in-each $name $count $i $around $forms)))
; Whether the name stands elsewhere than at the head of a call with COUNT operands.
(= (file:handed-on? $name $count LNil) False)
(= (file:handed-on? $name $count (LCons $form $forms)) (if (file:handed-in? $name $count (file:runs-in $form)) True (file:handed-on? $name $count $forms)))
(= (file:handed-in? $name $count $form)
   (case $form
     (((token $word) (== $word $name))
      ((form (LCons (token $word2) $fields)) (if (if (== $word2 $name) (not (== (gslt:length $fields) $count)) False) True (file:handed-in-any? $name $count $fields)))
      ((form $fields2) (file:handed-in-any? $name $count $fields2))
      ($_ False))))
(= (file:handed-in-any? $name $count LNil) False)
(= (file:handed-in-any? $name $count (LCons $form $forms)) (if (file:handed-in? $name $count $form) True (file:handed-in-any? $name $count $forms)))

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
; (Read PATTERN) for each question to this space, and (Takes PATTERN) for an atom that
; it removes and only a run knows.
(= (file:reads-of $self $form)
   (case $form (((form (LCons (token "=") (LCons $head (LCons $body LNil)))) (file:reads $self $body)) ($_ (file:reads $self $form)))))
(= (file:reads $self $form)
   (case $form
     (((form (LCons (token "match") (LCons $space (LCons $pattern (LCons $body LNil)))))
       (gslt:append (file:reads-with $self $space $pattern) (gslt:append (file:reads $self $space) (file:reads $self $body))))
      ((form (LCons (token "get-atoms") (LCons $space2 LNil))) (file:reads-with $self $space2 (token "$any")))
      ((form (LCons (token "remove-atom") (LCons $space3 (LCons $atom LNil))))
       (if (file:open? $atom) (if (file:own-space? $self $space3) (LCons (Takes $atom) LNil) LNil) (file:reads-with $self $space3 $atom)))
      ; PeTTa translates with this function.
      ((form (LCons (token "add-translator-rule!") (LCons $name LNil)))
       (LCons (Read (petta:form2 "=" (form (LCons $name (LCons (token "$any") LNil))) (token "$any2"))) LNil))
      ((form $fields) (file:reads-in $self $fields))
      ($_ LNil))))
; A conjunction asks each of its patterns.
(= (file:reads-with $self $space $pattern)
   (if (file:own-space? $self $space)
       (case $pattern (((form (LCons (token ",") $patterns)) (file:read-each $patterns)) ($_ (LCons (Read $pattern) LNil))))
       LNil))
(= (file:read-each LNil) LNil)
(= (file:read-each (LCons $pattern $patterns)) (LCons (Read $pattern) (file:read-each $patterns)))
(= (file:reads-in $self LNil) LNil)
(= (file:reads-in $self (LCons $field $fields)) (gslt:append (file:reads $self $field) (file:reads-in $self $fields)))
; Whether one of them can be answered with this equation. A variable can stand for
; anything, also one that has a value there: only a run knows this value.
(= (file:any-may-match? LNil $form) False)
(= (file:any-may-match? (LCons ($_ $pattern) $reads) $form)
   (if (file:may-match? $pattern $form) True (file:any-may-match? $reads $form)))
; Without the atoms that the program looks at itself before it removes them.
(= (file:only-read LNil) LNil)
(= (file:only-read (LCons $read $reads)) (let $more (file:only-read $reads) (case $read (((Takes $_) $more) ($_1 (LCons $read $more))))))
(= (file:may-match? $pattern $form)
   (case ($pattern $form)
     ((($_ none) False)
      (((token $a) $_1) (or (petta:formal? $a) (case $form (((token $b) (or (== $a $b) (petta:formal? $b))) ($_2 False)))))
      (($_3 (token $b2)) (petta:formal? $b2))
      (((form $xs) (form $ys)) (file:all-may-match? $xs $ys))
      ($_4 False))))
(= (file:all-may-match? $xs $ys)
   (case ($xs $ys)
     (((LNil LNil) True)
      (((LCons $x $more) (LCons $y $rest)) (if (file:may-match? $x $y) (file:all-may-match? $more $rest) False))
      ($_ False))))

; ---- equations that it adds and removes ----
; An equation that stands in the text, as in (add-atom &self (= (f $x) B)), is one more
; equation of the program, as long as the space has it. So it is unfolded like the
; others. (WithWritten ITEMS CHANGES): the items with a name, @equation-N, in the place of
; such an equation, and (Change N WORD EQUATION) for each, where WORD adds or removes it.
; Its variables may stand nowhere else in the form.
(= (file:with-written $items)
   (let* (((WithWritten $now $found) (file:each-with-written $items LNil))) (WithWritten (gslt:append $now (file:added $found)) $found)))
(= (file:each-with-written $items $so-far)
   (case $items
     (((LCons $item $rest)
       (let* (((Walked $now $found) (file:item-walked $item $so-far)) ((WithWritten $more $all) (file:each-with-written $rest $found))) (WithWritten (LCons $now $more) $all)))
      ($_ (WithWritten LNil $so-far)))))
(= (file:added LNil) LNil)
(= (file:added (LCons (Change $n $word $form) $rest)) (let $more (file:added $rest) (if (== $word "add-atom") (LCons (Added $form) $more) $more)))
(= (file:item-walked $item $so-far)
   (case $item
     (((Asks $form)
       (let (Walked $now $found) (file:walked $form $so-far) (if (file:apart? $now (gslt:length $so-far) $found) (Walked (Asks $now) $found) (Walked $item $so-far))))
      ((Equation $form2)
       (let (Walked $now2 $found2) (file:walked $form2 $so-far) (if (file:apart? $now2 (gslt:length $so-far) $found2) (Walked (Equation $now2) $found2) (Walked $item $so-far))))
      ($_ (Walked $item $so-far)))))
(= (file:walked $form $so-far)
   (case $form
     (((form (LCons (token "quote") $_)) (Walked $form $so-far))
      ((form (LCons (token $word) (LCons (token "&self") (LCons (form (LCons (token "=") (LCons $head (LCons $body LNil)))) LNil))))
       (if (if (or (== $word "add-atom") (== $word "remove-atom")) (not (== (file:word-of $head) Unknown)) False)
           (let* (($n (+ (gslt:length $so-far) 1)) ($name (gslt:format "@equation-{}" $n)))
             (Walked (petta:form2 $word (token "&self") (token $name)) (gslt:append $so-far (LCons (Change $n $word (petta:form2 "=" $head $body)) LNil))))
           (Walked $form $so-far)))
      ((form $fields) (let (Walked $now $found) (file:each-walked $fields $so-far) (Walked (form $now) $found)))
      ($_1 (Walked $form $so-far)))))
(= (file:each-walked LNil $so-far) (Walked LNil $so-far))
(= (file:each-walked (LCons $form $forms) $so-far)
   (let* (((Walked $now $found) (file:walked $form $so-far)) ((Walked $more $all) (file:each-walked $forms $found))) (Walked (LCons $now $more) $all)))
(= (file:apart? $form $count $found)
   (let* (($names (gslt:dedup (petta:formals $form)))) (file:none-shared? $names $count $found)))
(= (file:none-shared? $names $count LNil) True)
(= (file:none-shared? $names $count (LCons (Change $n $word $form) $rest))
   (if (if (> $n $count) (gslt:any-member (petta:formals $form) $names) False) False (file:none-shared? $names $count $rest)))

; ---- what it changes ----
; (Changes WORD) for a word that gets or loses equations while the program runs,
; (Retypes WORD) for one that gets or loses a type, and Unknown for WORD if only a run
; knows which.
(= (file:changes $items)
   (let* (($running (file:running-meant $items)) ($self (file:self $items)) ($equations (file:has-equations? $self $running)))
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
(= (file:unknown $equations) (if $equations (LCons (Changes Perhaps) LNil) LNil))
; An atom that only a run knows can be an equation. In Relay the program looks at it
; then, see relay:looked-at, and elsewhere every word can have changed.
(= (file:settled $looks LNil) LNil)
(= (file:settled $looks (LCons $change $changes))
   (let $more (file:settled $looks $changes) (if (== $change (Changes Perhaps)) (if $looks $more (LCons (Changes Unknown) $more)) (LCons $change $more))))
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
          ($reads (file:reads-of-each $self (file:meant (gslt:append (file:forms $first) (file:others $items))))))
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
