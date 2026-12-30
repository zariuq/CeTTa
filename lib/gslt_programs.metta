; A program together with the definition of its language. See lib/gslt/petta/.
;
; (gslt:program-in-metta PATH THEORY LIBRARY TEXT) unfolds the definition into
; the program TEXT, equations as PeTTa has them. The language is put together
; from the modules in langdef/basis/. The result is (MeTTa COUNT EQUATIONS), an
; ordinary PeTTa program in which nothing asks the definition any more, or what
; is wrong. With the definition of PeTTa it is the program itself.
;
; What is left to the host stands in langdef/basis/Host.module. It is used if the
; language has these theories unchanged.
!(import! &self "gslt_petta.metta")
!(import! &self "gslt/petta/code.metta")
!(import! &self "gslt/petta/unfolding.metta")
!(import! &self "gslt/petta/matching.metta")
!(import! &self "gslt/petta/variables.metta")
!(import! &self "gslt/petta/files.metta")
!(import! &self "gslt/petta/programs.metta")
!(import! &self "gslt/petta/asked.metta")
!(import! &self "gslt/petta/relay.metta")
!(import! &self "gslt/petta/host.metta")
!(import! &self (library syntax))

(= (gslt:program-in-metta $path $theory $library $text)
   (let $definition (gslt:definition-of $path $theory $library) (gslt:unfolded-program $definition $text)))

; The same in two steps, for several programs of one language.
; (Unfoldable ENV TABLE LABELS HOST) has the equations by function, the
; constructors of the language, and what it has in common with the host.
; It is read once, see gslt/petta/prepared.metta.
(= (gslt:definition-of $path $theory $library) (gslt:definition-for petta $path $theory $library))
; The same for a program that RUNS in petta or in relay.
(= (gslt:definition-for $runs $path $theory $library)
   (let $host (program:host-path $runs)
     (case (prepared:kept (LCons $path (LCons $host LNil)) program:definition-of ($runs $path $theory $library))
       (((Kept $env $groups $labels $common) (Unfoldable $env (Grouped (gslt:str-map-build $groups)) $labels $common)) ($bad $bad)))))
; (Kept ENV GROUPS LABELS HOST) has the table as a list of pairs (KEY CLAUSES), see
; unfold:table-get. A map has a vector, and not every profile of the reader has a
; form for one.
(= (program:definition-of $runs $path $theory $library)
   (case (program:table-of $runs $path $theory $library)
     (((Table $env $table $terms $words)
       (let* (((token $arity) (petta:function $env "arity")) ($own (program:owned $words (gslt:str-map-get $table $arity))) ($labels (program:labels $terms))
              ($host-theory (if (gslt:member "Float" $labels) "HostWithFloats" "Host")) ((Table $host-env $host-table $host-terms $host-words) (program:host-table $runs $host-theory))
              ($all (program:in-common $env $table $words $own $host-env $host-table $host-words)) ($common (if (== $runs relay) (relay:has $host-theory $words $all) $all))
              ($whole (if (== $runs petta) (if (program:all-of-petta? $path $theory) (LCons Whole $common) $common) (LCons (Runs $runs) (LCons (Inner (program:inner $env $terms $table)) $common))))
              ($same (if (program:keeps-calls? $env) (LCons Keeps $whole) $whole)) ((token $call) (petta:function $env "call")))
         (Kept $env (LCons ("|names" (program:own-names $call $words $same)) (program:groups-in (program:needed $env $table $same))) $labels (Host $words (gslt:append (let (token $kinds) (petta:function $env "kinds") (program:own-kinds $words (unfold:table-get $table $kinds))) $own) $same))))
      ($bad $bad))))
; Whether a call that has no meaning stays, see langdef/basis/Keeping.module.
(= (program:keeps-calls? (Env $prefix $ports $deep $dialect $types $laws)) (not (== (petta:ports "kept" $ports) none)))
; Whether this is the language that CeTTa runs. eval hands it a program that only
; a run knows, so it has to be the whole of it.
(= (program:all-of-petta? $path $theory)
   (if (== $theory "PeTTa") (let $root (system:runtime-root) (program:same-file? $path (str:concat $root "/langdef/basis/PeTTa.module"))) False))
(= (program:same-file? $a $b) (let* (($x (fs:try-canonical-path $a)) ($y (fs:try-canonical-path $b))) (== $x $y)))
; Pairs (FUNCTION CLAUSES) for what the unfolding of a program can come to. A
; question about a function that the host has the same way never gets here, so its
; arithmetic is not needed.
(= (program:needed $env $table $same)
   (let $first (LCons "value" (LCons "call" (LCons "unevaluated" (LCons "kept" LNil))))
     ; Relay has the checks of declared types from the definition.
     (program:needed-from $env $table $same (if (== (program:runs $same) relay) (LCons "checked" $first) $first) LNil)))
(= (program:needed-from $env $table $same $judgments $found)
   (case $judgments
     ((LNil $found)
      ((LCons $judgment $rest)
       (let (token $function) (petta:function $env $judgment)
         (program:needed-from $env $table $same $rest (program:reached-from $env $table $same (LCons $function LNil) $found)))))))
(= (program:reached-from $env $table $same LNil $found) $found)
(= (program:reached-from $env $table $same (LCons $function $more) $found)
   (if (not (== (gslt:lookup-type $found $function) none)) (program:reached-from $env $table $same $more $found)
       (let* (($all (unfold:table-get $table $function)) ($clauses (program:without-same $env $same $function $all)) ((Env $prefix $ports $deep $dialect $types $laws) $env))
         (if (== $all LNil) (program:reached-from $env $table $same $more $found)
             (program:reached-from $env $table $same (gslt:append (gslt:dedup (program:asked-in-each (gslt:format "{}:" $prefix) $clauses)) $more)
               (LCons ($function $clauses) $found))))))
; call and wrong without the functions that are the same. A judgment of which
; nothing is left still has no answer, so it keeps one clause that says so.
(= (program:without-same $env $same $function $clauses)
   (if (or (== (petta:function $env "call") (token $function)) (== (petta:function $env "wrong") (token $function)))
       (let $left (program:about-others $same $clauses)
         (if (and (== $left LNil) (not (== $clauses LNil)))
             (let (LCons (Clause $inputs $tree) $_) $clauses (LCons (Clause (program:unknown (gslt:length $inputs) 1) (Each LNil)) LNil)) $left))
       $clauses))
(= (program:about-others $same LNil) LNil)
(= (program:about-others $same (LCons (Clause $inputs $tree) $rest))
   (let $more (program:about-others $same $rest)
     (case $inputs
       (((LCons (form (LCons (token "\"Lit\"") (LCons (form (LCons (token $constructor) $_)) LNil))) $_1)
         (if (gslt:member (Constant $constructor) $same) $more (LCons (Clause $inputs $tree) $more)))
        ($_2 (LCons (Clause $inputs $tree) $more))))))
(= (program:groups-in LNil) LNil)
(= (program:groups-in (LCons ($function $clauses) $rest))
   (LCons ($function $clauses)
     (gslt:append (if (> (gslt:length $clauses) 8) (LCons ((gslt:format "{}|" $function) (LCons yes LNil)) (program:by-front $function $clauses)) LNil)
       (program:groups-in $rest))))
(= (program:by-front $function $clauses)
   (let $map (gslt:str-map-build (program:keyed-by-front $function $clauses)) (program:groups-only (gslt:str-map-buckets $map))))
(= (program:keyed-by-front $function LNil) LNil)
(= (program:keyed-by-front $function (LCons $clause $rest))
   (LCons ((gslt:format "{}|{}" $function (unfold:key-of $clause)) $clause) (program:keyed-by-front $function $rest)))
(= (program:groups-only $buckets) (program:buckets-joined $buckets 0 (size-atom $buckets)))
(= (program:buckets-joined $buckets $i $n) (if (== $i $n) LNil (gslt:append (index-atom $buckets $i) (program:buckets-joined $buckets (+ $i 1) $n))))
(= (program:table-of $runs $path $theory $library)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $language $page)
           (case (petta:definition $runs "language" (gslt:goals-of direct $language $page LNil))
             (((Definition (Env $prefix $ports $deep $dialect $types $laws) $count $joined)
               (if (not (program:free-terms? $laws)) (gslt:invalid "terms with laws have no form of PeTTa yet" $name)
                   (let* (($env (Env $prefix $ports $deep $dialect $types $laws)) ($terms (gslt:language-terms $language))
                          ((gvalue $items $exports $origins $collections (Notation $_ $_1 $notations $_2)) $value))
                     (Table $env (gslt:str-map-build (program:clauses $env $joined)) $terms (program:notated $terms $notations)))))
              ($bad3 $bad3))))
          ($bad $bad))))
      ($bad2 $bad2))))
; What CeTTa does itself, read once. Relay has a part of it, see gslt/petta/relay.metta.
(= (program:host-path $runs) (let $root (system:runtime-root) (str:concat $root "/langdef/basis/Host.module")))
!(bind! &program-host (new-space))
; A language without numbers that have a point is compared with the host as it is
; without them.
(= (program:host-table $runs) (program:host-table $runs "Host"))
(= (program:host-table $runs $theory)
   (case (collapse (match &program-host (host $runs $theory $files $table) ($files $table)))
     (((($files $found)) (let* (($before (gslt:files-asked)) ($_ (gslt:files-asked-are (gslt:append $files $before)))) $found))
      ($_1 (let* (($path (program:host-path $runs)) ($before2 (gslt:files-asked)) ($_2 (gslt:files-asked-are (LCons ($path $path) LNil)))
                  ($table2 (program:table-of $runs $path $theory LNil)) ($files2 (gslt:dedup (gslt:files-asked)))
                  ($_3 (gslt:files-asked-are (gslt:append $files2 $before2))) ($_4 (add-atom &program-host (host $runs $theory $files2 $table2))))
             $table2)))))
; A value of the host is equal to no other one. So the terms may have no laws,
; except that the members of a bag have no order.
(= (program:free-terms? (Laws $carriers $reductions)) (and (== $reductions LNil) (== (petta:joining $carriers) LNil)))
(= (gslt:unfolded-program $unfoldable $text) (gslt:unfolded-beside $unfoldable $text LNil))
; The program in a file, together with the files that it imports, see
; gslt/petta/files.metta. FOLDERS are those in which (library NAME) is looked up.
(= (gslt:unfolded-file $unfoldable $path $folders)
   (case (file:with-imports $path $folders)
     (((Read $forms) (case (gslt:unfolded-program $unfoldable (Read $forms)) (((gslt:invalid $why $what) (gslt:unfolded-asked $unfoldable $forms (gslt:invalid $why $what))) ($program $program))))
      ($bad (gslt:diagnostic $bad)))))
; A function that cannot be unfolded matters only if a question can reach it. The program
; without the others says in a comment which ones these are.
(= (gslt:unfolded-asked $unfoldable $forms $refused)
   (let* (($asked (file:asked-for $forms)) ($names (file:left-out $forms $asked)))
     (if (== $names LNil) $refused
         (case (gslt:unfolded-program $unfoldable (Read $asked))
           (((MeTTa $count $texts) (MeTTa $count (LCons (gslt:formatted "; Left out, as no question comes to them: {}. Reason: {}" ((str:join ", " (gslt:list-to-tuple $names)) (gslt:shown-reason $refused))) $texts)))
            ($_ $refused))))))
(= (gslt:shown-reason (gslt:invalid $why $what)) (let $text (repr $what) (gslt:format "{}, {}" $why $text)))
; THERE are functions that the program finds where it is defined, (There NAME TYPES)
; with the texts of their types. The host runs them.
(= (gslt:unfolded-beside $unfoldable $text $there)
   (case $unfoldable
     (((Unfoldable $env $table $labels $host)
       (case (program:for-host $host (program:unfolded $env $table $labels $host $text $there))
         ((Empty (gslt:invalid "a step of this compiler has no answer for this program" $text))
          ; If the host runs the whole language, every form with that word stays.
          ((gslt:invalid "the definition does not say what this word of the host does" $word)
           (let (Host $words $own $same) $host
             (if (if (gslt:member Whole $same) (not (gslt:member (Unsaid $word) $there)) False) (gslt:unfolded-beside $unfoldable $text (LCons (Unsaid $word) $there))
                 (gslt:invalid "the definition does not say what this word of the host does" $word))))
          ($written $written))))
      ($bad $bad))))
(= (program:for-host $host $unfolded)
   (let (Host $words $own $same) $host (if (== (program:runs $same) relay) (relay:program $host $unfolded) (host:program $host $unfolded))))
; A program for SPACE, with the functions that the space has already.
(= (gslt:unfolded-in $space $unfoldable $text) (gslt:unfolded-in-with $space $unfoldable $text LNil))
(= (gslt:unfolded-in-with $space $unfoldable $text $there)
   (let $program (gslt:unfolded-beside $unfoldable $text $there)
     (case $program
       (((PeTTa $count $texts $data $stay)
         (case (petta:functions-there $space $data) ((LNil $program) ($more (gslt:unfolded-in-with $space $unfoldable $text (gslt:append $more $there))))))
        ($refused $refused)))))
; An EXPRESSION asked beside a PROGRAM, as the host has to ask it: (Question TEXT
; DATA), with the words that are data in it. A definition can hand arguments on
; in another way than they are written. (gslt:answers SPACE QUESTION) asks it.
;
; Program and question know the functions they were made with. If the space has
; a function where they have data, both are refused. One that is added later is
; as with every program of PeTTa: the data becomes a call.
(= (gslt:expression-in-metta $unfoldable $program $expression)
   (case (program:expression-in-metta $unfoldable $program $expression)
     ((Empty (gslt:invalid "a step of this compiler has no answer for this question" $expression)) ($written $written))))
(= (program:expression-in-metta $unfoldable $program $expression)
   (case $unfoldable
     (((Unfoldable $env $table $labels $host)
       (case ((host:written $host (program:unfolded $env $table $labels $host $program LNil)) (program:read $program) (program:read $expression))
         ((((Equations $kept $residuals $declared $file) (Read $forms) (Read (LCons $form LNil)))
           (let* (($functions (program:functions-of $host $forms)) ($words (Words $functions $labels $host)))
             (case (program:unfolded-expression $env $table $words $form)
               (((Residual $name $patterns $tree $origin)
                 (let $asked (host:equation (host:as $host $functions) (Residual $name $patterns $tree $origin))
                   (case $asked
                     (((form (LCons (token "=") (LCons $_ (LCons $body LNil))))
                       (let* (($asking (LCons (Residual $name $patterns $tree $origin) LNil))
                              ; A name in the question can come to a place where the program applies it.
                              ($counts (gslt:append (host:counts $asking) (host:counts $residuals)))
                              ($data (host:words (host:as $host $functions) (host:function-names (program:only-functions $functions)) $counts $asking)))
                         (case (file:changed-for (file:reads Named $body) $kept $residuals)
                           (((some $name5) (gslt:invalid "this reads an equation that the unfolding has changed" $name5)) ($_5 (Question (gslt:transform-text $body) $data))))))
                      ($bad (gslt:diagnostic $bad))))))
                ($bad2 (gslt:diagnostic $bad2))))))
          (((gslt:invalid $why $what) $_1 $_2) (gslt:invalid $why $what))
          ($_3 (gslt:invalid "one expression is needed" $expression)))))
      ($bad3 $bad3))))

(= (gslt:answers $space $question)
   (case $question
     (((Question $text $data)
       (case (petta:called-data $space $data)
         ((none (let $asked (parse $text) (evalc $asked $space)))
          ((some $word) (gslt:invalid "this space has a function where the question has data" $word)))))
      ($refused $refused))))

; Without unfolding, to compare: the program as equations beside the ones that
; (gslt:to-metta "language" petta PATH THEORY LIBRARY) gives for the definition,
; and an expression of the program as the question for the value it has. They are
; (Beside COUNT EQUATIONS), because they add to functions of the language. The DIALECT is
; that of the equations of the definition, petta or relay.
(= (gslt:asked-program $unfoldable $text) (gslt:asked-program petta $unfoldable $text))
(= (gslt:asked-program $dialect $unfoldable $text)
   (case $unfoldable
     (((Unfoldable $env $table $labels $host)
       (let $equations (program:asked $env $table $labels $host $text)
         (case (program:wrong $equations)
           (((some $bad) (gslt:diagnostic $bad)) ($_ (Beside (gslt:length $equations) (petta:texts-in $dialect $equations)))))))
      ($bad2 $bad2))))
(= (gslt:question $unfoldable $program $expression) (gslt:question petta $unfoldable $program $expression))
(= (gslt:question $dialect (Unfoldable $env $table $labels $host) $program $expression)
   (let* (((Read $forms) (program:read $program)) ((Read (LCons $form LNil)) (program:read $expression))
          ($words (Words (program:functions-of $host $forms) $labels $host)))
     (program:question-in $dialect $env (program:body $words LNil $form))))
; The question for the value of TERM.
(= (program:question-in $dialect $env $term)
   (let (token $value) (petta:function $env "value") (petta:text-in $dialect (petta:form1 $value (program:nameless $term)))))
; A value of the definition as the host writes it.
(= (gslt:as-host-writes $value) (let (Table $env $table $terms $words) (program:host-table petta) (program:printed $words $value)))
(= (gslt:as-host-writes (Unfoldable $env $table $labels (Host $words $own $same)) $value) (program:printed $words $value))
(= (program:printed $words $value)
   (let* (($text (repr $value)) ((Read (LCons $form LNil)) (program:read $text))) (gslt:transform-text (host:term (As printed LNil $words petta) $form))))
; And a value of the host as the definition has it.
(= (gslt:as-definition-has $definition $value) (let* (($text (repr $value)) ($term (gslt:atom petta $definition $text))) (parse $term)))
; An atom of a program as the definition has it, written in the DIALECT of a run. Its
; variables stay what they are.
(= (gslt:atom $dialect (Unfoldable $env $table $labels $host) $text)
   (let* (((Read (LCons $form LNil)) (program:read $text)) ($words (Words LNil $labels $host)) ($values (program:themselves (gslt:dedup (petta:formals $form)))))
     (petta:text-in $dialect (program:data $words $values LNil $form))))
(= (program:themselves LNil) LNil)
(= (program:themselves (LCons $name $names)) (LCons ($name (token $name)) (program:themselves $names)))
