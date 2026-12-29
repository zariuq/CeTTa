; ---- terms in the notation of their page ----
; concrete_grammar.metta makes a grammar from the notation lines of a theory;
; this file reads and writes terms with it. Both directions pass through one tree:
;
;   (note:name TEXT)                a name, without its guillemets; the name of a hole begins with a mark (concrete:hole)
;   (note:exact TEXT)               a name that a constructor with arguments has too, between guillemets or a word elsewhere
;   (note:scope BINDER TREE)        x. body, BINDER is (note:one NAME) or (note:several NAMES)
;   (note:node OPERATORS OPERANDS)  operators that are written alike, and what stands between their words, each
;                                   (note:one TREE) or (note:many TREES), or (note:sorts TYPES)
;   (note:row ELEMENTS)             operands and operators in the order of the text (concrete:elements), and at its end
;                                   (note:to PARTS K) if the trees of the text differ in how it goes on (concrete:part-ways)
;   (note:either TREE TREE)         two trees of the same part of a row
;   (note:read ENTRIES)             what a tree is read as, if this is known, (note:in SCOPE READINGS) for each scope of it
;
; To read, the grammar gives rows of operands and operators. The sorts and the
; priorities line decide for each operator of a row, and for each of those that are
; written alike, which operands it takes. To write goes the same way back. What is
; written reads as the same term, up to the names of its bound variables.
;
;   notation  (note:notation PARSER MEANINGS TABLES)
;   tables    (note:tables SORTS LEVELS MEET INJECTIONS FORMS TWINS PLAIN BARE WORDS):
;     SORTS       every sort with its code
;     LEVELS      the priorities line
;     MEET        (note:meet GOING BEGINS ENDS LEADING), which sorts meet in a row, and the separators of the lists
;                 that begin an operator
;     INJECTIONS  (note:injections INJECTIONS KNOWN), the constructors that are written without a word, and a space with
;                 (note:answer QUESTION ANSWER) for the questions about sorts that have been asked (concrete:asked)
;     FORMS       for a constructor the ways to write it, each (note:form SLOTS OPERATOR ENDING)
;     TWINS       for a way to write all operators that are written in this way
;     PLAIN       for a name the sorts of the constructors without arguments that have this name
;     BARE        the constructors a collection stands for at their sort, (note:bare KIND SORT LABEL MODE),
;                 MODE as in literal:owners
;     WORDS       (note:words WORDS BEGINNINGS POINT CHECKED KINDS), the words of the page and, as names, the constructors
;                 with arguments, everything a word begins with, whether "." can go on after an operand,
;                 whether every text is read back (concrete:checked), and the marks of the labels of trees

(= (concrete:keyed-names LNil) LNil)
(= (concrete:keyed-names (LCons ($name $sort) $plain)) (LCons ((gslt:written $name) $name) (concrete:keyed-names $plain)))
; The key of a label is what stands before the bracket of its tree.
(= (concrete:form-key $label)
   (case $label (((note:instance $name) (str:concat (gslt:written $name) "[")) ((note:list-of $cons $empty) "lists") ($plain (gslt:written $plain)))))
(= (concrete:keyed-forms $going LNil) LNil)
(= (concrete:keyed-forms $going (LCons (note:operator $label $origin $result $params $slots) $ops))
   (LCons ((concrete:form-key $label) (note:form $slots (note:operator $label $origin $result $params $slots) (concrete:ending $going $slots)))
     (concrete:keyed-forms $going $ops)))
(= (concrete:keyed-twins LNil) LNil)
(= (concrete:keyed-twins (LCons (note:operator $label $origin $result $params $slots) $ops))
   (LCons ((concrete:kinds-key $slots) (note:operator $label $origin $result $params $slots)) (concrete:keyed-twins $ops)))
; A name is a constructor without arguments if it has one, as everywhere in the format.
(= (concrete:plain-names LNil) LNil)
(= (concrete:plain-names (LCons $entry $entries))
   (let $rest (concrete:plain-names $entries)
     (case $entry
       (((note:constructor $origin (grule $label $category LNil $algebra $representation))
         (LCons ($label (concrete:result-sort $category $algebra)) $rest))
        ($other $rest)))))

; The words of all operators, and all their beginnings.
(= (concrete:all-words LNil $words) $words)
(= (concrete:all-words (LCons (note:operator $label $origin $result $params $slots) $ops) $words)
   (concrete:all-words $ops (concrete:slot-words $slots $words)))
(= (concrete:slot-words LNil $words) $words)
(= (concrete:slot-words (LCons $slot $slots) $words)
   (concrete:slot-words $slots
     (case $slot
       (((note:word $w) (LCons $w $words))
        ((note:members $s $separator $t) (LCons $separator $words))
        ((note:several $s2 $separator2 $t2) (LCons $separator2 $words))
        ((note:listed $s4 $separator4 $t4) (LCons $separator4 $words))
        ((note:wrapped $s3 $open $close $t3) (LCons $open (LCons $close $words)))
        ($other $words)))))
(= (concrete:beginnings LNil) LNil)
(= (concrete:beginnings (LCons $word $words))
   (concrete:beginnings-of $word 2 (str:char-length $word) (concrete:beginnings $words)))
(= (concrete:beginnings-of $word $i $n $rest)
   (if (> $i $n) $rest
       (LCons ((str:char-slice $word 0 $i) $n) (concrete:beginnings-of $word (+ $i 1) $n $rest))))
; NAMES and LABELS, the constructors with arguments, are words too, but nothing begins with them. A tree begins like a word only where the page itself writes quotes.
(= (concrete:has-quotes LNil) False)
(= (concrete:has-quotes (LCons $word $words))
   (case (str:find $word "\"") (((TextNotFound $where) (concrete:has-quotes $words)) ($found True))))
(= (concrete:words-of $ops $trees $twins $names $labels)
   (let $words (concrete:without "" (concrete:all-distinct (concrete:all-words $ops (LCons "^" (LCons "." (LCons "," (LCons "(" (LCons ")" (LCons "[" (LCons "]" LNil))))))))))
     (note:words (gslt:str-map-build (concrete:keyed-by $labels arguments (concrete:keyed-by $names name (concrete:keyed-by $words word LNil))))
            (gslt:str-map-build (concrete:beginnings (if (concrete:has-quotes $words) (concrete:all-words $trees $words) $words)))
            (concrete:point-goes-on $ops) (if (concrete:some-open-list $ops) lists (concrete:checked $twins $ops))
            (gslt:str-map-build (concrete:keyed-kinds (concrete:argument-kinds $trees LNil) 0)))))
; A text is read back if brackets or guillemets have a meaning of their own on the page, if a list ends or begins an
; operator, so that no word tells where it is over (CHECKED is lists), and if operators that are written alike bind names
; or stand between many operands: then their operands have other scopes, or are other ones.
(= (concrete:checked $twins LNil) False)
(= (concrete:checked $twins (LCons (note:operator $label $origin $result $params $slots) $ops))
   (if (or (concrete:is-own-bracket $slots) (concrete:slots-write "«" $slots)) True
       (if (if (or (concrete:names-binder $slots) (concrete:is-many (concrete:last-written $slots)))
               (> (gslt:length (gslt:str-map-get $twins (concrete:kinds-key $slots))) 1) False)
           True (concrete:checked $twins $ops))))
(= (concrete:some-open-list LNil) False)
(= (concrete:some-open-list (LCons $op $ops)) (if (concrete:has-open-list $op) True (concrete:some-open-list $ops)))
(= (concrete:has-open-list $op) (if (== (concrete:list-ending $op) none) (not (== (concrete:list-begun-by $op) none)) True))
(= (concrete:names-binder LNil) False)
(= (concrete:names-binder (LCons $slot $slots)) (if (concrete:has-name (LCons $slot LNil)) True (concrete:names-binder $slots)))
(= (concrete:is-word (note:words $words $beginnings $point $checked $kinds) $text) (not (== (gslt:text-map-get $words $text) LNil)))
(= (concrete:is-keyword (note:words $words $beginnings $point $checked $kinds) $text) (gslt:member word (gslt:text-map-get $words $text)))
(= (concrete:takes-arguments (note:words $words $beginnings $point $checked $kinds) $name) (gslt:member arguments (gslt:text-map-get $words $name)))
(= (concrete:point-goes-on LNil) False)
(= (concrete:point-goes-on (LCons (note:operator $label $origin $result $params $slots) $ops))
   (if (gslt:member "." (concrete:slot-separators $slots LNil)) True
       (case $slots (((LCons (note:operand $s $t) (LCons (note:word ".") $_)) True) ($other (concrete:point-goes-on $ops))))))
(= (concrete:bare-constructors LNil) LNil)
(= (concrete:bare-constructors (LCons $entry $entries))
   (let $rest (concrete:bare-constructors $entries)
     (case $entry
       (((note:constructor $origin $rule)
         (case (gslt:bare-carrier $rule)
           (((some ($kind $element)) (LCons (note:bare $kind (gslt:rule-category $rule) (gslt:rule-label $rule) implicit) $rest)) ($none $rest))))
        ($other $rest)))))

; The notation of a theory value. WITH-TREES also reads and writes the tree
; "LABEL"(a, b) of every constructor.
(= (concrete:notation $value $with-trees) (concrete:notation-of $value (concrete:grammar $value $with-trees) LNil))
; WORDS are further words of the grammar.
(= (concrete:notation-of $value $grammar $words)
   (case $grammar
     (((note:grammar $document $meanings $sorts $own $trees $injections $missing $order $meet)
       (case (order:levels $order)
         (((note:order $levels)
           (case (gslt:module-syntax $document "Start")
             (((SyntaxGSLTAdmittedV1 $entry)
               (note:notation (langdef:compile-parser (SyntaxGSLTAdmittedV1 $entry) auto) (gslt:str-map-build $meanings)
                 (concrete:tables $value $sorts $levels $own $trees $injections $meet $words)))
              ($refused (gslt:invalid "the notation of the theory is no grammar" $refused)))))
          ($bad (gslt:invalid "the priorities have no order" $bad)))))
      ($bad2 $bad2))))
(= (concrete:tables $value $sorts $levels $own $trees $injections $meet $words)
   (let* (((gvalue $items $exports $instances $binary $literals) $value) ((note:meet $going $begins $ends $leading) $meet)
          ($constructors (concrete:constructors $items)) ($plain (concrete:plain-names $constructors))
          ($forms (gslt:append (concrete:keyed-forms $going $own)
                    (gslt:append (concrete:keyed-names $plain) (concrete:keyed-forms $going $trees))))
          ($twins (gslt:str-map-build (concrete:keyed-twins (gslt:append $own $trees)))))
     (note:tables $sorts $levels $meet (note:injections $injections (new-space)) (gslt:str-map-build $forms)
       $twins (gslt:str-map-build $plain)
       (concrete:bare-constructors $constructors)
       (concrete:words-of $own $trees $twins $words (concrete:labels-with-arguments $constructors)))))
(= (concrete:labels-with-arguments LNil) LNil)
(= (concrete:labels-with-arguments (LCons $entry $entries))
   (let $rest (concrete:labels-with-arguments $entries)
     (case $entry
       (((note:constructor $origin (grule $label $category (LCons $param $params) $algebra $representation)) (LCons $label $rest))
        ($other $rest)))))
(= (concrete:close (note:notation $parser $meanings $tables)) (langdef:close-parser $parser))

; ---- from the parse to rows ----
; A row is a list of (note:value TREE), (note:prefix OPERATORS OPERANDS LAST),
; (note:infix OPERATORS OPERANDS LAST) and (note:postfix OPERATORS OPERANDS). OPERANDS are
; those between the words of the operator. The last operand of prefix and infix is the rest of
; the row as far as it reaches. LAST is one, or more if it ends a list; then the other members of
; the list are the last one of OPERANDS. The last element can be (note:to PARTS K).
(= (concrete:meaning $map $node)
   (case (gslt:str-map-get $map (gslt:label $node)) (((LCons $meaning $_) $meaning) ($none none))))
(= (concrete:row-tree $c $node)
   (concrete:row (concrete:elements $c $node LNil)))
(= (concrete:row $elements) (case $elements (((LCons (note:value $tree) LNil) $tree) ($several (note:row $several)))))
(= (concrete:elements-of $c LNil $rest) $rest)
(= (concrete:elements-of $c (LCons $node $nodes) $rest)
   (concrete:elements $c $node (concrete:elements-of $c $nodes $rest)))
(= (concrete:elements $c $node $rest)
   (let* (((note:notation $parser $map $tables) $c) ($meaning (concrete:meaning $map $node)) ($children (gslt:children $node)))
     (case $meaning
       ((end $rest)
        ((note:path $roles $end) (concrete:path-elements $c $roles $end $children LNil $rest))
        (named (concrete:named-elements $c $children $rest))
        (name (concrete:named-elements $c $children $rest))
        (binder (let (LCons $binder (LCons $body LNil)) $children
                  (LCons (note:value (note:scope (concrete:binder $binder) (concrete:row-tree $c $body))) $rest)))
        (none (case $node (((LbnfAstTokenV1 $category ParserPartV1 $k $at $span $raw) (LCons (note:to $parser $k) $rest)) ($empty $rest))))
        ($other (concrete:elements-of $c $children $rest))))))
(= (concrete:named-elements $c (LCons $name $more) $rest)
   (let* (((note:notation $parser $map $tables) $c) ($tree (concrete:name-tree $tables $name)))
     (case $more
       ((LNil (LCons (note:value $tree) $rest))
        ((LCons $next $_)
         (if (== (concrete:meaning $map $next) scope)
             (LCons (note:value (note:scope (note:one (concrete:name-in $name)) (concrete:row-tree $c (gslt:child $next 0)))) $rest)
             (LCons (note:value $tree) (concrete:elements $c $next $rest))))))))
(= (concrete:name-tree (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $node)
   (let $text (concrete:name-in $node)
     (if (if (if (== (gslt:label $node) "Quoted") True (concrete:is-keyword $words $text)) (concrete:takes-arguments $words $text) False)
         (note:exact $text) (note:name $text))))
(= (concrete:name-in $node)
   (let $text (gslt:token (gslt:child $node 0)) (if (== (gslt:label $node) "Hole") (concrete:hole $text) $text)))
; The hole #$p has the name #p behind a mark, a character for private use, so that it is no name of the language.
(= (concrete:hole-mark) (str:from-codepoints (57348)))
(= (concrete:hole $text) (str:concat (concrete:hole-mark) (str:join "" (str:split "$" $text))))
(= (concrete:is-hole $name) (str:starts-with $name (concrete:hole-mark)))
(= (concrete:hole-name $name) (str:char-slice $name 1 (str:char-length $name)))
(= (concrete:hole-text $name) (concrete:signed "" (concrete:hole-name $name)))
(= (concrete:signed $signs $text)
   (if (str:starts-with $text "#") (concrete:signed (str:concat $signs "#") (str:char-slice $text 1 (str:char-length $text)))
       (str:concat $signs (str:concat "$" $text))))
(= (concrete:binder $node)
   (if (== (gslt:label $node) "OneBinder") (note:one (concrete:name-in (gslt:child $node 0)))
       (note:several (concrete:binder-names (gslt:child $node 0)))))
(= (concrete:binder-names $node)
   (case (gslt:children $node)
     (((LCons $a (LCons $b LNil)) (LCons (concrete:name-in $a) (concrete:binder-names $b)))
      ($none LNil))))
; The nodes of the members of a list
(= (concrete:member-nodes $map $node)
   (case (concrete:meaning $map $node)
     ((list (let (LCons $first (LCons $more LNil)) (gslt:children $node) (LCons $first (concrete:member-nodes $map $more))))
      (row (concrete:member-nodes $map (gslt:child $node 0)))
      ($none LNil))))
(= (concrete:row-trees $c LNil) LNil)
(= (concrete:row-trees $c (LCons $node $nodes)) (LCons (concrete:row-tree $c $node) (concrete:row-trees $c $nodes)))
; READ are the operands that have been read, the last one first, as (note:child ROLE NODE)
(= (concrete:path-elements $c $roles $end $children $read $rest)
   (case $roles
     (((LCons $role $later)
       (let (LCons $child $more) $children
         (concrete:path-elements $c $later $end $more (LCons (note:child $role $child) $read) $rest)))
      ($none
       (case $end
         (((note:closed $ops)
           (LCons (concrete:closed-element $c $ops (concrete:operands $c $read LNil)) (concrete:elements-of $c $children $rest)))
          ((note:open $ops2)
           (let (LCons (note:child $role2 $last) $before) $read
             (concrete:open-elements $c $ops2 (concrete:operands $c $before LNil) $role2 $last $rest)))
          ($branch
           (let* (((LCons $then $_) $children) ((note:notation $parser $map $tables) $c)
                  ((note:path $roles3 $end3) (concrete:meaning $map $then)))
             (concrete:path-elements $c $roles3 $end3 (gslt:children $then) $read $rest)))))))))
(= (concrete:operands $c LNil $operands) $operands)
(= (concrete:operands $c (LCons (note:child $role $node) $read) $operands)
   (concrete:operands $c $read
     (LCons (case $role
              ((one (note:one (concrete:row-tree $c $node)))
               (only (note:many (LCons (concrete:row-tree $c $node) LNil)))
               ((note:other "Sorts") (note:sorts (concrete:sorts-in $node)))
               ((note:other "HoleCall")
                (let* (($text (gslt:token $node)) ($name (str:char-slice $text 0 (- (str:char-length $text) 1)))) (note:one (note:name (concrete:hole $name)))))
               ((note:other $head) (note:label (concrete:label-key (gslt:token $node))))
               ($many (let (note:notation $parser $map $tables) $c (note:many (concrete:row-trees $c (concrete:member-nodes $map $node)))))))
            $operands)))
; What a marked label stands for: the key of its constructor
(= (concrete:label-key $text)
   (let* (($n (str:char-length $text)) ($last (str:char-slice $text (- $n 1) $n)) ($end (if (or (== $last "(") (== $last "[")) (- $n 2) (- $n 1))))
     (gslt:formatted "\"{}\"{}" ((str:char-slice $text 1 $end) (if (== $last "[") "[" "")))))
; What an operator for many trees has read, as the constructor of this label writes its tree
(= (concrete:labelled (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $operands)
   (let* (((LCons (note:label $key) $arguments) $operands) ((note:form $slots $op $ending) (gslt:last-or (gslt:str-map-get $forms $key) none)))
     (note:node (LCons $op LNil) (concrete:as-arguments $slots $arguments))))
; In the brackets of a tree and of a judgment without a notation, and where a collection is asked for, a collection is
; written as in the format: where the sort is open it stands for itself and for no constructor that is written like it.
(= (concrete:as-arguments $slots LNil) LNil)
(= (concrete:as-arguments (LCons $slot $slots) (LCons $operand $operands))
   (case (note:pair $slot $operand)
     (((note:pair (note:word $w) $_) (concrete:as-arguments $slots (LCons $operand $operands)))
      ((note:pair (note:argument $s $t) (note:one $tree)) (LCons (note:one (concrete:as-argument $s $tree)) (concrete:as-arguments $slots $operands)))
      ($other (LCons $operand (concrete:as-arguments $slots $operands))))))
(= (concrete:as-argument $s $tree)
   (case (note:pair $s $tree)
     (((note:pair $_ (note:scope $binder $body))
       (case (concrete:under-binder LNil $s $binder)
         (((note:under $names $c) (note:scope $binder (concrete:as-argument $c $body))) ($none $tree))))
      ((note:pair any (note:node $ops $operands)) (concrete:as-collection $ops $operands $tree none))
      ((note:pair (coll $kind $element) (note:node $ops2 $operands2)) (concrete:as-collection $ops2 $operands2 $tree none))
      ((note:pair $_2 (note:row (LCons (note:to $parts $k) LNil))) (concrete:part-as (note:argument $s) $parts $k))
      ($other $tree))))
; One tree for each sort of collection that the text can be, or the tree as it is if it can be none
(= (concrete:as-collection LNil $operands $tree $found) (if (== $found none) $tree $found))
(= (concrete:as-collection (LCons (note:operator $label $origin $result $params $slots) $ops) $operands $tree $found)
   (concrete:as-collection $ops $operands $tree
     (case $label
       (((note:literal $kind)
         (let* (((coll $k $element) $result)
                ($this (note:node (LCons (note:operator $label $origin $result $params $slots) LNil) (concrete:as-members $element $operands))))
           (if (== $found none) $this (note:either $found $this))))
        ($name $found)))))
(= (concrete:as-members $s $operands)
   (case $operands (((LCons (note:many $trees) LNil) (LCons (note:many (concrete:each-argument $s $trees)) LNil)) ($other $other))))
(= (concrete:each-argument $s LNil) LNil)
(= (concrete:each-argument $s (LCons $tree $trees)) (LCons (concrete:as-argument $s $tree) (concrete:each-argument $s $trees)))
(= (concrete:begins-with-operand $ops)
   (case $ops
     (((LCons (note:operator $label $origin $result $params (LCons (note:operand $s $t) $_)) $_2) True)
      ($other False))))
(= (concrete:closed-element $c $ops $operands)
   (case $ops
     (((LCons (note:operator tree $origin $result $params $slots) $_)
       (let (note:notation $parser $map $tables) $c (note:value (concrete:labelled $tables $operands))))
      ((LCons (note:operator (note:relation $head) $origin2 $result2 $params2 $slots2) LNil) (concrete:closed-judgment $ops $slots2 $operands))
      ((LCons (note:operator (note:asked $head3) $origin3 $result3 $params3 $slots3) LNil) (concrete:closed-judgment $ops $slots3 $operands))
      ($own (if (concrete:begins-with-operand $own) (note:postfix $own $operands) (note:value (note:node $own $operands)))))))
(= (concrete:closed-judgment $ops $slots $operands)
   (if (concrete:begins-with-operand $ops) (note:postfix $ops $operands) (note:value (note:node $ops (concrete:as-arguments $slots $operands)))))
(= (concrete:open-elements $c $ops $operands $role $last $rest)
   (if (== $role one) (LCons (concrete:open-element $ops $operands one) (concrete:elements $c $last $rest))
       (let* (((note:notation $parser $map $tables) $c) ($nodes (concrete:member-nodes $map $last))
              ((note:ended $before $end) (concrete:ended-list $nodes)))
         (LCons (concrete:open-element $ops (gslt:append $operands (LCons (note:many (concrete:row-trees $c $before)) LNil)) more)
                (concrete:elements $c $end $rest)))))
(= (concrete:open-element $ops $operands $last)
   (if (concrete:begins-with-operand $ops) (note:infix $ops $operands $last) (note:prefix $ops $operands $last)))
(= (concrete:ended-list (LCons $node $nodes))
   (if (== $nodes LNil) (note:ended LNil $node)
       (let (note:ended $before $end) (concrete:ended-list $nodes) (note:ended (LCons $node $before) $end))))

; ---- the parts that the trees of a text share ----
; If a text has several trees, a piece of it where they differ is a part with a number (langdef:parser-parse-text-shared).
; PARTS is a space with
;   (note:part K WAYS)              the ways to read the part, each a list of elements; where another part stands in them it has
;                                   a larger number
;   (note:known K SCOPE READINGS)   what a row has been read as that is only this part
;   (note:names K SETS)             the names that operators in the part bind behind (concrete:name-sets)
; and K can be (note:as MODE K): the ways of the part K, each read as a whole row (concrete:in-mode).
(= (concrete:part-ways $parts $k)
   (case $k
     (((note:as $mode $j) (concrete:ways-in $mode (concrete:part-ways $parts $j)))
      ($_ (case (collapse (match $parts (note:part $k $ways) $ways)) ((($found) $found) ($none LNil)))))))
(= (concrete:ways-in $mode LNil) LNil)
(= (concrete:ways-in $mode (LCons $way $ways))
   (let $rest (concrete:ways-in $mode $ways)
     (case (concrete:in-mode $mode (concrete:row $way)) ((none $rest) ($tree (LCons (concrete:row-elements $tree) $rest))))))
(= (concrete:part-as $mode $parts $k) (note:row (LCons (note:to $parts (note:as $mode $k)) LNil)))
(= (concrete:in-mode $mode $tree)
   (case $mode
     (((note:argument $s) (concrete:as-argument $s $tree)) ((note:only $bare) (concrete:only $bare $tree)) ($term (concrete:as-term $tree)))))
; The parts of a text, each with its trees, put into a space; none if there are none
(= (concrete:parts-of $map $tables $trees)
   (if (== $trees ()) none
       (let* (($parts (new-space)) ($done (concrete:keep-parts (note:notation $parts $map $tables) $parts 1 (gslt:tuple-list $trees)))) $parts)))
(= (concrete:keep-parts $c $parts $k LNil) done)
(= (concrete:keep-parts $c $parts $k (LCons $trees $more))
   (let* (($ways (concrete:elements-each $c (gslt:tuple-list $trees))) ($kept (add-atom $parts (note:part $k $ways))) ($next (+ $k 1)))
     (concrete:keep-parts $c $parts $next $more)))
(= (concrete:elements-each $c LNil) LNil)
(= (concrete:elements-each $c (LCons $node $nodes)) (LCons (concrete:elements $c $node LNil) (concrete:elements-each $c $nodes)))
; What is wrong with a text is told of the first way of each part.
(= (concrete:told $result)
   (case $result (((note:wrong $why $detail) (let $first (concrete:first-ways $detail) (note:wrong $why $first))) ($other $other))))
(= (concrete:first-ways $x)
   (if (== (get-metatype $x) Expression)
       (case $x
         ((() ())
          ((note:row $elements) (concrete:row (concrete:first-ways $elements)))
          ((LCons (note:to $parts $k) LNil)
           (case (concrete:part-ways $parts $k) (((LCons $way $ways) (concrete:first-ways $way)) ($none LNil))))
          ($_ (let* ((($first $more) (decons-atom $x)) ($a (concrete:first-ways $first)) ($rest (concrete:first-ways $more))) (cons-atom $a $rest)))))
       $x))

; ---- from a tree to its readings ----
; What a tree can be read as is a list of (note:as SORT RESULT TREE): its sort, any for a free name; what was
; read; and the tree of the part of the text. SCOPE holds (note:bound NAME SORT) for every binder around, the innermost
; first, and after them (note:free NAME SORT) for the variables of a rule that are declared. In a row that is read again it
; begins with note:again.
;   result   (Ok TERM), (note:two READING READING) for the smallest part of the text that has two, each
;            (note:reading SCOPE SORT TERM), (note:wrong REASON DETAIL), or unread if the term has a sort
;            that no place around it takes
; WANTED are the sorts that the places around the tree take. Without any the readings only show their sorts.
(= (concrete:bound LNil $x $i) none)
(= (concrete:bound (LCons $entry $scope) $x $i)
   (case $entry
     (((note:bound $name $sort) (if (== $name $x) (note:at $i $sort) (concrete:bound $scope $x (+ $i 1))))
      (note:again (concrete:bound $scope $x $i))
      ($declared (let (note:free $free $sort2) $declared (if (== $free $x) (note:declared $sort2) (concrete:bound $scope $x $i)))))))
(= (concrete:same-sort $a $b)
   (if (== (Key $a) (Key $b)) True
       (case (note:pair $a $b)
         (((note:pair any $x) True) ((note:pair $y any) True)
          ((note:pair (note:fun $d $c) (note:fun $e $f)) (and (concrete:same-sort $d $e) (concrete:same-sort $c $f)))
          ((note:pair (note:many $m $r) (note:many $n $s)) (and (concrete:same-sort $m $n) (concrete:same-sort $r $s)))
          ((note:pair (coll $k $i) (coll $k $j)) (concrete:same-sort $i $j))
          ($other False)))))
; All ways to bring a term of sort R to the sort S by constructors without a word,
; each the list of these constructors from the outside
(= (concrete:ways $injections $all $s $r $seen)
   (if (or (== $s any) (concrete:same-sort $s $r)) (LCons LNil LNil)
       (if (gslt:member $s $seen) LNil (concrete:ways-by $injections $all $s $r (LCons $s $seen)))))
(= (concrete:ways-by LNil $all $s $r $seen) LNil)
(= (concrete:ways-by (LCons $injection $injections) $all $s $r $seen)
   (let $rest (concrete:ways-by $injections $all $s $r $seen)
     (case $injection
       (((note:injection $label $from $to $params $target)
         (if (concrete:same-sort $to $s)
             (gslt:append (concrete:each-under $injection (concrete:ways $all $all $from $r $seen)) $rest) $rest))
        ($other $rest)))))
(= (concrete:each-under $injection LNil) LNil)
(= (concrete:each-under $injection (LCons $way $ways)) (LCons (LCons $injection $way) (concrete:each-under $injection $ways)))
(= (concrete:injections-of (note:tables $sorts $levels $meet (note:injections $all $known) $forms $twins $plain $bare $words)) $all)
(= (concrete:ways-to $t $s $r) (if (or (== $s any) (concrete:same-sort $s $r)) (LCons LNil LNil) (concrete:asked $t (note:ways $s $r))))
(= (concrete:leads $t $s $r) (if (concrete:same-sort $s $r) True (concrete:asked $t (note:some-way $s $r))))
; A page has few sorts, and the reader asks the same about them again and again: what was found is kept.
(= (concrete:asked $t $question)
   (let (note:tables $sorts $levels $meet (note:injections $all $known) $forms $twins $plain $bare $words) $t
     (case (collapse (match $known (note:answer $question $answer) $answer))
       ((() (let* (($new (concrete:answer $t $question)) ($kept (add-atom $known (note:answer $question $new)))) $new))
        ($found (car-atom $found))))))
(= (concrete:answer $t $question)
   (let (note:tables $sorts $levels (note:meet $going $begins $ends $leading) (note:injections $all $known) $forms $twins $plain $bare $words) $t
     (case $question
       (((note:ways $s $r) (concrete:ways $all $all $s $r LNil))
        ((note:some-way $s2 $r2) (not (== (concrete:ways-to $t $s2 $r2) LNil)))
        ((note:begins $r3 $s3) (concrete:can-stand $begins $r3 $s3))
        ((note:ends $r4 $s4) (concrete:can-stand $ends $r4 $s4))))))
(= (concrete:is-wanted $t LNil $r) False)
(= (concrete:is-wanted $t (LCons $s $wanted) $r) (if (concrete:leads $t $s $r) True (concrete:is-wanted $t $wanted $r)))
(= (concrete:inject LNil $term) $term)
(= (concrete:inject (LCons (note:injection $label $from $to $params $target) $way) $term)
   (let $args (concrete:injected $params 0 $target (concrete:inject $way $term)) (apply $label $args)))
; Its arguments: the term at its place, and lists without members
(= (concrete:injected LNil $i $target $term) LNil)
(= (concrete:injected (LCons $param $params) $i $target $term)
   (let $rest (concrete:injected $params (+ $i 1) $target $term)
     (if (== (concrete:target-index $target) $i)
         (case $target
           (((note:member $n $separator) (let (coll $kind $e) $param (LCons (coll $kind (LCons $term LNil) none) $rest)))
            ($plain (LCons $term $rest))))
         (case $param (((coll $kind2 $e2) (LCons (coll $kind2 LNil none) $rest)) ($other $rest))))))

(= (concrete:readings $t $scope $wanted $tree)
   (case $tree
     (((note:name $x) (concrete:name-readings $t $scope $wanted $x $tree False))
      ((note:exact $y) (concrete:name-readings $t $scope $wanted $y $tree True))
      ((note:scope $binder $body)
       (if (== $wanted LNil) (LCons (note:as any unread $tree) LNil) (concrete:scope-readings $t $scope $wanted $binder $body)))
      ((note:node (LCons $constant $constants) LNil)
       (case (concrete:hiding-name $scope (concrete:slots-in $constant))
         (((some $hiding) (concrete:name-readings $t $scope $wanted $hiding (note:name $hiding) False))
          ($none (concrete:node-readings $t $scope $wanted (LCons $constant $constants) LNil)))))
      ((note:node $ops $operands) (concrete:node-readings $t $scope $wanted $ops $operands))
      ((note:row $elements) (concrete:row-readings $t $scope $elements))
      ((note:read $entries) (concrete:entry-at $scope $entries))
      ((note:either $one $two) (gslt:append (concrete:readings $t $scope $wanted $one) (concrete:readings $t $scope $wanted $two)))
      ($other (LCons (note:as any (note:wrong "no tree of a term" $other) $other) LNil)))))
(= (concrete:plain-sorts (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $x) (gslt:text-map-get $plain $x))
; A bound or declared name hides the constant that is written with the same word, as it hides one with this name.
; (some NAME) if one hides the constant that is written with these slots
(= (concrete:hiding-name $scope $slots)
   (case $slots
     (((LCons (note:word $w) LNil) (if (== (concrete:bound $scope $w 0) none) none (some $w)))
      ($other none))))
; A variable, or a constructor without arguments. A constructor with arguments is no term by itself; the
; variable of this name is written between guillemets (EXACT).
(= (concrete:name-readings $t $scope $wanted $x $tree $exact)
   (case (concrete:bound $scope $x 0)
     (((note:at $i $r) (LCons (note:as $r (Ok (bvar $i)) $tree) LNil))
      ; A name that mentions K binders around it (gslt/formation/names_below_binders.metta) stands for its body, and after ?
      ; for the function.
      ((note:declared (note:below $k $function)) (LCons (note:as (concrete:result-after $k $function) (Ok (fvar $x)) $tree) LNil))
      ((note:declared $r2) (LCons (note:as $r2 (Ok (fvar $x)) $tree) (concrete:body-readings $wanted $r2 $x $tree)))
      ($free
       (case (concrete:plain-sorts $t $x)
         ((LNil
           (LCons (note:as any (if (if $exact False (concrete:needs-arguments $t $x)) (note:wrong "a constructor without its arguments" $x) (Ok (fvar $x)))
                           $tree) LNil))
          ($results (concrete:plain-readings $x $tree $results))))))))
; A variable of a rule that has the sort of a body stands at the place of the function too: it is the body without its binders.
(= (concrete:is-body-of $s $r)
   (case $s (((note:fun $d $c) (concrete:same-sort (concrete:open-sort $c) $r)) ((note:many $m $c2) (concrete:same-sort (concrete:open-sort $c2) $r))
             ($plain False))))
(= (concrete:body-readings LNil $r $x $tree) LNil)
(= (concrete:body-readings (LCons $s $wanted) $r $x $tree)
   (let $rest (concrete:body-readings $wanted $r $x $tree)
     (if (concrete:is-body-of $s $r) (LCons (note:as $s (Ok (fvar $x)) $tree) $rest) $rest)))
(= (concrete:result-after $k $sort)
   (if (== $k 0) $sort (case $sort (((note:fun $d $c) (concrete:result-after (- $k 1) $c)) ((note:many $m $c2) $c2) ($plain $plain)))))
(= (concrete:needs-arguments (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $x)
   (concrete:takes-arguments $words $x))
(= (concrete:plain-readings $x $tree LNil) LNil)
(= (concrete:plain-readings $x $tree (LCons $r $results))
   (LCons (note:as $r (Ok (apply $x LNil)) $tree) (concrete:plain-readings $x $tree $results)))
; x. body has the sort of the place where it stands, or that of a function for which a constructor without a word stands there.
(= (concrete:scope-readings $t $scope $wanted $binder $body)
   (concrete:scope-at-each $t $scope (gslt:dedup (concrete:scope-sorts-of $t $wanted)) $binder $body))
(= (concrete:scope-at-each $t $scope LNil $binder $body) LNil)
(= (concrete:scope-at-each $t $scope (LCons $s $sorts) $binder $body)
   (LCons (note:as $s (concrete:fit-scope $t $scope $s $binder $body) (note:scope $binder $body))
     (concrete:scope-at-each $t $scope $sorts $binder $body)))
(= (concrete:scope-sorts-of $t LNil) LNil)
(= (concrete:scope-sorts-of $t (LCons $s $wanted))
   (let $sorts (concrete:scope-sorts $t $s)
     (gslt:append (if (== $sorts LNil) (LCons $s LNil) $sorts) (concrete:scope-sorts-of $t $wanted))))
(= (concrete:scope-sorts $t $s)
   (if (== (concrete:form-of $s) body) (LCons $s LNil) (concrete:functions-to $t $s (concrete:injections-of $t))))
(= (concrete:functions-to $t $s LNil) LNil)
(= (concrete:functions-to $t $s (LCons (note:injection $label $from $to $params $target) $injections))
   (let $rest (concrete:functions-to $t $s $injections)
     (if (if (== (concrete:form-of $from) body) (concrete:leads $t $s $to) False)
         (let $function (if (== $from any) (note:fun any any) $from) (if (gslt:member $function $rest) $rest (LCons $function $rest)))
         $rest)))
; One reading for every operator. If several of them are wanted, what they share is read before.
(= (concrete:node-readings $t $scope $wanted $ops $operands)
   (let $read (case (concrete:wanted-operators $t $wanted $ops)
                ((LNil $operands) ((LCons $only LNil) $operands) ($several (concrete:read-operands $t $scope $several LNil $operands))))
     (case (concrete:each-reading $t $scope $wanted $ops $read $operands)
       ((LNil (LCons (note:as any (note:wrong "brackets that stand for a term of the page" (note:expected $wanted)) (note:node $ops $operands)) LNil))
        ($readings $readings)))))
(= (concrete:wanted-operators $t $wanted LNil) LNil)
(= (concrete:wanted-operators $t $wanted (LCons (note:operator $label $origin $result $params $slots) $ops))
   (let $rest (concrete:wanted-operators $t $wanted $ops)
     (if (if (== $label group) False (concrete:is-wanted $t $wanted $result)) (LCons (note:operator $label $origin $result $params $slots) $rest) $rest)))
(= (concrete:each-reading $t $scope $wanted LNil $read $operands) LNil)
(= (concrete:each-reading $t $scope $wanted (LCons $op $ops) $read $operands)
   (gslt:append (concrete:operator-readings $t $scope $wanted $op $read (note:node (LCons $op LNil) $operands))
                (concrete:each-reading $t $scope $wanted $ops $read $operands)))
(= (concrete:operator-readings $t $scope $wanted $op $operands $tree)
   (let (note:operator $label $origin $result $params $slots) $op
     (case (note:pair $label $operands)
       (((note:pair group $_1) (let (note:node $_2 $trees) $tree (concrete:group-readings $t $scope $wanted $op $trees)))
        ((note:pair invoke (LCons (note:one $head) (LCons (note:many $trees) LNil))) (concrete:invoke-readings $t $scope $wanted $head $trees $tree))
        ((note:pair rest (LCons (note:one (note:name $x)) LNil))
         (LCons (note:as any (Ok (apply rest (LCons (case (concrete:bound $scope $x 0) (((note:at $i $s) (bvar $i)) ($free (fvar $x)))) LNil))) $tree) LNil))
        ($_ (LCons (note:as $result (if (concrete:is-wanted $t $wanted $result) (concrete:built-by $t $scope $op $operands) unread) $tree) LNil))))))
; Brackets are read once for each kind of place: for those where they mean a term of the page this is not wanted.
(= (concrete:group-readings $t $scope $wanted (note:operator $group $origin $any $own $none) $trees)
   (let* (($op (note:operator $group $origin $any $own $none)) ($places (if (== $own LNil) $wanted (concrete:not-own $t $own $wanted))))
     (if (if (== $places LNil) (not (== $wanted LNil)) False) LNil
         (case $trees
           (((LCons (note:one $inner) LNil) (concrete:in-group $op (concrete:readings $t $scope $places $inner)))
            ((LCons (note:many (LCons $member LNil)) LNil) (concrete:in-group $op (concrete:readings $t $scope $places $member)))
            ($several LNil))))))
(= (concrete:not-own $t $own LNil) LNil)
(= (concrete:not-own $t $own (LCons $s $wanted))
   (let $rest (concrete:not-own $t $own $wanted)
     (if (if (== $s any) False (concrete:is-own $t $s $own)) $rest (LCons $s $rest))))
(= (concrete:is-own $t $s LNil) False)
(= (concrete:is-own $t $s (LCons $r $own)) (if (concrete:leads $t $s $r) True (concrete:is-own $t $s $own)))
; Whether a reading with the sort R can stand at a place of the sort S: if S is open the brackets are at a place of the sort R.
(= (concrete:stands $t $s $r $tree)
   (case $tree
     (((note:node (LCons (note:operator group $origin $any $own $none) LNil) $inside)
       (if (== $own LNil) True (not (concrete:is-own $t (if (== $s any) $r $s) $own))))
      ($other True))))
(= (concrete:in-group $group LNil) LNil)
(= (concrete:in-group $group (LCons (note:as $r $result $tree) $readings))
   (LCons (note:as $r $result (note:node (LCons $group LNil) (LCons (note:one $tree) LNil))) (concrete:in-group $group $readings)))
(= (concrete:built-by $t $scope (note:operator $label $origin $result $params $slots) $operands)
   (concrete:built (concrete:with-sorts $label $operands)
     (concrete:fit-arguments $t $scope $params 0 (concrete:places $slots $operands))))
(= (concrete:with-sorts $label $operands)
   (case (note:pair $label $operands)
     (((note:pair (note:instance $name) (LCons (note:sorts $types) $_)) (instantiated $name $types))
      ($_2 $label))))
(= (concrete:built $label $result)
   (case $result
     (((Ok $args) (Ok (concrete:build $label $args))) ($other $other))))
(= (concrete:build $label $args)
   (case $label
     (((note:literal $kind) (let (LCons $elements $_) $args $elements)) ((note:relation $head) (judgment $head $args))
      ((note:list-of $cons $empty) (let (LCons (coll list $members $end) $_2) $args (concrete:chained $cons $members (gslt:get-or $end (concrete:nothing-in $empty)))))
      ((note:asked $head2) (absent (judgment $head2 $args))) ($name (apply $label $args)))))
(= (concrete:nothing-in $empty)
   (case $empty (((note:rows $inner) (concrete:nothing-in $inner)) ((note:some $nothing) $nothing) ($nothing2 $nothing2))))
(= (concrete:chained $cons LNil $end) $end)
(= (concrete:chained $cons (LCons $member $members) $end)
   (let $rest (concrete:chained $cons $members $end) (apply $cons (LCons $member (LCons $rest LNil)))))
; ?P[a, b], a variable of a rule that stands for a body with names for a and b. If it is declared, its sort
; tells those of its arguments and of the whole.
(= (concrete:invoke-readings $t $scope $wanted $head $trees $tree)
   (case (concrete:fit-head $t $scope $head)
     (((note:head $term $sort)
       (let (note:taken $sorts $result) (concrete:taken-sorts $sort $trees)
         (LCons (note:as $result
                  (if (concrete:is-wanted $t $wanted $result)
                      (case (concrete:fit-list $t $scope (concrete:sorted-each $sorts $trees))
                        (((Ok $args) (Ok (apply invoke (LCons $term $args)))) ($bad $bad)))
                      unread)
                  $tree) LNil)))
      ($wrong (LCons (note:as any $wrong $tree) LNil)))))
(= (concrete:fit-head $t $scope $head)
   (case $head
     (((note:name $x)
       (case (concrete:bound $scope $x 0)
         (((note:at $i $r) (note:head (bvar $i) $r)) ((note:declared (note:below $k $function)) (note:head (fvar $x) $function))
          ((note:declared $r2) (note:head (fvar $x) $r2)) ($free (note:head (fvar $x) any)))))
      ((note:exact $y) (concrete:fit-head $t $scope (note:name $y)))
      ($other (note:wrong "a name is expected after ?" $other)))))
(= (concrete:taken-sorts $sort LNil) (note:taken LNil $sort))
(= (concrete:taken-sorts $sort (LCons $tree $trees))
   (let (note:taken $sorts $result)
        (concrete:taken-sorts (case $sort (((note:fun $d $c) $c) ((note:many $m $r) (if (== $trees LNil) $r $sort)) ($other any))) $trees)
     (note:taken (LCons (concrete:domain $sort) $sorts) $result)))
(= (concrete:sorted-each LNil LNil) LNil)
; Trees with the sorts they are read at, (note:for SORT TREE)
(= (concrete:sorted-each (LCons $s $sorts) (LCons $tree $trees)) (LCons (note:for $s $tree) (concrete:sorted-each $sorts $trees)))

; What stands at the places of an operator, (note:put TARGET SORT OPERAND). An
; operator between many operands uses its last place again.
(= (concrete:places $slots LNil) LNil)
(= (concrete:places (LCons $slot $slots) (LCons $operand $operands))
   (case $slot
     (((note:word $w) (concrete:places $slots (LCons $operand $operands)))
      ($other (LCons (note:put (concrete:slot-target $slot) (concrete:slot-sort $slot) $operand)
                (concrete:places (if (== $slots LNil) (LCons $slot LNil) $slots) $operands))))))
(= (concrete:slot-target $slot)
   (case $slot
     (((note:operand $s $t) $t) ((note:argument $s1 $t1) $t1) ((note:members $s2 $separator2 $t2) $t2)
      ((note:several $s3 $separator3 $t3) $t3) ((note:listed $s5 $separator5 $t5) $t5) ((note:wrapped $s4 $open $close $t4) $t4) ($word none))))
(= (concrete:places-of $i LNil) LNil)
(= (concrete:places-of $i (LCons (note:put $target $s $operand) $places))
   (let $rest (concrete:places-of $i $places)
     (if (== (concrete:target-index $target) $i) (LCons (note:put $target $s $operand) $rest) $rest)))
; The names an operator writes for the binders of its I-th argument
(= (concrete:binders-of $i $j LNil $all) LNil)
(= (concrete:binders-of $i $j (LCons (note:put $target $s $operand) $places) $all)
   (case (if (== $target (note:bind $i $j)) $operand none)
     (((note:one (note:name $x)) (LCons $x (concrete:binders-of $i (+ $j 1) $all $all)))
      ((note:one (note:exact $x2)) (LCons $x2 (concrete:binders-of $i (+ $j 1) $all $all)))
      ($other (concrete:binders-of $i $j $places $all)))))
(= (concrete:under-names LNil $d $scope) $scope)
(= (concrete:under-names (LCons $x $xs) $d $scope) (concrete:under-names $xs $d (LCons (note:bound $x $d) $scope)))
; The scope of an operand of an operator with these PLACES: a body has names for its binders.
(= (concrete:inner-scope $scope $params $target $places)
   (case $target
     (((note:body $i) (concrete:under-names (concrete:binders-of $i 0 $places $places) (concrete:domain (gslt:at $params $i)) $scope))
      ($plain $scope))))

; The operands of operators that are written alike are read once for all of them, as (note:read ENTRIES) with
; an entry (note:in SCOPE READINGS) for every scope they give to it. A name that one of them binds stays as it is.
; GIVEN are operands that stand before these and are not read here.
(= (concrete:read-operands $t $scope $ops $given $operands)
   (if (== $operands LNil) LNil (concrete:read-placed $t $scope (concrete:placed-by $ops $given $operands) $operands)))
; For every operator (note:placed PARAMS PLACES ALL), its places from the first of OPERANDS on and all of them
(= (concrete:placed-by LNil $given $operands) LNil)
(= (concrete:placed-by (LCons (note:operator $label $origin $result $params $slots) $ops) $given $operands)
   (let* (($all (concrete:places $slots (gslt:append $given $operands))) ($own (concrete:behind $given $all)))
     (LCons (note:placed $params $own $all) (concrete:placed-by $ops $given $operands))))
(= (concrete:behind LNil $places) $places)
(= (concrete:behind (LCons $given $more) (LCons $place $places)) (concrete:behind $more $places))
(= (concrete:read-placed $t $scope $placed LNil) LNil)
(= (concrete:read-placed $t $scope $placed (LCons $operand $operands))
   (LCons (case $operand
            (((note:one $tree) (note:one (concrete:read-for $t (concrete:asked-at $scope $placed LNil) $tree)))
             ((note:many $trees) (note:many (concrete:read-each $t (concrete:asked-at $scope $placed LNil) $trees)))
             ($other $other)))
     (concrete:read-placed $t $scope (concrete:at-next $placed) $operands)))
(= (concrete:at-next LNil) LNil)
(= (concrete:at-next (LCons (note:placed $params (LCons $place $places) $all) $placed))
   (LCons (note:placed $params $places $all) (concrete:at-next $placed)))
; The sorts that the first places take, by scope; none where a name is bound
(= (concrete:asked-at $scope LNil $asked) $asked)
(= (concrete:asked-at $scope (LCons (note:placed $params (LCons (note:put $target $s $operand) $places) $all) $placed) $asked)
   (case $s
     (((note:name $d) none)
      ($sort (concrete:asked-at $scope $placed (concrete:add-at (concrete:inner-scope $scope $params $target $all) (LCons $s LNil) $asked))))))
(= (concrete:read-for $t $asked $tree) (if (== $asked none) $tree (note:read (concrete:read-at $t $asked $tree))))
(= (concrete:read-each $t $asked LNil) LNil)
(= (concrete:read-each $t $asked (LCons $tree $trees)) (LCons (concrete:read-for $t $asked $tree) (concrete:read-each $t $asked $trees)))
(= (concrete:read-at $t LNil $tree) LNil)
(= (concrete:read-at $t (LCons (note:in $scope $sorts) $asked) $tree)
   (LCons (note:in $scope (concrete:readings $t $scope (gslt:dedup $sorts) $tree)) (concrete:read-at $t $asked $tree)))
; Lists by scope, (note:in SCOPE LIST)
(= (concrete:add-at $scope $xs LNil) (LCons (note:in $scope $xs) LNil))
(= (concrete:add-at $scope $xs (LCons (note:in $other $ys) $entries))
   (if (== (Key $scope) (Key $other)) (LCons (note:in $other (gslt:append $ys $xs)) $entries)
       (LCons (note:in $other $ys) (concrete:add-at $scope $xs $entries))))
(= (concrete:entry-at $scope LNil) LNil)
(= (concrete:entry-at $scope (LCons (note:in $other $xs) $entries))
   (if (or (== $entries LNil) (== (Key $scope) (Key $other))) $xs (concrete:entry-at $scope $entries)))

; ---- from a row to its readings ----
; A row is read from left to right. An operator that waits for its last operand is a
;   (note:frame NUMBER OPERATOR LAST SCOPE INNER LISTS WAYS)
; and those that began later have larger numbers. INNER is the scope of the last operand. LISTS are the separators of the
; lists that go on there because no word closes them, of this operator and of those that wait under it. A way
; (note:way OPERANDS PASSED NUMBERS) has the operands before the last one, the last one first, and the numbers of the frames
; that can take the result. LAST is one, more as in the row, or listed: then the operand is a member of the list at the head
; of OPERANDS, which has its last member first. The row itself is the frame of the operator none.
; What stands before the next operator is a list of (note:item FRAME PASSED READINGS): what each frame has then as its last
; operand. PASSED are words behind an operand in its text, brackets aside; only those are kept that a list at the beginning of
; an operator has as its separator. UNDER are the frames that take the results of others. All these lists have the largest
; number first.
; Many operators can wait for the result of the same frame, and readings of one sort at one place are joined, so the work
; does not grow with the number of trees that a row can have.
; The result is the readings of the row. If no term can be made they are one that is wrong.
(= (concrete:row-readings $t $scope $elements)
   (case $elements
     (((LCons (note:to $parts $k) LNil)
       (case (collapse (match $parts (note:known $k $scope $readings) $readings))
         ((($known) $known)
          ($none (let* (($new (concrete:read-row $t $scope $elements)) ($kept (add-atom $parts (note:known $k $scope $new)))) $new)))))
      ($_ (concrete:read-row $t $scope $elements)))))
(= (concrete:read-row $t $scope $elements)
   (case (concrete:name-sets $elements)
     (((LCons $names LNil) (concrete:read-with $t $scope $names $elements))
      ($several (let (LCons (note:to $parts $k) $before) (gslt:reverse $elements) (concrete:read-apart $t $scope (gslt:reverse $before) (concrete:part-ways $parts $k)))))))
; Trees that bind other names behind are read for themselves.
(= (concrete:read-apart $t $scope $before LNil) LNil)
(= (concrete:read-apart $t $scope $before (LCons $way $ways))
   (gslt:append (concrete:read-row $t $scope (gslt:append $before $way)) (concrete:read-apart $t $scope $before $ways)))
(= (concrete:read-with $t $scope $names $elements)
   (let $around (if (== $names LNil) $scope (concrete:without-sorts $names $scope))
     (case (concrete:to-the-end $t $around (concrete:await $t LNil (LCons (note:frame 0 none one $around $around LNil LNil) LNil) 1 $elements))
       (((note:wrong $why $detail) (LCons (note:as any (note:wrong $why $detail) (note:row $elements)) LNil))
        ($readings (if (if (== $names LNil) True (gslt:member note:again $scope)) $readings (concrete:read-again $t $scope $readings)))))))
(= (concrete:row-elements $tree) (case $tree (((note:row $elements) $elements) ($one (LCons (note:value $one) LNil)))))
; Where the row goes on in several ways, at a part, each of them is read from there. What arrives at the same part again waits
; until everything has arrived that stands before it: ARRIVED has the smallest number first, and an entry
;   (note:at PARTS K N UNDER FRAMES ITEMS)   FRAMES that wait for an operand, or ITEMS that stand before the next operator
; joins all that came there. So each part is read once in a row, whatever the number of trees. Frames are numbered from N on,
; in all ways together. FOUND are the readings at the end of the row, or what is wrong.
(= (concrete:to-the-end $t $scope $result)
   (case $result (((note:at $parts $k $n $under $frames $items) (concrete:arrived $t $scope $n (LCons $result LNil) nothing)) ($ended $ended))))
(= (concrete:arrived $t $scope $n LNil $found) $found)
(= (concrete:arrived $t $scope $n (LCons (note:at $parts $k $m $under $frames $items) $arrived) $found)
   (concrete:each-from $t $scope $n (concrete:part-ways $parts $k) (note:at $parts $k $m $under $frames $items) $arrived $found))
(= (concrete:each-from $t $scope $n LNil $at $arrived $found) (concrete:arrived $t $scope $n $arrived $found))
(= (concrete:each-from $t $scope $n (LCons $way $ways) $at $arrived $found)
   (case (let (note:at $parts $k $m $under $frames $items) $at
           (if (== $items LNil) (concrete:await $t $under $frames $n $way) (concrete:go-on $t $under $items $n $way)))
     (((note:at $parts2 $k2 $n2 $under2 $frames2 $items2)
       (concrete:each-from $t $scope $n2 $ways $at (concrete:arrive $t (note:at $parts2 $k2 $n2 $under2 $frames2 $items2) $arrived) $found))
      ($ended (concrete:each-from $t $scope $n $ways $at $arrived (concrete:found-with $t $scope $ended $found))))))
(= (concrete:arrive $t $at LNil) (LCons $at LNil))
(= (concrete:arrive $t $at (LCons $other $arrived))
   (let* (((note:at $parts $k $n $under $frames $items) $at) ((note:at $parts2 $k2 $n2 $under2 $frames2 $items2) $other))
     (if (> $k $k2) (LCons $other (concrete:arrive $t $at $arrived))
         (if (== $k $k2)
             (LCons (note:at $parts $k $n (concrete:merged-frames $under $under2) (concrete:merged-frames $frames $frames2)
                      (concrete:merged-items $t $items $items2)) $arrived)
             (LCons $at (LCons $other $arrived))))))
(= (concrete:merged-items $t LNil $items) $items)
(= (concrete:merged-items $t (LCons (note:item $f $passed $readings) $more) $items)
   (concrete:merged-items $t $more (concrete:put-readings $t $f $passed $readings $items)))
(= (concrete:put-readings $t $f $passed LNil $items) $items)
(= (concrete:put-readings $t $f $passed (LCons $reading $readings) $items)
   (concrete:put-readings $t $f $passed $readings (concrete:put-item $t $f $passed $reading $items)))
(= (concrete:found-with $t $scope $new $found)
   (case (note:pair $new $found)
     (((note:pair $first nothing) $first)
      ((note:pair (note:wrong $why $detail) $known) $known)
      ((note:pair $good (note:wrong $why2 $detail2)) $good)
      ((note:pair LNil $all) $all)
      ((note:pair (LCons $reading $readings) $more) (concrete:found-with $t $scope $readings (concrete:put-reading $t $scope $reading $more))))))
; The names that operators bind behind in the trees of a row: one set of them, or several if the trees differ in it
(= (concrete:name-sets $elements)
   (let $names (concrete:names-behind False $elements LNil)
     (case (gslt:last-or $elements none)
       (((note:to $parts $k) (concrete:with-names $names (concrete:part-names $parts $k)))
        ($end (LCons $names LNil))))))
(= (concrete:with-names $names $sets)
   (if (== $names LNil) $sets (case $sets (((LCons $set $more) (LCons (gslt:append $set $names) (concrete:with-names $names $more))) ($none LNil)))))
(= (concrete:part-names $parts $k)
   (case (collapse (match $parts (note:names $k $sets) $sets))
     ((($known) $known)
      ($none (let* (($new (gslt:dedup (concrete:names-in-ways (concrete:part-ways $parts $k)))) ($kept (add-atom $parts (note:names $k $new)))) $new)))))
(= (concrete:names-in-ways LNil) LNil)
(= (concrete:names-in-ways (LCons $way $ways)) (gslt:append (concrete:name-sets $way) (concrete:names-in-ways $ways)))
; In  body where x = a  the name stands behind the body, where it is not known yet. The trees of such a row are found
; as if these names were free, and then they are read again, once with all that stands in them: a row in such a row is
; not read again for itself. An operator binds behind a body if it begins with the
; body or ends with the name. LISTED tells that a list before can go on in this row, also behind  x. body.
(= (concrete:names-behind $listed LNil $names) $names)
(= (concrete:names-behind $listed (LCons $element $elements) $names)
   (case $element
     (((note:infix $ops $operands $last)
       (concrete:names-behind (if $listed True (concrete:some-listed $ops)) $elements
         (concrete:bound-behind $ops (LCons (note:one none) (gslt:append $operands (concrete:next-value $elements))) $names)))
      ((note:prefix $ops2 $operands2 $last2)
       (concrete:names-behind (if $listed True (concrete:some-listed $ops2)) $elements
         (concrete:bound-behind $ops2 (gslt:append $operands2 (concrete:next-value $elements)) $names)))
      ((note:postfix $ops3 $operands3)
       (concrete:names-behind $listed $elements (concrete:bound-behind $ops3 (LCons (note:one none) $operands3) $names)))
      ((note:value $tree)
       (case (if $listed $tree none)
         (((note:scope $binder $body) (concrete:names-behind True (concrete:row-elements $body) $names))
          ($other (concrete:names-behind $listed $elements $names)))))
      ($part $names))))
(= (concrete:some-listed LNil) False)
(= (concrete:some-listed (LCons $op $ops)) (if (== (concrete:list-ending $op) none) (concrete:some-listed $ops) True))
; The separator of the list at the end of an operator that no word closes
(= (concrete:list-ending (note:operator $label $origin $result $params $slots))
   (case (concrete:last-written $slots) (((note:listed $s $separator $t) (some $separator)) ($other none))))
(= (concrete:next-value $elements) (case $elements (((LCons (note:value $tree) $_) (LCons (note:one $tree) LNil)) ($none LNil))))
(= (concrete:bound-behind LNil $operands $names) $names)
(= (concrete:bound-behind (LCons (note:operator $label $origin $result $params $slots) $ops) $operands $names)
   (concrete:bound-behind $ops $operands
     (if (or (concrete:has-body $slots) (concrete:has-name (LCons (concrete:last-written $slots) LNil)))
         (gslt:append (concrete:bound-names (concrete:places $slots $operands)) $names) $names)))
(= (concrete:has-body $slots) (case $slots (((LCons (note:operand $s (note:body $i)) $_) True) ($other False))))
(= (concrete:has-name $slots) (case $slots (((LCons (note:operand $s (note:bind $i $j)) $_) True) ($other False))))
(= (concrete:bound-names LNil) LNil)
(= (concrete:bound-names (LCons (note:put $target $s $operand) $places))
   (let $rest (concrete:bound-names $places)
     (case (note:pair $target $operand)
       (((note:pair (note:bind $i $j) (note:one (note:name $x))) (LCons $x $rest))
        ((note:pair (note:bind $i2 $j2) (note:one (note:exact $x2))) (LCons $x2 $rest))
        ($other $rest)))))
(= (concrete:without-sorts LNil $scope) (if (gslt:member note:again $scope) $scope (LCons note:again $scope)))
(= (concrete:without-sorts (LCons $x $xs) $scope) (LCons (note:free $x any) (concrete:without-sorts $xs $scope)))
(= (concrete:read-again $t $scope LNil) LNil)
(= (concrete:read-again $t $scope (LCons (note:as $s $result $tree) $readings))
   (gslt:append (concrete:readings $t $scope (LCons any LNil) $tree) (concrete:read-again $t $scope $readings)))

; FRAMES wait for an operand.  x. body  has a row of its own, but where a list can go on its body is read in this row: then the
; binder is an operator that waits, too, until the separator or the end of the row.
(= (concrete:await $t $under $frames $n (LCons $element $rest))
   (case $element
     (((note:value $tree)
       (let $lists (concrete:some-lists $frames)
         (case (if $lists $tree none)
           (((note:scope $binder $body)
             (concrete:await-new $t (gslt:append $frames $under) (concrete:binder-frames $t $n $binder (concrete:frames-by-place $frames LNil)) $n
               (concrete:row-elements $body)))
            ($closed
             (let* (($words (if (concrete:minds-words $t $lists) (concrete:words-shown $t True $tree) LNil)) ($open (concrete:frames-open-to $words $frames)))
               (if (== $open LNil) (concrete:needs-brackets $words)
                   (let* (($lefts (concrete:left-sorts $rest))
                          ; A part of a text can be this operand alone: then the place around the row asks for its sort.
                          ($first (if (== $rest LNil) (LCons any LNil) $lefts)) ($read (concrete:read-at $t (concrete:sorts-asked $open $first $lefts LNil) $tree)))
                     (concrete:go-on $t $under (concrete:items-of $open (concrete:pass-on $t $words LNil) $read) $n $rest)))))))))
      ((note:prefix $ops $operands $last)
       (let* (($words2 (if (concrete:minds-words $t (concrete:some-lists $frames)) (concrete:words-behind $ops $operands $rest) LNil))
              ($open2 (concrete:frames-open-to $words2 $frames)))
         (if (== $open2 LNil) (concrete:needs-brackets $words2)
             (concrete:await-new $t (gslt:append $open2 $under)
               (concrete:prefix-frames $t $n $ops $operands $last (concrete:pass-on $t $words2 LNil) (concrete:frames-by-place $open2 LNil)) $n $rest))))
      ((note:to $parts $k) (note:at $parts $k $n $under $frames LNil))
      ($other (note:wrong "an operand is expected" $other)))))
; FRAMES have begun with the number N. Of those UNDER them only the ones are kept that can still take a result.
(= (concrete:await-new $t $under $frames $n $rest)
   (concrete:await $t (concrete:numbered-to (concrete:largest-under $frames 0) $under) $frames (+ $n (gslt:length $frames)) $rest))
(= (concrete:largest-under LNil $most) $most)
(= (concrete:largest-under (LCons (note:frame $n $op $last $scope $inner $lists $ways) $frames) $most)
   (concrete:largest-under $frames (concrete:largest-in $ways $most)))
(= (concrete:largest-in LNil $most) $most)
(= (concrete:largest-in (LCons (note:way $operands $passed (LCons $m $numbers)) $ways) $most) (concrete:largest-in $ways (gslt:max $m $most)))
(= (concrete:numbered-to $most LNil) LNil)
(= (concrete:numbered-to $most (LCons $f $frames))
   (if (> (concrete:number-of $f) $most) (concrete:numbered-to $most $frames) (LCons $f $frames)))
(= (concrete:number-of (note:frame $n $op $last $scope $inner $lists $ways)) $n)
(= (concrete:numbers-of LNil) LNil)
(= (concrete:numbers-of (LCons $f $frames)) (LCons (concrete:number-of $f) (concrete:numbers-of $frames)))
(= (concrete:frame-at $n (LCons $f $frames)) (if (== (concrete:number-of $f) $n) $f (concrete:frame-at $n $frames)))
; All frames of two lists, each once
(= (concrete:merged-frames $as $bs)
   (case (note:pair $as $bs)
     (((note:pair (LCons $a $more) (LCons $b $rest))
       (let* (($n (concrete:number-of $a)) ($m (concrete:number-of $b)))
         (if (> $n $m) (LCons $a (concrete:merged-frames $more $bs))
             (if (== $n $m) (LCons $a (concrete:merged-frames $more $rest)) (LCons $b (concrete:merged-frames $as $rest))))))
      ((note:pair LNil $others) $others)
      ($_ $as))))
(= (concrete:some-lists LNil) False)
(= (concrete:some-lists (LCons $f $frames)) (if (== (concrete:lists-of $f) LNil) (concrete:some-lists $frames) True))
(= (concrete:lists-of (note:frame $n $op $last $scope $inner $lists $ways)) $lists)
(= (concrete:inner-of (note:frame $n $op $last $scope $inner $lists $ways)) $inner)
(= (concrete:needs-brackets $words) (note:wrong "a list goes on with this word: what is meant here needs brackets" (gslt:list-to-tuple $words)))
; What an operand is asked for: FIRST if it begins the row, else the sort that the operator before it takes, and LEFTS
(= (concrete:sorts-asked LNil $first $lefts $asked) $asked)
(= (concrete:sorts-asked (LCons (note:frame $n $op $last $scope $inner $lists $ways) $frames) $first $lefts $asked)
   (concrete:sorts-asked $frames $first $lefts
     (concrete:add-at $inner
       (if (== $op none) $first (case (concrete:right-sort $op) (((note:name $d) $lefts) ($s (LCons $s $lefts))))) $asked)))
(= (concrete:right-sort (note:operator $label $origin $result $params $slots)) (concrete:slot-sort (concrete:last-written $slots)))
(= (concrete:left-sort (note:operator $label $origin $result $params (LCons (note:operand $s $target) $slots))) $s)
; The sorts of the first operands of the operator that comes next
(= (concrete:left-sorts $elements)
   (case $elements
     (((LCons (note:to $parts $k) $_) (concrete:left-sorts-in (concrete:part-ways $parts $k)))
      ((LCons $element $_2) (concrete:first-sorts (concrete:element-operators $element)))
      ($none LNil))))
(= (concrete:left-sorts-in LNil) LNil)
(= (concrete:left-sorts-in (LCons $way $ways)) (gslt:append (concrete:left-sorts $way) (concrete:left-sorts-in $ways)))
(= (concrete:first-sorts LNil) LNil)
(= (concrete:first-sorts (LCons $op $ops))
   (let $rest (concrete:first-sorts $ops) (case (concrete:left-sort $op) (((note:name $d) $rest) ($s (LCons $s $rest))))))
(= (concrete:element-operators $element)
   (case $element (((note:infix $ops $operands $last) $ops) ((note:postfix $ops2 $operands2) $ops2) ($other LNil))))
(= (concrete:items-of LNil $passed $read) LNil)
(= (concrete:items-of (LCons $f $frames) $passed $read)
   (LCons (note:item $f $passed (concrete:entry-at (concrete:inner-of $f) $read)) (concrete:items-of $frames $passed $read)))

; Frames, or items, at one place: the scope there and the lists that can go on are the same, (note:waiting SCOPE LISTS XS).
(= (concrete:frames-by-place LNil $groups) $groups)
(= (concrete:frames-by-place (LCons $f $frames) $groups) (concrete:frames-by-place $frames (concrete:add-waiting $f $f $groups)))
(= (concrete:items-by-place LNil $groups) $groups)
(= (concrete:items-by-place (LCons (note:item $f $passed $readings) $items) $groups)
   (concrete:items-by-place $items (concrete:add-waiting $f (note:item $f $passed $readings) $groups)))
(= (concrete:add-waiting $f $x LNil) (LCons (note:waiting (concrete:inner-of $f) (concrete:lists-of $f) (LCons $x LNil)) LNil))
(= (concrete:add-waiting $f $x (LCons (note:waiting $scope $lists $xs) $groups))
   (if (if (== $lists (concrete:lists-of $f)) (== (Key $scope) (Key (concrete:inner-of $f))) False)
       (LCons (note:waiting $scope $lists (gslt:append $xs (LCons $x LNil))) $groups)
       (LCons (note:waiting $scope $lists $xs) (concrete:add-waiting $f $x $groups))))
(= (concrete:prefix-frames $t $n $ops $operands $last $passed LNil) LNil)
(= (concrete:prefix-frames $t $n $ops $operands $last $passed (LCons (note:waiting $scope $lists $under) $groups))
   (concrete:framed-each $n $ops $last $scope $lists $operands
     (LCons (note:way (gslt:reverse (concrete:read-operands $t $scope $ops LNil $operands)) $passed (concrete:numbers-of $under)) LNil)
     (concrete:prefix-frames $t $n $ops $operands $last $passed $groups)))
(= (concrete:framed-each $n LNil $last $scope $lists $operands $ways $frames) $frames)
(= (concrete:framed-each $n (LCons $op $ops) $last $scope $lists $operands $ways $frames)
   (concrete:framed $n $op $last $scope $lists $operands $ways (concrete:framed-each $n $ops $last $scope $lists $operands $ways $frames)))
; The frame of an operator, before those that began at the same place. OPERANDS have the names it binds.
(= (concrete:framed $n $op $last $scope $lists $operands $ways $frames)
   (let* (((note:operator $label $origin $result $params $slots) $op) ($m (+ $n (gslt:length $frames)))
          ($inner (concrete:inner-scope $scope $params (concrete:slot-target (concrete:last-written $slots)) (concrete:places $slots $operands))))
     (LCons (case (concrete:list-ending $op)
              (((some $w) (note:frame $m $op listed $scope $inner (if (gslt:member $w $lists) $lists (LCons $w $lists)) (concrete:with-list $ways)))
               ($none (note:frame $m $op $last $scope $inner $lists $ways))))
       $frames)))
(= (concrete:with-list LNil) LNil)
(= (concrete:with-list (LCons (note:way $operands $passed $numbers) $ways))
   (LCons (note:way (LCons (note:many LNil) $operands) $passed $numbers) (concrete:with-list $ways)))
; The binder of  x. body  as an operator, (note:operator (note:abstraction BINDER) none SORT LNil SLOTS), for each sort that the
; frames take there: SORT is a function, and its only slot is the body.
(= (concrete:binder-frames $t $n $binder LNil) LNil)
(= (concrete:binder-frames $t $n $binder (LCons (note:waiting $scope $lists $under) $groups))
   (concrete:binder-frames-at $n $binder $scope $lists $under (gslt:dedup (concrete:scope-sorts-of $t (concrete:right-sorts $under)))
     (concrete:binder-frames $t $n $binder $groups)))
(= (concrete:right-sorts LNil) LNil)
(= (concrete:right-sorts (LCons (note:frame $n $op $last $scope $inner $lists $ways) $frames))
   (LCons (concrete:right-sort $op) (concrete:right-sorts $frames)))
(= (concrete:binder-frames-at $n $binder $scope $lists $under LNil $frames) $frames)
(= (concrete:binder-frames-at $n $binder $scope $lists $under (LCons $s $sorts) $frames)
   (let (note:under $inner $c) (concrete:body-under $scope $s $binder)
     (LCons (note:frame (+ $n (gslt:length $frames)) (note:operator (note:abstraction $binder) none $s LNil (LCons (note:operand $c (note:arg 0)) LNil))
              one $scope $inner $lists (LCons (note:way LNil LNil (concrete:numbers-of $under)) LNil))
       (concrete:binder-frames-at $n $binder $scope $lists $under $sorts $frames))))
(= (concrete:is-abstraction (note:operator $label $origin $result $params $slots)) (case $label (((note:abstraction $binder) True) ($other False))))
(= (concrete:body-under $scope $s $binder)
   (case (concrete:under-binder $scope $s $binder) ((none (concrete:under-each $scope $s (concrete:binder-list $binder))) ($under $under))))
(= (concrete:under-each $scope $s LNil) (note:under $scope $s))
(= (concrete:under-each $scope $s (LCons $x $xs))
   (case $s (((note:fun $d $c) (concrete:under-each (LCons (note:bound $x $d) $scope) $c $xs)) ($other (concrete:under-each (LCons (note:bound $x any) $scope) any $xs)))))

; Words that stand right behind an operand: the one behind the first operand of an operator, and what an operand begins with
; that stands right behind another one, if no word of the operator comes later (concrete:stands-behind). While a list can go on
; with such a word it does, so in its row the operator needs brackets. OPERANDS are those of the operator behind its first
; word, and REST is the row behind them.
(= (concrete:words-behind (LCons (note:operator $label $origin $result $params $slots) $ops) $operands $rest)
   (case $slots
     (((LCons (note:operand $s $t) $more) (concrete:words-behind-first $more $operands $rest))
      ($begun (concrete:words-in True $begun $operands $rest)))))
(= (concrete:words-behind-first $slots $operands $rest)
   (let $later (concrete:words-in False $slots $operands $rest)
     (case $slots (((LCons (note:word $w) $_) (LCons $w $later)) ($direct $later)))))
; CLOSED tells that no operand stands right before the first of SLOTS.
(= (concrete:words-in $closed LNil $operands $rest) LNil)
(= (concrete:words-in $closed (LCons $slot $slots) $operands $rest)
   (case $slot
     ((absent LNil)
      ((note:word $w) (concrete:words-in True $slots $operands $rest))
      ($place
       (let* (((note:pair $begins $others) (concrete:next-begins $operands $rest)) ($later (concrete:words-in (concrete:is-closed-slot $place) $slots $others $rest)))
         (if (if $closed False (if (== (concrete:slot-kind $place) operand) (concrete:no-word $slots) False)) (gslt:append $begins $later) $later))))))
(= (concrete:next-begins $operands $rest)
   (case $operands
     (((LCons (note:one $tree) $more) (note:pair (concrete:begins $tree) $more))
      ((LCons (note:many (LCons $tree2 $trees)) $more2) (note:pair (concrete:begins $tree2) $more2))
      ((LCons $other $more3) (note:pair LNil $more3))
      ($none (note:pair (concrete:row-begins $rest) LNil)))))
; The word right behind the first operand
(= (concrete:next-word (LCons (note:operator $label $origin $result $params $slots) $ops) $operands $rest)
   (case $slots
     (((LCons (note:operand $s $t) (LCons (note:word $w) $_)) (LCons $w LNil))
      ((LCons (note:operand $s2 $t2) (LCons $slot $more)) (if (concrete:no-word $more) (concrete:words-in False (LCons $slot LNil) $operands $rest) LNil))
      ($begun LNil))))
; The words behind an operand in the text of a tree, brackets aside. A binder at the end reaches as far as it can: BODIES
; tells whether what is under it counts. An operand with a row of its own ends before the word behind it, and so do its binders.
(= (concrete:words-shown $t $bodies $tree)
   (case $tree
     (((note:node (LCons (note:operator $label $origin $result $params $slots) $ops) $operands)
       (gslt:append (concrete:words-at-end $t $bodies $slots $operands)
         (case $slots
           (((LCons (note:operand $s $target) $more)
             (let (LCons $first $others) $operands
               (gslt:append (concrete:words-behind-first $more $others LNil) (concrete:words-of-operand $t $bodies $first))))
            ($begun (concrete:words-in True $begun $operands LNil))))))
      ((note:row $elements) (concrete:words-of-row $t $bodies $elements))
      ((note:either $one $two) (concrete:words-shown $t $bodies $one))
      ((note:read $entries) (concrete:words-shown $t $bodies (concrete:tree-read $tree)))
      ((note:scope $binder $body) (if $bodies (concrete:words-shown $t $bodies $body) LNil))
      ($name LNil))))
; Those in the last operand, if no word closes the operator
(= (concrete:words-at-end $t $bodies $slots $operands)
   (if (if (== $slots LNil) True (concrete:is-closed-slot (concrete:last-written $slots))) LNil
       (concrete:words-of-operand $t (if $bodies True (not (== (Key (concrete:ending-of $t $slots)) (Key open)))) (gslt:last-or $operands none))))
(= (concrete:words-of-operand $t $bodies $operand)
   (case $operand (((note:one $tree) (concrete:words-shown $t $bodies $tree)) ((note:many $trees) (concrete:words-of-each $t $bodies $trees)) ($other LNil))))
(= (concrete:words-of-each $t $bodies LNil) LNil)
(= (concrete:words-of-each $t $bodies (LCons $tree $trees))
   (gslt:append (concrete:words-shown $t $bodies $tree) (concrete:words-of-each $t $bodies $trees)))
(= (concrete:words-of-row $t $bodies LNil) LNil)
(= (concrete:words-of-row $t $bodies (LCons $element $elements))
   (gslt:append
     (case $element
       (((note:value $tree) (concrete:words-shown $t $bodies $tree))
        ((note:prefix $ops $operands $last) (concrete:words-behind $ops $operands $elements))
        ((note:infix $ops2 $operands2 $last2) (concrete:words-behind $ops2 $operands2 $elements))
        ((note:postfix $ops3 $operands3) (concrete:words-of-closed $t $bodies $ops3 $operands3))))
     (concrete:words-of-row $t $bodies $elements)))
(= (concrete:words-of-closed $t $bodies (LCons (note:operator $label $origin $result $params $slots) $ops) $operands)
   (gslt:append (concrete:words-behind (LCons (note:operator $label $origin $result $params $slots) LNil) $operands LNil)
     (concrete:words-at-end $t $bodies $slots $operands)))
; The word that a text begins with, as a list, if this is no name
(= (concrete:begins $tree)
   (case $tree
     (((note:node (LCons (note:operator $label $origin $result $params $slots) $ops) $operands)
       (case $slots
         (((LCons (note:word $w) $_) (LCons $w LNil))
          ((LCons (note:operand $s $t) $_2) (let (note:pair $begins $others) (concrete:next-begins $operands LNil) $begins))
          ($other LNil))))
      ((note:row $elements) (concrete:row-begins $elements))
      ((note:either $one $two) (concrete:begins $one))
      ((note:read $entries) (concrete:begins (concrete:tree-read $tree)))
      ($name LNil))))
(= (concrete:row-begins $elements)
   (case $elements
     (((LCons (note:value $tree) $_) (concrete:begins $tree))
      ((LCons (note:prefix (LCons (note:operator $label $origin $result $params (LCons (note:word $w) $slots)) $ops) $operands $last) $_2) (LCons $w LNil))
      ($other LNil))))
(= (concrete:minds-words $t $lists) (if $lists True (not (== (concrete:leading-of $t) LNil))))
(= (concrete:leading-of (note:tables $sorts $levels (note:meet $going $begins $ends $leading) $injections $forms $twins $plain $bare $words)) $leading)
(= (concrete:frames-open-to $words $frames) (if (== $words LNil) $frames (concrete:each-open-to $words $frames)))
(= (concrete:each-open-to $words LNil) LNil)
(= (concrete:each-open-to $words (LCons $f $frames))
   (let $rest (concrete:each-open-to $words $frames) (if (gslt:any-member $words (concrete:lists-of $f)) $rest (LCons $f $rest))))
; The items that an operator with these words can take: where a list goes on with one of them it is its separator.
(= (concrete:open-to $op $words $items) (if (== $words LNil) $items (concrete:each-item-open $words (concrete:is-separator $op) $items)))
(= (concrete:each-item-open $words $separates LNil) LNil)
(= (concrete:each-item-open $words $separates (LCons (note:item $f $passed $readings) $items))
   (let* (($rest (concrete:each-item-open $words $separates $items)) ($goes-on (gslt:any-member $words (concrete:lists-of $f))))
     (if (if $separates $goes-on (not $goes-on)) (LCons (note:item $f $passed $readings) $rest) $rest)))
(= (concrete:pass-on $t $words $passed)
   (if (== $words LNil) $passed (concrete:those-in (concrete:leading-of $t) (gslt:append $words $passed))))

; ITEMS stand before the next element.
(= (concrete:go-on $t $under $items $n LNil)
   (case (concrete:sift $t $under end $items LNil LNil)
     (((note:sifted LNil $joined) (concrete:stuck $t $under end LNil $items)) ((note:sifted $rows $joined2) (concrete:readings-of $rows)))))
(= (concrete:go-on $t $under $items $n (LCons $element $rest))
   (case $element
     (((note:infix $ops $operands $last) (concrete:go-on-with $t $under $items $n $ops $operands $last $rest))
      ((note:postfix $ops2 $operands2) (concrete:go-on-with $t $under $items $n $ops2 $operands2 none $rest))
      ((note:to $parts $k) (note:at $parts $k $n $under LNil $items))
      ($other (note:wrong "an operator is expected" $other)))))
; LAST is none if nothing of the row is an operand of the operators.
(= (concrete:go-on-with $t $under $items $n $ops $operands $last $rest)
   (let* (($first (concrete:first-operand $items)) ($past (concrete:list-past $t $first)) ($minds (concrete:minds-words $t (concrete:some-lists-in $items)))
          ($next (if (if $minds True (not (== $past LNil))) (concrete:next-word $ops $operands $rest) LNil)))
     (if (gslt:any-member $next $past) (concrete:needs-brackets $next)
         (let* (($words (if $minds (if (== $last none) (concrete:words-of-closed $t True $ops $operands) (concrete:words-behind $ops $operands $rest)) LNil))
                ($taken (concrete:taken-by $t $under $ops $next $words $items)) ($read (concrete:read-behind $t $ops $first $operands $taken)))
           (if (== $last none)
               (let $after (concrete:postfix-items $t $taken $first $words $read LNil)
                 (if (== $after LNil) (concrete:stuck $t $under (concrete:first-of $ops) $words $items) (concrete:go-on $t $under $after $n $rest)))
               (let $frames (concrete:infix-frames $t $n $taken $first $operands $last $words $read)
                 (if (== $frames LNil) (concrete:stuck $t $under (concrete:first-of $ops) $words $items)
                     (concrete:await-new $t (concrete:merged-frames (concrete:frames-in $items) $under) $frames $n $rest))))))))
; The frames of items, each once
(= (concrete:frames-in LNil) LNil)
(= (concrete:frames-in (LCons (note:item $f $passed $readings) $items))
   (let $frames (concrete:frames-in $items)
     (case $frames (((LCons $g $_) (if (== (concrete:number-of $g) (concrete:number-of $f)) $frames (LCons $f $frames))) ($none (LCons $f LNil))))))
(= (concrete:readings-of LNil) LNil)
(= (concrete:readings-of (LCons (note:item $f $passed $readings) $items)) (gslt:append $readings (concrete:readings-of $items)))
; The separator of a list that ends the tree right before an operator and has closed pieces as its members: it would go on there.
(= (concrete:list-past $t $operand)
   (case $operand
     (((note:one (note:node (LCons (note:operator $label $origin $result $params $slots) $ops) $operands))
       (case (concrete:list-ending (note:operator $label $origin $result $params $slots))
         (((some $w) (if (== (Key (concrete:ending-of $t $slots)) (Key open)) LNil (LCons $w LNil))) ($none LNil))))
      ($other LNil))))
(= (concrete:some-lists-in LNil) False)
(= (concrete:some-lists-in (LCons (note:item $f $passed $readings) $items)) (if (== (concrete:lists-of $f) LNil) (concrete:some-lists-in $items) True))
; The first operator, and only if there is no other one the separator of a list
(= (concrete:first-of (LCons $op $ops)) (if (if (== $ops LNil) False (concrete:is-separator $op)) (concrete:first-of $ops) $op))
; The tree right before an operator, whose name it can bind. It can be one of several, but only one name.
(= (concrete:first-operand $items) (note:one (concrete:name-or-tree $items none)))
(= (concrete:name-or-tree LNil $found) $found)
(= (concrete:name-or-tree (LCons (note:item $f $passed $readings) $items) $found)
   (let $tree (concrete:name-among $readings $found) (if (concrete:is-name $tree) $tree (concrete:name-or-tree $items $tree))))
(= (concrete:name-among LNil $found) $found)
(= (concrete:name-among (LCons (note:as $r $result $tree) $readings) $found)
   (if (concrete:is-name $tree) $tree (concrete:name-among $readings $tree)))
; What each operator takes, (note:takes OPERATOR ITEMS FRAMES): items by their place, and frames of operators that go on.
; The word right behind the operand (NEXT) goes on with a list that waits there, and none of WORDS does so where the
; operator itself stands.
(= (concrete:taken-by $t $under LNil $next $words $items) LNil)
(= (concrete:taken-by $t $under (LCons $op $ops) $next $words $items)
   (let (note:sifted $taken $joined) (concrete:sift $t $under $op (concrete:open-to $op $next $items) LNil LNil)
     (LCons (note:takes $op (concrete:items-by-place (concrete:open-to $op $words $taken) LNil) $joined)
       (concrete:taken-by $t $under $ops $next $words $items))))
; The operands behind the first word of the operators, read in every scope where one of them stands
(= (concrete:read-behind $t $ops $first $operands $taken)
   (if (== $operands LNil) LNil (concrete:read-behind-at $t $ops $first $operands $taken LNil)))
(= (concrete:read-behind-at $t $ops $first $operands LNil $read) $read)
(= (concrete:read-behind-at $t $ops $first $operands (LCons (note:takes $op $groups $joined) $taken) $read)
   (concrete:read-behind-at $t $ops $first $operands $taken (concrete:read-in-each $t $ops $first $operands $groups $read)))
(= (concrete:read-in-each $t $ops $first $operands LNil $read) $read)
(= (concrete:read-in-each $t $ops $first $operands (LCons (note:waiting $scope $lists $items) $groups) $read)
   (concrete:read-in-each $t $ops $first $operands $groups
     (if (concrete:has-scope $scope $read) $read
         (LCons (note:in $scope (concrete:read-operands $t $scope $ops (LCons $first LNil) $operands)) $read))))
(= (concrete:has-scope $scope LNil) False)
(= (concrete:has-scope $scope (LCons (note:in $other $xs) $entries)) (if (== (Key $scope) (Key $other)) True (concrete:has-scope $scope $entries)))
(= (concrete:infix-frames $t $n LNil $first $operands $last $words $read) LNil)
(= (concrete:infix-frames $t $n (LCons (note:takes $op $groups $joined) $taken) $first $operands $last $words $read)
   (concrete:renewed $n $joined
     (concrete:frames-at $t $n $op $groups $first $operands $last $words $read (concrete:infix-frames $t $n $taken $first $operands $last $words $read))))
(= (concrete:frames-at $t $n $op LNil $first $operands $last $words $read $frames) $frames)
(= (concrete:frames-at $t $n $op (LCons (note:waiting $scope $lists $items) $groups) $first $operands $last $words $read $frames)
   (concrete:framed $n $op $last $scope $lists (LCons $first $operands)
     (concrete:ways-of $t $op $first $words (gslt:reverse (concrete:entry-at $scope $read)) $items)
     (concrete:frames-at $t $n $op $groups $first $operands $last $words $read $frames)))
(= (concrete:ways-of $t $op $first $words $after LNil) LNil)
(= (concrete:ways-of $t $op $first $words $after (LCons (note:item $f $passed $readings) $items))
   (LCons (note:way (gslt:append $after (LCons (concrete:operand-at (concrete:left-sort $op) $first (concrete:inner-of $f) $readings) LNil))
            (concrete:pass-on $t $words $passed) (LCons (concrete:number-of $f) LNil))
     (concrete:ways-of $t $op $first $words $after $items)))
; What has been read, or the name itself where a name is bound
(= (concrete:operand-at $s $first $scope $readings)
   (case $s (((note:name $d) $first) ($sort (note:one (note:read (LCons (note:in $scope $readings) LNil)))))))
(= (concrete:renewed $n LNil $frames) $frames)
(= (concrete:renewed $n (LCons (note:frame $m $op $last $scope $inner $lists $ways) $joined) $frames)
   (concrete:renewed $n $joined (LCons (note:frame (+ $n (gslt:length $frames)) $op $last $scope $inner $lists $ways) $frames)))
(= (concrete:postfix-items $t LNil $first $words $read $items) $items)
(= (concrete:postfix-items $t (LCons (note:takes $op $groups $joined) $taken) $first $words $read $items)
   (concrete:postfix-items $t $taken $first $words $read (concrete:postfix-at $t $op $groups $first $words $read $items)))
(= (concrete:postfix-at $t $op LNil $first $words $read $items) $items)
(= (concrete:postfix-at $t $op (LCons (note:waiting $scope $lists $taken) $groups) $first $words $read $items)
   (concrete:postfix-at $t $op $groups $first $words $read (concrete:postfix-each $t $op $scope $first $words (concrete:entry-at $scope $read) $taken $items)))
(= (concrete:postfix-each $t $op $scope $first $words $after LNil $items) $items)
(= (concrete:postfix-each $t $op $scope $first $words $after (LCons (note:item $f $passed $readings) $taken) $items)
   (concrete:postfix-each $t $op $scope $first $words $after $taken
     (concrete:put-item $t $f (concrete:pass-on $t $words $passed)
       (concrete:reading-by $t $scope $op (LCons (concrete:operand-at (concrete:left-sort $op) $first $scope $readings) $after)) $items)))

; What the operator Q, or the end of the row, can take of ITEMS: (note:sifted ITEMS FRAMES). What an operator before Q
; takes instead is its last operand, and its result goes to the frames under it.
(= (concrete:sift $t $under $q LNil $taken $joined) (note:sifted $taken $joined))
(= (concrete:sift $t $under $q (LCons (note:item $f $passed $readings) $items) $taken $joined)
   (let* (((note:frame $n $p $last $scope $inner $lists $ways) $f) ((note:split $before $after $join) (concrete:split-by $t $p $q $passed $readings))
          ($below (concrete:numbered-to $n $under)))
     (concrete:sift $t $below $q (if (== $before LNil) $items (concrete:reduced $t $below $f $passed $before $items))
       (if (== $after LNil) $taken (LCons (note:item $f $passed $after) $taken))
       (if (== $join LNil) $joined
           (LCons (note:frame $n $p $last $scope $inner $lists
                    (concrete:pushed-ways $t $last (note:one (note:read (LCons (note:in $inner $join) LNil))) $passed $ways)) $joined)))))
(= (concrete:split-by $t $p $q $passed LNil) (note:split LNil LNil LNil))
(= (concrete:split-by $t $p $q $passed (LCons $reading $readings))
   (let* (((note:split $before $after $join) (concrete:split-by $t $p $q $passed $readings)) ($side (concrete:decide $t $p $q $passed $reading)))
     (note:split (if (or (== $side before) (== $side open)) (LCons $reading $before) $before)
                 (if (or (== $side after) (== $side open)) (LCons $reading $after) $after)
                 (if (== $side join) (LCons $reading $join) $join))))
(= (concrete:reduced $t $under (note:frame $n $op $last $scope $inner $lists $ways) $passed $readings $items)
   (let $operand (concrete:operand-at (concrete:right-sort $op) (concrete:tree-operand $readings) $inner $readings)
     (concrete:reduced-ways $t $under $scope $op $last (concrete:pushed-ways $t $last $operand $passed $ways) $items)))
(= (concrete:tree-operand (LCons (note:as $r $result $tree) $readings)) (note:one $tree))
(= (concrete:reduced-ways $t $under $scope $op $last LNil $items) $items)
(= (concrete:reduced-ways $t $under $scope $op $last (LCons (note:way $operands $passed $numbers) $ways) $items)
   (concrete:reduced-ways $t $under $scope $op $last $ways
     (concrete:put-each $t $under $numbers $passed (concrete:reading-by $t $scope $op (concrete:in-order $last $operands)) $items)))
(= (concrete:pushed-ways $t $last $operand $new LNil) LNil)
(= (concrete:pushed-ways $t $last $operand $new (LCons (note:way $operands $passed $numbers) $ways))
   (LCons (note:way (concrete:pushed $last $operand $operands) (concrete:pass-on $t $new $passed) $numbers) (concrete:pushed-ways $t $last $operand $new $ways)))
(= (concrete:pushed $last $operand $operands)
   (case $last
     ((one (LCons $operand $operands))
      (listed (let* (((note:one $tree) $operand) ((LCons (note:many $trees) $before) $operands)) (LCons (note:many (LCons $tree $trees)) $before)))
      ($more (let* (((note:one $tree2) $operand) ((LCons (note:many $trees2) $before2) $operands))
               (LCons (note:many (gslt:append $trees2 (LCons $tree2 LNil))) $before2))))))
; The operands of a way from left to right
(= (concrete:in-order $last $operands)
   (case (note:pair $last $operands)
     (((note:pair listed (LCons (note:many $trees) $before)) (gslt:reverse (LCons (note:many (gslt:reverse $trees)) $before)))
      ($_ (gslt:reverse $operands)))))
(= (concrete:reading-by $t $scope (note:operator $label $origin $result $params $slots) $operands)
   (case (note:pair $label $operands)
     (((note:pair (note:abstraction $binder) (LCons (note:one $body) LNil))
       (note:as $result (concrete:fit-scope $t $scope $result $binder $body) (note:scope $binder (concrete:tree-read $body))))
      ($_ (note:as $result (concrete:built-by $t $scope (note:operator $label $origin $result $params $slots) $operands)
            (note:node (LCons (note:operator $label $origin $result $params $slots) LNil) (concrete:trees-of-operands $operands)))))))
(= (concrete:trees-of-operands LNil) LNil)
(= (concrete:trees-of-operands (LCons $operand $operands))
   (LCons (case $operand
            (((note:one $tree) (note:one (concrete:tree-read $tree))) ((note:many $trees) (note:many (concrete:trees-read $trees))) ($other $other)))
     (concrete:trees-of-operands $operands)))
(= (concrete:trees-read LNil) LNil)
(= (concrete:trees-read (LCons $tree $trees)) (LCons (concrete:tree-read $tree) (concrete:trees-read $trees)))
(= (concrete:tree-read $tree)
   (case $tree
     (((note:read (LCons (note:in $scope (LCons (note:as $r $result $inner) $readings)) $entries))
       (if (gslt:member note:again $scope) (concrete:either-tree $inner $readings) $inner))
      ($other $other))))
(= (concrete:either-tree $tree LNil) $tree)
(= (concrete:either-tree $tree (LCons (note:as $r $result $other) $readings)) (concrete:either-tree (note:either $tree $other) $readings))
(= (concrete:put-each $t $under LNil $passed $reading $items) $items)
(= (concrete:put-each $t $under (LCons $n $numbers) $passed $reading $items)
   (concrete:put-each $t $under $numbers $passed $reading (concrete:put-item $t (concrete:frame-at $n $under) $passed $reading $items)))
(= (concrete:put-item $t $f $passed $reading LNil) (LCons (note:item $f $passed (LCons $reading LNil)) LNil))
(= (concrete:put-item $t $f $passed $reading (LCons (note:item $g $old $readings) $items))
   (let* (($n (concrete:number-of $f)) ($m (concrete:number-of $g)))
     (if (> $n $m) (LCons (note:item $f $passed (LCons $reading LNil)) (LCons (note:item $g $old $readings) $items))
         (if (if (== $n $m) (== $passed $old) False)
             (LCons (note:item $g $old (concrete:put-reading $t (concrete:inner-of $f) $reading $readings)) $items)
             (LCons (note:item $g $old $readings) (concrete:put-item $t $f $passed $reading $items))))))
(= (concrete:put-reading $t $scope $new LNil) (LCons $new LNil))
(= (concrete:put-reading $t $scope $new (LCons $old $readings))
   (let* (((note:as $r $result $tree) $old) ((note:as $s $result2 $tree2) $new))
     (if (== (Key $r) (Key $s))
         (LCons (note:as $r (concrete:either $t $scope $r $result $result2) (concrete:tree-of-both $scope $result $result2 $tree $tree2)) $readings)
         (LCons $old (concrete:put-reading $t $scope $new $readings)))))
; What is known needs only one tree. If names that stand behind are free as yet, all that are not wrong are read again.
(= (concrete:tree-of-both $scope $result $result2 $tree $tree2)
   (case (note:pair $result $result2)
     (((note:pair (note:wrong $why $detail) $_) $tree2)
      ((note:pair $_2 (note:wrong $why2 $detail2)) $tree)
      ($both (if (gslt:member note:again $scope) (note:either $tree $tree2) $tree)))))
; Why the operator Q with these WORDS, or the end of the row, can take nothing
(= (concrete:stuck $t $under $q $words (LCons (note:item $f $passed (LCons $reading $readings)) $items))
   (let (note:frame $n $p $last $scope $inner $lists $ways) $f
     (if (== $p none)
         (if (concrete:is-separator $q) (note:wrong "the separator of a list, and no list goes on here" (concrete:label-in $q)) (concrete:misplaced (concrete:left-sort $q) $reading))
         (if (concrete:goes $t (concrete:right-sort $p) $reading)
             (if (case (concrete:list-ending $p) (((some $w) (gslt:member $w $words)) ($none False))) (concrete:needs-brackets $words)
                 (if (if (or (== $q end) (gslt:any-member $words $lists)) False (concrete:can-follow $t $p $q)) (concrete:misplaced (concrete:left-sort $q) $reading)
                     (concrete:stuck $t $under $q $words (concrete:reduced $t $under $f $passed (LCons $reading LNil) LNil))))
             (concrete:misplaced (concrete:right-sort $p) $reading)))))
(= (concrete:misplaced $s (note:as $r $result $tree))
   (case $result
     (((note:wrong $why $detail) (note:wrong $why $detail))
      ($other (note:wrong "a term of another sort" (note:expected $s but $r of $tree))))))

; Which operator takes the operand between them in  .. P b Q ..  : before if P does, after if Q does, join
; if both are one operator between many operands, or if Q is the separator of the list at the end of P, neither, or open if
; nothing decides. Only an operator whose place takes the sort of b, and whose result can stand where the other one leads it,
; comes into question; a list at the beginning of Q is one only if its separator is no word of b (PASSED). If both
; do, the priorities line decides, and without it a binder reaches as far as it can.
; P is none at the beginning of the row, and Q is end behind it.
(= (concrete:decide $t $p $q $passed $reading)
   (if (== $p none) (if (== $q end) after (if (concrete:goes-first $t $q $passed $reading) after neither))
       (let $takes (concrete:goes $t (concrete:right-sort $p) $reading)
         (if (== $q end) (if $takes before neither)
             (if (concrete:is-separator $q) (if $takes (if (concrete:goes-on-in $p $q) join before) neither)
                 (if (concrete:is-again $p $q) (if $takes join neither)
                     (concrete:ordered $t $p $q
                       (if (if $takes (not (concrete:is-abstraction $p)) False) (concrete:can-lead $t $p $q) False)
                       (if (concrete:can-follow $t $p $q) (concrete:goes-first $t $q $passed $reading) False))))))))
(= (concrete:ordered $t $p $q $before $after)
   (case (note:pair $before $after)
     (((note:pair True False) before)
      ((note:pair False True) after)
      ((note:pair False False) neither)
      ($both
       (case (order:compare (concrete:levels-of $t) (concrete:origin-of $p) (concrete:origin-of $q))
         ((tighter before) (left before) (looser after) (right after)
          ($unordered (if (concrete:ends-in-body $p) after open))))))))
(= (concrete:goes $t $s (note:as $r $result $tree))
   (case $s (((note:name $d) (concrete:is-name $tree)) ($sort (if (concrete:leads $t $sort $r) (concrete:stands $t $sort $r $tree) False)))))
(= (concrete:goes-first $t $q $passed $reading)
   (if (if (concrete:is-separator $q) True (concrete:has-passed $passed (concrete:list-begun-by $q))) False
       (concrete:goes $t (concrete:left-sort $q) $reading)))
(= (concrete:has-passed $passed $list) (case $list (((some $w) (gslt:member $w $passed)) ($none False))))
(= (concrete:goes-on-in $p (note:operator $label $origin $result $params $slots))
   (case (note:pair (concrete:list-ending $p) $label) (((note:pair (some $w) (note:separator $v)) (== $v $w)) ($other False))))
(= (concrete:is-name $tree) (case $tree (((note:name $x) True) ((note:exact $y) True) ($other False))))
; P before Q: the result of P ends the first operand of Q. P after Q: the result of Q begins the last operand of P.
(= (concrete:can-lead $t $p $q) (concrete:asked $t (note:ends (concrete:result-of $p) (concrete:left-sort $q))))
(= (concrete:can-follow $t $p $q) (concrete:asked $t (note:begins (concrete:result-of $q) (concrete:right-sort $p))))
(= (concrete:can-stand $sets $result $place)
   (case $place (((note:name $d) False) ($sort (if (== $result any) True (gslt:member $result (concrete:led-from $sort $sets)))))))
(= (concrete:led-from $s LNil) LNil)
(= (concrete:led-from $s (LCons (note:leads $sort (note:set $key $members)) $sets))
   (if (== (Key $s) (Key $sort)) $members (concrete:led-from $s $sets)))
(= (concrete:result-of (note:operator $label $origin $result $params $slots)) $result)
(= (concrete:origin-of (note:operator $label $origin $result $params $slots)) $origin)
(= (concrete:ends-in-body (note:operator $label $origin $result $params $slots))
   (concrete:has-body (LCons (concrete:last-written $slots) LNil)))
; Q goes on with the operator P between many operands, p | q | r
(= (concrete:is-again (note:operator $lp $op $rp $pp $slots) (note:operator $lq $oq $rq $pq $slots2))
   (if (== (Key $lp) (Key $lq)) (concrete:is-many (concrete:last-written $slots)) False))
(= (concrete:is-many $slot) (case $slot (((note:operand $s (note:items $i)) True) ($other False))))

; ---- from the readings to the term of a sort ----
(= (concrete:fit $t $scope $s $tree)
   (case $tree
     (((note:scope $binder $body)
       (if (== (concrete:form-of $s) body) (concrete:fit-scope $t $scope $s $binder $body) (concrete:fit-reading $t $scope $s $tree)))
      ($other (concrete:fit-reading $t $scope $s $tree)))))
(= (concrete:fit-reading $t $scope $s $tree)
   (concrete:choice $t $scope $s (concrete:readings $t $scope (LCons $s LNil) $tree) nothing))
(= (concrete:choice $t $scope $s LNil $found) $found)
(= (concrete:choice $t $scope $s (LCons $reading $readings) $found)
   (concrete:choice $t $scope $s $readings (concrete:either $t $scope $s $found (concrete:placed $t $scope $s $reading))))
; The term of sort R where a term of sort S is expected
(= (concrete:placed $t $scope $s (note:as $r $result $tree))
   (if (concrete:stands $t $s $r $tree) (concrete:placed-under $t $scope $s (note:as $r $result $tree))
       (note:wrong "brackets that stand for a term of the page" (note:expected $s))))
(= (concrete:placed-under $t $scope $s (note:as $r $result $tree))
   (if (concrete:same-sort $s $r) $result
       (case (concrete:ways-for $t $tree (concrete:ways-to $t $s $r))
         ((LNil (note:wrong "a term of another sort" (note:expected $s but $r of $tree)))
          ($ways
           (case $result
             (((Ok $term)
               (let (LCons $way $others) $ways
                 (if (== $others LNil) (Ok (concrete:inject $way $term))
                     (let (LCons $way2 $_) $others
                       (concrete:two $scope $s (concrete:inject $way $term) (concrete:inject $way2 $term))))))
              ($other $other))))))))
; Where a list with one member is all that a constructor writes, its separator does not stand in the member behind an
; operand: there it would go on with the list.
(= (concrete:ways-for $t $tree $ways)
   (if (or (== $ways LNil) (== (concrete:leading-of $t) LNil)) $ways (concrete:each-way-for $t $tree $ways)))
(= (concrete:each-way-for $t $tree LNil) LNil)
(= (concrete:each-way-for $t $tree (LCons $way $ways))
   (let $rest (concrete:each-way-for $t $tree $ways) (if (concrete:some-shown $t $tree $way) $rest (LCons $way $rest))))
(= (concrete:some-shown $t $tree LNil) False)
(= (concrete:some-shown $t $tree (LCons $injection $way))
   (if (case (concrete:list-begun-by $injection) (((some $w) (gslt:member $w (concrete:words-shown $t False $tree))) ($none False))) True
       (concrete:some-shown $t $tree $way)))
(= (concrete:either $t $scope $s $a $b)
   (case (note:pair $a $b)
     (((note:pair nothing $first) $first)
      ((note:pair (note:wrong $w1 $d1) (note:wrong $w2 $d2)) $a)
      ((note:pair (note:wrong $w3 $d3) $good) $good)
      ((note:pair $good2 (note:wrong $w4 $d4)) $good2)
      ((note:pair (Ok $p) (Ok $q)) (if (concrete:same-term $p $q) $a (concrete:two $scope $s $p $q)))
      ((note:pair (Ok $p2) $two) $two)
      ($both $a))))
; Whether two terms are the same up to the names of their bound variables
(= (concrete:same-term $a $b)
   (if (== (Key $a) (Key $b)) True
       (case (note:pair $a $b)
         (((note:pair (lambda $x $p) (lambda $y $q)) (concrete:same-term $p $q))
          ((note:pair (mlambda $n $xs $p2) (mlambda $m $ys $q2)) (if (== $n $m) (concrete:same-term $p2 $q2) False))
          ((note:pair (apply $l $ps) (apply $k $qs)) (if (== (Key $l) (Key $k)) (concrete:same-terms $ps $qs) False))
          ((note:pair (judgment $h $ps2) (judgment $g $qs2)) (if (== (Key $h) (Key $g)) (concrete:same-terms $ps2 $qs2) False))
          ((note:pair (absent $p3) (absent $q3)) (concrete:same-term $p3 $q3))
          ((note:pair (coll $c $ps3 $r) (coll $d $qs3 $s)) (if (== (note:pair $c $r) (note:pair $d $s)) (concrete:same-terms $ps3 $qs3) False))
          ($other False)))))
(= (concrete:same-terms $as $bs)
   (case (note:pair $as $bs)
     (((note:pair (LCons $a $more) (LCons $b $rest)) (if (concrete:same-term $a $b) (concrete:same-terms $more $rest) False))
      ($ends (== (Key $as) (Key $bs))))))
(= (concrete:two $scope $s $p $q) (note:two (note:reading $scope $s $p) (note:reading $scope $s $q)))
; The texts of two readings: as they are written, and with their constructors in the tree spelling if this is the same.
; What is no reading of a term stays as it is.
(= (concrete:two-texts $c $a $b)
   (case (note:pair $a $b)
     (((note:pair (note:reading $scope $s $p) (note:reading $scope2 $s2 $q))
       (let* (((note:notation $parser $map $t) $c)
              ($one (concrete:as-text $c $scope $s $p)) ($two (concrete:as-text $c $scope2 $s2 $q)))
         (if (== $one $two) ((concrete:as-tree $t $scope $s $p) (concrete:as-tree $t $scope2 $s2 $q)) ($one $two))))
      ($other ($a $b)))))
; Without names around it a term is written so that its text has no other reading.
(= (concrete:as-text $c $scope $s $term)
   (let (note:notation $parser $map $t) $c
     (if (== $scope LNil)
         (case (concrete:write-term $c $s $term) (((gslt:invalid $why $detail) (concrete:as-tree $t $scope $s $term)) ($text $text)))
         (case (concrete:spell $t $scope (gslt:names $term) $s $term)
           (((Ok $tree) (concrete:text $t $scope $s $tree)) ($wrong (concrete:as-tree $t $scope $s $term)))))))
(= (concrete:as-tree $t $scope $s $term)
   (case (case $term
           (((apply $label $args) (concrete:spell-form $t $scope (gslt:names $term) $s $args (gslt:last-or (concrete:forms-of $t $label) none)))
            ($other (concrete:spell-as $t $scope (gslt:names $term) $s True $term))))
     (((Ok $tree) (concrete:text $t $scope $s $tree))
      ($wrong
       (case (concrete:spell-top (concrete:with-levels only-trees $t) $scope (gslt:names $term) $s $term)
         (((Ok $trees) (concrete:text $t $scope $s $trees)) ($bad (gslt:written $term))))))))

; What is under a binder at a sort: (note:under SCOPE SORT)
(= (concrete:under-binder $scope $s $binder)
   (case (note:pair $s $binder)
     (((note:pair (note:fun $d $c) (note:one $x)) (note:under (LCons (note:bound $x $d) $scope) $c))
      ((note:pair (note:many $m $r) (note:several $xs)) (note:under (concrete:under-names $xs $m $scope) $r))
      ((note:pair any (note:one $x2)) (note:under (LCons (note:bound $x2 any) $scope) any))
      ((note:pair any (note:several $xs2)) (note:under (concrete:under-names $xs2 any $scope) any))
      ($other none))))
(= (concrete:fit-scope $t $scope $s $binder $body)
   (case (concrete:under-binder $scope $s $binder)
     (((note:under $inner $c) (concrete:abstracted $binder (concrete:fit $t $inner $c $body)))
      ($none
       (case (note:pair $s $binder)
         (((note:pair (note:fun $d $c2) (note:several (LCons $x $xs))) (concrete:fit-several $t $scope $s (LCons $x $xs) $body))
          ($other (note:wrong "a binder where the notation has none" (note:binds $binder $s)))))))))
; ^[x, y]. body where the sort is a function of each in turn
(= (concrete:fit-several $t $scope $s LNil $body) (concrete:fit $t $scope $s $body))
(= (concrete:fit-several $t $scope $s (LCons $x $xs) $body)
   (case $s
     (((note:fun $d $c) (concrete:abstracted (note:one $x) (concrete:fit-several $t (LCons (note:bound $x $d) $scope) $c $xs $body)))
      ($other (note:wrong "more binders than the notation has" $x)))))
(= (concrete:abstraction (note:one $x) $body) (lambda (some $x) $body))
(= (concrete:abstraction (note:several $xs) $body) (mlambda (gslt:length $xs) $xs $body))
(= (concrete:binder-list (note:one $x)) (LCons $x LNil))
(= (concrete:binder-list (note:several $xs)) $xs)
(= (concrete:abstracted $binder $result)
   (case $result
     (((Ok $body)
       (case (concrete:hole-among (concrete:binder-list $binder))
         (((some $hole) (note:wrong "a hole cannot name a bound variable" (concrete:hole-text $hole)))
          ($none (Ok (concrete:abstraction $binder $body))))))
      ($other $other))))
(= (concrete:hole-among LNil) none)
(= (concrete:hole-among (LCons $x $xs)) (if (concrete:is-hole $x) (some $x) (concrete:hole-among $xs)))
(= (concrete:both $first $rest)
   (case (note:pair $first $rest)
     (((note:pair (Ok $a) (Ok $as)) (Ok (LCons $a $as)))
      ((note:pair (note:two $x $y) (note:wrong $why $detail)) $rest)
      ((note:pair (Ok $a2) $_) $rest)
      ($other $first))))
(= (concrete:fit-arguments $t $scope LNil $i $places) (Ok LNil))
(= (concrete:fit-arguments $t $scope (LCons $param $params) $i $places)
   (case (concrete:fit-argument $t $scope $param $i (concrete:places-of $i $places) $places)
     (((note:wrong $why $detail) (note:wrong $why $detail))
      ($good (concrete:both $good (concrete:fit-arguments $t $scope $params (+ $i 1) $places))))))
(= (concrete:fit-argument $t $scope $param $i $own $places)
   (case $own
     ((LNil (case $param (((coll $k $e) (Ok (coll $k LNil none))) ($none (note:wrong "a missing argument" $i)))))
      ((LCons (note:put (note:arg $i1) $s1 (note:one $tree1)) LNil) (concrete:fit $t $scope $s1 $tree1))
      ((LCons (note:put (note:body $i2) $s2 (note:one $tree2)) LNil)
       (concrete:fit-body $t $scope $param $s2 (concrete:binders-of $i 0 $places $places) $tree2))
      ($rows (case $param
               (((coll $k3 $e3) (concrete:fit-members $t $scope $k3 (concrete:members-of $rows)))
                ($bad (note:wrong "a list where none is expected" $param))))))))
(= (concrete:fit-body $t $scope $param $s $names $tree)
   (case $param
     (((note:many $d $c) (concrete:abstracted (note:several $names) (concrete:fit $t (concrete:under-names $names $d $scope) $c $tree)))
      ((note:fun $d2 $c2)
       (case $names
         (((LCons $x LNil) (concrete:abstracted (note:one $x) (concrete:fit $t (LCons (note:bound $x $d2) $scope) $c2 $tree)))
          ($several (note:wrong "one binder is expected" $names)))))
      ($other (note:wrong "a binder where the notation has none" $param)))))
(= (concrete:members-of LNil) LNil)
(= (concrete:members-of (LCons (note:put $target $s $operand) $places))
   (let $rest (concrete:members-of $places)
     (case $operand (((note:one $tree) (LCons (note:for $s $tree) $rest)) ($many (let (note:many $trees) $many (concrete:sorted-trees $s $trees $rest)))))))
(= (concrete:sorted-trees $s LNil $rest) $rest)
(= (concrete:sorted-trees $s (LCons $tree $trees) $rest) (LCons (note:for $s $tree) (concrete:sorted-trees $s $trees $rest)))
(= (concrete:fit-members $t $scope $kind $trees)
   (case (concrete:fit-list $t $scope $trees)
     (((Ok $elements) (concrete:collected $kind LNil $elements)) ($other $other))))
; ...x stands for the other members, after all that are written.
(= (concrete:collected $kind $before $elements)
   (case $elements
     (((LCons (apply rest (LCons $end LNil)) LNil)
       (if (== $kind list) (Ok (coll $kind (gslt:reverse $before) (some $end)))
           (case $end (((fvar $y) (Ok (coll $kind (gslt:reverse $before) (some $y)))) ($bound (note:wrong "the other members of a collection are no bound name" $bound))))))
      ((LCons (apply rest (LCons (fvar $x) LNil)) $more)
       (if (== $more LNil) (Ok (coll $kind (gslt:reverse $before) (some $x)))
           (note:wrong "the other members of a collection stand at its end" $x)))
      ((LCons $element $others) (concrete:collected $kind (LCons $element $before) $others))
      ($none (Ok (coll $kind (gslt:reverse $before) none))))))
(= (concrete:fit-list $t $scope LNil) (Ok LNil))
(= (concrete:fit-list $t $scope (LCons (note:for $s $tree) $trees))
   (case (concrete:fit $t $scope $s $tree)
     (((note:wrong $why $detail) (note:wrong $why $detail))
      ($good (concrete:both $good (concrete:fit-list $t $scope $trees))))))

; ---- from the term to a tree ----
; A result is (Ok TREE) or (note:wrong REASON DETAIL). AVOID are the free names of the
; whole term, which no binder may take. No text has a name with a closing guillemet in it.
(= (concrete:binder-name $t $scope $avoid $hint)
   (let $name (case $hint (((some $x) (if (or (== $x "") (concrete:text-has $x "»")) "x" $x)) ($none "x")))
     (concrete:unused-name $t $scope $avoid $name)))
(= (concrete:unused-name $t $scope $avoid $name)
   (if (or (not (== (concrete:bound $scope $name 0) none))
           (or (gslt:member $name $avoid) (not (== (concrete:plain-sorts $t $name) LNil))))
       (concrete:unused-name $t $scope $avoid (str:concat $name "_"))
       $name))
(= (concrete:new-names $t $scope $avoid $d $hints)
   (case $hints
     (((LCons $hint $more)
       (let* (($x (concrete:binder-name $t $scope $avoid (some $hint)))
              ((note:named $names $inner) (concrete:new-names $t (LCons (note:bound $x $d) $scope) $avoid $d $more)))
         (note:named (LCons $x $names) $inner)))
      ($none (note:named LNil $scope)))))
(= (concrete:spell $t $scope $avoid $s $term) (concrete:spell-as $t $scope $avoid $s False $term))
; ITSELF tells that a collection stands for itself and for no constructor that is written like it (concrete:as-argument).
(= (concrete:spell-as $t $scope $avoid $s $itself $term)
   (case $term
     (((bvar $i)
       (case (gslt:nth $scope $i)
         (((some (note:bound $x $r)) (if (== $x "") (note:wrong "a variable without a name" $i) (concrete:named-at $s $r $x)))
          ($none (note:wrong "an index without its binder" $i)))))
      ((fvar $y)
       (case (concrete:bound $scope $y 0)
         (((note:declared $r2) (if (concrete:is-body-of $s $r2) (Ok (note:name $y)) (concrete:named-at $s $r2 $y)))
          ($free (if (== (concrete:plain-sorts $t $y) LNil) (Ok (note:name $y)) (note:wrong "a variable with the name of a constructor" $y))))))
      ; a binder around the premise in which the term stands (place:marked)
      ((lit-symbol $w)
       (if (if (== (concrete:bound $scope $w 0) none) (== (concrete:plain-sorts $t $w) LNil) False) (Ok (note:name $w))
           (note:wrong "the name of a binder that stands for something else here" $w)))
      ((apply $label $args)
       (case (concrete:spell-chain $t $scope $avoid $label $args)
         (((Ok $tree) (Ok $tree)) ($none2 (concrete:spell-constructor $t $scope $avoid $s $label (concrete:arguments-of $label $args))))))
      ((lambda $hint $body)
       (case $s
         (((note:fun $d $c) (concrete:spell-scope $t $scope $avoid $d $c $itself $hint $body))
          (any (concrete:spell-scope $t $scope $avoid any any $itself $hint $body))
          ($other (note:wrong "a binder where the sort has none" $s)))))
      ((mlambda $k $hints $body2)
       (case $s
         (((note:many $m $r2) (concrete:spell-scopes $t $scope $avoid $m $r2 $itself $k $hints $body2))
          (any (concrete:spell-scopes $t $scope $avoid any any $itself $k $hints $body2))
          ($other2 (note:wrong "a binder where the sort has none" $s)))))
      ((coll $kind $elements $rest) (concrete:spell-collection $t $scope $avoid $s $itself $kind (concrete:with-rest $elements $rest)))
      ((subst $body $value)
       (concrete:spell-constructor $t $scope $avoid $s open-body (LCons (lambda none $body) (LCons $value LNil))))
      ((judgment $head $fields) (concrete:spell-judgment $t $scope $avoid $s (note:relation $head) $fields))
      ((absent (judgment $head2 $fields2))
       (let $asked (note:asked $head2)
         (concrete:spell-judgment $t $scope $avoid any (if (== (concrete:forms-of $t $asked) LNil) (note:relation $head2) $asked) $fields2)))
      ($more (note:wrong "no notation of a term" $more)))))
; A list that ends with Nil is written in its brackets, if the notation has them. A member and the others, a :: as, are
; written as their constructor is.
(= (concrete:spell-chain $t $scope $avoid $label $args)
   (case (if (== (concrete:levels-of $t) only-trees) none (concrete:listing-of $t $label))
     (((note:form $slots (note:operator (note:list-of $cons $empty) $origin $list (LCons (coll list $member) LNil) $slots2) $ending)
       (case (concrete:members-until $cons (concrete:nothing-in $empty) (apply $label $args) LNil)
         (((some $members)
           (case (concrete:spell-list $t $scope $avoid $member False $members)
             (((Ok $trees)
               (Ok (note:node (LCons (note:operator (note:list-of $cons $empty) $origin $list (LCons (coll list $member) LNil) $slots2) LNil)
                     (LCons (note:many $trees) LNil))))
              ($wrong none))))
          (none none))))
      ($nothing none))))
(= (concrete:members-until $cons $empty $term $before)
   (if (== (Key $term) (Key $empty)) (some (gslt:reverse $before))
       (case $term
         (((apply $label (LCons $member (LCons $rest LNil)))
           (if (== (Key $label) (Key $cons)) (concrete:members-until $cons $empty $rest (LCons $member $before)) none))
          ($other none)))))
(= (concrete:listing-of $t $label)
   (let $found (concrete:listings-in $t) (concrete:listing-among $found $label)))
(= (concrete:listing-among LNil $label) none)
(= (concrete:listing-among (LCons $form $forms) $label)
   (case $form
     (((note:form $slots (note:operator (note:list-of $cons $empty) $origin $list $params $slots2) $ending)
       (if (== (Key $cons) (Key $label)) $form (concrete:listing-among $forms $label)))
      ($other (concrete:listing-among $forms $label)))))
(= (concrete:listings-in (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words)) (gslt:str-map-get $forms "lists"))
(= (concrete:spell-judgment $t $scope $avoid $s $label $fields)
   (let $forms (concrete:forms-of $t $label)
     (if (concrete:takes $forms (gslt:length $fields))
         (concrete:spell-forms $t $scope $avoid $s $label (concrete:closed-lists $fields) $forms nothing)
         (note:wrong "another number of arguments" $label))))
(= (concrete:takes $forms $n)
   (case $forms
     (((LCons (note:form $slots (note:operator $label $origin $result $params $slots2) $ending) $more) (== (gslt:length $params) $n))
      ($none True))))
; The other members of a collection, ...x, are written as its last one, and what a variable is applied to as a list.
(= (concrete:with-rest $elements $rest)
   (case $rest (((some $x) (gslt:append $elements (LCons (apply rest (LCons (fvar $x) LNil)) LNil))) ($none $elements))))
(= (concrete:closed-lists LNil) LNil)
(= (concrete:closed-lists (LCons $arg $args))
   (LCons (case $arg (((coll $kind $elements (some $x)) (coll $kind (concrete:with-rest $elements (some $x)) none)) ($same $same)))
     (concrete:closed-lists $args)))
(= (concrete:arguments-of $label $args)
   (case (note:pair $label $args)
     (((note:pair invoke (LCons $head $more)) (LCons $head (LCons (coll vec $more none) LNil)))
      ($_ (concrete:closed-lists $args)))))
(= (concrete:named-at $s $r $x)
   (if (case $s (((note:name $d) True) ($sort (concrete:same-sort $sort $r)))) (Ok (note:name $x))
       (note:wrong "a term of another sort" (note:expected $s but $r))))
(= (concrete:spell-scope $t $scope $avoid $d $c $itself $hint $body)
   (let $x (concrete:binder-name $t $scope $avoid $hint)
     (concrete:scoped (note:one $x) (concrete:spell-as $t (LCons (note:bound $x $d) $scope) $avoid $c $itself $body))))
(= (concrete:spell-scopes $t $scope $avoid $d $c $itself $k $hints $body)
   (let (note:named $names $inner) (concrete:new-names $t $scope $avoid $d (if (== $hints LNil) (gslt:replicate $k "x" LNil) $hints))
     (concrete:scoped (note:several $names) (concrete:spell-as $t $inner $avoid $c $itself $body))))
(= (concrete:scoped $binder $result) (case $result (((Ok $tree) (Ok (note:scope $binder $tree))) ($wrong $wrong))))
(= (concrete:forms-of (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $label)
   (let $ways (gslt:str-map-get $forms (concrete:form-key $label))
     (if (== $levels only-trees) (case $label (((note:literal $kind) $ways) ($name (LCons (gslt:last-or $ways none) LNil)))) $ways)))
(= (concrete:twins-of (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $slots)
   (gslt:str-map-get $twins (concrete:kinds-key $slots)))
(= (concrete:spell-collection $t $scope $avoid $s $itself $kind $elements)
   (case (concrete:spell-literals $t $scope $avoid $s $itself (concrete:forms-of $t (note:literal $kind)) $elements nothing)
     ((nothing
       (case (concrete:bare-at $s $kind (concrete:bare-of $t))
         (((LCons $only LNil) (concrete:spell-constructor $t $scope $avoid $s $only (LCons (coll $kind $elements none) LNil)))
          (LNil (note:wrong "a collection where the notation has none" (note:expected $s but (coll $kind any))))
          ($several (note:wrong "a collection that stands for several constructors" $several)))))
      ($result $result))))
; Where the sort is open the members decide between collections of one kind.
(= (concrete:spell-literals $t $scope $avoid $s $itself LNil $elements $found) $found)
(= (concrete:spell-literals $t $scope $avoid $s $itself (LCons $form $forms) $elements $found)
   (let (note:form $slots (note:operator $label $origin $result $params $slots2) $ending) $form
     (if (concrete:same-sort $s $result)
         (let (coll $kind $element) $result
           (case (concrete:noded (LCons (note:operator $label $origin $result $params $slots2) LNil)
                   (concrete:lists (concrete:spell-list $t $scope $avoid $element $itself $elements) (Ok LNil)))
             (((Ok (note:node $ops $operands))
               (if (if $itself True
                       (concrete:only-one $t $scope $s (note:operator $label $origin $result $params $slots2) $operands
                         (concrete:without-literals (concrete:twins-of $t $slots))))
                   (Ok (note:node $ops $operands))
                   (concrete:spell-literals $t $scope $avoid $s $itself $forms $elements (note:wrong "a constructor is written like this collection" $label))))
              ($wrong (concrete:spell-literals $t $scope $avoid $s $itself $forms $elements (if (== $found nothing) $wrong $found))))))
         (concrete:spell-literals $t $scope $avoid $s $itself $forms $elements $found))))
(= (concrete:without-literals LNil) LNil)
(= (concrete:without-literals (LCons (note:operator $label $origin $result $params $slots) $ops))
   (let $rest (concrete:without-literals $ops)
     (case $label (((note:literal $kind) $rest) ($name (LCons (note:operator $label $origin $result $params $slots) $rest))))))
; A collection stands for the only constructor of its sort that has such a one as its argument.
(= (concrete:bare-of (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words)) $bare)
(= (concrete:with-bare $new (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words))
   (note:tables $sorts $levels $meet $injections $forms $twins $plain $new $words))
(= (concrete:bare-at $s $kind LNil) LNil)
(= (concrete:bare-at $s $kind (LCons (note:bare $k $sort $label $mode) $bare))
   (let $rest (concrete:bare-at $s $kind $bare)
     (if (and (== $k $kind) (== (Key $s) (Key $sort))) (LCons $label $rest) $rest)))
(= (concrete:spell-list $t $scope $avoid $s $itself LNil) (Ok LNil))
(= (concrete:spell-list $t $scope $avoid $s $itself (LCons $term $terms))
   (case (concrete:spell-as $t $scope $avoid $s $itself $term)
     (((Ok $tree) (case (concrete:spell-list $t $scope $avoid $s $itself $terms) (((Ok $trees) (Ok (LCons $tree $trees))) ($wrong $wrong))))
      ($wrong2 $wrong2))))
(= (concrete:lists $result $rest)
   (case (note:pair $result $rest)
     (((note:pair (Ok $trees) (Ok $operands)) (Ok (LCons (note:many $trees) $operands)))
      ((note:pair (Ok $trees2) $wrong) $wrong) ($wrong2 $result))))
(= (concrete:noded $ops $result) (case $result (((Ok $operands) (Ok (note:node $ops $operands))) ($wrong $wrong))))

(= (concrete:spell-constructor $t $scope $avoid $s $label $args)
   (case $label
     (((instantiated $name $types)
       (case (concrete:spell-forms $t $scope $avoid $s $name $args (concrete:forms-of $t (note:instance $name)) nothing)
         (((Ok (note:node $ops $operands)) (Ok (note:node $ops (LCons (note:sorts $types) $operands)))) ($wrong $wrong))))
      ($_
       (case (if (== (concrete:levels-of $t) only-trees) none (concrete:silent $t $s $label $args))
         (((note:silent $r $core $labels) (concrete:spell-core $t $scope $avoid $s $r $label $args $core $labels))
          ($none (concrete:spell-forms $t $scope $avoid $s $label $args (concrete:forms-of $t $label) nothing))))))))
; The longest row of constructors without a word that ends here, as (note:silent SORT
; TERM LABELS) with the term under them and its sort
(= (concrete:silent $t $s $label $args)
   (case (concrete:injection-of (concrete:injections-of $t) $s $label)
     (((note:injection $l $from $to $params $target)
       (case (concrete:injected-term $target $args 0 none)
         (((some $inner)
           (case $inner
             (((apply $label2 $args2)
               (case (concrete:silent $t $from $label2 $args2)
                 (((note:silent $r $core $labels) (note:silent $r $core (LCons $label $labels))) ($none (note:silent $from $inner (LCons $label LNil))))))
              ($plain (note:silent $from $inner (LCons $label LNil))))))
          ($none2 none))))
      ($none3 none))))
(= (concrete:injected-term $target LNil $i $found) $found)
(= (concrete:injected-term $target (LCons $arg $args) $i $found)
   (if (== (concrete:target-index $target) $i)
       (case $target
         (((note:member $n $separator) (case $arg (((coll $k (LCons $inner LNil) none) (concrete:injected-term $target $args (+ $i 1) (some $inner))) ($other none))))
          ($plain (concrete:injected-term $target $args (+ $i 1) (some $arg)))))
       (case $arg (((coll $k2 LNil none) (concrete:injected-term $target $args (+ $i 1) $found)) ($full none)))))
(= (concrete:injection-of LNil $s $label) none)
(= (concrete:injection-of (LCons $injection $injections) $s $label)
   (case $injection
     (((note:injection $l $from $to $params $target)
       (if (and (== (Key $l) (Key $label)) (concrete:same-sort $to $s)) $injection (concrete:injection-of $injections $s $label)))
      ($other (concrete:injection-of $injections $s $label)))))
; The constructors without a word are left out if the reader puts them back:
; the sort of the term under them must show, and lead here in one way.
(= (concrete:spell-core $t $scope $avoid $s $r $label $args $core $labels)
   (case (concrete:led-back $t $scope $s $labels (concrete:spell $t $scope $avoid $r $core))
     ((none (concrete:spell-forms $t $scope $avoid $s $label $args (concrete:forms-of $t $label) nothing))
      ($found $found))))
(= (concrete:labels-of LNil) LNil)
(= (concrete:labels-of (LCons (note:injection $label $from $to $params $target) $way)) (LCons $label (concrete:labels-of $way)))
; The only member of a list stands in brackets if the text would go on with the list (concrete:ways-for).
(= (concrete:led-back $t $scope $s $labels $result)
   (case $result
     (((Ok $tree)
       (case (concrete:sort-at $t $scope $s $tree)
         (((some $shown)
           (case (concrete:ways-to $t $s $shown)
             (((LCons $way LNil)
               (if (== (Key (concrete:labels-of $way)) (Key $labels))
                   (if (== (concrete:ways-for $t $tree (LCons $way LNil)) LNil)
                       (Ok (note:node (LCons (note:operator group none any LNil LNil) LNil) (LCons (note:one $tree) LNil))) (Ok $tree))
                   none))
              ($other none))))
          ($hidden none))))
      ($wrong none))))
; The sort of a tree at the place of a sort: x. body is the only function that can stand there.
(= (concrete:sort-at $t $scope $s $tree)
   (case $tree
     (((note:scope $binder $body) (case (concrete:scope-sorts $t $s) (((LCons $only LNil) (some $only)) ($several none))))
      ($other (concrete:tree-sort $t $scope $tree)))))
; The sort a tree shows by itself: none for a free name, or if it can have several
(= (concrete:tree-sort $t $scope $tree)
   (let $readings (concrete:readings $t $scope LNil $tree)
     (case (concrete:not-wrong $readings) ((LNil (concrete:only-sort $readings)) ($some (concrete:only-sort $some))))))
(= (concrete:not-wrong LNil) LNil)
(= (concrete:not-wrong (LCons (note:as $r $result $tree) $readings))
   (let $rest (concrete:not-wrong $readings)
     (case $result (((note:wrong $why $detail) $rest) ($other (LCons (note:as $r $result $tree) $rest))))))
(= (concrete:only-sort LNil) none)
(= (concrete:only-sort (LCons (note:as $r $result $tree) $readings))
   (if (== $r any) none (if (concrete:all-of-sort $r $readings) (some $r) none)))
(= (concrete:all-of-sort $r LNil) True)
(= (concrete:all-of-sort $r (LCons (note:as $s $result $tree) $readings))
   (if (== (Key $r) (Key $s)) (concrete:all-of-sort $r $readings) False))

; The ways to write a constructor are tried in order, then its name, and last its tree.
(= (concrete:spell-forms $t $scope $avoid $s $label $args LNil $found)
   (case $found ((nothing (note:wrong "nothing writes this constructor here" $label)) ($wrong $wrong))))
(= (concrete:spell-forms $t $scope $avoid $s $label $args (LCons $form $forms) $found)
   (case (concrete:spell-form $t $scope $avoid $s $args $form)
     (((Ok $tree) (Ok $tree))
      ($wrong (concrete:spell-forms $t $scope $avoid $s $label $args $forms (if (== $found nothing) $wrong $found))))))
(= (concrete:spell-form $t $scope $avoid $s $args $form)
   (case $form
     (((note:form $slots $op $ending) (concrete:spell-operator $t $scope $avoid $s $args $slots $op))
      ($label (case (concrete:plain-sorts $t $label)
                (((LCons $r LNil) (if (concrete:same-sort $s $r) (Ok (note:name $label)) (note:wrong "a term of another sort" (note:expected $s but $r))))
                 ($several (note:wrong "several constructors have this name" $label))))))))
; Where any sort is allowed the whole text is a term or a function (concrete:as-term), so a collection that is
; written like the constructor is no second reading of it.
(= (concrete:spell-top $t $scope $avoid $s $term)
   (if (== $s any)
       (case $term
         (((lambda $hint $body)
           (let $x (concrete:binder-name $t $scope $avoid $hint)
             (concrete:scoped (note:one $x) (concrete:spell-top $t (LCons (note:bound $x any) $scope) $avoid any $body))))
          ((apply $label $args)
           (case (concrete:spell-as-term $t $scope $avoid (concrete:arguments-of $label $args) (concrete:forms-of $t $label))
             (((Ok $tree) (Ok $tree)) ($none (concrete:spell $t $scope $avoid any $term)))))
          ($other (concrete:spell $t $scope $avoid any $term))))
       (concrete:spell-as $t $scope $avoid $s (concrete:is-collection $s) $term)))
(= (concrete:is-collection $s) (case $s (((coll $kind $element) True) ($other False))))
(= (concrete:spell-as-term $t $scope $avoid $args LNil) none)
(= (concrete:spell-as-term $t $scope $avoid $args (LCons $form $forms))
   (case (case $form
           (((note:form $slots (note:operator tree $o $r $p $s2) $ending) none)
            ((note:form $slots2 $op $ending2)
             (concrete:spell-among $t $scope $avoid any $args $slots2 $op (concrete:without-literals (concrete:twins-of $t $slots2))))
            ($name none)))
     (((Ok $tree) (Ok $tree)) ($other (concrete:spell-as-term $t $scope $avoid $args $forms)))))
(= (concrete:spell-operator $t $scope $avoid $s $args $slots $op)
   (concrete:spell-among $t $scope $avoid $s $args $slots $op (concrete:twins-of $t $slots)))
(= (concrete:spell-among $t $scope $avoid $s $args $slots (note:operator $label $origin $result $params $slots2) $twins)
   (if (== (concrete:same-sort $s $result) False) (note:wrong "a term of another sort" (note:expected $s but $result))
     (if (if (== (concrete:hiding-name $scope $slots) none) (== (concrete:suits-form $slots $args $params) False) True)
         (note:wrong "another way to write it is needed" $label)
       (case (concrete:spell-slots $t $scope $avoid $params $args $slots LNil)
         (((Ok $operands)
           (let* (($op (note:operator $label $origin $result $params $slots2)) ($others (concrete:fitting $t $scope $op $operands $twins)))
             (if (concrete:none-leads $t $s $operands $others)
                 (Ok (concrete:with-its-sort $scope $result $twins $others (note:node (concrete:led-by $op $twins) $operands)))
                 (note:wrong "another constructor is written alike" $label))))
          ($wrong $wrong))))))
; If the sorts of the operands leave one of the operators that are written alike, the tree shows its sort.
(= (concrete:with-its-sort $scope $r $twins $others $node)
   (case (note:pair $twins $others)
     (((note:pair (LCons $one (LCons $two $more)) LNil) (note:read (LCons (note:in $scope (LCons (note:as $r unread $node) LNil)) LNil)))
      ($other $node))))
; The operators that are written alike, the one that is meant first: it tells where names are bound.
(= (concrete:led-by $op $twins) (LCons $op (gslt:remove-name $op $twins)))
; Whether every argument can stand in this form: a row by the number of its members. $P[a] needs a hole.
(= (concrete:is-hole-call $slot) (case $slot (((note:other "HoleCall") True) ($other False))))
(= (concrete:suits-form $slots $args $params)
   (case $slots
     (((LCons (note:other "HoleCall") $more)
       (let (LCons $head $others) $args
         (if (case $head (((fvar $x) (concrete:is-hole $x)) ($other False))) (concrete:suits $more $others $params 1) False)))
      ($plain (concrete:suits $slots $args $params 0)))))
(= (concrete:suits $slots LNil $params $i) True)
(= (concrete:suits $slots (LCons $arg $args) $params $i)
   (if (concrete:suits-one (concrete:slots-of $i $slots) $arg) (concrete:suits $slots $args $params (+ $i 1)) False))
(= (concrete:slots-of $i LNil) LNil)
(= (concrete:slots-of $i (LCons $slot $slots))
   (let $rest (concrete:slots-of $i $slots)
     (if (== (concrete:target-of $slot) $i) (LCons $slot $rest) $rest)))
(= (concrete:suits-one $slots $arg)
   (case $slots
     ((LNil (case $arg (((coll $k0 LNil none) True) ($full False))))
      ((LCons (note:operand $s1 (note:arg $i1)) LNil) True)
      ((LCons (note:argument $s2 $t2) LNil) True)
      ((LCons (note:operand $s3 (note:body $i3)) LNil) (case $arg (((lambda $h $b) True) ((mlambda $k3 $hs $b3) True) ($other3 False))))
      ((LCons (note:operand $s4 (note:member $i4 $p4)) LNil) (case $arg (((coll $k4 (LCons $e4 LNil) none) True) ($other4 False))))
      ((LCons (note:members $s5 $p5 $t5) LNil) (case $arg (((coll $k5 $es5 none) True) ($other5 False))))
      ((LCons (note:wrapped $s6 $o6 $c6 $t6) LNil) (case $arg (((coll $k6 $es6 none) True) ($other6 False))))
      ((LCons (note:several $s7 $p7 $t7) LNil) (case $arg (((coll $k7 (LCons $e7 $es7) none) True) ($other7 False))))
      ((LCons (note:listed $sA $pA $tA) LNil) (case $arg (((coll $kA (LCons $eA $esA) none) True) ($otherA False))))
      ((LCons $item9 (LCons (note:wrapped $s9 $o9 $c9 $t9) LNil)) (case $arg (((coll $k9 (LCons $e9 $es9) none) True) ($other9 False))))
      ($two (case $arg (((coll $k8 (LCons $e8 (LCons $f8 $es8)) none) True) ($other8 False)))))))
; The operands of a form in the order of its slots. The names of binders come from
; the abstraction that is written; NAMES holds those chosen, as (note:chosen I (note:named NAMES INNER)).
(= (concrete:chosen $i LNil) none)
(= (concrete:chosen $i (LCons (note:chosen $j $named) $more)) (if (== $i $j) (some $named) (concrete:chosen $i $more)))
(= (concrete:choose-names $t $scope $avoid $param $arg)
   (case (note:pair $param $arg)
     (((note:pair (note:fun $d $c) (lambda $hint $body))
       (let $x (concrete:binder-name $t $scope $avoid $hint) (note:named (LCons $x LNil) (LCons (note:bound $x $d) $scope))))
      ((note:pair (note:many $m $r) (mlambda $k $hints $body2))
       (concrete:new-names $t $scope $avoid $m (if (== $hints LNil) (gslt:replicate $k "x" LNil) $hints)))
      ($other (note:named LNil $scope)))))
(= (concrete:spell-slots $t $scope $avoid $params $args LNil $names) (Ok LNil))
(= (concrete:spell-slots $t $scope $avoid $params $args (LCons $slot $slots) $names)
   (case (if (concrete:is-hole-call $slot) (note:arg 0) (concrete:slot-target $slot))
     ((none (concrete:spell-slots $t $scope $avoid $params $args $slots $names))
      ($target
       (let* (($i (case $target (((note:bind $n $j) $n) ($plain (concrete:target-index $target)))))
              ($arg (gslt:at $args $i)) ($known (concrete:chosen $i $names))
              ($now (case $known (((some $these) $these) ($none (concrete:choose-names $t $scope $avoid (gslt:at $params $i) $arg)))))
              ($all (if (== $known none) (LCons (note:chosen $i $now) $names) $names))
              ((note:named $written $inner) $now))
         (concrete:put-first (concrete:spell-slot $t $scope $avoid $slot $target $arg $written $inner)
           (concrete:spell-slots $t $scope $avoid $params $args $slots $all)))))))
(= (concrete:put-first $result $rest)
   (case (note:pair $result $rest)
     (((note:pair (Ok $new) (Ok $operands)) (Ok (gslt:append $new $operands)))
      ((note:pair (Ok $new2) $wrong) $wrong) ($wrong2 $result))))
; One slot gives one operand; the last slot of an operator between many operands
; gives all that are left.
(= (concrete:spell-slot $t $scope $avoid $slot $target $arg $names $inner)
   (let $s (concrete:slot-sort $slot)
     (case $target
       (((note:bind $i $j) (case (gslt:nth $names $j) (((some $x) (Ok (LCons (note:one (note:name $x)) LNil))) ($none (note:wrong "a binder without a name" $arg)))))
        ((note:body $i1)
         (case $arg
           (((lambda $h $body) (concrete:one-operand (concrete:spell $t $inner $avoid $s $body)))
            ((mlambda $k $hs $body2) (concrete:one-operand (concrete:spell $t $inner $avoid $s $body2)))
            ($other (note:wrong "no abstraction" $arg)))))
        ((note:member $i2 $p2)
         (let (coll $k2 (LCons $e2 $es2) $r2) $arg (concrete:one-operand (concrete:spell $t $scope $avoid $s $e2))))
        ((note:items $i3)
         (let (coll $k3 (LCons $e3 $es3) $r3) $arg
           (let $trees (concrete:spell-list $t $scope $avoid $s False $es3)
             (case $slot (((note:operand $s3 $t3) (concrete:each-operand $trees)) ($list (concrete:lists $trees (Ok LNil))))))))
        ($plain
         (case $slot
           (((note:operand $s4 $t4) (concrete:one-operand (concrete:spell $t $scope $avoid $s $arg)))
            ((note:other $hole-call) (concrete:one-operand (concrete:spell $t $scope $avoid $s $arg)))
            ((note:argument $s5 $t5) (concrete:one-operand (concrete:spell-as $t $scope $avoid $s True $arg)))
            ($row (let (coll $k6 $es6 $r6) $arg (concrete:lists (concrete:spell-list $t $scope $avoid $s False $es6) (Ok LNil)))))))))))
(= (concrete:one-operand $result) (case $result (((Ok $tree) (Ok (LCons (note:one $tree) LNil))) ($wrong $wrong))))
(= (concrete:each-operand $result) (case $result (((Ok $trees) (Ok (concrete:ones $trees))) ($wrong $wrong))))
(= (concrete:ones LNil) LNil)
(= (concrete:ones (LCons $tree $trees)) (LCons (note:one $tree) (concrete:ones $trees)))
; Whether the reader can take no other operator that is written alike: its result or
; one of its operands has the wrong sort
(= (concrete:only-one $t $scope $s $op $operands $twins) (concrete:none-leads $t $s $operands (concrete:fitting $t $scope $op $operands $twins)))
(= (concrete:none-leads $t $s $operands LNil) True)
(= (concrete:none-leads $t $s $operands (LCons (note:operator $label $origin $result $params $slots) $ops))
   (let $tree (note:node (LCons (note:operator $label $origin $result $params $slots) LNil) $operands)
     (if (== (concrete:ways-for $t $tree (concrete:ways-to $t $s $result)) LNil) (concrete:none-leads $t $s $operands $ops) False)))
; The other operators that can take these operands
(= (concrete:fitting $t $scope $op $operands LNil) LNil)
(= (concrete:fitting $t $scope $op $operands (LCons $twin $twins))
   (let* (($rest (concrete:fitting $t $scope $op $operands $twins)) ((note:operator $label $origin $result $params $slots) $twin))
     (if (if (if (== (Key $twin) (Key $op)) True (concrete:has-one-for $slots $operands)) True (concrete:some-misfit $t $scope (concrete:places $slots $operands))) $rest
         (LCons $twin $rest))))
; Whether an operator has one operand where a list with several members stands: with one they would be written alike.
(= (concrete:has-one-for $slots $operands)
   (case (concrete:last-written $slots) (((note:operand $s $t) (concrete:has-several (gslt:last-or $operands none))) ($other False))))
(= (concrete:has-several $operand) (case $operand (((note:many (LCons $a (LCons $b $more))) True) ($one False))))
(= (concrete:some-misfit $t $scope LNil) False)
(= (concrete:some-misfit $t $scope (LCons (note:put $target $s $operand) $places))
   (if (case $operand (((note:one $tree) (concrete:misfit $t $scope $s $tree)) ((note:many $trees) (concrete:any-misfit $t $scope $s $trees)))) True
       (concrete:some-misfit $t $scope $places)))
(= (concrete:any-misfit $t $scope $s LNil) False)
(= (concrete:any-misfit $t $scope $s (LCons $tree $trees))
   (if (concrete:misfit $t $scope $s $tree) True (concrete:any-misfit $t $scope $s $trees)))
(= (concrete:misfit $t $scope $s $tree)
   (case $s
     (((note:name $d) False)
      ($sort (case (concrete:tree-sort $t $scope $tree) (((some $r) (== (concrete:ways-to $t $sort $r) LNil)) ($hidden False)))))))

; ---- from the tree to its text ----
; (note:laid TOKENS KIND LEFTS RIGHTS ENDS): KIND is single if the text can stand
; right before another operand; LEFTS and RIGHTS are the operators that are open at its ends, which meet
; those outside, each (note:beside OPERATORS READINGS) with the readings of its operand there; ENDS holds what
; else goes on behind it in its row: binder, and the separators of lists that no word closes.
; TOKENS is (note:word TEXT), (note:ident TEXT), blank, (note:then TOKENS TOKENS) or none.
; STOP tells of the lists around in the same row: W if an operator with the word W behind an operand needs brackets, and
; (note:alone W) if a list with the separator W needs them that no word closes and that has more than one member.
(= (concrete:in-brackets (note:laid $tokens $kind $lefts $rights $ends))
   (note:laid (note:then (note:word "(") (note:then $tokens (note:word ")"))) single LNil LNil LNil))
(= (concrete:lay $t $scope $s $stop $tree)
   (case $tree
     (((note:name $x) (note:laid (note:ident $x) single LNil LNil LNil))
      ((note:exact $y) (note:laid (note:ident $y) single LNil LNil LNil))
      ((note:scope $binder $body)
       (let* (((note:under $inner $c) (concrete:laid-under $scope (gslt:last-or (concrete:scope-sorts $t $s) any) $binder))
              ((note:laid $tokens $kind $lefts $rights $ends) (concrete:lay $t $inner $c $stop $body)))
         (note:laid (note:then (concrete:binder-tokens $t $binder) (note:then blank $tokens)) other LNil LNil (LCons binder $ends))))
      ((note:node (LCons (note:operator group $o $r $p $none) $_) (LCons (note:one $inside) LNil))
       (concrete:in-brackets (concrete:lay $t $scope $s LNil $inside)))
      ((note:node $ops $operands)
       (let (LCons (note:operator $label $origin $result $params $slots) $_2) $ops
         (let $ending (concrete:ending-of $t $slots)
           (if (concrete:meets-list $stop $slots $operands)
               (concrete:in-brackets (concrete:lay-node $t $scope LNil $ops $slots $ending $operands))
               (concrete:lay-node $t $scope $stop $ops $slots $ending $operands)))))
      ((note:row $elements) (concrete:lay $t $scope $s $stop (concrete:some-tree $elements)))
      ((note:either $one $two) (concrete:lay $t $scope $s $stop $one))
      ((note:read $entries) (concrete:lay $t $scope $s $stop (concrete:tree-read $tree)))
      ($other (note:laid (note:ident "?") single LNil LNil LNil)))))
(= (concrete:meets-list $stop $slots $operands)
   (if (== $stop LNil) False
       (if (case $slots (((LCons (note:operand $s $t) $more) (concrete:goes-on-with $stop $more)) ($begun False))) True
           (case (concrete:last-written $slots)
             (((note:listed $s2 $w $t2) (if (gslt:member (note:alone $w) $stop) (concrete:has-several (gslt:last-or $operands none)) False)) ($plain False))))))
(= (concrete:laid-under $scope $s $binder)
   (case (concrete:under-binder $scope $s $binder) ((none (concrete:under-binder $scope any $binder)) ($under $under))))
; Any tree of a row: without brackets all of them have one text.
(= (concrete:some-tree $elements)
   (case $elements
     (((LCons (note:value $tree) LNil) $tree)
      ((LCons (note:value $tree2) (LCons (note:infix $ops $operands $last) $rest))
       (concrete:with-last $ops (LCons (note:one $tree2) $operands) $last (concrete:some-tree $rest)))
      ((LCons (note:value $tree3) (LCons (note:postfix $ops2 $operands2) $rest2))
       (concrete:some-tree (LCons (note:value (note:node $ops2 (LCons (note:one $tree3) $operands2))) $rest2)))
      ((LCons (note:prefix $ops3 $operands3 $last3) $rest3) (concrete:with-last $ops3 $operands3 $last3 (concrete:some-tree $rest3)))
      ($other (note:name "?")))))
(= (concrete:with-last $ops $operands $last $tree)
   (note:node $ops (gslt:reverse (concrete:pushed $last (note:one $tree) (gslt:reverse $operands)))))
(= (concrete:after-first $slots) (case $slots (((LCons (note:operand $s $t) $rest) $rest) ($all $all))))
(= (concrete:ending-of $t $slots)
   (let (note:tables $sorts $levels (note:meet $going $begins $ends $leading) $injections $forms $twins $plain $bare $words) $t
     (concrete:ending $going $slots)))
; x. body is written ^x. body if "." can also go on after an operand, or stands between the members of a list.
(= (concrete:has-point (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare (note:words $words $beginnings $point $checked $kinds))) $point)
(= (concrete:binder-tokens $t $binder)
   (case $binder
     (((note:one $x) (if (concrete:has-point $t) (note:then (note:word "^") (note:then (note:ident $x) (note:word "."))) (note:then (note:ident $x) (note:word "."))))
      ((note:several $xs) (note:then (note:word "^") (note:then (note:word "[") (note:then (concrete:name-tokens $xs) (note:then (note:word "]") (note:word ".")))))))))
(= (concrete:name-tokens LNil) none)
(= (concrete:name-tokens (LCons $x $xs))
   (if (== $xs LNil) (note:ident $x) (note:then (note:ident $x) (note:then (note:word ",") (note:then blank (concrete:name-tokens $xs))))))

; The operands of a node with their slots, words in between. LEFT tells that the
; slot shares the left end of the row, RIGHT that it shares the right end. STOP holds for
; the operands at both ends. Every operand is (note:stands SCOPE SORT OPERAND), PAST are the ENDS of the one right before.
(= (concrete:lay-node $t $scope $stop $ops $slots $ending $operands)
   (let* (((LCons (note:operator $label $origin $result $params $slots2) $_) $ops) ($places (concrete:places $slots $operands))
          ($standing (concrete:standing $scope $params $places $places))
          ((note:laid-row $tokens $lefts $rights $ends) (concrete:lay-slots $t $stop LNil $ops $slots $ending $standing none True)))
     (note:laid $tokens
       (case ($slots $ending) ((((LCons (note:word $w) $_2) shut) single) ($other other)))
       (if (concrete:begins-with-operand $ops) (LCons (note:beside $ops (concrete:shown-first $t $standing)) $lefts) LNil)
       (if (== (Key $ending) (Key open)) (LCons (note:beside $ops (concrete:shown-last $t $standing)) $rights) LNil)
       $ends)))
(= (concrete:standing $scope $params LNil $all) LNil)
(= (concrete:standing $scope $params (LCons (note:put $target $s $operand) $places) $all)
   (LCons (note:stands (concrete:inner-scope $scope $params $target $all) $s $operand) (concrete:standing $scope $params $places $all)))
(= (concrete:shown-first $t (LCons $operand $operands)) (concrete:shown-at $t $operand))
(= (concrete:shown-last $t $operands) (concrete:shown-at $t (gslt:last-or $operands none)))
(= (concrete:shown-at $t (note:stands $scope $s $operand))
   (case $operand
     (((note:one $tree) (concrete:readings $t $scope LNil $tree))
      ((note:many $trees) (concrete:readings $t $scope LNil (gslt:last-or $trees none)))
      ($other LNil))))
; Whether the operators PS that meet QS come BEFORE or AFTER them. Those that are written alike are read
; together, so nothing may decide otherwise for any two of them and any reading of the operand between them.
(= (concrete:all-before $t $rights $qs)
   (case $rights
     (((LCons (note:beside $ps $readings) $more) (if (concrete:all-decide $t $ps $qs $readings before) (concrete:all-before $t $more $qs) False))
      ($none True))))
(= (concrete:all-after $t $ps $lefts)
   (case $lefts
     (((LCons (note:beside $qs $readings) $more) (if (concrete:all-decide $t $ps $qs $readings after) (concrete:all-after $t $ps $more) False))
      ($none True))))
(= (concrete:all-decide $t LNil $qs $readings $wanted) True)
(= (concrete:all-decide $t (LCons $p $ps) $qs $readings $wanted)
   (if (concrete:decides-each $t $p $qs $readings $wanted) (concrete:all-decide $t $ps $qs $readings $wanted) False))
(= (concrete:decides-each $t $p LNil $readings $wanted) True)
(= (concrete:decides-each $t $p (LCons $q $qs) $readings $wanted)
   (if (concrete:decides-for $t $p $q $readings $wanted) (concrete:decides-each $t $p $qs $readings $wanted) False))
(= (concrete:decides-for $t $p $q LNil $wanted) True)
(= (concrete:decides-for $t $p $q (LCons $reading $readings) $wanted)
   (let $decision (concrete:decide $t $p $q LNil $reading)
     (if (if (== $decision $wanted) True (== $decision neither)) (concrete:decides-for $t $p $q $readings $wanted) False)))
; An operand gets brackets if it stands right before another one and is not single, if a
; binder or a list at its end would go on, or if an operator open at its end would not stop here.
(= (concrete:goes-on-after $ends $ops)
   (if (== $ends LNil) False
       (if (gslt:member binder $ends) True
           (let (LCons (note:operator $label $origin $result $params $slots) $_) $ops
             (concrete:goes-on-with $ends (concrete:after-first $slots))))))
; It also gets them if it stands right behind another one and begins with a word that goes on with a list there.
(= (concrete:apart-from $words $ops $slot $slots $laid)
   (if (if (== $words LNil) False
           (let (LCons $op $_) $ops (if (concrete:stands-behind $op $slot $slots) (concrete:begins-with $words $laid) False)))
       (concrete:in-brackets $laid) $laid))
(= (concrete:begins-with $words (note:laid $tokens $kind $lefts $rights $ends))
   (case (concrete:first-token $tokens) (((note:word $w) (gslt:member $w $words)) ($other False))))
(= (concrete:first-token $tokens)
   (case $tokens (((note:then $a $b) (case (concrete:first-token $a) ((none (concrete:first-token $b)) ($found $found)))) (blank none) ($token $token))))
(= (concrete:guarded $t $ops $left $right $direct (note:laid $tokens $kind $lefts $rights $ends))
   (if (if (== (concrete:levels-of $t) no-brackets) True
           (if (if $direct (== $kind single) True)
               (if (if $left (if (concrete:goes-on-after $ends $ops) False (concrete:all-before $t $rights $ops)) True)
                   (if $right (concrete:all-after $t $ops $lefts) True) False) False))
       (note:laid $tokens $kind $lefts $rights $ends)
       (concrete:in-brackets (note:laid $tokens $kind $lefts $rights $ends))))
(= (concrete:levels-of (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words)) $levels)
; The same tables to write trees alone (only-trees), or no brackets (no-brackets)
(= (concrete:with-levels $new (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words))
   (note:tables $sorts $new $meet $injections $forms $twins $plain $bare $words))
(= (concrete:lay-slots $t $stop $past $ops $slots $ending $operands $before $first)
   (case $slots
     ((LNil (note:laid-row none LNil LNil LNil))
      ((LCons absent LNil) (note:laid-row none LNil LNil LNil))
      ((LCons (note:word $w) $more)
       (let (note:laid-row $tokens $lefts $rights $ends)
            (concrete:lay-slots $t $stop LNil $ops $more $ending $operands (if $first (note:sign $w) (note:word $w)) False)
         (note:laid-row (note:then (concrete:gap $before (note:word $w) $slots (concrete:begins-with-operand $ops)) (note:then (note:word $w) $tokens)) LNil $rights $ends)))
      ((LCons $slot $rest)
       (let* (((LCons (note:stands $scope $s $operand) $others) $operands)
              ($last (concrete:is-end $rest)) ($again (and $last (not (== $others LNil))))
              ($left (and $first (concrete:is-operand $slot)))
              ($right (and $last (== (Key $ending) (Key open))))
              ($own (gslt:append (concrete:stops-in $slot) (if (or $left $last) $stop LNil)))
              ($direct (and (not $first) (concrete:followed-directly $slots)))
              ((note:laid $tokens2 $kind2 $lefts2 $rights2 $ends2)
               (concrete:apart-from (gslt:append $past $stop) $ops $slot $rest
                 (concrete:lay-operand $t $scope $s $ops $slot $operand $own (or $left $again) $right $direct)))
              ((note:laid-row $tokens3 $lefts3 $rights3 $ends3)
               (concrete:lay-slots $t $stop $ends2 $ops (if $again (concrete:again $ops) $rest) $ending $others
                 (if (concrete:is-hole-call $slot) (note:word "[") (if $first first operand)) False)) ($final (and $last (not $again))))
         (note:laid-row (note:then (concrete:gap $before $slot $slots (concrete:begins-with-operand $ops)) (note:then $tokens2 $tokens3)) $lefts2
              (if $final $rights2 $rights3)
              (if $final (if $right $ends2 (case $ending (((note:lists $w) (LCons $w LNil)) ($closed LNil)))) $ends3)))))))
; What a slot says of separators to its operands: the one of a list between two words, of one that no word closes, and of
; one that begins the operator
(= (concrete:stops-in $slot)
   (case $slot
     (((note:listed $s $w $t) (LCons $w LNil))
      ((note:operand $s2 (note:member $i $w2)) (if (== $w2 "") LNil (LCons $w2 LNil)))
      ($other (case (concrete:separator-of $slot) (((LCons $w3 LNil) (LCons $w3 (LCons (note:alone $w3) LNil))) ($none LNil)))))))
(= (concrete:is-operand $slot) (case $slot (((note:operand $s $t) True) ($other False))))
; The words and the slot that repeat in an operator between many operands
(= (concrete:again $ops)
   (let (LCons (note:operator $label $origin $result $params (LCons $first $rest)) $_) $ops $rest))
(= (concrete:lay-operand $t $scope $s $ops $slot $operand $stop $left $right $direct)
   (case $operand
     (((note:one $tree)
       (case $slot
         (((note:other $call) (let (note:name $x) $tree (note:laid (note:word (str:concat (concrete:hole-text $x) "[")) single LNil LNil LNil)))
          ($_ (concrete:guarded $t $ops $left $right $direct (concrete:lay $t $scope $s $stop $tree))))))
      ((note:sorts $types) (note:laid (concrete:sorts-tokens $types) other LNil LNil LNil))
      ((note:many $trees)
       (case $slot
         (((note:wrapped $s2 $open $close $target) (note:laid (concrete:lay-wrapped $t $scope $s $open $close $trees) other LNil LNil LNil))
          ($list
           (let* (($separator (concrete:separator-text $slot)) ($single (if $direct True (== $separator "")))
                  ((note:laid $tokens $kind $lefts $rights $ends) (concrete:lay-list $t $scope $s $ops $separator $single $stop $right $trees)))
             (note:laid $tokens $kind $lefts $rights (LCons $separator $ends))))))))))
; Sorts as the format writes them
(= (concrete:sorts-tokens LNil) none)
(= (concrete:sorts-tokens (LCons $type $types))
   (if (== $types LNil) (concrete:sort-tokens $type)
       (note:then (concrete:sort-tokens $type) (note:then (note:word ",") (note:then blank (concrete:sorts-tokens $types))))))
(= (concrete:sort-tokens $type)
   (case $type
     (((tarrow (tmulti (tbase $n)) $r) (note:then (note:ident $n) (note:then (note:word "*") (note:then blank (note:then (note:word "->") (note:then blank (concrete:sort-tokens $r)))))))
      ((tarrow $d $c) (note:then (concrete:sort-tokens $d) (note:then blank (note:then (note:word "->") (note:then blank (concrete:sort-tokens $c))))))
      ((tcoll $kind $e) (concrete:applied-sort (gslt:collection-type-name $kind) (LCons $e LNil)))
      ((tfamily $f $args) (concrete:applied-sort $f $args))
      ((tbase $n2) (note:ident $n2))
      ($other (note:word "?")))))
(= (concrete:applied-sort $name $args) (note:then (note:ident $name) (note:then (note:word "(") (note:then (concrete:sorts-tokens $args) (note:word ")")))))
(= (concrete:separator-text $slot)
   (case $slot (((note:members $s $separator $t) $separator) ((note:several $s2 $separator2 $t2) $separator2)
                ((note:listed $s3 $separator3 $t3) $separator3) ($other ","))))
; RIGHT tells that no word closes the list. Then its members stand in the row around: all but the last one end before the
; separator, and each of them stands behind the operator.
(= (concrete:lay-list $t $scope $s $ops $separator $single $stop $right $trees)
   (case $trees
     ((LNil (note:laid none single LNil LNil LNil))
      ((LCons $tree LNil) (concrete:guarded $t $ops False $right $single (concrete:lay $t $scope $s $stop $tree)))
      ((LCons $tree2 $more)
       (let* (($laid (concrete:guarded $t $ops False $right $single (concrete:lay $t $scope $s $stop $tree2)))
              ((note:laid $tokens $kind $lefts $rights $ends) (if (if $right (concrete:goes-on-at $separator $laid) False) (concrete:in-brackets $laid) $laid))
              ((note:laid $tokens2 $kind2 $lefts2 $rights2 $ends2) (concrete:lay-list $t $scope $s $ops $separator $single $stop $right $more)))
         (note:laid (note:then $tokens (note:then (concrete:separator-tokens $separator) $tokens2)) other LNil $rights2 $ends2))))))
(= (concrete:goes-on-at $separator (note:laid $tokens $kind $lefts $rights $ends)) (gslt:member $separator $ends))
(= (concrete:separator-tokens $separator)
   (if (== $separator "") blank
       (if (or (== $separator ",") (== $separator ";")) (note:then (note:word $separator) blank)
           (note:then blank (note:then (note:word $separator) blank)))))
(= (concrete:lay-wrapped $t $scope $s $open $close LNil) none)
(= (concrete:lay-wrapped $t $scope $s $open $close (LCons $tree $trees))
   (let (note:laid $tokens $kind $lefts $rights $ends) (concrete:lay $t $scope $s LNil $tree)
     (note:then (note:word $open) (note:then $tokens (note:then (note:word $close) (if (== $trees LNil) none (note:then blank (concrete:lay-wrapped $t $scope $s $open $close $trees))))))))

; Whether a blank stands between two parts of an operator. BEFORE is none, (note:sign W)
; for the word the operator begins with, first for an operand it begins with, (note:word W) or operand.
(= (concrete:opens $w) (or (gslt:member $w (LCons "(" (LCons "[" (LCons "⟨" (LCons "⟦" (LCons "⌊" (LCons "⌈" LNil))))))) (str:ends-with $w "(")))
(= (concrete:closes $w) (if (concrete:closing-bracket $w) True (gslt:member $w (LCons "," (LCons ";" (LCons "." LNil))))))
(= (concrete:closing-bracket $w) (gslt:member $w (LCons ")" (LCons "]" (LCons "⟩" (LCons "⟧" (LCons "⌋" (LCons "⌉" LNil))))))))
(= (concrete:gap $before $slot $slots $infix)
   (case (note:pair $before $slot)
     (((note:pair none $any) none)
      ((note:pair (note:sign $a) (note:word $b)) (concrete:between-words $a $b))
      ((note:pair (note:word $c) (note:word $d)) (concrete:between-words $c $d))
      ((note:pair first (note:word $e)) (if (or (concrete:closes $e) (concrete:postfix-like $slots)) none blank))
      ((note:pair operand (note:word $f)) (if (concrete:closes $f) none blank))
      ((note:pair (note:sign $g) $h) (if (or (concrete:opens $g) (and (concrete:is-close $h $slots) (not (concrete:ends-like-name $g)))) none blank))
      ((note:pair (note:word $i) $j) (if (or (concrete:opens $i) (and $infix (== $i "."))) none blank))
      ($other blank))))
(= (concrete:between-words $a $b)
   (if (or (concrete:opens $a) (or (concrete:closes $b) (or (concrete:opens $b) (and (== $a "{") (== $b "}"))))) none blank))
; A sign stands close to its only operand, and to the name it binds.
(= (concrete:is-close $slot $slots)
   (case $slots
     (((LCons $only LNil) True) ($more (case $slot (((note:operand (note:name $d) $t) True) ($other False)))))))
(= (concrete:ends-like-name $text)
   (let $n (str:char-length $text)
     (if (== $n 0) False
         (let $points (str:codepoint-values (str:char-slice $text (- $n 1) $n))
           (gslt:in-alphabet (car-atom $points) (gslt:id-suffix))))))
; x!(y) and a[i]: signs and an opening bracket right after the operand, or signs that end the operator
(= (concrete:postfix-like $slots)
   (case $slots
     ((LNil True)
      ((LCons (note:word $w) $more)
       (if (concrete:opens $w) True (if (or (== $w "{") (concrete:ends-like-name $w)) False (concrete:postfix-like $more))))
      ($operand False))))

; ---- the text of tokens ----
; Two tokens stand together only if the reader takes them apart again.
(= (concrete:flat $tokens $rest)
   (case $tokens
     ((none $rest)
      ((note:then $a $b) (concrete:flat $a (concrete:flat $b $rest)))
      ($token (LCons $token $rest)))))
(= (concrete:shown-name (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $x)
   (if (concrete:is-hole $x) (concrete:hole-text $x) (concrete:shown-word $words $x)))
(= (concrete:shown-word $words $x)
   (if (concrete:is-word $words $x) (gslt:formatted "«{}»" ($x)) (concrete:name-text $x)))
(= (concrete:first-character $text) (str:char-slice $text 0 1))
(= (concrete:touches (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare (note:words $words $beginnings $point $checked $kinds)) $a $b)
   (let $next (concrete:first-character $b)
     (if (== (gslt:str-map-get $beginnings (str:concat $a $next)) LNil)
         (if (concrete:ends-like-name $a) (or (concrete:ends-like-name $next) (and (== $next "[") (concrete:text-has $a "$"))) False)
         True)))
(= (concrete:pieces $t $before LNil) LNil)
(= (concrete:pieces $t $before (LCons $token $tokens))
   (case $token
     ((blank (if (or (== $before "") (concrete:needs-no-blank $tokens)) (concrete:pieces $t $before $tokens)
                 (LCons " " (concrete:pieces $t "" $tokens))))
      ($other
       (let $text (case $token (((note:ident $x) (concrete:shown-name $t $x)) ((note:word $w) $w) ($bad "?")))
         (if (if (== $before "") False (concrete:touches $t $before $text))
             (LCons " " (LCons $text (concrete:pieces $t $text $tokens)))
             (LCons $text (concrete:pieces $t $text $tokens))))))))
; An operand can begin with a closing bracket.
(= (concrete:needs-no-blank $tokens)
   (case $tokens ((LNil True) ((LCons (note:word $w) $more) (concrete:closing-bracket $w)) ($other False))))
; The text of a tree at a sort, under the names of SCOPE
(= (concrete:text $t $scope $s $tree)
   (let (note:laid $tokens $kind $lefts $rights $ends) (concrete:lay $t $scope $s LNil $tree) (concrete:joined $t $tokens)))
(= (concrete:joined $t $tokens) (str:join "" (gslt:list-to-tuple (concrete:pieces $t "" (concrete:flat $tokens LNil)))))

; ---- reading and writing ----
; The quotes around the label of a tree become marks. What stands between quotes is a label if a constructor has it: any
; before "(", one with sort variables before "[", and one without arguments elsewhere.
(= (concrete:marked (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $text)
   (let $pieces (gslt:tuple-list (str:split "\"" $text))
     (case $pieces
       (((LCons $only LNil) $text)
        ((LCons $start $more)
         (str:join "" (gslt:list-to-tuple (LCons $start (concrete:marked-pieces $forms (concrete:kinds-of $words) $more)))))))))
(= (concrete:kinds-of (note:words $words $beginnings $point $checked $kinds)) $kinds)
(= (concrete:marked-pieces $forms $kinds LNil) LNil)
(= (concrete:marked-pieces $forms $kinds (LCons $piece $pieces))
   (case (concrete:quoted-piece $piece $pieces)
     (((note:quoted $inside (LCons $next $more))
       (case (concrete:mark-of $forms $kinds (gslt:formatted "\"{}\"" ($inside)) (str:char-slice $next 0 1))
         ((none (LCons "\"" (LCons $piece (concrete:marked-pieces $forms $kinds $pieces))))
          ($mark (LCons (str:from-codepoints ($mark)) (LCons $inside (LCons (str:from-codepoints ((concrete:label-closing)))
                   (LCons $next (concrete:marked-pieces $forms $kinds $more)))))))))
      ($open (LCons "\"" (LCons $piece (concrete:marked-pieces $forms $kinds $pieces)))))))
; What stands between a quote and the next one that has no \ before it
(= (concrete:quoted-piece $piece $pieces)
   (case $pieces
     (((LCons $next $more)
       (if (concrete:escapes $piece) (concrete:quoted-piece (gslt:formatted "{}\"{}" ($piece $next)) $more) (note:quoted $piece $pieces)))
      ($none (note:quoted $piece LNil)))))
(= (concrete:escapes $text)
   (if (str:ends-with $text "\\") (not (concrete:escapes (str:char-slice $text 0 (- (str:char-length $text) 1)))) False))
(= (concrete:mark-of $forms $kinds $key $next)
   (case (gslt:last-or (gslt:str-map-get $forms (if (== $next "[") (str:concat $key "[") $key)) none)
     (((note:form (LCons $head $slots) (note:operator $label $origin $result $params $slots2) $ending)
       (if (or (== $next "(") (== $next "["))
           (let (LCons $mark $_) (gslt:str-map-get $kinds (gslt:written (note:kind $params $slots))) $mark)
           (if (== $params LNil) (concrete:label-opening) none)))
      ($none none))))
; The trees of a text with a mark in front, (Ok TREES), or what is wrong. TREES is (note:trees NODES C OTHERS), where C is the
; notation with the parts of the text in the place of its parser (concrete:part-ways). Two trees that are read differently
; settle it, so only four are made at first. If there are more, OTHERS is (note:others TEXT COUNT), and concrete:next-tree goes
; on with the parts that they share: of the text and of each part it takes COUNT trees, and four times as many if there are more.
(= (concrete:parsed-text $c $mark $text)
   (let* (((note:notation $parser $map $tables) $c) ($marked (concrete:marked $tables $text)) ($all (str:concat $mark $marked)))
     (case (concrete:trees-from $c $all 4)
       (((Ok $trees) (Ok $trees))
        ((ParserRejectedV1 $scalar $byte $expected) (concrete:stopped $mark $marked $expected $scalar))
        ; A sign that begins no word. With the mark, which stands only in front, in its place the parser says what
        ; could stand there, or where the text before it stops to be right.
        ((ParserLexicalRejectedV1 $scalar2 $byte2 $detail)
         (case (langdef:parser-parse-text $parser (str:concat (str:char-slice $all 0 $scalar2) $mark))
           (((ParserRejectedV1 $scalar3 $byte3 $expected3) (concrete:stopped $mark $marked $expected3 $scalar3))
            ($_ (concrete:stopped $mark $marked () $scalar2)))))
        ($other (note:wrong "the text was not read" $other))))))
(= (concrete:trees-from $c $text $count)
   (let* (((note:notation $parser $map $tables) $c) ($names (if (> $count 4) (concrete:shared-rows $tables) ())))
     (case (langdef:parser-parse-text-shared $parser $text $names $count)
       (((ParserSharedV1 (ParserAcceptedV1 $trees $span) $parts $more)
         (let $kept (concrete:parts-of $map $tables $parts)
           (Ok (note:trees (gslt:tuple-list $trees) (note:notation $kept $map $tables)
                 (if $more (let $larger (* 4 $count) (note:others $text $larger)) none)))))
        ((ParserSharedV1 $refused $none $_) $refused)
        ($failed $failed)))))
; The categories whose trees are parts (concrete:name-of). Which operator a list without a word at its end goes on with depends
; on the words of a whole tree (concrete:words-behind): on a page that has one each tree is read for itself.
(= (concrete:shared-rows (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare (note:words $words $beginnings $point $checked $kinds)))
   (let (note:meet $going $begins $ends $leading) $meet
     (if (or (== $checked lists) (not (== $leading LNil))) () ("Row" "Body" "Next" "Atom"))))
; The next tree of a text, (note:next TREE C TREES). None is left if there are no more, or if two readings are FOUND.
(= (concrete:next-tree $c $found $trees)
   (case (note:pair $found $trees)
     (((note:pair (note:two $a $b) $rest) none)
      ((note:pair $x (note:trees (LCons $tree $more) $shared $others)) (note:next $tree $shared (note:trees $more $shared $others)))
      ((note:pair $y (note:trees LNil $shared2 (note:others $text $count)))
       (case (concrete:trees-from $c $text $count) (((Ok $again) (concrete:next-tree $c $found $again)) ($wrong none))))
      ($end none))))
(= (concrete:stopped $mark $text $expected $scalar)
   (concrete:off $text $expected (concrete:after-blanks $text (- $scalar (str:char-length $mark)))))
(= (concrete:code-of LNil $s) none)
(= (concrete:code-of (LCons (note:code $x $code) $sorts) $s) (if (== (Key $x) (Key $s)) (some $code) (concrete:code-of $sorts $s)))
; The trees of a text at a sort, as concrete:parsed-text gives them; more than one only if the grammar has conflicts.
; A word stands for itself wherever the notation can go on with it, and is a name elsewhere (gslt:words-as-names).
(= (concrete:trees-of $c $s $text)
   (let (note:notation $parser $map (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words)) $c
     (case (concrete:code-of $sorts $s)
       (((some $code) (concrete:parsed-text $c (concrete:mark $code) $text))
        ($none (note:wrong "the notation has no such sort" $s))))))
(= (concrete:after-blanks $text $i)
   (if (gslt:member (str:char-slice $text $i (+ $i 1)) (LCons " " (LCons "\n" (LCons "\t" (LCons "\r" LNil)))))
       (concrete:after-blanks $text (+ $i 1)) $i))
; The name that begins at a place, "" if none does
(= (concrete:name-at $text $i)
   (let $points (gslt:tuple-list (str:codepoint-values (str:char-slice $text $i (str:char-length $text))))
     (case $points
       (((LCons $first $rest)
         (if (gslt:in-alphabet $first (gslt:id-initial)) (str:char-slice $text $i (concrete:name-end $rest (+ $i 1))) ""))
        ($end "")))))
(= (concrete:name-end LNil $i) $i)
(= (concrete:name-end (LCons $c $cs) $i) (if (gslt:in-alphabet $c (gslt:id-suffix)) (concrete:name-end $cs (+ $i 1)) $i))
; Where a text stops to be in the notation, what stands there and what could
(= (concrete:off $text $expected $at)
   (let* (($name (concrete:name-at $text $at))
          ($found (if (== $name "") (str:char-slice $text $at (+ $at 1)) $name))
          ($words (concrete:expected-words (gslt:tuple-list $expected))))
     (note:wrong "the text is not in the notation"
       (note:at $at (note:found (case $found (("" the-end) ($other (if (concrete:is-mark $other) "\"" $other)))))
         (note:expected (gslt:list-to-tuple $words))))))
(= (concrete:is-mark $text)
   (let* (($points (str:codepoint-values $text)) ($code (car-atom $points))) (or (== $code (concrete:label-opening)) (>= $code (concrete:kind-opening 0)))))
(= (concrete:expected-words LNil) LNil)
(= (concrete:expected-words (LCons $terminal $terminals))
   (let $rest (concrete:expected-words $terminals)
     (case $terminal
       ((pp-terminal-eof (LCons the-end $rest))
        ((pp-span-terminal (bnfc-builtin-token "Ident")) (LCons a-name $rest))
        ((pp-span-terminal (pp-keyword $codes))
         (let $word (str:from-codepoints (gslt:list-to-tuple (concrete:characters $codes)))
           (if (str:starts-with $word "\"") $rest (LCons $word $rest))))
        ($other $rest)))))
(= (concrete:characters $codes)
   (case $codes (((bnf-v1:text-cons $code $more) (LCons $code (concrete:characters $more))) ($end LNil))))
(= (concrete:read-term $c $s $text)
   (case (concrete:read-text $c $s $text)
     (((Ok $term) $term)
      ((note:two $a $b) (let $texts (concrete:two-texts $c $a $b) (gslt:invalid "the text has two readings" $texts)))
      ((note:wrong $why $detail) (gslt:invalid $why $detail)))))
; A text at a sort: (Ok TERM), (note:two READING READING) or (note:wrong REASON DETAIL)
(= (concrete:read-text $c $s $text)
   (case (concrete:trees-of $c $s $text) (((Ok $trees) (concrete:read-trees $c $s $trees nothing nothing)) ($wrong $wrong))))
; Where any sort is allowed, the text is a term of one of the sorts of the page, or a function: what a constructor
; writes like a bare collection is the constructor. BARE is what the trees are read as that are only a collection.
(= (concrete:read-trees $c $s $trees $found $bare)
   (case (concrete:next-tree $c $found $trees)
     (((note:next $node $shared $more)
       (let* (((note:notation $parts $map $t) $shared) ($tree (concrete:row-tree $shared (gslt:child $node 0))))
         (if (== $s any)
             (let* (($bare2 (concrete:with-reading $t $s $bare (concrete:only True $tree)))
                    ($found2 (concrete:with-reading $t $s $found (concrete:only False $tree))))
               (concrete:read-trees $c $s $more $found2 $bare2))
             (let $found3 (concrete:with-reading $t $s $found (if (concrete:is-collection $s) (concrete:as-argument $s $tree) $tree))
               (concrete:read-trees $c $s $more $found3 $bare)))))
      ($end
       (concrete:told
         (case (note:pair $found $bare)
           (((note:pair nothing $any) $bare) ((note:pair (note:wrong $why $detail) (Ok $term2)) $bare)
            ((note:pair (note:wrong $why2 $detail2) (note:two $a $b)) $bare) ($other $found))))))))
(= (concrete:with-reading $t $s $found $tree)
   (if (== $tree none) $found (concrete:either $t LNil $s $found (concrete:fit $t LNil $s $tree))))
; The tree without what is no bare collection (BARE), or without what is one; none if nothing is left
(= (concrete:only $bare $tree)
   (case $tree
     (((note:node (LCons (note:operator group $o $r $p $s) LNil) (LCons (note:one $inner) LNil))
       (case (concrete:only $bare $inner)
         ((none none) ($kept (note:node (LCons (note:operator group $o $r $p $s) LNil) (LCons (note:one $kept) LNil))))))
      ((note:scope $binder $body) (case (concrete:only $bare $body) ((none none) ($kept2 (note:scope $binder $kept2)))))
      ((note:node $ops $operands)
       (let $own (concrete:without-literals $ops) (if $bare (if (== $own LNil) $tree none) (if (== $own LNil) none (note:node $own $operands)))))
      ((note:row (LCons (note:to $parts $k) LNil))
       (if (== (concrete:part-ways $parts (note:as (note:only $bare) $k)) LNil) none (concrete:part-as (note:only $bare) $parts $k)))
      ($other (if $bare none $other)))))
(= (concrete:as-term $tree)
   (case $tree
     (((note:node (LCons (note:operator group $o $r $p $s) LNil) (LCons (note:one $inner) LNil))
       (note:node (LCons (note:operator group $o $r $p $s) LNil) (LCons (note:one (concrete:as-term $inner)) LNil)))
      ((note:scope $binder $body) (note:scope $binder (concrete:as-term $body)))
      ((note:node $ops $operands)
       (let $own (concrete:without-literals $ops) (if (== $own LNil) $tree (note:node $own $operands))))
      ((note:row (LCons (note:to $parts $k) LNil)) (concrete:part-as term $parts $k))
      ($other $other))))
(= (concrete:write-term $c $s $term)
   (let (note:notation $parser $map $tables) $c
     (case (concrete:spell-top $tables LNil (gslt:names $term) $s $term)
       (((Ok $tree) (concrete:certain $c $s $term (concrete:text $tables LNil $s $tree)))
        ((note:wrong $why $detail) (gslt:invalid $why $detail))))))
; If the grammar has conflicts, or on a page whose texts are checked, a text is read before
; it is given; the term is written in trees alone if the text reads as anything else.
(= (concrete:certain $c $s $term $text)
   (let* (((note:notation $parser $map $tables) $c)
          ((note:tables $sorts $levels $meet $injections $forms $twins $plain $bare (note:words $words $beginnings $point $checked $kinds)) $tables)
          ((ParserInfoV1 $name $asked $route $users $size $eligible) (langdef:parser-info $parser)))
     (if (if (== $checked False) (if (== $route predictive) (not (concrete:is-open-collection $s $term)) False) False) $text
         (if (concrete:reads-as $c $s $term $text) $text
             (case (concrete:spell-top (concrete:with-levels only-trees $tables) LNil (gslt:names $term) $s $term)
               (((Ok $tree)
                 (let $trees (concrete:text $tables LNil $s $tree)
                   (if (concrete:reads-as $c $s $term $trees) $trees (gslt:invalid "no text reads as this term" $trees))))
                ((note:wrong $why $detail) (gslt:invalid $why $detail))))))))
(= (concrete:is-open-collection $s $term)
   (if (== $s any) (case $term (((coll $kind $elements $rest) True) ($other False))) False))
(= (concrete:reads-as $c $s $term $text)
   (case (concrete:read-text $c $s $text) (((Ok $read) (== (Key (gslt:erase $read)) (Key (gslt:erase $term)))) ($other False))))

; A sort of the notation as the pages write it
(= (concrete:sort-text $s)
   (case $s
     ((any "any sort")
      ((note:name $d) "a name")
      ((note:fun $d2 $c) (gslt:formatted "{} -> {}" ((concrete:sort-text $d2) (concrete:sort-text $c))))
      ((note:many $d3 $c3) (gslt:formatted "{}* -> {}" ((concrete:sort-text $d3) (concrete:sort-text $c3))))
      ((coll $kind $e) (gslt:formatted "{}({})" ((gslt:collection-type-name $kind) (concrete:sort-text $e))))
      ((note:within $form $set) (concrete:sort-text $form))
      ($sort (gslt:formatted "{}" ($sort))))))

; ---- what a notation leaves open ----
; Two operators that meet in a row, .. P b Q .. , two that are written alike, and two ways from one sort to another
; without a word can give a text two readings. Each is found here for itself, and shown in the shortest text, written
; with free names. A longer text can have two readings although nothing is found: constructors without words can say
; any context-free grammar, and no method decides whether such a grammar is ambiguous. The reader refuses such a text.
;   (note:undecided P Q TEXT READING READING)  nothing orders the two operators
;   (note:alike P Q TEXT)                      the two operators are written alike at one sort
;   (note:two-ways TO FROM TEXT)               a term of one sort, or a function x. y, is a term of the other in two ways
;   (note:ordered P Q)                         only the priorities line orders the two operators
(= (concrete:operators-that $side LNil) LNil)
(= (concrete:operators-that $side (LCons ($key (note:form $slots $op $ending)) $keyed))
   (let $rest (concrete:operators-that $side $keyed)
     (if (if (== $side right) (== (Key $ending) (Key open)) (concrete:begins-with-operand (LCons $op LNil))) (LCons $op $rest) $rest)))
(= (concrete:meeting $t LNil $qs $found) $found)
(= (concrete:meeting $t (LCons $p $ps) $qs $found)
   (concrete:meeting $t $ps $qs (concrete:meeting-one $t $p $qs $found)))
(= (concrete:meeting-one $t $p LNil $found) $found)
(= (concrete:meeting-one $t $p (LCons $q $qs) $found)
   (concrete:meeting-one $t $p $qs
     (case (concrete:meet-pair $t $p $q) ((none $found) ($open (LCons $open $found))))))
; Two operators are open if both can take a name between them and no line orders them. The line can also say that they
; do not repeat: then neither takes it, and the text is refused as it should be. Operators that are written like
; them are read together with them: they are open too if P takes the name from Q, a Q2 takes it from a P2, and both
; terms have a sort in common.
(= (concrete:meet-pair $t $p $q)
   (if (concrete:taken-by-list $p $q) none
     (case (concrete:decide-name $t $p $q)
       ((open (case (concrete:order-of $t $p $q) ((none (concrete:open-pair $t $p $q $p $q)) ($ordered $ordered))))
        (before
         (case (if (concrete:leads $t (concrete:left-sort $q) (concrete:result-of $p))
                   (concrete:crossing $t $q (concrete:twins-of $t (concrete:slots-in $p)) (concrete:twins-of $t (concrete:slots-in $q))) none)
           (((note:cross $p2 $q2) (concrete:open-pair $t $p $q $p2 $q2)) ($none (concrete:order-of $t $p $q)))))
        ($other (concrete:order-of $t $p $q))))))
(= (concrete:slots-in (note:operator $label $origin $result $params $slots)) $slots)
(= (concrete:label-in (note:operator $label $origin $result $params $slots)) $label)
(= (concrete:decide-name $t $p $q) (concrete:decide $t $p $q LNil (note:as any unread (note:name "x"))))
(= (concrete:crossing $t $q LNil $qs) none)
(= (concrete:crossing $t $q (LCons $p2 $ps) $qs)
   (if (concrete:common-sort $t (concrete:result-of $q) (concrete:result-of $p2))
       (case (concrete:taken-after $t $p2 $qs) (((some $q2) (note:cross $p2 $q2)) ($none (concrete:crossing $t $q $ps $qs))))
       (concrete:crossing $t $q $ps $qs)))
(= (concrete:taken-after $t $p LNil) none)
(= (concrete:taken-after $t $p (LCons $q $qs))
   (if (if (== (concrete:decide-name $t $p $q) after) (concrete:leads $t (concrete:right-sort $p) (concrete:result-of $q)) False) (some $q)
       (concrete:taken-after $t $p $qs)))
(= (concrete:order-of $t $p $q)
   (if (if (concrete:can-lead $t $p $q) (concrete:can-follow $t $p $q) False)
       (if (== (order:compare (concrete:levels-of $t) (concrete:origin-of $p) (concrete:origin-of $q)) none) none
           (note:ordered (concrete:label-in $p) (concrete:label-in $q)))
       none))
; Q cannot go on right behind a list at the end of P that has its word as separator.
(= (concrete:taken-by-list $p (note:operator $label $origin $result $params $slots))
   (case (concrete:list-ending $p) (((some $w) (concrete:goes-on-with (LCons $w LNil) (concrete:after-first $slots))) ($none False))))
; The smallest text for two operators that meet directly, with two readings: P takes what stands between them, or Q2 does
(= (concrete:open-pair $t $p $q $p2 $q2)
   (let* (((note:example $before $names) (concrete:example-operands $p (concrete:example-names $t)))
          (($left-part $last) (concrete:split-last $before)) ((note:example (LCons $first $right-part) $rest) (concrete:example-operands $q $names))
          ($one (concrete:example-node $t $q (LCons (note:one (concrete:example-node $t $p $before)) $right-part)))
          ($inner (concrete:example-node $t $q2 (LCons (note:one (concrete:only-tree $last)) $right-part)))
          ($two (concrete:example-node $t $p2 (gslt:append $left-part (LCons (concrete:instead-of $last $inner) LNil)))))
     (note:undecided (concrete:label-in $p) (concrete:label-in $q)
       (concrete:text (concrete:with-levels no-brackets $t) LNil any $one) (concrete:text $t LNil any $one) (concrete:text $t LNil any $two))))
(= (concrete:example-node $t $op $operands) (note:node (concrete:led-by $op (concrete:twins-of $t (concrete:slots-in $op))) $operands))
(= (concrete:only-tree $operand) (case $operand (((note:one $tree) $tree) ((note:many (LCons $member $_)) $member))))
(= (concrete:instead-of $operand $tree) (case $operand (((note:one $_) (note:one $tree)) ($many (note:many (LCons $tree LNil))))))
(= (concrete:split-last (LCons $x $xs))
   (if (== $xs LNil) (LNil $x) (let ($before $last) (concrete:split-last $xs) ((LCons $x $before) $last))))
(= (concrete:example-names (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words))
   (concrete:free-names $words $plain (gslt:tuple-list (str:split " " "a b c d e f g h i j k l m n o p q r s t u v w x y z a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1 l1 m1 n1 o1 p1 q1 r1 s1 t1"))))
(= (concrete:free-names $words $plain LNil) LNil)
(= (concrete:free-names $words $plain (LCons $x $xs))
   (let $rest (concrete:free-names $words $plain $xs)
     (if (or (concrete:is-word $words $x) (not (== (gslt:str-map-get $plain $x) LNil))) $rest (LCons $x $rest))))
(= (concrete:example-operands (note:operator $label $origin $result $params $slots) $names) (concrete:example-slots $slots $names))
(= (concrete:example-slots LNil $names) (note:example LNil $names))
(= (concrete:example-slots (LCons $slot $slots) $names)
   (case $slot
     (((note:word $w) (concrete:example-slots $slots $names))
      (absent (concrete:example-slots $slots $names))
      ($other
       (let* (((LCons $x $more) $names) ((note:example $operands $rest) (concrete:example-slots $slots $more))
              ($tree (note:name $x)))
         (note:example (LCons (case $other (((note:operand $s $t) (note:one $tree)) ((note:argument $s1 $t1) (note:one $tree)) ($list (note:many (LCons $tree LNil))))) $operands) $rest))))))
; Operators that are written alike and can stand at one sort
(= (concrete:alike $t LNil $found) $found)
(= (concrete:alike $t (LCons ($key (note:form $slots $op $ending)) $keyed) $found)
   (concrete:alike $t $keyed (concrete:alike-one $t $op (concrete:after $op (concrete:twins-of $t $slots)) $found)))
(= (concrete:after $op LNil) LNil)
(= (concrete:after $op (LCons $twin $twins)) (if (== (Key $op) (Key $twin)) $twins (concrete:after $op $twins)))
(= (concrete:alike-one $t $op LNil $found) $found)
(= (concrete:alike-one $t $op (LCons $twin $twins) $found)
   (let* (((note:operator $lp $op1 $rp $pp $slots) $op) ((note:operator $lq $oq $rq $pq $slots2) $twin))
     (concrete:alike-one $t $op $twins
       (if (if (concrete:common-sort $t $rp $rq) (not (concrete:same-literals (concrete:injections-of $t) $lp $rp $rq)) False)
           (let (note:example $operands $rest) (concrete:example-operands $op (concrete:example-names $t))
             (LCons (note:alike $lp $lq (concrete:text $t LNil any (note:node (LCons $op LNil) $operands))) $found))
           $found))))
; Two collections of one kind, one of them with members of any sort, are the same term if no constructor
; without a word can stand around them or around a member.
(= (concrete:same-literals $injections $label $a $b)
   (case $label
     (((note:literal $kind)
       (if (concrete:same-sort $a $b) (not (or (concrete:takes-injection $injections $a) (concrete:takes-injection $injections $b))) False))
      ($other False))))
(= (concrete:takes-injection LNil $s) False)
(= (concrete:takes-injection (LCons (note:injection $label $from $to $params $target) $injections) $s)
   (if (or (== (Key $from) (Key $s)) (concrete:has-sort $to $s)) True (concrete:takes-injection $injections $s)))
(= (concrete:has-sort $part $s)
   (if (== (Key $part) (Key $s)) True
       (case $s
         (((note:fun $d $c) (or (concrete:has-sort $part $d) (concrete:has-sort $part $c)))
          ((note:many $d2 $c2) (or (concrete:has-sort $part $d2) (concrete:has-sort $part $c2)))
          ((coll $k $e) (concrete:has-sort $part $e))
          ($other False)))))
(= (concrete:common-sort $t $a $b)
   (if (concrete:same-sort $a $b) True
       (let (note:tables $sorts $levels $meet $injections $forms $twins $plain $bare $words) $t (concrete:some-common $t $a $b $sorts))))
(= (concrete:some-common $t $a $b LNil) False)
(= (concrete:some-common $t $a $b (LCons (note:code $s $code) $sorts))
   (if (if (== (concrete:ways-to $t $s $a) LNil) False (not (== (concrete:ways-to $t $s $b) LNil))) True
       (concrete:some-common $t $a $b $sorts)))
; Two ways from one sort to another without a word, with a term that shows its sort
(= (concrete:two-ways $t $keyed LNil $found) $found)
(= (concrete:two-ways $t $keyed (LCons (note:code $s $code) $sorts) $found)
   (concrete:two-ways $t $keyed $sorts
     (if (concrete:is-reached $s (concrete:injections-of $t))
         (concrete:two-ways-to $t $keyed $s $keyed LNil (concrete:two-ways-for-scope $t $s (concrete:scope-sorts $t $s) $found)) $found)))
(= (concrete:two-ways-for-scope $t $s $functions $found)
   (case (concrete:ways-from-each $t $s $functions)
     (((LCons $way1 (LCons $way2 $more))
       (let* (((LCons $function $_) $functions) ((LCons $x (LCons $y $_2)) (concrete:example-names $t)))
         (LCons (note:two-ways $s $function (concrete:text $t LNil any (note:scope (note:one $x) (note:name $y)))) $found)))
      ($one $found))))
(= (concrete:ways-from-each $t $s LNil) LNil)
(= (concrete:ways-from-each $t $s (LCons $function $functions))
   (gslt:append (concrete:ways-to $t $s $function) (concrete:ways-from-each $t $s $functions)))
(= (concrete:is-reached $s LNil) False)
(= (concrete:is-reached $s (LCons (note:injection $label $from $to $params $target) $injections))
   (if (concrete:same-sort $s $to) True (concrete:is-reached $s $injections)))
(= (concrete:two-ways-to $t $all $s LNil $seen $found) $found)
(= (concrete:two-ways-to $t $all $s (LCons ($key (note:form $slots $op $ending)) $keyed) $seen $found)
   (let (note:operator $label $origin $result $params $slots2) $op
     (if (gslt:member $result $seen) (concrete:two-ways-to $t $all $s $keyed $seen $found)
         (concrete:two-ways-to $t $all $s $keyed (LCons $result $seen)
           (case (concrete:ways-to $t $s $result)
             (((LCons $way1 (LCons $way2 $more))
               (let (note:example $operands $rest) (concrete:example-operands $op (concrete:example-names $t))
                 (LCons (note:two-ways $s $result (concrete:text $t LNil any (note:node (LCons $op LNil) $operands))) $found)))
              ($one $found)))))))
; (note:conflicts ROUTE MISSING LIST), ROUTE what the parser says of the grammar
(= (concrete:conflicts $value)
   (case (concrete:grammar $value False)
     (((note:grammar $document $meanings $sorts $own $trees $injections $missing $order $meet)
       (case (concrete:notation $value False)
         (((note:notation $parser $map $tables)
           (let* (((note:meet $going $begins $ends $leading) $meet) ($keyed (concrete:keyed-forms $going $own))
                  ($pairs (concrete:meeting $tables (concrete:operators-that right $keyed) (concrete:operators-that left $keyed) LNil))
                  ((ParserInfoV1 $name $asked $route $users $size $eligible) (langdef:parser-info $parser))
                  ($_ (langdef:close-parser $parser)))
             (note:conflicts $eligible $missing
               (gslt:append (concrete:two-ways $tables $keyed $sorts LNil) (gslt:append (concrete:alike $tables $keyed LNil) $pairs)))))
          ($bad $bad))))
      ($bad2 $bad2))))
