; Reading texts by inferences.
;
; A page of syntax says which texts belong to a category and which tree each of them has. `(gslt:compile-texts SYNTAX)`
; writes a program of the calculus for it. The program derives the tree of a text from its characters, and nothing else
; reads the text. A production becomes an inference:
;
;   Sum . Exp ::= Exp "+" Num ;
;
;   (infer Sum (reads "Exp" $p $p1 $t0) (word-at "+" $p1 $p2) (reads "Num" $p2 $e $t2) ---
;     (reads "Exp" $p $e (Sum $t0 $t2)))
;
; 1. A place in a text is what comes there. Among the characters this is `(end)` or `(letter C P)`, the character C and
;    the place P behind it. Among the words it is `(end)`, `(word W B P)` or `(token K B X P)`. B is the place among the
;    characters where this word begins, P is the place behind it, and X has the characters of the token.
; 2. `(reads C P E T)` says that the words between the places P and E belong to the category C and have the tree T.
; 3. In the inference of a production each symbol is a premise that leads from the place in front of it to the one behind
;    it: `(reads C P E T)` for a category, `(word-at W P E)` for a word that the page writes in quotes, and
;    `(token-at K P B X E)` for a token. The conclusion leads from the first place to the last. An empty production ends
;    where it begins.
; 4. A choice between productions is a choice between inferences. Their order says nothing. If a text has two trees, both
;    are derived.
; 5. A tree is `(LABEL TREE ...)`. That of a token is `(token-text K X)`, and that of a coercion is the tree in it. A
;    repetition is a category like the others, with productions for the empty list, the list of one member and the list
;    with one member more. Its trees are `(list-nil)` and `(list-cons T TREES)`.
; 6. `(words P W E)` says that the characters at P have the words W up to E. The longest word is taken, and the rest is cut
;    in the same way. E is the end of the text, or the place where no word begins.
; 7. A text P has the tree T, `(tree P T)`, if it has the words W up to its end and `(reads ROOT W (end) T)` holds.
; 8. The kinds of words are what is left out, which is comments and white space, the words in quotes, and the tokens. The
;    expressions of all kinds together become one automaton. A state is what each kind still needs after the characters
;    that were read, by the derivatives of its expression. `(cut S P D F)` says for the state S that F is the longest word
;    that ends at P or behind it, or D if there is none. A word of several kinds has the first of them in the order that
;    this sentence names, and the tokens have the order of the page.
; 9. An inference is written once for each word that can come first in its production. If the production can be empty,
;    these are also the words that can follow its category. So the next word chooses among the inferences. Where the last
;    category of a production can be followed by more than the category of the production, `(follows C E)` asks whether
;    the word at the end can follow this one. In the tree of a whole text both hold for every production that was used,
;    so no tree is lost.
; 10. `(open)` is a place of which nothing is known. No word chooses there, and each production has an inference for it.
;
; That such a program derives exactly the trees of the page is a theorem of MeTTapedia (ReadingTexts, `tree_iff`) with two
; conditions. The automaton has to recognize the kinds of words: `gslt:automaton` has the derivatives of their expressions
; as its states. And the inferences for a choice have to be there for every word that can come next: `gslt:first-words` and
; `gslt:next-words` go through all categories that can stand there. Both are computed, and nothing checks them again when a
; page is compiled.
;
; A page can say more about its texts than which words they have: that the columns of a text matter (layout), or that a
; string has expressions in it (interpolation). Such a page is refused with the name of this declaration, and so is one
; that asks for another rule than the longest word. If a text does not belong to the page, the session refuses the
; question for its tree. The questions that are refused on the way tell where the text goes wrong and which words could
; stand there (tcalc:read-text in lib/tcalc_texts.metta).

; A text as the calculus reads it: a backslash stands before a quotation mark and before a backslash, and every other
; character stands for itself.
(= (gslt:quoted $text)
   (let* (($parts (str:split "\\" $text)) ($doubled (str:join "\\\\" $parts))
          ($pieces (str:split "\"" $doubled)) ($escaped (str:join "\\\"" $pieces)))
     (str:join "" ("\"" $escaped "\""))))

; ---- sets of characters ----

; A set is a list of ranges `(LOW HIGH)` of code points. The lowest range comes first, and there is a gap between two.
(= (gslt:all-characters) (LCons (0 1114111) LNil))
(= (gslt:with-range $a $b LNil) (LCons ($a $b) LNil))
(= (gslt:with-range $a $b (LCons ($c $d) $rest))
   (if (< (+ $b 1) $c)
       (LCons ($a $b) (LCons ($c $d) $rest))
       (if (< (+ $d 1) $a)
           (LCons ($c $d) (gslt:with-range $a $b $rest))
           (gslt:with-range (if (< $a $c) $a $c) (if (< $b $d) $d $b) $rest))))
(= (gslt:with-ranges LNil $ranges) $ranges)
(= (gslt:with-ranges (LCons ($a $b) $more) $ranges) (gslt:with-ranges $more (gslt:with-range $a $b $ranges)))
(= (gslt:without-range $a $b LNil) LNil)
(= (gslt:without-range $a $b (LCons ($c $d) $rest))
   (if (< $d $a)
       (LCons ($c $d) (gslt:without-range $a $b $rest))
       (if (< $b $c)
           (LCons ($c $d) $rest)
           (let* (($behind (+ $b 1)) ($before (- $a 1))
                  ($above (if (< $b $d) (LCons ($behind $d) $rest) (gslt:without-range $a $b $rest))))
             (if (< $c $a) (LCons ($c $before) $above) $above)))))
(= (gslt:without-ranges $ranges LNil) $ranges)
(= (gslt:without-ranges $ranges (LCons ($a $b) $more)) (gslt:without-ranges (gslt:without-range $a $b $ranges) $more))
(= (gslt:in-ranges $c LNil) False)
(= (gslt:in-ranges $c (LCons ($a $b) $rest)) (if (< $c $a) False (if (<= $c $b) True (gslt:in-ranges $c $rest))))

; ---- expressions and their derivatives ----

; An expression is one of the page, with `(letters SET)` for its characters, ranges and `rx-any`. The four operations
; that build one keep it small, so that only finitely many derivatives are different: a sequence leans to the right, and
; an alternative has each part once and all its letters in one set, and next to every text nothing else is needed.
(= (gslt:letters $set) (case $set ((LNil rx-empty) ($_ (letters $set)))))
(= (gslt:then $a $b)
   (case $a
     ((rx-empty rx-empty)
      (rx-eps $b)
      ((rx-seq $x $y) (gslt:then $x (gslt:then $y $b)))
      ($_ (case $b ((rx-empty rx-empty) (rx-eps $a) ($_2 (rx-seq $a $b))))))))
(= (gslt:every-text) (let $all (gslt:all-characters) (rx-star (letters $all))))
(= (gslt:either $a $b)
   (let $every (gslt:every-text)
     (if (if (gslt:same $a $every) True (gslt:same $b $every))
         $every
         (case $a
           ((rx-empty $b)
            ((rx-alt $x $y) (gslt:either $x (gslt:either $y $b)))
            ($_ (gslt:with-part $a $b)))))))
(= (gslt:with-part $a $b)
   (case $b
     ((rx-empty $a)
      ((rx-alt $x $y)
       (case (gslt:one-part $a $x)
         (((some $z) (rx-alt $z $y))
          (none (let $rest (gslt:with-part $a $y) (rx-alt $x $rest))))))
      ($_ (case (gslt:one-part $a $b) (((some $z) $z) (none (rx-alt $b $a))))))))
(= (gslt:one-part $a $b)
   (if (gslt:same $a $b)
       (some $a)
       (case ($a $b)
         ((((letters $x) (letters $y)) (let $both (gslt:with-ranges $x $y) (some (letters $both))))
          ($_ none)))))
(= (gslt:repeated $a)
   (case $a ((rx-empty rx-eps) (rx-eps rx-eps) ((rx-star $x) (rx-star $x)) ($_ (rx-star $a)))))
(= (gslt:but-not $a $b)
   (case ($a $b)
     (((rx-empty $_) rx-empty)
      (($_ rx-empty) $a)
      (((letters $x) (letters $y)) (gslt:letters (gslt:without-ranges $x $y)))
      ($_ (if (if (gslt:same $a $b) True (gslt:same $b (gslt:every-text))) rx-empty (rx-minus $a $b))))))

(= (gslt:expression $x)
   (case $x
     ((rx-empty rx-empty)
      (rx-eps rx-eps)
      (rx-any (let $all (gslt:all-characters) (letters $all)))
      ((rx-char (cp $c)) (letters (LCons ($c $c) LNil)))
      ((rx-range (cp $a) (cp $b)) (letters (LCons ($a $b) LNil)))
      ((rx-star $a) (gslt:repeated (gslt:expression $a)))
      ((rx-seq $a $b) (gslt:then (gslt:expression $a) (gslt:expression $b)))
      ((rx-alt $a $b) (gslt:either (gslt:expression $a) (gslt:expression $b)))
      ((rx-minus $a $b) (gslt:but-not (gslt:expression $a) (gslt:expression $b))))))
(= (gslt:spelling LNil) rx-eps)
(= (gslt:spelling (LCons $c $rest)) (gslt:then (letters (LCons ($c $c) LNil)) (gslt:spelling $rest)))

; Whether the empty word belongs to the expression, and what its words still need after the character C.
(= (gslt:ends-here $x)
   (case $x
     ((rx-eps True)
      ((rx-star $_) True)
      ((rx-seq $a $b) (if (gslt:ends-here $a) (gslt:ends-here $b) False))
      ((rx-alt $a $b) (if (gslt:ends-here $a) True (gslt:ends-here $b)))
      ((rx-minus $a $b) (if (gslt:ends-here $a) (not (gslt:ends-here $b)) False))
      ($_2 False))))
(= (gslt:after $c $x)
   (case $x
     (((letters $set) (if (gslt:in-ranges $c $set) rx-eps rx-empty))
      ((rx-seq $a $b)
       (let $first (gslt:then (gslt:after $c $a) $b)
         (if (gslt:ends-here $a) (gslt:either $first (gslt:after $c $b)) $first)))
      ((rx-alt $a $b) (gslt:either (gslt:after $c $a) (gslt:after $c $b)))
      ((rx-star $a) (gslt:then (gslt:after $c $a) (rx-star $a)))
      ((rx-minus $a $b) (gslt:but-not (gslt:after $c $a) (gslt:after $c $b)))
      ($_ rx-empty))))

; ---- the kinds of words ----

; `(kind NAME EXPRESSION)`, where NAME is `(space)` for what is left out, `(word W)` or `(token K)`.
(= (gslt:text-points (bnf-v1:text-nil)) LNil)
(= (gslt:text-points (bnf-v1:text-cons $c $rest)) (LCons $c (gslt:text-points $rest)))
(= (gslt:comment-kinds LNil) LNil)
(= (gslt:comment-kinds (LCons $declaration $rest))
   (let $more (gslt:comment-kinds $rest)
     (case $declaration
       (((ParserLineCommentV1 $opens $_)
         (let* (($line (gslt:letters (gslt:without-range 10 10 (gslt:all-characters))))
                ($words (gslt:then (gslt:spelling (gslt:text-points $opens)) (gslt:repeated $line))))
           (LCons (kind (space) $words) $more)))
        ((ParserBlockCommentV1 $opens $closes $_)
         (let* (($any (gslt:every-text)) ($close (gslt:spelling (gslt:text-points $closes)))
                ($inside (gslt:but-not $any (gslt:then $any (gslt:then $close $any))))
                ($words (gslt:then (gslt:spelling (gslt:text-points $opens)) (gslt:then $inside $close))))
           (LCons (kind (space) $words) $more)))))))
; The first of these declarations that says more about the texts than where a comment begins and ends.
(= (gslt:beyond-comments LNil) none)
(= (gslt:beyond-comments (LCons $declaration $rest))
   (case $declaration
     (((ParserLineCommentV1 $_ $_2) (gslt:beyond-comments $rest))
      ((ParserBlockCommentV1 $_3 $_4 $_5) (gslt:beyond-comments $rest))
      ($other (some $other)))))
; The tokens in the order in which they are preferred: those of the page as they come, and then those that every page has.
(= (gslt:built-in-tokens) (LCons TokenStringV1 (LCons TokenCharV1 (LCons TokenDoubleV1 (LCons TokenIntegerV1 (LCons TokenIdentV1 LNil))))))
(= (gslt:token-kinds $declarations)
   (let $built-in (gslt:built-in-tokens)
     (gslt:append (gslt:tokens-of page $built-in $declarations) (gslt:collect-built-in $built-in $declarations))))
(= (gslt:collect-built-in LNil $declarations) LNil)
(= (gslt:collect-built-in (LCons $value $values) $declarations)
   (gslt:append (gslt:tokens-of $value LNil $declarations) (gslt:collect-built-in $values $declarations)))
(= (gslt:tokens-of $wanted $built-in LNil) LNil)
(= (gslt:tokens-of $wanted $built-in (LCons $declaration $rest))
   (let $more (gslt:tokens-of $wanted $built-in $rest)
     (case $declaration
       (((RegularTokenDeclV1 $name $_ $x $value $_2)
         (if (if (gslt:same $wanted page) (not (gslt:member $value $built-in)) (gslt:same $wanted $value))
             (let $words (gslt:expression $x) (LCons (kind (token $name) $words) $more))
             $more))
        ($_3 $more)))))
(= (gslt:trivia-kinds LNil) LNil)
(= (gslt:trivia-kinds (LCons $declaration $rest))
   (let $more (gslt:trivia-kinds $rest)
     (case $declaration
       (((RegularTriviaDeclV1 $_ $x $_2) (let $words (gslt:expression $x) (LCons (kind (space) $words) $more)))
        ($_3 $more)))))
(= (gslt:fixed-kinds LNil) LNil)
(= (gslt:fixed-kinds (LCons $word $rest))
   (let* (($points (str:codepoint-values $word)) ($x (gslt:spelling (gslt:tuple-list $points))) ($more (gslt:fixed-kinds $rest)))
     (LCons (kind (word $word) $x) $more)))
(= (gslt:kinds-of-words $fixed $declarations $comments)
   (gslt:append (gslt:comment-kinds $comments)
     (gslt:append (gslt:trivia-kinds $declarations)
       (gslt:append (gslt:fixed-kinds $fixed) (gslt:token-kinds $declarations)))))

; ---- classes of characters ----

; Two characters are of one class if they are in the same sets of the expressions. A class is a set, too.
(= (gslt:sets-of $x)
   (case $x
     (((letters $set) (LCons $set LNil))
      ((rx-star $a) (gslt:sets-of $a))
      ((rx-seq $a $b) (gslt:append (gslt:sets-of $a) (gslt:sets-of $b)))
      ((rx-alt $a $b) (gslt:append (gslt:sets-of $a) (gslt:sets-of $b)))
      ((rx-minus $a $b) (gslt:append (gslt:sets-of $a) (gslt:sets-of $b)))
      ($_ LNil))))
(= (gslt:sets-of-kinds LNil) LNil)
(= (gslt:sets-of-kinds (LCons (kind $name $x) $rest)) (gslt:append (gslt:sets-of $x) (gslt:sets-of-kinds $rest)))
(= (gslt:unless-empty $set $rest) (case $set ((LNil $rest) ($_ (LCons $set $rest)))))
(= (gslt:split-classes $set LNil) LNil)
(= (gslt:split-classes $set (LCons $class $rest))
   (let* (($more (gslt:split-classes $set $rest)) ($outside (gslt:without-ranges $class $set)))
     (gslt:unless-empty (gslt:without-ranges $class $outside) (gslt:unless-empty $outside $more))))
(= (gslt:classes-by LNil $classes) $classes)
(= (gslt:classes-by (LCons $set $sets) $classes) (gslt:classes-by $sets (gslt:split-classes $set $classes)))
(= (gslt:classes-of-characters $kinds)
   (gslt:classes-by (gslt:dedup (gslt:sets-of-kinds $kinds)) (LCons (gslt:all-characters) LNil)))

; `(infer "class 97" --- (listed "a" "3"))` for each character but those of the class that has the most of them. A
; character that is not listed is in this one.
(= (gslt:size-of-set LNil) 0)
(= (gslt:size-of-set (LCons ($a $b) $rest)) (+ (- $b $a) (+ 1 (gslt:size-of-set $rest))))
(= (gslt:largest-class LNil $i) (Largest 0 0))
(= (gslt:largest-class (LCons $class $rest) $i)
   (let* (((Largest $size $n) (gslt:largest-class $rest (+ $i 1))) ($own (gslt:size-of-set $class)))
     (if (< $own $size) (Largest $size $n) (Largest $own $i))))
(= (gslt:listed-lines $i LNil) LNil)
(= (gslt:listed-lines $i (LCons ($a $b) $rest))
   (let* (($text (str:from-codepoints ($a))) ($character (gslt:quoted $text)) ($next (+ $a 1))
          ($line (format-args "(infer \"class {}\" --- (listed {} \"{}\"))\n" ($a $character $i)))
          ($more (gslt:listed-lines $i (if (< $b $next) $rest (LCons ($next $b) $rest)))))
     (LCons $line $more)))
(= (gslt:class-lines LNil $largest $i) LNil)
(= (gslt:class-lines (LCons $class $rest) $largest $i)
   (let $more (gslt:class-lines $rest $largest (+ $i 1))
     (if (== $i $largest) $more (gslt:append (gslt:listed-lines $i $class) $more))))
(= (gslt:alphabet-lines $classes)
   (let* (((Largest $_ $n) (gslt:largest-class $classes 0))
          ($line (format-args "(infer \"no class\" (absent (listed $c)) --- (class $c \"{}\"))\n" ($n)))
          ($lines (gslt:class-lines $classes $n 0)))
     (LCons $line $lines)))

; ---- the automaton ----

; A state is what is left of the kinds, without those that can no longer be reached.
(= (gslt:kinds-after $c LNil) LNil)
(= (gslt:kinds-after $c (LCons (kind $name $x) $rest))
   (let* (($left (gslt:after $c $x)) ($more (gslt:kinds-after $c $rest)))
     (case $left ((rx-empty $more) ($_ (LCons (kind $name $left) $more))))))
(= (gslt:first-ending LNil) none)
(= (gslt:first-ending (LCons (kind $name $x) $rest)) (if (gslt:ends-here $x) (some $name) (gslt:first-ending $rest)))

; `(state N KINDS)` for each state, numbered in a space of its own. A step of a state is the number of a class, that
; of the state it leads to, and the kind that ends there. Where no kind is left there is no step.
(= (gslt:number-of $table $kinds)
   (case (collapse (match $table (state $n $kinds) $n))
     ((() (let* (($all (collapse (match $table (state $m $_) $m))) ($n (size-atom $all)) ($_2 (add-atom $table (state $n $kinds)))) (new $n)))
      ($known (let $n (car-atom $known) (known $n))))))
(= (gslt:steps-from $table $kinds $i LNil) (Steps LNil LNil))
(= (gslt:steps-from $table $kinds $i (LCons $class $classes))
   (let* (($next (+ $i 1)) ((Steps $steps $new) (gslt:steps-from $table $kinds $next $classes))
          ((LCons ($c $_) $_2) $class) ($left (gslt:kinds-after $c $kinds)) ($found (gslt:first-ending $left)))
     (case $left
       ((LNil (Steps $steps $new))
        ($_3 (case (gslt:number-of $table $left)
               (((new $n) (Steps (LCons ($i $n $found) $steps) (LCons (state $n $left) $new)))
                ((known $n) (Steps (LCons ($i $n $found) $steps) $new)))))))))
(= (gslt:reached-states $table $classes LNil) LNil)
(= (gslt:reached-states $table $classes (LCons (state $n $kinds) $rest))
   (let* (((Steps $steps $new) (gslt:steps-from $table $kinds 0 $classes))
          ($more (gslt:reached-states $table $classes (gslt:append $new $rest))))
     (LCons (State $n $steps) $more)))
(= (gslt:automaton $kinds $classes)
   (let* (($table (new-space)) ($_ (add-atom $table (state 0 $kinds))))
     (gslt:reached-states $table $classes (LCons (state 0 $kinds) LNil))))

; ---- the grammar ----

; `(production LABEL CATEGORY SYMBOLS)`, where a symbol is `(word W)`, `(token K)` or `(category C)`. An internal
; production of the page belongs to no text.
(= (gslt:token-names LNil) LNil)
(= (gslt:token-names (LCons $declaration $rest))
   (let $more (gslt:token-names $rest)
     (case $declaration (((RegularTokenDeclV1 $name $_ $_2 $_3 $_4) (LCons $name $more)) ($_5 $more)))))
(= (gslt:sort-at $place (LCons (TermSimple $other (TBase $sort)) $rest))
   (if (== $place $other) $sort (gslt:sort-at $place $rest)))
(= (gslt:symbols-of $tokens $parameters LNil) LNil)
(= (gslt:symbols-of $tokens $parameters (LCons $item $rest))
   (let $more (gslt:symbols-of $tokens $parameters $rest)
     (case $item
       (((SyntaxTerminal $word) (LCons (word $word) $more))
        ((SyntaxNonTerminal $place)
         (let $sort (gslt:sort-at $place $parameters)
           (if (gslt:member $sort $tokens) (LCons (token $sort) $more) (LCons (category $sort) $more))))))))
(= (gslt:productions-of $tokens LNil LNil) LNil)
(= (gslt:productions-of $tokens (LCons (GrammarRule $label $category $parameters $items $_) $rules)
                                (LCons (ParserProductionMetadataV1 $_2 $visible $_3) $metadata))
   (let* (($more (gslt:productions-of $tokens $rules $metadata)) ($symbols (gslt:symbols-of $tokens $parameters $items)))
     (if (== $visible ParserInternalV1) $more (LCons (production $label $category $symbols) $more))))
(= (gslt:fixed-words LNil) LNil)
(= (gslt:fixed-words (LCons (production $_ $_2 $symbols) $rest))
   (gslt:append (gslt:words-among $symbols) (gslt:fixed-words $rest)))
(= (gslt:words-among LNil) LNil)
(= (gslt:words-among (LCons $symbol $rest))
   (let $more (gslt:words-among $rest) (case $symbol (((word $word) (LCons $word $more)) ($_ $more)))))

; The categories that have the empty text.
(= (gslt:all-empty $empty LNil) True)
(= (gslt:all-empty $empty (LCons $symbol $rest))
   (case $symbol (((category $c) (if (gslt:member $c $empty) (gslt:all-empty $empty $rest) False)) ($_ False))))
(= (gslt:more-empty LNil $empty) $empty)
(= (gslt:more-empty (LCons (production $_ $category $symbols) $rest) $empty)
   (if (gslt:member $category $empty)
       (gslt:more-empty $rest $empty)
       (gslt:more-empty $rest (if (gslt:all-empty $empty $symbols) (LCons $category $empty) $empty))))
(= (gslt:empty-categories $productions $empty)
   (let $more (gslt:more-empty $productions $empty)
     (if (gslt:same $more $empty) $empty (gslt:empty-categories $productions $more))))

; The words with which one of these right sides can begin. The productions of a category are looked at once.
(= (gslt:right-sides-of $category LNil) LNil)
(= (gslt:right-sides-of $category (LCons (production $_ $other $symbols) $rest))
   (if (== $category $other) (LCons $symbols (gslt:right-sides-of $category $rest)) (gslt:right-sides-of $category $rest)))
(= (gslt:with-word $word $words) (if (gslt:member $word $words) $words (LCons $word $words)))
(= (gslt:first-words $grammar LNil $seen $words) $words)
(= (gslt:first-words $grammar (LCons LNil $sides) $seen $words) (gslt:first-words $grammar $sides $seen $words))
(= (gslt:first-words (Grammar $productions $empty $root) (LCons (LCons $symbol $symbols) $sides) $seen $words)
   (case $symbol
     (((category $c)
       (let $more (if (gslt:member $c $empty) (LCons $symbols $sides) $sides)
         (if (gslt:member $c $seen)
             (gslt:first-words (Grammar $productions $empty $root) $more $seen $words)
             (gslt:first-words (Grammar $productions $empty $root) (gslt:append (gslt:right-sides-of $c $productions) $more)
                               (LCons $c $seen) $words))))
      ($word (gslt:first-words (Grammar $productions $empty $root) $sides $seen (gslt:with-word $word $words))))))

; The words that can come behind a text of the category. Behind one of the root this is also the end.
(= (gslt:symbols-behind $category (production $label $other LNil)) LNil)
(= (gslt:symbols-behind $category (production $label $other (LCons $symbol $symbols)))
   (let $more (gslt:symbols-behind $category (production $label $other $symbols))
     (case $symbol (((category $c) (if (== $c $category) (LCons (behind $symbols $other) $more) $more)) ($_ $more)))))
(= (gslt:all-symbols-behind $category LNil) LNil)
(= (gslt:all-symbols-behind $category (LCons $production $rest))
   (gslt:append (gslt:symbols-behind $category $production) (gslt:all-symbols-behind $category $rest)))
(= (gslt:ended-by $empty LNil) LNil)
(= (gslt:ended-by $empty (LCons (behind $symbols $category) $rest))
   (let $more (gslt:ended-by $empty $rest) (if (gslt:all-empty $empty $symbols) (LCons $category $more) $more)))
(= (gslt:only-symbols LNil) LNil)
(= (gslt:only-symbols (LCons (behind $symbols $category) $rest)) (LCons $symbols (gslt:only-symbols $rest)))
(= (gslt:next-words $grammar LNil $seen $words) $words)
(= (gslt:next-words (Grammar $productions $empty $root) (LCons $category $rest) $seen $words)
   (if (gslt:member $category $seen)
       (gslt:next-words (Grammar $productions $empty $root) $rest $seen $words)
       (let* (($behind (gslt:all-symbols-behind $category $productions))
              ($more (gslt:first-words (Grammar $productions $empty $root) (gslt:only-symbols $behind) LNil $words))
              ($all (if (== $category $root) (gslt:with-word (end) $more) $more)))
         (gslt:next-words (Grammar $productions $empty $root) (gslt:append (gslt:ended-by $empty $behind) $rest)
                          (LCons $category $seen) $all))))

; ---- the inferences ----

; The place of a word that stands there, with a variable for each of its parts.
(= (gslt:place-of $word $behind)
   (case $word
     (((end) "(end)")
      ((open) "(open)")
      ((word $w) (let $name (gslt:quoted $w) (format-args "(word {} $b {})" ($name $behind))))
      ((token $k) (let $name (gslt:quoted $k) (format-args "(token {} $b $x {})" ($name $behind)))))))
; The premises for the symbols of a production from the place FIRST on. The symbols have numbers, and so do the variables
; for them: the tree of the Ith one is `$tI`, and it begins at the place `$pI`.
(= (gslt:place-behind $symbols $next) (case $symbols ((LNil "$e") ($_ (format-args "$p{}" ($next))))))
(= (gslt:premises-of $first LNil $i) "")
(= (gslt:premises-of $first (LCons $symbol $symbols) $i)
   (let* (($next (+ $i 1)) ($to (gslt:place-behind $symbols $next)) ($from (format-args "$p{}" ($next))) ($more (gslt:premises-of $from $symbols $next)))
     (case $symbol
       (((category $c) (let $name (gslt:quoted $c) (format-args "(reads {} {} {} $t{}) {}" ($name $first $to $i $more))))
        ((word $w) (let $name (gslt:quoted $w) (format-args "(word-at {} {} {}) {}" ($name $first $to $more))))
        ((token $k) (let $name (gslt:quoted $k) (format-args "(token-at {} {} $b{} $x{} {}) {}" ($name $first $i $i $to $more))))))))
(= (gslt:trees-of LNil $i) ())
(= (gslt:trees-of (LCons $symbol $symbols) $i)
   (let* (($next (+ $i 1)) ($more (gslt:trees-of $symbols $next)))
     (case $symbol
       (((category $_) (let $tree (format-args "$t{}" ($i)) (cons-atom $tree $more)))
        ((token $k) (let* (($name (gslt:quoted $k)) ($tree (format-args "(token-text {} $x{})" ($name $i)))) (cons-atom $tree $more)))
        ($_2 $more)))))
(= (gslt:tree-of $label $trees)
   (case $label
     (("_" (car-atom $trees))
      ("[]" "(list-nil)")
      ("(:[])" (format-args "(list-cons {} (list-nil))" $trees))
      ("(:)" (format-args "(list-cons {} {})" $trees))
      ($_ (let* (($all (cons-atom $label $trees)) ($text (str:join " " $all))) (format-args "({})" ($text)))))))

; `(infer NAME PREMISES --- (reads CATEGORY PLACE END TREE))`. An empty production ends at its own place.
(= (gslt:inference-text $name $premises $category $place $symbols $tree)
   (let* (($label (gslt:quoted $name)) ($c (gslt:quoted $category)) ($end (case $symbols ((LNil $place) ($_ "$e")))))
     (format-args "(infer {} {}--- (reads {} {} {} {}))\n" ($label $premises $c $place $end $tree))))
; Where a word has not been read yet nothing chooses among the productions of a category. So each of them has an inference
; for the place `(open)`, too.
(= (gslt:inference-from $name $category $symbols $behind $tree $place)
   (let* (($own (gslt:premises-of $place $symbols 0)) ($premises (str:concat $own $behind)))
     (gslt:inference-text $name $premises $category $place $symbols $tree)))
(= (gslt:inferences-from $name $category $symbols $behind $tree LNil $i) LNil)
(= (gslt:inferences-from $name $category $symbols $behind $tree (LCons $word $words) $i)
   (let* (($next (+ $i 1)) ($own (format-args "{}.{}" ($name $i))) ($place (gslt:place-of $word "$r"))
          ($text (gslt:inference-from $own $category $symbols $behind $tree $place))
          ($more (gslt:inferences-from $name $category $symbols $behind $tree $words $next)))
     (LCons $text $more)))
(= (gslt:begins-with-word LNil) False)
(= (gslt:begins-with-word (LCons $symbol $symbols)) (case $symbol (((category $_) False) ($_2 True))))
; A production that begins with a word has this word in the place of its conclusion.
(= (gslt:inferences-of $grammar $name (production $label $category $symbols) $behind)
   (let* (($tree (gslt:tree-of $label (gslt:trees-of $symbols 0))) ($open (str:concat $name ".open"))
          ($last (gslt:inference-from $open $category $symbols $behind $tree "(open)")))
     (if (gslt:begins-with-word $symbols)
         (let* (((LCons $word $others) $symbols) ($to (gslt:place-behind $others 1)) ($place (gslt:first-place $word $to))
                ($more (gslt:premises-of "$p1" $others 1)) ($premises (str:concat $more $behind))
                ($text (gslt:inference-text $name $premises $category $place $symbols $tree)))
           (LCons $text (LCons $last LNil)))
         (let* (($words (gslt:beginnings $grammar $category $symbols))
                ($texts (gslt:inferences-from $name $category $symbols $behind $tree $words 0)))
           (gslt:append $texts (LCons $last LNil))))))
(= (gslt:first-place $word $behind)
   (case $word
     (((word $w) (let $name (gslt:quoted $w) (format-args "(word {} $b0 {})" ($name $behind))))
      ((token $k) (let $name (gslt:quoted $k) (format-args "(token {} $b0 $x0 {})" ($name $behind)))))))

; The end of a production is checked where its last category can be followed by more than its own category. So a text of
; the category does not end in front of a word that cannot come there.
(= (gslt:last-category LNil) none)
(= (gslt:last-category (LCons $symbol LNil)) (case $symbol (((category $c) (some $c)) ($_ none))))
(= (gslt:last-category (LCons $symbol (LCons $next $symbols))) (gslt:last-category (LCons $next $symbols)))
(= (gslt:same-words $xs $ys) (if (gslt:all-member $xs $ys) (gslt:all-member $ys $xs) False))
(= (gslt:what-follows $grammar $category) (gslt:next-words $grammar (LCons $category LNil) LNil LNil))
(= (gslt:checked-end $grammar $category $symbols)
   (case (gslt:last-category $symbols)
     (((some $last) (not (gslt:same-words (gslt:what-follows $grammar $category) (gslt:what-follows $grammar $last))))
      (none False))))
(= (gslt:inferences-for $grammar LNil $i) (Inferences LNil LNil))
(= (gslt:inferences-for $grammar (LCons (production $label $category $symbols) $rest) $i)
   (let* (($next (+ $i 1)) ((Inferences $texts $checked) (gslt:inferences-for $grammar $rest $next))
          ($name (format-args "{} {}" ($label $i))) ($ends (gslt:checked-end $grammar $category $symbols))
          ($behind (if $ends (let $c (gslt:quoted $category) (format-args "(follows {} $e) " ($c))) ""))
          ($own (gslt:inferences-of $grammar $name (production $label $category $symbols) $behind))
          ($all (gslt:append $own $texts)))
     (Inferences $all (if $ends (gslt:with-word $category $checked) $checked))))
(= (gslt:beginnings (Grammar $productions $empty $root) $category $symbols)
   (let* (($first (gslt:first-words (Grammar $productions $empty $root) (LCons $symbols LNil) LNil LNil)))
     (if (gslt:all-empty $empty $symbols)
         (gslt:next-words (Grammar $productions $empty $root) (LCons $category LNil) LNil $first)
         $first)))
(= (gslt:follower-lines $category LNil $i) LNil)
(= (gslt:follower-lines $category (LCons $word $words) $i)
   (let* (($next (+ $i 1)) ($place (gslt:place-of $word "$r")) ($c (gslt:quoted $category))
          ($numbered (format-args "{} {}" ($category $i))) ($name (gslt:quoted $numbered))
          ($text (format-args "(infer {} --- (follows {} {}))\n" ($name $c $place))) ($more (gslt:follower-lines $category $words $next)))
     (LCons $text $more)))
(= (gslt:followers $grammar LNil) LNil)
(= (gslt:followers $grammar (LCons $category $rest))
   (gslt:append (gslt:follower-lines $category (LCons (open) (gslt:what-follows $grammar $category)) 0) (gslt:followers $grammar $rest)))

; ---- the inferences of the automaton ----

(= (gslt:found-text $found)
   (case $found
     ((none "$d")
      ((some (space)) "(found (space) $p)")
      ((some (word $w)) (let $text (gslt:quoted $w) (format-args "(found (word {}) $p)" ($text))))
      ((some (token $k)) (let $text (gslt:quoted $k) (format-args "(found (token {}) $p)" ($text)))))))
(= (gslt:step-line $n $i $step)
   (case $step
     ((none (format-args "(infer \"{}.{}\" --- (step \"{}\" \"{}\" $p $d $d))\n" ($n $i $n $i)))
      ((some ($m $found))
       (let $best (gslt:found-text $found)
         (format-args "(infer \"{}.{}\" (cut \"{}\" $p {} $f) --- (step \"{}\" \"{}\" $p $d $f))\n"
                      ($n $i $m $best $n $i)))))))
(= (gslt:step-lines $n $i $count $steps)
   (if (== $i $count)
       LNil
       (let $next (+ $i 1)
         (case $steps
           (((LCons ($k $m $found) $rest)
             (if (== $k $i)
                 (let* (($line (gslt:step-line $n $i (some ($m $found)))) ($more (gslt:step-lines $n $next $count $rest))) (LCons $line $more))
                 (let* (($line (gslt:step-line $n $i none)) ($more (gslt:step-lines $n $next $count $steps))) (LCons $line $more))))
            ($_ (let* (($line (gslt:step-line $n $i none)) ($more (gslt:step-lines $n $next $count LNil))) (LCons $line $more))))))))
(= (gslt:automaton-lines $count LNil) LNil)
(= (gslt:automaton-lines $count (LCons (State $n $steps) $rest))
   (gslt:append (gslt:step-lines $n 0 $count $steps) (gslt:automaton-lines $count $rest)))

; ---- the program ----

(= (gslt:text-judgments)
   "(mode cut (in $s $p $d) (out $f))
(mode words (in $p) (out $w $e))
(mode taken (in $f $p) (out $w $e))
(mode step (in $s $k $p $d) (out $f))
(mode class (in $c) (out $k))
(mode listed (in $c) (out $k))
(mode between (in $p $q) (out $x))
(mode reads (in $c $p) (out $e $t))
(mode word-at (in $w $p) (out $e))
(mode token-at (in $k $p) (out $b $x $e))
(mode follows (in $c $p) (out))
(mode whole (in $p) (out))
(mode end-at (in $p) (out))
(mode tree (in $p) (out $t))
(infer \"words end\" --- (words (end) (end) (end)))
(infer \"words open\" --- (words (open) (open) (open)))
(infer words (cut \"0\" (letter $c $p) (nothing) $f) (taken $f (letter $c $p) $w $e) --- (words (letter $c $p) $w $e))
(infer \"taken nothing\" --- (taken (nothing) $p (end) $p))
(infer \"taken space\" (words $q $w $e) --- (taken (found (space) $q) $p $w $e))
(infer \"taken word\" (words $q $w $e) --- (taken (found (word $k) $q) $p (word $k $p $w) $e))
(infer \"taken token\" (between $p $q $x) (words $q $w $e) --- (taken (found (token $k) $q) $p (token $k $p $x $w) $e))
(infer \"nothing between\" --- (between $q $q (end)))
(infer between (check (apart (letter $c $p) $q)) (between $p $q $x) --- (between (letter $c $p) $q (letter $c $x)))
(infer cut (class $c $k) (step $s $k $p $d $f) --- (cut $s (letter $c $p) $d $f))
(infer \"cut end\" --- (cut $s (end) $d $d))
(infer \"cut open\" --- (cut $s (open) $d $d))
(infer class (listed $c $k) --- (class $c $k))
(infer word-at --- (word-at $w (word $w $b $r) $r))
(infer token-at --- (token-at $k (token $k $b $x $r) $b $x $r))
(infer end-at --- (end-at (end)))
(infer \"whole end\" --- (whole (end)))
(infer \"whole open\" --- (whole (open)))
")
; What a page can say about its texts and an inference here does not have is refused by its name.
(= (gslt:compile-texts $syntax)
   (case (langdef:inspect-syntax-gslt $syntax)
     (((SyntaxGSLTInspectionV1 (GSLTLanguageDefWireV1 $name $types $rules $_ $_2)
         (GSLTParserProfileLayerV2 $_3 $root $_4 $_5 (ParserTokenLayerV1 $policy $words $comments $metadata $_6)) $_7 $_8)
       (case ($policy (gslt:beyond-comments $comments))
         ((((SyntaxLexicalPolicyV1 bnfc-documented) none) (gslt:compile-page $root $rules $words $comments $metadata))
          (($_9 (some $declaration)) (gslt:refused "the words of these texts are not enough for their trees" $declaration))
          ($_10 (gslt:refused "these texts are cut into words by another rule than the longest word" $policy)))))
      ($other (gslt:refused "expected a page of syntax with its kinds of words" $other)))))
(= (gslt:compile-page $root $rules $words $comments $metadata)
   (let* (($productions (gslt:productions-of (gslt:token-names $words) $rules $metadata))
          ($empty (gslt:empty-categories $productions LNil)) ($grammar (Grammar $productions $empty $root))
          ($kinds (gslt:kinds-of-words (gslt:dedup (gslt:fixed-words $productions)) $words $comments))
          ($classes (gslt:classes-of-characters $kinds))
          ((Inferences $inferences $checked) (gslt:inferences-for $grammar $productions 0))
          ($followers (gslt:followers $grammar $checked))
          ($automaton (gslt:automaton-lines (gslt:length $classes) (gslt:automaton $kinds $classes)))
          ($start (let $c (gslt:quoted $root)
                    (format-args "(infer tree (words $p $w $z) (whole $z) (reads {} $w $e $t) (end-at $e) --- (tree $p $t))\n" ($c))))
          ($judgments (gslt:text-judgments)) ($alphabet (gslt:alphabet-lines $classes))
          ($lines (gslt:append $inferences (gslt:append $followers (gslt:append $alphabet $automaton))))
          ($body (str:join "" (gslt:list-to-tuple $lines))))
     (str:join "" ($judgments $start $body))))
