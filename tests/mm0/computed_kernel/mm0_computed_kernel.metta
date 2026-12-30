; MM0 libraries (.mmu), checked by the program compiled from the definition of MM0's logic.
; Nothing else decides a proof step. Run it in its own directory, with the file of the compiled
; program (runtime/checkers/mm0.tcalc) as its first argument.
;
; Covers:
;   1. The small library (small.mmu), as it is and with all 5 RIGHT changes.
;   2. All 35 WRONG changes, asserting each is invalid at the exact same operation.
;   3. Paired adversarial & MM0-verifier tests (each wrong text beside a right twin differing in one place):
;      - pieces and text hiding text (comments, quotes, brackets, braces, CR/CRLF, NUL, >70 KiB lines,
;        two declarations on one line, mid-line declaration starts, comment without newline)
;      - declaration order, duplicate names, and sort modifiers (pure, strict, provable, free)
;      - expression typechecking on unmentioned bound/citation arguments, unused :let subproofs,
;        subproof name shadowing, conversion side checks, anonymous (_) names, and NotRead forms
;      - variable dependencies, dummy variables, and sequent hypotheses
;   4. Empty file, changed logic page (missing and weakened Conversion), budget Limit, and interleaved
;      wrong operations in a live session leaving subsequent valid theorems accepted.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/mm0_session.metta")

!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (str:concat $argument "")) ($text (checker:definition $path)))
   (change-state! &definition $text))
(= (definition) (get-state &definition))
(= (small-path) "small.mmu")

(= (checked $source) (let $definition (definition) (mm0-session:check-by $definition $source)))

; Small library baseline.
!(test (checked (File (small-path)))
       (Checked (Accepted 34) (asked 16) (theorems 16) (axioms 7) (defs 4)))
; A declaration that does not parse: where it begins, and where it goes wrong.
!(test (checked (Lines ("(sort wff)" "" "(sort" "  (wff))")))
       (Checked (Invalid 3 (NoParse 4 3 (expected Name "axiom" "def" "free" ...)))
        (asked 0) (theorems 0) (axioms 0) (defs 0)))
; A byte that is no text in UTF-8, in a line with a comment.
!(test (let* (($byte (str:from-bytes (255))) ($line (str:join "" ("(sort " $byte ") -- a sort"))))
         (checked (Lines ("(sort wff)" $line))))
       (Checked (NotRead 2 (NoText 2 7)) (asked 0) (theorems 0) (axioms 0) (defs 0)))

; Summarize a check verdict on raw text as:
;   (Accepted N), (Invalid NAME kernel), (Invalid NAME reader), (Invalid parse reader),
;   (Limit ...), (Undecided ...), etc.
(= (check-text $text)
   (let* (($lines (str:split "\n" $text))
          ((cons $_checked (cons $verdict $_parts)) (checked (Lines $lines))))
     (case $verdict
       (((Accepted $n) (Accepted $n))
        ((Invalid $_line $name (NotAdmitted $_what)) (Invalid $name kernel))
        ((Invalid $_line $name (NotFormed $_why)) (Invalid $name kernel))
        ((Invalid $_line $name $_why) (Invalid $name reader))
        ((Invalid $_line $_why) (Invalid parse reader))
        ((NotRead $_line $name $_why) (NotRead $name))
        ((NotRead $_line $_why) (NotRead file))
        ((Limit $_line $name $lim) (Limit $name $lim))
        ((Limit $_line $lim) (Limit parse $lim))
        ($_ $verdict)))))

(= (apply-edits $text $edits)
   (case $edits
     ((() (Ok $text))
      ((cons ($old $new) $more)
       (let $parts (str:split $old $text)
         (if (== (size-atom $parts) 2)
             (apply-edits (str:join $new $parts) $more)
             (BadEdit $old (size-atom $parts))))))))

(= (tally $results)
   (let* (($wrong (collapse (let $r (superpose $results) (if (== $r right) (empty) $r))))
          ($n (- (size-atom $results) (size-atom $wrong))))
     ($n $wrong)))

; ---- 1. All 5 RIGHT changes on small.mmu.
(= (right-changes) (
   ("a further definition" (("-- definitions are opened" "(def nothing () (wff ()) () (not (tru)))\n-- definitions are opened")))
   ("a dummy variable of another name" (("(def tru () (wff ()) ((x nat)) (al x (eq x x)))" "(def tru () (wff ()) ((y nat)) (al y (eq y y)))")))
   ("a definition is opened with another variable"
    (("(theorem truth () () (tru) ((x nat))" "(theorem truth () () (tru) ((y nat))")
     ("(:unfold tru () (x) (al x (eq x x))) (ax_gen (x (eq x x)) (ax_refl (x)))"
      "(:unfold tru () (y) (al y (eq y y))) (ax_gen (y (eq y y)) (ax_refl (y)))")))
   ("a definition is opened and closed again"
    (("(id ((an a b)))))" "(:conv (im (an a b) (an a b)) (im (:unfold an (a b) () (:sym (:unfold an (a b) () (not (im a (not b)))))) (an a b)) (id ((an a b))))))")))
   ("another proof of the same"
    (("(a1i ((eq x x) (eq (zero) (zero))) (ax_refl ((zero)))) (ax_refl (x))" "(id ((eq (zero) (zero)))) (ax_refl ((zero)))")
     ("(ax_mp ((eq x x) (eq (zero) (zero)))" "(ax_mp ((eq (zero) (zero)) (eq (zero) (zero)))")))))

(= (run-right $table)
   (let* ((($what $edits) (superpose $table))
          ($base (fs:read-text (small-path))))
     (case (apply-edits $base $edits)
       (((Ok $txt)
         (let $got (check-text $txt)
           (case $got (((Accepted $_n) right) ($_ ($what $got))))))
        ($err ($what $err))))))

!(test (let $t (right-changes) (tally (collapse (run-right $t)))) (5 ()))

; ---- 2. All 35 WRONG changes on small.mmu, checked for refusal at the exact same operation.
(= (wrong-changes) (
   ("the arguments of the first axiom in a1i are exchanged" (Invalid "a1i" kernel)
    (("(ax_1 (b a)) h" "(ax_1 (a b)) h")))
   ("the parts of ax_mp are exchanged" (Invalid "twice" kernel)
    (("(ax_mp (a b) k h)" "(ax_mp (a b) h k)")))
   ("a theorem says something else than its proof" (Invalid "a1i" kernel)
    (("((h b)) (im a b) ()" "((h b)) (im b a) ()")))
   ("a hypothesis says something else" (Invalid "twice" kernel)
    (("((h a) (g (im a (im a b)))) b" "((h a) (g (im a (im b a)))) b")))
   ("a hypothesis is missing" (Invalid "twice" reader)
    (("((h a) (g (im a (im a b)))) b" "((g (im a (im a b)))) b")))
   ("a name of a proof is used outside of its scope" (Invalid "twice" reader)
    (("(:let k (ax_mp (a (im a b)) g h) (ax_mp (a b) k h))" "(ax_mp (a b) (:let k (ax_mp (a (im a b)) g h) k) k)")))
   ("a theorem cites itself" (Invalid "a1i" reader)
    (("(ax_mp (b (im a b)) (ax_1 (b a)) h)" "(a1i (a b) h)")))
   ("a theorem with a variable hypothesis cites itself" (Invalid "al2" reader)
    (("(ax_gen (x (al y p)) (ax_gen (y p) h))" "(al2 (x y p) h)")))
   ("a theorem cites a later one" (Invalid "self" reader)
    (("(ax_refl (x)))\n\n(theorem al_self" "(self (x)))\n\n(theorem al_self")))
   ("a theorem cites one that is not there" (Invalid "truth" reader)
    (("(axiom ax_refl" "(axiom ax_reflexive")))
   ("a theorem is cited with another number of values" (Invalid "a1i" reader)
    (("(ax_1 (b a)) h" "(ax_1 (b)) h")))
   ("a hypothesis is proved for one value only" (Invalid "al_self" reader)
    (("(ax_gen (x (eq x x)) (self (x)))" "(ax_gen (x (eq x x)) (self ((zero))))")))
   ("a variable is mentioned outside of its hypothesis" (Invalid "alimi" kernel)
    (("((h (im p q))) (im (al x p) (al x q))" "((h (im p q))) (im p (al x q))")))
   ("variables are bound in another order" (Invalid "al2" kernel)
    (("((h p)) (al x (al y p))" "((h p)) (al y (al x p))")))
   ("one of two hypotheses with a variable is used for one value only" (Invalid "al_mp" kernel)
    (("(ax_gen (x q) (ax_mp (p q) h1 h2))" "(ax_mp (p (al x q)) (ax_5 (x p)) h2)")))
   ("another variable is generalized" (Invalid "al_self" kernel)
    (("(ax_gen (x (eq x x)) (self (x)))" "(ax_gen (y (eq x x)) (self (x)))")
     ("(al x (eq x x)) ()\n  (ax_gen" "(al x (eq x x)) ((y nat))\n  (ax_gen")))
   ("ax_5 for a formula with the variable that it binds" (Invalid "five" kernel)
    (("(theorem self ((x nat)) () (eq x x) ()"
      "(theorem five ((x nat)) () (im (eq x x) (al x (eq x x))) () (ax_5 (x (eq x x))))\n(theorem self ((x nat)) () (eq x x) ()")))
   ("a term stands in the place of a bound variable" (Invalid "al_self" reader)
    (("(ax_gen (x (eq x x)) (self (x)))" "(ax_gen ((zero) (eq x x)) (self (x)))")))
   ("a regular variable stands in the place of a bound one" (Invalid "some_open" reader)
    (("(im (some a) (not (al x (not (eq x a))))) ()" "(im (some a) (not (al a (not (eq a a))))) ()")))
   ("a statement mentions a dummy variable of its proof" (Invalid "some_open" reader)
    (("(theorem some_open ((x nat) (a nat ())) ()" "(theorem some_open ((a nat ())) ()")
     ("(not (al x (not (eq x a))))) ()" "(not (al x (not (eq x a))))) ((x nat))")))
   ("a definition is opened to something else" (Invalid "an_open" reader)
    (("(im (:unfold an (a b) () (not (im a (not b)))) (not (im a (not b))))\n"
      "(im (:unfold an (b a) () (not (im a (not b)))) (not (im a (not b))))\n")))
   ("a definition is opened with another variable than the proof has" (Invalid "truth" reader)
    (("(theorem truth () () (tru) ((x nat))" "(theorem truth () () (tru) ((x nat) (y nat))")
     ("(:unfold tru () (x) (al x (eq x x)))" "(:unfold tru () (y) (al y (eq y y)))")))
   ("a definition is not opened" (Invalid "truth" kernel)
    (("(:conv (tru) (:unfold tru () (x) (al x (eq x x))) (ax_gen (x (eq x x)) (ax_refl (x))))"
      "(ax_gen (x (eq x x)) (ax_refl (x)))")))
   ("a definition is opened in the other direction" (Invalid "an_close" reader)
    (("(:sym (:unfold an (a b) () (not (im a (not b)))))" "(:unfold an (a b) () (not (im a (not b))))")))
   ("a definition captures a variable" (Invalid "captured" kernel)
    (("(theorem self ((x nat)) () (eq x x) ()"
      "(theorem captured ((x nat)) () (im (some x) (ex x (eq x x))) () (:conv (im (some x) (ex x (eq x x))) (im (:unfold some (x) (x) (ex x (eq x x))) (ex x (eq x x))) (id ((ex x (eq x x))))))\n(theorem self ((x nat)) () (eq x x) ()")))
   ("something is opened that is no definition" (Invalid "truth" reader)
    (("(:unfold tru () (x) (al x (eq x x)))" "(:unfold zero () () (al x (eq x x)))")))
   ("a definition has a free variable" (Invalid "tru" reader)
    (("(def tru () (wff ()) ((x nat)) (al x (eq x x)))" "(def tru () (wff ()) ((x nat) (y nat)) (al x (eq x y)))")))
   ("a definition uses its argument outside of the binder" (Invalid "ex" reader)
    (("(def ex ((x nat) (p wff (x))) (wff ()) () (not (al x (not p))))" "(def ex ((x nat) (p wff (x))) (wff ()) () (not p))")))
   ("a definition mentions itself" (Invalid "tru" reader)
    (("(def tru () (wff ()) ((x nat)) (al x (eq x x)))" "(def tru () (wff ()) () (not (tru)))")))
   ("a definition has another sort than its body" (Invalid "tru" reader)
    (("(def tru () (wff ()) ((x nat)) (al x (eq x x)))" "(def tru () (nat ()) ((x nat)) (al x (eq x x)))")))
   ("a term is declared a second time" (Invalid "tru" reader)
    (("-- definitions are opened" "(def tru () (wff ()) () (eq (zero) (zero)))\n-- definitions are opened")))
   ("a term has another number of arguments" (Invalid "id" reader)
    (("(theorem id ((a wff ())) () (im a a) ()" "(theorem id ((a wff ())) () (im a) ()")))
   ("a term has an argument of another sort" (Invalid "a1i" reader)
    (("((h b)) (im a b) ()" "((h b)) (im a (zero)) ()")))
   ("an axiom has an argument of another sort" (Invalid "ax_1" reader)
    (("(axiom ax_1 ((a wff ()) (b wff ())) () (im a (im b a)))" "(axiom ax_1 ((a wff ()) (b nat ())) () (im a (im b a)))")))
   ("a parenthesis is missing" (Invalid parse reader)
    (("(self (x))))" "(self (x)))")))))

(= (run-wrong $table)
   (let* ((($what $expected $edits) (superpose $table))
          ($base (fs:read-text (small-path))))
     (case (apply-edits $base $edits)
       (((Ok $txt)
         (let $got (check-text $txt)
           (if (== $got $expected) right ($what $got expected $expected))))
        ($err ($what $err))))))

!(test (let $t (wrong-changes) (tally (collapse (run-wrong $t)))) (35 ()))

; ---- 3. Paired adversarial tests: each wrong file beside a right twin differing in one place.
(= (repeat-str $s $n)
   (if (< (str:byte-length $s) $n)
       (repeat-str (str:concat $s $s) $n)
       (str:byte-slice $s 0 $n)))

(= (mini-base)
   "(sort wff strict provable)\n(sort nat)\n(term im ((p wff ()) (q wff ())) (wff ()))\n(term al ((x nat) (p wff (x))) (wff ()))\n(term eq ((a nat ()) (b nat ())) (wff ()))\n(term zero () (nat ()))\n(axiom ax_mp ((a wff ()) (b wff ())) ((im a b) a) b)\n(axiom ax_gen ((x nat) (p wff (x))) (p) (al x p))\n(axiom ax_refl ((a nat ())) () (eq a a))\n")

(= (adversarial-pairs)
   (let* (($base (mini-base))
          ($long (repeat-str "a" 70000))
          ($nul (str:from-codepoints (0)))) (
   ; Pieces and text hiding text
   ("parenthesis inside comment vs outside comment"
    "-- (open comment\n(sort wff)\n"
    "(open comment\n(sort wff)\n"
    (Invalid parse reader))
   ("two declarations on one line vs stray token between them"
    "(sort a) (sort b)\n"
    "(sort a) stray (sort b)\n"
    (Invalid parse reader))
   ("declaration starting mid-line across two lines vs unclosed at EOF"
    "(sort a) (sort\nb)"
    "(sort a) (sort\nb"
    (Invalid parse reader))
   ("comment without line end vs unclosed paren without line end"
    "(sort wff)\n-- comment at eof"
    "(sort wff)\n(sort nat"
    (Invalid parse reader))
   ("bare CR inside comment hides junk vs LF exposes junk"
    "-- comment\r(bad\n(sort wff)\n"
    "-- comment\n(bad\n(sort wff)\n"
    (Invalid parse reader))
   ("CRLF line endings right vs extra closing paren on CRLF"
    "(sort a)\r\n(sort b)\r\n"
    "(sort a)\r\n(sort b))\r\n"
    (Invalid parse reader))
   ("quotes inside comment vs quotes in code"
    "-- \"quoted\"\n(sort wff)\n"
    "(sort \"wff\")\n"
    (Invalid parse reader))
   ("brackets inside comment vs brackets in code"
    "-- [bracket]\n(sort wff)\n"
    "(sort [wff])\n"
    (Invalid parse reader))
   ("braces inside comment vs braces in code"
    "-- {brace}\n(sort wff)\n"
    "(sort {wff})\n"
    (Invalid parse reader))
   ("NUL inside comment vs NUL in code"
    (str:join "" ("-- nul" $nul "\n(sort wff)\n"))
    (str:join "" ("(sort wff)" $nul "\n"))
    (Invalid parse reader))
   ("very long line (>70 KiB) right vs missing closing paren"
    (str:join "" ("-- " $long "\n(sort wff)\n"))
    (str:join "" ("-- " $long "\n(sort wff\n"))
    (Invalid parse reader))
   ("mid-identifier double-dash vs comment hiding closing paren"
    "(sort a--b)\n"
    "(sort a --b)\n"
    (Invalid parse reader))
   ("keyword sort name string vs out-of-order sort modifiers"
    "(sort string strict free)\n"
    "(sort string free strict)\n"
    (Invalid parse reader))
   ; Order and duplicates
   ("ordered definitions vs mutual cyclic definitions"
    "(sort wff)\n(term z () (wff ()))\n(def b () (wff ()) () (z))\n(def a () (wff ()) () (b))\n"
    "(sort wff)\n(term z () (wff ()))\n(def a () (wff ()) () (b))\n(def b () (wff ()) () (a))\n"
    (Invalid "a" reader))
   ("term declared before theorem vs term declared after theorem"
    "(sort wff provable)\n(term z () (wff ()))\n(axiom ax () () (z))\n(theorem ok () () (z) () (ax ()))\n"
    "(sort wff provable)\n(axiom ax () () (z))\n(theorem ok () () (z) () (ax ()))\n(term z () (wff ()))\n"
    (Invalid "ax" reader))
   ("theorem cites earlier theorem vs theorem cites later theorem"
    (str:concat $base "(theorem t1 ((a nat ())) () (eq a a) () (ax_refl (a)))\n(theorem t2 ((a nat ())) () (eq a a) () (t1 (a)))\n")
    (str:concat $base "(theorem t2 ((a nat ())) () (eq a a) () (t1 (a)))\n(theorem t1 ((a nat ())) () (eq a a) () (ax_refl (a)))\n")
    (Invalid "t2" reader))
   ("distinct sorts vs duplicate sort"
    "(sort a)\n(sort b)\n"
    "(sort a)\n(sort a)\n"
    (Invalid "a" reader))
   ("duplicate underscore binders right vs duplicate named binders wrong"
    "(sort a)\n(term f ((_ a ()) (_ a ())) (a ()))\n"
    "(sort a)\n(term f ((x a ()) (x a ())) (a ()))\n"
    (Invalid "f" reader))
   ("distinct dummies vs duplicate dummy"
    (str:concat $base "(theorem t () () (eq (zero) (zero)) ((x nat) (y nat)) (ax_refl ((zero))))\n")
    (str:concat $base "(theorem t () () (eq (zero) (zero)) ((x nat) (x nat)) (ax_refl ((zero))))\n")
    (Invalid "t" reader))
   ("dummy distinct from binder vs dummy colliding with binder"
    (str:concat $base "(theorem t ((x nat)) () (eq x x) ((y nat)) (ax_refl (x)))\n")
    (str:concat $base "(theorem t ((x nat)) () (eq x x) ((x nat)) (ax_refl (x)))\n")
    (Invalid "t" reader))
   ("duplicate hypothesis name: later hypothesis wins (right proves later, wrong proves earlier)"
    (str:concat $base "(theorem t ((p wff ()) (q wff ())) ((_ p) (_ q)) q () _)\n")
    (str:concat $base "(theorem t ((p wff ()) (q wff ())) ((_ p) (_ q)) p () _)\n")
    (Invalid "t" kernel))
   ; Incomplete proofs (?)
   ("complete proof vs sorry (?) proof invalid according to theorem name"
    (str:concat $base "(theorem goal () () (eq (zero) (zero)) () (ax_refl ((zero))))\n")
    (str:concat $base "(theorem goal () () (eq (zero) (zero)) () ?)\n")
    (Invalid "goal" reader))
   ("complete proof vs sorry (?) hidden in unused :let"
    (str:concat $base "(theorem goal () () (eq (zero) (zero)) () (:let k (ax_refl ((zero))) (ax_refl ((zero)))))\n")
    (str:concat $base "(theorem goal () () (eq (zero) (zero)) () (:let k ? (ax_refl ((zero)))))\n")
    (Invalid "goal" reader))
   ; Dependencies, dummies, and sequent hypotheses
   ("variable of the theorem in a hypothesis vs dummy variable of the proof in a hypothesis"
    (str:concat $base "(theorem t ((x nat)) ((h (eq x x))) (eq (zero) (zero)) () (ax_refl ((zero))))\n")
    (str:concat $base "(theorem t () ((h (eq x x))) (eq (zero) (zero)) ((x nat)) (ax_refl ((zero))))\n")
    (Invalid "t" reader))
   ("bound binder in conclusion right vs dummy free in conclusion wrong"
    (str:concat $base "(theorem t ((y nat)) () (eq y y) () (ax_refl (y)))\n")
    (str:concat $base "(theorem t () () (eq y y) ((y nat)) (ax_refl (y)))\n")
    (Invalid "t" reader))
   ("dependency on earlier bound binder vs dependency on later binder"
    "(sort wff)\n(sort nat)\n(term al ((x nat) (p wff (x))) (wff ()))\n"
    "(sort wff)\n(sort nat)\n(term al ((p wff (x)) (x nat)) (wff ()))\n"
    (Invalid "al" reader))
   ("sequent hyp with bound var in both conclusion and hyp right vs constant-only proof wrong"
    (str:concat $base "(theorem both ((x nat) (p wff (x))) ((h p)) (al x p) () (ax_gen (x p) h))\n(theorem use ((x nat)) () (al x (eq x x)) () (both (x (eq x x)) (ax_refl (x))))\n")
    (str:concat $base "(theorem both ((x nat) (p wff (x))) ((h p)) (al x p) () (ax_gen (x p) h))\n(theorem use ((x nat)) () (al x (eq x x)) () (both (x (eq x x)) (ax_refl ((zero)))))\n")
    (Invalid "use" kernel))
   ; Every remaining refusal reason, paired with a right twin
   ("declared sort vs undeclared sort in term"
    "(sort s)\n(term c () (s ()))\n"
    "(sort s)\n(term c () (u ()))\n"
    (Invalid "c" reader))
   ("underscore dummy accepted vs referencing underscore dummy as variable refused"
    (str:concat $base "(def t () (wff ()) ((x nat) (_ nat)) (al x (eq x x)))\n")
    (str:concat $base "(def t () (wff ()) ((x nat) (_ nat)) (al x (eq x _)))\n")
    (Invalid "t" reader))
   ("declared variable vs undeclared variable in axiom"
    "(sort wff strict provable)\n(axiom ax ((a wff ())) () a)\n"
    "(sort wff strict provable)\n(axiom ax ((a wff ())) () b)\n"
    (Invalid "ax" reader))
   ("exact proof count in citation vs extra proof in citation"
    (str:concat $base "(theorem t ((a nat ())) () (eq a a) () (ax_refl (a)))\n")
    (str:concat $base "(theorem t ((a nat ())) () (eq a a) () (ax_refl (a) (ax_refl (a))))\n")
    (Invalid "t" reader))
   ("unfold exact dummy count vs unfold wrong dummy count"
    (str:concat $base "(def tr () (wff ()) ((x nat)) (al x (eq x x)))\n(theorem t () () (tr) ((x nat)) (:conv (tr) (:unfold tr () (x) (al x (eq x x))) (ax_gen (x (eq x x)) (ax_refl (x)))))\n")
    (str:concat $base "(def tr () (wff ()) ((x nat)) (al x (eq x x)))\n(theorem t () () (tr) ((x nat)) (:conv (tr) (:unfold tr () () (al x (eq x x))) (ax_gen (x (eq x x)) (ax_refl (x)))))\n")
    (Invalid "t" reader))
   ("file ending cleanly vs file ending in the middle of a proof"
    (str:concat $base "(theorem t () () (eq (zero) (zero)) () (ax_refl ((zero))))\n")
    (str:concat $base "(theorem t () () (eq (zero) (zero)) () (ax_refl ((zero")
    (Invalid parse reader))
   ; Valid MM0 constructs not read by this encoding -> NotRead (exit 2), never Invalid
   ("closed return type vs dependent return type (FreeInReturn -> NotRead)"
    "(sort wff)\n(sort nat)\n(term f ((x nat)) (wff ()))\n"
    "(sort wff)\n(sort nat)\n(term f ((x nat)) (wff (x)))\n"
    (NotRead "f"))
   ("library without input vs library with (input string) -> NotRead"
    "(sort string strict free)\n"
    "(sort string strict free)\n(input string)\n"
    (NotRead file))
   ("library without output vs library with (output string) -> NotRead"
    "(sort string strict free)\n"
    "(sort string strict free)\n(output string)\n"
    (NotRead file))
   ("two theorems with two names vs two theorems with one name (DeclaredTwice -> NotRead)"
    (str:concat $base "(theorem t1 ((a nat ())) () (eq a a) () (ax_refl (a)))\n(theorem t2 ((a nat ())) () (eq a a) () (ax_refl (a)))\n")
    (str:concat $base "(theorem t1 ((a nat ())) () (eq a a) () (ax_refl (a)))\n(theorem t1 ((a nat ())) () (eq a a) () (ax_refl (a)))\n")
    (NotRead "t1"))
   ("theorem with a name of its own vs theorem with the name of a term (DeclaredTwice -> NotRead)"
    (str:concat $base "(theorem zero_refl () () (eq (zero) (zero)) () (ax_refl ((zero))))\n")
    (str:concat $base "(theorem zero () () (eq (zero) (zero)) () (ax_refl ((zero))))\n")
    (NotRead "zero"))
   ("term with a name of its own vs term with the name of an axiom (DeclaredTwice -> NotRead)"
    (str:concat $base "(term one () (nat ()))\n")
    (str:concat $base "(term ax_refl () (nat ()))\n")
    (NotRead "ax_refl"))
   ("inhabited dummy sort vs uninhabited dummy sort (NoClosedTerm -> NotRead)"
    "(sort wff strict provable)\n(sort s)\n(term c () (s ()))\n(term eq ((a s ()) (b s ())) (wff ()))\n(axiom refl ((a s ())) () (eq a a))\n(axiom mp ((a wff ()) (b wff ())) ((eq (c) (c)) a) b)\n(theorem t () () (eq (c) (c)) ((x s)) (mp ((eq x x) (eq (c) (c))) (refl ((c))) (refl (x))))\n"
    "(sort wff strict provable)\n(sort s)\n(sort u)\n(term c () (s ()))\n(term eq ((a s ()) (b s ())) (wff ()))\n(term p ((a u ())) (wff ()))\n(axiom refl ((a s ())) () (eq a a))\n(axiom axp ((a u ())) () (p a))\n(axiom mp ((a wff ()) (b wff ())) ((eq (c) (c)) a) b)\n(theorem t () () (eq (c) (c)) ((x u)) (mp ((p x) (eq (c) (c))) (refl ((c))) (axp (x))))\n"
    (NotRead "t")))))

(= (run-pair $table)
   (let* ((($what $right-txt $wrong-txt $expected) (superpose $table))
          ($rgot (check-text $right-txt))
          ($wgot (check-text $wrong-txt)))
     (case $rgot
       (((Accepted $_n) (if (== $wgot $expected) right ($what wrong-got $wgot expected $expected)))
        ($_ ($what right-failed $rgot))))))

!(test (let $t (adversarial-pairs) (tally (collapse (run-pair $t)))) (40 ()))

; ---- 3b. MM0 verifier edge-case pairs (sort modifiers, typechecking of unmentioned arguments,
;          unused :let, subproof shadowing, conversion side checks, both-right cases, and accepted forms).
(= (verifier-base)
   "(sort wff strict provable)\n(sort nat)\n(sort set)\n(sort bare pure)\n(sort empty free)\n(term im ((p wff ()) (q wff ())) (wff ()))\n(term al ((x nat) (p wff (x))) (wff ()))\n(term eq ((a nat ()) (b nat ())) (wff ()))\n(term is ((s set ()) (t set ())) (wff ()))\n(term none () (set ()))\n(term zero () (nat ()))\n(term at ((x nat) (a nat ())) (wff ()))\n(term same ((a empty ()) (b empty ())) (wff ()))\n(axiom ax_1 ((a wff ()) (b wff ())) () (im a (im b a)))\n(axiom ax_mp ((a wff ()) (b wff ())) ((im a b) a) b)\n(axiom ax_gen ((x nat) (p wff (x))) (p) (al x p))\n(axiom ax_5 ((x nat) (p wff ())) () (im p (al x p)))\n(axiom ax_refl ((a nat ())) () (eq a a))\n(axiom ax_at ((x nat) (a nat ())) () (at x a))\n(axiom ax_same ((a empty ())) () (same a a))\n(def tru () (wff ()) ((x nat)) (al x (eq x x)))\n(def two ((x nat) (y nat) (p wff (x y))) (wff ()) () (al x (al y p)))\n")

(= (verifier-pairs)
   (let $b (verifier-base) (
   ; Sort modifiers (pure, strict, provable, free)
   ("a statement of a sort that is not provable"
    (str:concat $b "(theorem t ((a nat ())) () (eq a a) () (ax_refl (a)))\n")
    (str:concat $b "(axiom t () () (zero))\n")
    (Invalid "t" reader))
   ("a hypothesis of a sort that is not provable"
    (str:concat $b "(axiom t ((p wff ())) (p) p)\n")
    (str:concat $b "(axiom t ((p wff ())) ((zero)) p)\n")
    (Invalid "t" reader))
   ("a term of a pure sort"
    (str:concat $b "(term t () (set ()))\n")
    (str:concat $b "(term t () (bare ()))\n")
    (Invalid "t" reader))
   ("a definition of a pure sort"
    (str:concat $b "(def t ((a set ())) (set ()) () a)\n")
    (str:concat $b "(def t ((a bare ())) (bare ()) () a)\n")
    (Invalid "t" reader))
   ("a bound variable of a strict sort"
    (str:concat $b "(term t ((x nat) (q wff (x))) (wff ()))\n")
    (str:concat $b "(term t ((x wff) (q wff (x))) (wff ()))\n")
    (Invalid "t" reader))
   ("a dummy variable of a strict sort"
    (str:concat $b "(def t () (wff ()) ((x nat)) (al x (eq x x)))\n")
    (str:concat $b "(def t () (wff ()) ((x nat) (y wff)) (al x (eq x x)))\n")
    (Invalid "t" reader))
   ("a dummy variable of a free sort"
    (str:concat $b "(def t () (wff ()) ((x nat) (y set)) (al x (eq x x)))\n")
    (str:concat $b "(def t () (wff ()) ((x nat) (y empty)) (al x (eq x x)))\n")
    (Invalid "t" reader))
   ; Typechecking of bound places and unmentioned citation arguments
   ("a bound place with something else, which nothing depends on"
    (str:concat $b "(theorem t ((x nat) (a nat ())) () (at x a) () (ax_at (x a)))\n")
    (str:concat $b "(axiom t ((x nat) (a nat ())) () (at (zero) a))\n")
    (Invalid "t" reader))
   ("a bound place with a term that is not declared"
    (str:concat $b "(axiom t ((x nat) (a nat ())) () (at x a))\n")
    (str:concat $b "(axiom t ((x nat) (a nat ())) () (at (nothing) a))\n")
    (Invalid "t" reader))
   ("a bound place with a variable of another sort"
    (str:concat $b "(axiom t ((x nat) (p wff ())) () (im p (al x p)))\n")
    (str:concat $b "(axiom t ((x set) (p wff ())) () (im p (al x p)))\n")
    (Invalid "t" reader))
   ("an argument of a citation that is not declared"
    (str:concat $b "(theorem t ((x nat) (p wff ())) () (im p (al x p)) () (ax_5 (x p)))\n")
    (str:concat $b "(theorem t ((x nat) (p wff ())) () (im p (al x p)) () (ax_5 ((nothing) p)))\n")
    (Invalid "t" reader))
   ("an argument of a citation that nothing mentions"
    (str:concat $b "(theorem u ((x nat) (p wff ())) ((h p)) p () h)\n(theorem t ((y nat) (p wff ())) ((h p)) p () (u (y p) h))\n")
    (str:concat $b "(theorem u ((x nat) (p wff ())) ((h p)) p () h)\n(theorem t ((y nat) (p wff ())) ((h p)) p () (u ((nothing) p) h))\n")
    (Invalid "t" reader))
   ("an argument of a citation of another sort that nothing mentions"
    (str:concat $b "(theorem u ((x nat) (p wff ())) ((h p)) p () h)\n(theorem t ((y nat) (p wff ())) ((h p)) p () (u (y p) h))\n")
    (str:concat $b "(theorem u ((x nat) (p wff ())) ((h p)) p () h)\n(theorem t ((y set) (p wff ())) ((h p)) p () (u (y p) h))\n")
    (Invalid "t" reader))
   ("a variable may not occur in an argument"
    (str:concat $b "(theorem t ((x nat) (a nat ())) () (im (eq a a) (al x (eq a a))) () (ax_5 (x (eq a a))))\n")
    (str:concat $b "(theorem t ((x nat)) () (im (eq x x) (al x (eq x x))) () (ax_5 (x (eq x x))))\n")
    (Invalid "t" kernel))
   ; Unused :let subproofs, subproof name shadowing, and conversion side checks
   ("a proof that nothing uses is wrong"
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k (ax_1 (p p)) h))\n")
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k (ax_mp (p p) h h) h))\n")
    (Invalid "t" kernel))
   ("a proof that nothing uses cites nothing"
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k (ax_1 (p p)) h))\n")
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k (nothing (p p)) h))\n")
    (Invalid "t" reader))
   ("a part of a proof has the name of a hypothesis"
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k h k))\n")
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let h h h))\n")
    (Invalid "t" reader))
   ("a part of a proof shadows an outer :let"
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k h (:let m k m)))\n")
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p () (:let k h (:let k k k)))\n")
    (Invalid "t" reader))
   ("a conversion that opens nothing says something else"
    (str:concat $b "(theorem t ((p wff ())) ((h (im p p))) (im p p) () (:conv (im p p) (im p p) h))\n")
    (str:concat $b "(theorem t ((p wff ()) (q wff ())) ((h (im p p))) (im p p) () (:conv (im p p) (im q q) h))\n")
    (Invalid "t" reader))
   ("a conversion that opens nothing has an unknown variable"
    (str:concat $b "(theorem t ((p wff ())) ((h (im p p))) (im p p) () (:conv (im p p) (im p p) h))\n")
    (str:concat $b "(theorem t ((p wff ())) ((h (im p p))) (im p p) () (:conv (im p p) (im p nothing) h))\n")
    (Invalid "t" reader))
   ("what a definition is opened to is not what follows"
    (str:concat $b "(theorem t ((y nat)) ((h (tru))) (al y (eq y y)) ()\n  (:conv (al y (eq y y)) (:sym (:unfold tru () (y) (al y (eq y y)))) h))\n")
    (str:concat $b "(theorem t ((y nat)) ((h (tru))) (al y (eq y y)) ()\n  (:conv (al y (eq y y)) (:sym (:unfold tru () (y) (al y (eq y (zero))))) h))\n")
    (Invalid "t" reader))
   ("what a definition is opened to binds another variable"
    (str:concat $b "(theorem t ((x nat) (y nat) (p wff (x))) ((h (two x y p))) (al x (al y p)) ()\n  (:conv (al x (al y p)) (:sym (:unfold two (x y p) () (al x (al y p)))) h))\n")
    (str:concat $b "(theorem t ((x nat) (y nat) (p wff (x))) ((h (two x y p))) (al x (al y p)) ()\n  (:conv (al x (al y p)) (:sym (:unfold two (x y p) () (al y (al y p)))) h))\n")
    (Invalid "t" reader))
   ("an opened definition binds a variable of its argument"
    (str:concat $b "(theorem t ((x nat) (y nat) (p wff (x y))) ((h (two x y p))) (al x (al y p)) ()\n  (:conv (al x (al y p)) (:sym (:unfold two (x y p) () (al x (al y p)))) h))\n")
    (str:concat $b "(def less ((x nat) (y nat) (p wff (x))) (wff ()) () (al x (al y p)))\n(theorem t ((x nat) (y nat) (p wff (x y))) ((h (less x y p))) (al x (al y p)) ()\n  (:conv (al x (al y p)) (:sym (:unfold less (x y p) () (al x (al y p)))) h))\n")
    (NotRead "t"))
   ("a statement mentions a dummy variable of its proof"
    (str:concat $b "(theorem t ((y nat) (p wff ())) () (im (al y p) (im p (al y p))) () (ax_1 ((al y p) p)))\n")
    (str:concat $b "(theorem t ((p wff ())) () (im (al y p) (im p (al y p))) ((y nat)) (ax_1 ((al y p) p)))\n")
    (Invalid "t" reader))
   ("a hypothesis mentions a dummy variable of its proof"
    (str:concat $b "(theorem t ((y nat) (p wff ())) ((h (al y (eq y y))) (g p)) p () g)\n")
    (str:concat $b "(theorem t ((p wff ())) ((h (al y (eq y y))) (g p)) p ((y nat)) g)\n")
    (Invalid "t" reader)))))

!(test (let $t (verifier-pairs) (tally (collapse (run-pair $t)))) (25 ()))

; Accepted cases: both-right pairs (disjointness not copied into reader; definition opening without disjointness)
; and valid forms with anonymous names and unused dummies.
(= (verifier-accepted)
   (let $b (verifier-base) (
   ("two bound variables of a citation are one (right)"
    (str:concat $b "(theorem u ((x nat) (y nat) (p wff ())) ((h p)) p () h)\n(theorem t ((x nat) (y nat) (p wff ())) ((h p)) p () (u (x y p) h))\n"))
   ("two bound variables of a citation are one (coinciding, both right here)"
    (str:concat $b "(theorem u ((x nat) (y nat) (p wff ())) ((h p)) p () h)\n(theorem t ((x nat) (y nat) (p wff ())) ((h p)) p () (u (x x p) h))\n"))
   ("opened definition with distinct bound args"
    (str:concat $b "(theorem t ((x nat) (y nat) (p wff (x y))) ((h (two x y p))) (al x (al y p)) ()\n  (:conv (al x (al y p)) (:sym (:unfold two (x y p) () (al x (al y p)))) h))\n"))
   ("opened definition with coinciding bound args (no disjointness in MM0)"
    (str:concat $b "(theorem t ((x nat) (y nat) (p wff (x y))) ((h (two x x p))) (al x (al x p)) ()\n  (:conv (al x (al x p)) (:sym (:unfold two (x x p) () (al x (al x p)))) h))\n"))
   ("opened definition with an argument that is its bound variable outside of the binder"
    (str:concat $b "(def sb ((a nat ()) (x nat) (p wff (x))) (wff ()) ((y nat)) (al y (im (eq y a) (al x (im (eq x y) p)))))\n(theorem t ((x nat) (y nat) (p wff (x))) ((h (sb x x p))) (al y (im (eq y x) (al x (im (eq x y) p)))) ()\n  (:conv (al y (im (eq y x) (al x (im (eq x y) p)))) (:sym (:unfold sb (x x p) (y) (al y (im (eq y x) (al x (im (eq x y) p)))))) h))\n"))
   ("two hypotheses without names"
    (str:concat $b "(theorem t ((p wff ()) (q wff ())) ((_ p) (_ q)) q () _)\n"))
   ("a dummy variable without a name"
    (str:concat $b "(def t () (wff ()) ((x nat) (_ nat)) (al x (eq x x)))\n"))
   ("two variables without names"
    (str:concat $b "(term t ((_ wff ()) (_ wff ())) (wff ()))\n"))
   ("a dummy variable that nothing uses"
    (str:concat $b "(theorem t ((p wff ())) ((h p)) p ((z set)) h)\n")))))

(= (run-accepted $table)
   (let* ((($what $txt) (superpose $table))
          ($got (check-text $txt)))
     (case $got (((Accepted $_n) right) ($_ ($what $got))))))

!(test (let $t (verifier-accepted) (tally (collapse (run-accepted $t)))) (9 ()))

; ---- 4. Empty file is accepted with 0 declarations.
!(test (check-text "") (Accepted 0))

; ---- 5. Changed logic page gives a changed checker.
(= (check-with $def $text)
   (let* (($lines (str:split "\n" $text))
          ((cons $_checked (cons $verdict $_parts)) (mm0-session:check-by $def (Lines $lines))))
     (case $verdict
       (((Accepted $n) (Accepted $n))
        ((Invalid $_line $name (NotAdmitted $_what)) (Invalid $name kernel))
        ((Invalid $_line $name (NotFormed $_why)) (Invalid $name kernel))
        ((Invalid $_line $name $_why) (Invalid $name reader))
        ($_ $verdict)))))

(= (without-conversion (typed $text $table))
   (let* ((($before $suffix) (str:split "\n(transform \"Conversion\" " $text))
          ((cons $_line $more) (str:split "\n" $suffix)))
     (typed (str:join "\n" (cons $before $more)) $table)))
; Remove the link between the requested conclusion and the target
; actually checked by the equality child, preserving all other rules.
(= (weakened-conversion (typed $text $table))
   (let* ((($before $from) (str:split "\n(transform \"Conversion\" " $text))
          ((cons $rule $more) (str:split "\n" $from))
          (($head $test $tail) (str:split "(@apply $q scope)" $rule))
          ($weaker (str:join "" ($before "\n(transform \"Conversion\" " $head
                                "(@apply $r scope)" $test "(@apply $q scope)" $tail))))
     (typed (str:join "\n" (cons $weaker $more)) $table)))

; One inference less (no Conversion): a proof without :conv still passes, one with :conv passes on the real page and is invalid without Conversion.
!(test (let* (($less (without-conversion (definition)))
              ($no-conv "(sort wff strict provable)\n(term im ((p wff ()) (q wff ())) (wff ()))\n(axiom ax1 ((a wff ()) (b wff ())) () (im a (im b a)))\n(theorem ok ((a wff ())) () (im a (im a a)) () (ax1 (a a)))\n")
              ($with-conv "(sort wff strict provable)\n(term im ((p wff ()) (q wff ())) (wff ()))\n(def d ((a wff ())) (wff ()) () (im a a))\n(axiom ax1 ((a wff ()) (b wff ())) () (im a (im b a)))\n(theorem c ((a wff ())) () (im a (d a)) () (:conv (im a (d a)) (im a (:unfold d (a) () (im a a))) (ax1 (a a))))\n"))
         ((check-with (definition) $no-conv) (check-with $less $no-conv) (check-with (definition) $with-conv) (check-with $less $with-conv)))
       ((Accepted 4) (Accepted 4) (Accepted 5) (Invalid "c" kernel)))

; Weakened Conversion (allows concluding any r from theorem p and prove p = q): a theorem with a valid
; conversion step to q but a different conclusion r is invalid by the real page and accepted by the weakened page.
!(test (let* (($weak (weakened-conversion (definition)))
              ($bad "(sort wff strict provable)\n(term im ((p wff ()) (q wff ())) (wff ()))\n(def d ((a wff ())) (wff ()) () (im a a))\n(axiom ax1 ((a wff ()) (b wff ())) () (im a (im b a)))\n(theorem bad ((a wff ())) () (im a a) () (:conv (im a (d a)) (im a (:unfold d (a) () (im a a))) (ax1 (a a))))\n"))
         ((check-with (definition) $bad) (check-with $weak $bad)))
       ((Invalid "bad" kernel) (Accepted 5)))

; ---- 6. A budget that is too small is Limit, never Invalid.
!(test (let* (($_small (change-state! &checker:budget 1))
              ($res (checked (File (small-path))))
              ($_restore (change-state! &checker:budget 1000000000)))
         (case $res
           (((Checked (Limit $_line $_name budget) $_a $_t $_ax $_d) limit-ok)
            ((Checked (Limit $_line budget) $_a $_t $_ax $_d) limit-ok)
            ($other $other))))
       limit-ok)

; ---- 7. Wrong operations interleaved in a live MM0 session are invalid and change nothing:
;         (a) a theorem given twice, (b) a theorem with the proof of another one, each followed
;         by a right theorem that is still accepted.
!(test (let* (($_ok (checked (File (small-path))))
              ($wff (cons "sort wff" ()))
              ($at1 (str:string->symbol "@1"))
              ($im-aa ("im" $at1 $at1))
              ($im-a-im-aa ("im" $at1 $im-aa))
              ($ctx (context 0 (binding $at1 $wff)))
              ($step-id (inference (sequent 0 (arguments $wff $im-aa) 1) (line (t "id") $at1)))
              ($deriv-dup (derivation (contexts $ctx) $step-id))
              ($res-dup (checker:prove (Theorem "id") (t "id") $deriv-dup))
              ($res-after-dup (checker:prove (Theorem "after_dup") (t "after_dup") $deriv-dup))
              ($step-wrong (inference (sequent 0 (arguments $wff $im-a-im-aa) 1) (line (t "id") $at1)))
              ($deriv-wrong (derivation (contexts $ctx) $step-wrong))
              ($res-wrong (checker:prove (Theorem "wrong_concl") (t "wrong_concl") $deriv-wrong))
              ($step-after-wrong (inference (sequent 0 (arguments $wff $im-aa) 1) (line (t "after_dup") $at1)))
              ($deriv-after-wrong (derivation (contexts $ctx) $step-after-wrong))
              ($res-after-wrong (checker:prove (Theorem "after_wrong") (t "after_wrong") $deriv-after-wrong)))
         ($res-dup $res-after-dup $res-wrong $res-after-wrong))
       ((NotTaken "error: 1:1: this label is that of an earlier line") true (NotAdmitted (Theorem "wrong_concl")) true))
