; Dedukti files, checked by the program that is computed from the definition of Dedukti's logic.
; Nothing else says that an entry is right. Run it in its own directory, with the file of the program as
; its argument.
;
; A row of a table is (WHAT BEFORE RIGHT WRONG ...): after the entries BEFORE, which are right, comes one
; more entry. RIGHT is accepted, and WRONG, which differs from it in one place, is refused. Dedukti 2.7
; says the same of all rows. The modules that some rows need are in this directory.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/dk_session.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument ()) (system:args)) ($path (str:concat $argument "")) ($text (fs:read-text $path)))
   (change-state! &definition $text))
(= (definition) (get-state &definition))

; What is said of a text: (Accepted N), or (Refused I kernel) and (Refused I reader) for its entry I,
; counted from zero.
(= (said $text) (let $definition (definition) (said-by $definition $text)))
(= (said-by $definition $text)
   (let (Checked $verdict $_asked) (dk-session:check-by $definition (Text "File" $text))
     (case $verdict
       (((Refused $_m $i (NotAdmitted $_what $_end)) (Refused $i kernel))
        ((Refused $_m $i $_why) (Refused $i reader))
        ($_ $verdict)))))
(= (after $before $entry) (str:join " " ($before $entry)))
; How many rows of a table came out as they say, and those that did not.
(= (tally $results)
   (let* (($wrong (collapse (let $r (superpose $results) (if (== $r right) (empty) $r))))
          ($n (- (size-atom $results) (size-atom $wrong))))
     ($n $wrong)))
(= (each $table)
   (let* (((cons $what (cons $before (cons $right (cons $wrong $_more)))) (superpose $table))
          ((Accepted $n) (said $before)) ($k (+ $n 1))
          ($good (after $before $right)) ($bad (after $before $wrong)) ($a (said $good)) ($b (said $bad)))
     (if (and (== $a (Accepted $k)) (== $b (Refused $n kernel))) right ($what $a $b))))

; ---- Declarations.
(= (some-types) "A : Type. B : Type. a : A. b : B. P : A -> Type. p : P a.")
(= (declarations) (let $some (some-types) (
   ("the type of a constant is a type" $some "c : A." "c : a.")
   ("a family at a value of its domain" $some "c : P a." "c : P b.")
   ("a definition has its type" $some "def c : A := a." "def c : A := b.")
   ("a proof has its type" $some "thm c : P a := p." "thm c : P a := a.")
   ("a value without a type" $some "def c := a." "def c := a a.")
   ("a sort is no value" $some "def c := A." "def c := Type.")
   ("a function and its body" $some "def c : A -> A := x => x." "def c : A -> B := x => x.")
   ("a parameter shadows an earlier one" $some
    "def c (x : A) (x : B) : B := x." "def c (x : A) (x : B) : A := x.")
   ("a type that depends on a parameter" $some
    "def c (x : A) (y : P x) : P x := y." "def c (x : A) (y : P x) : P a := y.")
   ("a product of types" $some "c : x : A -> P x." "c : x : B -> P x.")
   ("no product over all types" $some "c : A -> Type." "c : (X : Type -> X -> X)."))))
!(test (let $table (declarations) (tally (collapse (each $table)))) (11 ()))

; ---- When two terms are the same. The last part of a row has inferences of the definition: without
; them RIGHT is refused too.
(= (numbers) (str:join " " (
   "N : Type. z : N. s : N -> N. def plus : N -> N -> N. [n] plus z n --> n [m, n] plus (s m) n --> s (plus m n)."
   "V : N -> Type. v : V (s z). def one : N := s z. thm two : N := s one. def not : N -> N.")))
(= (conversions) (let $numbers (numbers) (
   ("a function at an argument" $numbers
    "#ASSERT (x : N => s x) z == s z." "#ASSERT (x : N => s x) z == z." ("AppliedBeta"))
   ("a definition and its value" $numbers "#ASSERT one == s z." "#ASSERT one == z." ("HeadFires"))
   ("a rewrite rule" $numbers
    "#ASSERT plus z one == one." "#ASSERT plus z one == z." ("HeadFires" "AppliedFires"))
   ("a rule at a computed argument" $numbers
    "#ASSERT plus one z == one." "#ASSERT plus one z == z." ("HeadFires"))
   ("the parts of an application" $numbers
    "#ASSERT s (plus z z) == s z." "#ASSERT s (plus z z) == s one." ("MeetsApplication"))
   ("a definition without rules" $numbers
    "#ASSERT not one == not (s z)." "#ASSERT not one == not z." ("MeetsApplication"))
   ("two functions" $numbers
    "#ASSERT (x : N => plus z x) == (x : N => x)." "#ASSERT (x : N => plus z x) == (x : N => z)." ("MeetsLam"))
   ("two products" $numbers
    "#ASSERT (V one -> N) == (V (s z) -> N)." "#ASSERT (V one -> N) == (V z -> N)." ("MeetsPi"))
   ("a type that computes" $numbers
    "def w : V (plus one z) := v." "def w : V (plus one one) := v." ("ChecksOther")))))
!(test (let $table (conversions) (tally (collapse (each $table)))) (9 ()))
; A theorem is not its proof, and a function is not said to be the one that applies it.
!(test (let* (($numbers (numbers)) ($text (after $numbers "#ASSERT two == s one."))) (said $text))
       (Refused 10 kernel))
!(test (let* (($numbers (numbers)) ($text (after $numbers "#ASSERTNOT two == s one."))) (said $text))
       (Accepted 11))
!(test (let* (($numbers (numbers)) ($text (after $numbers "#ASSERTNOT (x : N => s x) == s."))) (said $text))
       (Accepted 11))
; It is the definition that decides. If the inferences are taken out of it, then the entry is refused.
(= (without-inferences $definition $names)
   (case $names
     ((() $definition)
      ((cons $name $more)
       (let* (($head (str:join "" ("\n(infer " $name " ")))
              ((cons $before (cons $from ())) (str:split $head $definition))
              ((cons $_inference $after) (str:split "\n" $from)) ($others (str:join "\n" (cons $before $after))))
         (without-inferences $others $more))))))
(= (each-without $table)
   (let* ((($what $before $right $_wrong $names) (superpose $table)) ($whole (definition))
          ($definition (without-inferences $whole $names)) ($text (after $before $right))
          ($verdict (said-by $definition $text)))
     (case $verdict (((Refused $_i kernel) right) ($_ ($what $verdict))))))
!(test (let $table (conversions) (tally (collapse (each-without $table)))) (9 ()))

; ---- Rewrite rules. RIGHT keeps types.
(= (vectors) (str:join " " (
   "N : Type. z : N. s : N -> N. A : Type. a : A. B : Type. b : B. V : N -> Type. nil : V z."
   "cons : n : N -> A -> V n -> V (s n). def f : A -> A -> A. def tail : n : N -> V (s n) -> V n."
   "def F : N -> Type. G : N -> Type. def by : n : N -> G n -> G n. def of : n : N -> F n -> G n."
   "def at : (A -> A) -> A -> A. def on : (A -> A -> A) -> A. def many : n : N -> V n -> N."
   "private p : A -> A. private W : N -> Type. more : n : N -> W n -> W (s n). def rest : n : N -> W (s n) -> W n.")))
(= (rules) (let $vectors (vectors) (
   ("the right side has the type of the left one" $vectors "[x, y] f x y --> y." "[x, y] f x y --> b.")
   ("a type from the pattern" $vectors
    "[n, m, x, v] tail n (cons m x v) --> v." "[n, m, x, v] tail n (cons m x v) --> cons m x v.")
   ("a type of a variable that is written" $vectors "[x : A, y] f x y --> x." "[x : B, y] f x y --> x.")
   ("a family that is injective" $vectors "[n, y] by n y --> y." "[n, y] of n y --> y.")
   ("a family that is private can have rules" $vectors
    "[n, m, x, v] tail n (cons m x v) --> v." "[n, m, v] rest n (more m v) --> v.")
   ("a private constant has rules" $vectors "[x] p x --> x." "[x] p x --> b.")
   ("a constructor has no rules" $vectors "[x] f x a --> x." "[x] s x --> z.")
   ("a type that no vector has" $vectors "[n] many n nil --> n." "[n] tail n nil --> nil."))))
!(test (let $table (rules) (tally (collapse (each $table)))) (8 ()))
; What a rule does. A row is (WHAT RULE RIGHT WRONG), and the entries before these are those of above and
; RULE.
(= (uses) (
   ("a variable that stands twice" "[x] f x x --> x. c : A." "#ASSERT f c c == c." "#ASSERT f c a == c.")
   ("places without a name" "[] f _ _ --> ?_2. c : A." "#ASSERT f a c == c." "#ASSERT f a c == a.")
   ("a place that says what stands there" "[x] f x {a} --> x. c : A."
    "#ASSERT f c a == c." "#ASSERT f c c == c.")
   ("a place with a function" "[x] f x {at (y : A => f y x) x} --> x. c : A."
    "#ASSERT f c (at (y : A => f y c) c) == c." "#ASSERT f c (at (y : A => f y a) c) == c.")
   ("the body of a function" "[g, x] at (y => g y) x --> g x. t : A -> A."
    "#ASSERT at (y : A => t y) a == t a." "#ASSERT at (y : A => t y) a == a.")
   ("a function that does not use its variable" "[x] at (y => x) _ --> x."
    "#ASSERT at (y : A => a) a == a." "#ASSERT at (y : A => y) a == a.")
   ("the second of two variables" "[g] on (x => y => g y) --> g a. t : A -> A."
    "#ASSERT on (x : A => y : A => t y) == t a." "#ASSERT on (x : A => y : A => t x) == t a.")
   ("a variable that computing removes" "[g] on (x => y => g y) --> g a. t : A -> A."
    "#ASSERT on (x : A => y : A => (z : A => t y) x) == t a."
    "#ASSERT on (x : A => y : A => (z : A => t z) x) == t a.")
   ("a bound variable" "[] on (x => y => x) --> a."
    "#ASSERT on (x : A => y : A => x) == a." "#ASSERT on (x : A => y : A => y) == a.")))
(= (each-use $vectors $table)
   (let* ((($what $rule $right $wrong) (superpose $table)) ($before (after $vectors $rule))
          ($row ($what $before $right $wrong)))
     (each ($row))))
!(test (let* (($vectors (vectors)) ($table (uses))) (tally (collapse (each-use $vectors $table)))) (9 ()))
; Rules that are not read. The first variable has the name of the place before it. The function that the
; second rule gives back has its arguments in another order, so the type of the first one could mention
; the second one.
(= (unread) ("[?_1] f _ ?_1 --> ?_1." "[g] on (x => y => g y x) --> on g."))
(= (each-unread $before $rules)
   (let* (($rule (superpose $rules)) ((Accepted $n) (said $before)) ($text (after $before $rule))
          ($verdict (said $text)))
     (case $verdict (((NotRead $_m $i $_what) (if (== $i $n) right ($rule $verdict))) ($_ ($rule $verdict))))))
!(test (let* (($vectors (vectors)) ($rules (unread))) (tally (collapse (each-unread $vectors $rules)))) (2 ()))

; ---- What the reader refuses.
(= (names) (let $some (some-types) (
   ("a name that is not declared" $some "c : A." "c : C.")
   ("a name that is declared" $some "c : A." "a : A.")
   ("a full stop" $some "c : A." "c : A")
   ("a variable of a rule" $some "def f : A -> A. [x] f x --> x." "def f : A -> A. [x] f x --> y.")
   ("a module that is not there" $some "c : File.A." "c : Other.A.")
   ("the options of a command" $some "#EVAL[SNF, 3] p." "#EVAL[SNF, WHNF] p.")
   ("a pragma" $some "#PRAGMA any text -- 1.5 too. c : A." "#PRAGMA any text -- 1.5 too.c : A")
   ("a pragma is an entry" $some "#PRAGMA one. c : A." "c : #PRAGMA one. A.")
   ("a place that mentions a variable bound around it" $some
    "x : A. def f : A -> (A -> A) -> A. [y] f y (x => {y}) --> y."
    "x : A. def f : A -> (A -> A) -> A. [y] f y (x => {x}) --> y.")
   ("a private name of another module" $some "#ASSERT first.a : first.A." "#ASSERT first.hidden : first.A.")
   ("a module that waits for itself" $some "#REQUIRE first." "#REQUIRE round."))))
(= (each-name $table)
   (let* ((($what $before $right $wrong) (superpose $table)) ($good (after $before $right))
          ($bad (after $before $wrong)) ($a (said $good)) ($b (said $bad)))
     (case ($a $b) ((((Accepted $_n) (Refused $_i reader)) right) ($_ ($what $a $b))))))
!(test (let $table (names) (tally (collapse (each-name $table)))) (11 ()))
; ---- What stands in a comment or in a pragma is not read, and everything else is.
(= (hidden) (let $some (some-types) (
   ("a comment in a comment" $some "(; c : a. (; ;) ;) c : A." "(; c : A. (; ;) ;) c : a.")
   ("a pragma ends before a tab" $some "#PRAGMA one.\tc : A. #PRAGMA two." "#PRAGMA one.\tc : a. #PRAGMA two.")
   ("a pragma ends before the end of a line" $some
    "#PRAGMA one.\r\nc : A.\r\n#PRAGMA two.\r\n" "#PRAGMA one.\r\nc : a.\r\n#PRAGMA two.\r\n")
   ("no comment begins in a pragma" $some
    "#PRAGMA (; one. def c : A (; -> A ;) := a. #PRAGMA ;) two."
    "#PRAGMA (; one. def c : A (; -> A ;) := x => x. #PRAGMA ;) two.")
   ("a module is read when it is mentioned" $some "c : first.A." "c : first.a."))))
!(test (let $table (hidden) (tally (collapse (each $table)))) (5 ()))
; A command that only shows something says nothing of a term, but the term has to have a type.
!(test (let* (($some (some-types)) ($text (after $some "#CHECK a : B. #EVAL a."))) (said $text)) (Accepted 8))
!(test (let* (($some (some-types)) ($text (after $some "#EVAL a a."))) (said $text)) (Refused 6 kernel))

; ---- A question that meets the budget is no verdict on the file. Both sides are the number 2^10, by
; other additions, and every one of its successors is computed.
(= (powers) (let $numbers (numbers) (str:join " " ($numbers
   "def power : N -> N. [] power z --> one [n] power (s n) --> plus (power n) (power n)."
   "def eight : N := s (s (s (s (s (s (s one)))))). def nine : N := s eight."
   "#ASSERT power (s nine) == plus (power nine) (plus (power eight) (power eight))."))))
(= (with-budget $budget $text)
   (let* (($_this (change-state! &dk-session:budget $budget)) ($verdict (said $text))
          ($_usual (change-state! &dk-session:budget 1000000000)))
     $verdict))
!(test (let $powers (powers) (with-budget 2000 $powers)) (Limit "File" 14 budget))
!(test (let $powers (powers) (said $powers)) (Accepted 15))
