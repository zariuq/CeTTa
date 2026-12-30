; Dedukti files, checked by the program that is computed from the definition of Dedukti's logic.
; Nothing else says that an entry is right. Run it in its own directory, with the file of the program as
; its first argument.
;
; A row of a table is (WHAT BEFORE RIGHT WRONG ...): after the entries BEFORE, which are right, comes one
; more entry. RIGHT is accepted, and WRONG, which differs from it in one place, is refused, as by Dedukti
; (commit b828866). The modules that some rows need are in this directory.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/dk_session.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (str:concat $argument "")) ($text (fs:read-text $path)))
   (change-state! &definition $text))
(= (definition) (get-state &definition))

; What is said of a text: (Accepted N), or (Refused I kernel), (Refused I reader) and (Undecided I) for its
; entry I, counted from zero. The reader never asks something that is no term of the logic.
(= (said $text) (let $definition (definition) (said-by $definition $text)))
(= (said-by $definition $text)
   (let (Checked $verdict $_asked) (dk-session:check-by $definition (Text "File" $text))
     (case $verdict
       (((Refused $_m $i (NotAdmitted $_what)) (Refused $i kernel))
        ((Refused $_m $i (NotFormed $why)) (NotFormed $i $why))
        ((Refused $_m $i $_why) (Refused $i reader))
        ((Undecided $_m $i $_why) (Undecided $i))
        ($_ $verdict)))))
(= (after $before $entry) (str:join " " ($before $entry)))
; How many rows of a table came out as they say, and those that did not.
(= (tally $results)
   (let* (($wrong (collapse (let $r (superpose $results) (if (== $r right) (empty) $r))))
          ($n (- (size-atom $results) (size-atom $wrong))))
     ($n $wrong)))
(= (both $table)
   (let* (((cons $what (cons $before (cons $right (cons $wrong $_more)))) (superpose $table))
          ((Accepted $n) (said $before)) ($k (+ $n 1))
          ($good (after $before $right)) ($bad (after $before $wrong)) ($a (said $good)) ($b (said $bad)))
     ($what $n (== $a (Accepted $k)) $a $b)))
(= (each $table)
   (let ($what $n $accepted $a $b) (both $table)
     (if (and $accepted (== $b (Refused $n kernel))) right ($what $a $b))))

; ---- Declarations.
(= (some-types) "A : Type. B : Type. a : A. b : B. P : A -> Type. p : P a.")
(= (declarations) (let $some (some-types) (
   ("the type of a constant is a type" $some "c : A." "c : a.")
   ("a definition has its type" $some "def c : A := a." "def c : A := b.")
   ("a value without a type" $some "def c := a." "def c := a a.")
   ("a sort is no value" $some "def c := A." "def c := Type."))))
!(test (let $table (declarations) (tally (collapse (each $table)))) (4 ()))
(= (families) (let $some (some-types) (
   ("a family at a value of its domain" $some "c : P a." "c : P b.")
   ("a proof has its type" $some "thm c : P a := p." "thm c : P a := a.")
   ("a function and its body" $some "def c : A -> A := x => x." "def c : A -> B := x => x.")
   ("a parameter shadows an earlier one" $some
    "def c (x : A) (x : B) : B := x." "def c (x : A) (x : B) : A := x.")
   ("a type that depends on a parameter" $some
    "def c (x : A) (y : P x) : P x := y." "def c (x : A) (y : P x) : P a := y.")
   ("a product of types" $some "c : x : A -> P x." "c : x : B -> P x.")
   ("no product over all types" $some "c : A -> Type." "c : (X : Type -> X -> X)."))))
!(test (let $table (families) (tally (collapse (each $table)))) (7 ()))

; ---- When two terms are the same. The last part of a row has inferences of the definition: without them RIGHT is
; not accepted either.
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
!(test (let $numbers (numbers) (tally (collapse (each (
          ("a theorem and its proof" $numbers "#ASSERT two == two." "#ASSERT two == s one.")
          ("a function that applies another" $numbers "#ASSERT s == s." "#ASSERT (x : N => s x) == s."))))))
       (2 ()))

; ---- That two terms are not the same, or that a term has not a type, is right if the question about it
; is refused. The constant c has two rules, and it is equal to what each of them gives.
(= (two-rules) "A : Type. B : Type. a : A. b : A. d : A. def c : A. [] c --> a. [] c --> b. P : A -> Type. p : P b.")
(= (negations) (
   ("terms that differ" "#ASSERTNOT a == d." (Accepted 11))
   ("terms that are the same" "#ASSERTNOT a == a." (Refused 10 kernel))
   ("a type that the term does not have" "#ASSERTNOT a : B." (Accepted 11))
   ("a type that the term has" "#ASSERTNOT a : A." (Refused 10 kernel))
   ("a term and what its first rule gives" "#ASSERTNOT c == a." (Refused 10 kernel))
   ("a type that the term has by a rule" "#ASSERTNOT p : P c." (Refused 10 kernel))
   ("a term and what no rule gives" "#ASSERTNOT c == d." (Accepted 11))
   ("a term and what its second rule gives" "#ASSERTNOT c == b." (Refused 10 kernel))
   ("a type at another value" "#ASSERTNOT p : P d." (Accepted 11))))
(= (each-negation $before $table)
   (let* ((($what $entry $verdict) (superpose $table)) ($text (after $before $entry)) ($said (said $text)))
     (if (== $said $verdict) right ($what $said))))
!(test (let* (($before (two-rules)) ($table (negations))) (tally (collapse (each-negation $before $table)))) (9 ()))
; That c is b is found in a second search, which looks at every result. If this one ends too early, then
; nothing is known, and a module says of its file what it says itself.
(= (with-second-budget $units $text)
   (let* (($_few (change-state! &checker:second-budget $units)) ($said (said $text))
          ($_usual (change-state! &checker:second-budget 100000)))
     $said))
!(test (let* (($before (two-rules)) ($text (after $before "#ASSERT c == b."))
              ($each (collapse (let $units (superpose (0 10 1000)) (with-second-budget $units $text)))))
         $each)
       ((Undecided 10) (Undecided 10) (Accepted 11)))
!(test (let* (($some (some-types)) ($text (after $some "#REQUIRE undecided."))) (said $text)) (Undecided 8))
; It is the definition that decides. If the inferences are taken out of it, then the entry is not accepted.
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
     (case $verdict (((Refused $_i kernel) right) ((Undecided $_i) right) ($_ ($what $verdict))))))
!(test (let $table (conversions) (tally (collapse (each-without $table)))) (9 ()))

; ---- Rewrite rules. RIGHT keeps types, and WRONG does not.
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
(= (each-unread $before $rules)
   (let* (($rule (superpose $rules)) ((Accepted $n) (said $before)) ($text (after $before $rule))
          ($verdict (said $text)))
     (case $verdict (((NotRead $_m $i $_what) (if (== $i $n) right ($rule $verdict))) ($_ ($rule $verdict))))))
; A named variable cannot use the name of the anonymous place before it.
!(test (let $vectors (vectors) (tally (collapse (each-unread $vectors ("[?_1] f _ ?_1 --> ?_1."))))) (1 ()))
; In functional mode the result can use the whole function. The domain
; of y must be independent of x before the arguments can be reversed.
!(test (let* (($vectors (vectors)) ((Accepted $n) (said $vectors)) ($next (+ $n 1))
              ($text (after $vectors "[g] on (x => y => g y x) --> on g.")))
         (== (said $text) (Accepted $next)))
       true)
!(test (let* (($before (str:join " " (
                 "A : Type. a : A. b : A. k : A -> A -> A."
                 "def turn : (A -> A -> A) -> A -> A -> A."
                 "[g] turn (x => y => g y x) --> g.")))
              ($row ("permuted function" $before
                     "#ASSERT turn (x:A => y:A => k x y) a b == k b a."
                     "#ASSERT turn (x:A => y:A => k x y) a b == k a b.")))
         (each ($row)))
       right)

; ---- Symbols that are associative and commutative: o, and p with the unit u.
(= (symbols) (str:join " " (
   "T : Type. a : T. b : T. d : T. u : T. s : T -> T. P : T -> Type. defac o [T]. defacu p [T, u]."
   "def f : T -> T. def g : T -> T -> T. def k : (T -> T) -> T.")))
(= (sums) (let $symbols (symbols) (
   ("a type for the parts" $symbols "defac c [T]." "defac c [a].")
   ("a unit that has this type" $symbols "defacu c [T, a]." "defacu c [T, s].")
   ("the type of a sum" $symbols "def c : T := o a b." "def c : T := o a s.")
   ("the parts in another order" $symbols "#ASSERT o a (o b d) == o b (o a d)." "#ASSERT o a (o b d) == o b (o b d).")
   ("a part that is a sum" $symbols
    "#ASSERT o (o a b) (o d a) == o (o a (o a d)) b." "#ASSERT o (o a b) (o d a) == o (o a (o b d)) b.")
   ("each part as often" $symbols "#ASSERT o a (o b a) == o (o a a) b." "#ASSERT o a (o b a) == o a b.")
   ("the unit is no part" $symbols "#ASSERT p a (p u b) == p b a." "#ASSERT o a (o u b) == o b a.")
   ("the unit alone" $symbols "#ASSERT p u u == u." "#ASSERT p u a == u.")
   ("a sum of the other symbol" $symbols
    "#ASSERT p (o a b) d == p d (o b a)." "#ASSERT p (o a b) d == o d (p b a).")
   ("a sum of bound variables" $symbols
    "#ASSERT (x : T => y : T => o x y) == (x : T => y : T => o y x)."
    "#ASSERT (x : T => y : T => o x y) == (x : T => y : T => o y y).")
   ("a symbol with one argument" $symbols "#ASSERT o (o a b) == o (o b a)." "#ASSERT o (o a b) == o a.")
   ("a proof about a sum" $symbols
    "def c (q : P (o a (o b d))) : P (o (o d b) a) := q." "def c (q : P (o a (o b d))) : P (o (o d b) b) := q."))))
!(test (let $table (sums) (tally (collapse (each $table)))) (12 ()))
; What a rule does with a sum. For its own symbol it also changes a part of a longer one.
(= (sum-rules) (
   ("a part that stands anywhere" "[x, y] f (o (s x) y) --> o x y."
    "#ASSERT f (o (o a (s b)) d) == o a (o b d)." "#ASSERT f (o (o a (s b)) d) == o a (o a d).")
   ("two parts that are the same" "[x] f (o x x) --> x."
    "#ASSERT f (o (o a b) (o b a)) == o a b." "#ASSERT f (o (o a b) (o b b)) == o a b.")
   ("three parts that are the same" "[x] f (o x (o x x)) --> x."
    "#ASSERT f (o (o a b) (o b (o (o a a) b))) == o a b." "#ASSERT f (o (o a b) (o b (o (o a d) b))) == o a b.")
   ("two parts that are the same, and what is left" "[x, y] f (o x (o x y)) --> g x y."
    "#ASSERT f (o a (o b a)) == g a b." "#ASSERT f (o a (o b a)) == g b a.")
   ("two pairs of parts" "[x, y] f (o x (o x (o y y))) --> o x y."
    "#ASSERT f (o a (o b (o a b))) == o a b." "#ASSERT f (o a (o b (o a d))) == o a b.")
   ("parts that two arguments have" "[x, y] g (o x y) (o x (o x y)) --> x."
    "#ASSERT g (o a (o d b)) (o a (o b (o d (o a b)))) == o a b."
    "#ASSERT g (o a (o d b)) (o a (o b (o d (o a b)))) == o a d.")
   ("parts of sums of two symbols" "[x, y, z] g (o x y) (p x z) --> f z."
    "#ASSERT g (o a (o b d)) (p (s a) (o b a)) == f (s a)." "#ASSERT g (o a (o b d)) (p (s a) (o a a)) == f (s a).")
   ("a part that another argument has" "[x, y] g (o x y) x --> y."
    "#ASSERT g (o a (o b d)) (o d a) == b." "#ASSERT g (o a (o b d)) (o d d) == b.")
   ("a sum with one part" "[x] f (p x a) --> x." "#ASSERT f a == u." "#ASSERT f b == u.")
   ("a sum in a sum" "[x, y] f (p (o x a) y) --> g x y."
    "#ASSERT f (p b (o a d)) == g d b." "#ASSERT f (p b (o a d)) == g b d.")
   ("a sum below a binder" "[h] k (x => o x (h x)) --> h a."
    "#ASSERT k (x : T => o (s x) (o x b)) == o (s a) b." "#ASSERT k (x : T => o (s x) (o b b)) == o (s a) b.")
   ("a longer sum" "[] o a b --> d." "#ASSERT o b (o d a) == o d d." "#ASSERT o b (o d a) == d.")
   ("all parts of a longer sum" "[x] o x x --> x. [x, y] o (s x) (s y) --> s (o x y)."
    "#ASSERT o (s a) (o b (s b)) == o b (s (o a b))." "#ASSERT o (s a) (o b (s b)) == s (o a b).")
   ("a rule with one argument" "[x] o (s x) --> y => s (o x y)."
    "#ASSERT o a (s b) == s (o b a)." "#ASSERT o a (s b) == o b a.")
   ("a rule with one argument that is a sum" "[x] o (o (s x) b) --> y => o x y."
    "#ASSERT o b (o d (s a)) == o a d." "#ASSERT o b (o d (s a)) == o b d.")
   ("a sum of functions with an argument" "defac c [T -> T]. [x] g (c s f x) x --> x."
    "#ASSERT g (c f s a) a == a." "#ASSERT g (c f s a) b == a.")
   ("a type of a sum" "def h : x : T -> P x. i : x : T -> y : T -> P (o x y)."
    "[x, y] h (o x y) --> i y x." "[x, y] h (o x y) --> i x x.")))
!(test (let* (($symbols (symbols)) ($table (sum-rules))) (tally (collapse (each-use $symbols $table)))) (17 ()))
!(test (let* (($symbols (symbols)) ($table (
          ("sums that differ" "#ASSERTNOT o a b == o b b." (Accepted 13))
          ("sums that are the same" "#ASSERTNOT o a b == o b a." (Refused 12 kernel)))))
         (tally (collapse (each-negation $symbols $table))))
       (2 ()))
; Each inference about sums is needed. A row has the inference, a rule, and what is not accepted without it.
(= (needed) (let* (($half "[x, y] g (o x y) (o x (o x y)) --> x.")
                   ($part "[x, y] g (p x y) (p x (p x y)) --> x.")) (
   ("FiresLeft" "" "p a u == a") ("FiresRight" "" "p u a == a") ("MeetsSum" "" "o a b == o b a")
   ("FlatSum" "" "o a (o b d) == o b (o a d)") ("FlatPart" "" "o a b == o b a")
   ("OntoSum" "" "o (o a b) d == o a (o b d)") ("OntoPart" "" "o a b == o b a")
   ("AmongFirst" "" "o a (o b d) == o b (o a d)") ("AmongNext" "" "o a (o b d) == o b (o a d)")
   ("AmongLast" "" "o a b == o b a") ("AmongOnly" "[x] f (p x a) --> x." "f a == u")
   ("TakenPart" "" "o a b == o b a") ("TakenUnit" "[x, y] g (p x y) x --> y." "g a u == a")
   ("MinusPart" "" "o a b == o b a")
   ("MinusMore" "[x, y] g (o x y) x --> y." "g (o a (o b d)) (o d a) == b")
   ("EqualPart" "" "o a b == o b a") ("EqualMore" "" "o a b == o b a")
   ("DividedFirst" $half "g (o a b) (o a (o b a)) == a") ("DividedOthers" $half "g (o a b) (o b (o a b)) == b")
   ("DividedWith" $half "g (o a (o b d)) (o a (o b (o d (o a b)))) == o a b")
   ("DividedWithout" $half "g (o a (o b d)) (o a (o b (o d b))) == b")
   ("SomeDivided" $half "g (o a b) (o a (o b a)) == a")
   ("SomeAll" $part "g (p a b) (p a (p b (p b a))) == p a b") ("SomeNone" $part "g (p a b) (p b a) == u")
   ("FitsUnit" "[x] f (p a (p x x)) --> x." "f a == u") ("FitsPart" "[x] f (o x x) --> x." "f (o a a) == a")
   ("FitsMore" "[x] f (o x x) --> x." "f (o a (o b (o a b))) == o a b"))))
(= (each-needed $before $table)
   (let* ((($name $rule $equation) (superpose $table)) ($entries (str:join "" ($rule " #ASSERT " $equation ".")))
          ((Accepted $_n) (said (after $before $entries))) ($row ($name $before $entries "" ($name))))
     (each-without ($row))))
!(test (let* (($symbols (symbols)) ($table (needed))) (tally (collapse (each-needed $symbols $table)))) (27 ()))
; A variable that is bound outside of a sum stays itself, whatever is bound around the parts. So for each x
; the rule makes o x d of k (y => o x y). A proof about o x d is admitted, and one about o x x is not.
(= (from-outside $value)
   (str:join " " ((symbols) "[x, h] k (y => o x (h y)) --> o x (h d). S : T -> T -> Type. r : x : T -> S x x."
     "def c : x : T -> S (k (y : T => o x y)) (o x d) := x => r (o x" $value ").")))
!(test ((said (from-outside "d")) (said (from-outside "x"))) ((Accepted 16) (Refused 15 kernel)))
; Equations that are not found in the order in which Dedukti computes. They follow from the rules.
(= (other-ways) (
   ("a rule with two results" "[x, y] f (o x y) --> x." "#ASSERT f (o a b) == b." "#ASSERT f (o a b) == d.")
   ("a place that does not say what the first part is" "[x, y] g x (o {s x} y) --> y."
    "#ASSERT g a (o b (s a)) == b." "#ASSERT g a (o b (s b)) == b.")
   ("a rule with which the unit is a sum" "[x] p x x --> x."
    "#ASSERT p a (p b (p u a)) == p b a." "#ASSERT p a (p b u) == p b b.")
   ("a place that needs two parts" "[x, y] g (o x y) {s x} --> y."
    "#ASSERT g (o a (o b d)) (s (o b a)) == d." "#ASSERT g (o a (o b d)) (s (o a a)) == d.")
   ("a rule for a sum of functions with an argument" "defac c [T -> T]. [x] c s f x --> x."
    "#ASSERT c f s a == a." "#ASSERT c f s a == b.")
   ("a place in a longer sum" "[x] o (f x) {s x} --> x."
    "#ASSERT o (s a) (o b (f a)) == o a b." "#ASSERT o (s a) (o b (f b)) == o a b.")
   ("a part that a place says in a longer sum" "[x] o (g {s x} b) x --> x."
    "#ASSERT o (g (s a) b) (o a d) == o a d." "#ASSERT o (g (s a) b) (o a d) == o b d.")
   ("a part and the unit" "[x, y] f (p (s x) y) --> p x y." "#ASSERT f (s a) == a." "#ASSERT f (s a) == u.")))
!(test (let* (($symbols (symbols)) ($table (other-ways))) (tally (collapse (each-use $symbols $table)))) (8 ()))
; Each file says for itself which symbols these are. In the second one o is a function that gives its first argument.
!(test (let* (($symbols (symbols)) ($first "T : Type. a : T. b : T. def o : T -> T -> T. [] o --> x => y => x."))
         ((said $symbols) (said (after $first "#ASSERTNOT o a b == o b a."))))
       ((Accepted 12) (Accepted 6)))
; Symbols of another module.
(= (elsewhere) (
   ("a symbol of another module" ""
    "#ASSERT sums.o sums.a b == sums.o b sums.a." "#ASSERT sums.o sums.a b == sums.o b b.")
   ("a rule for a symbol of another module" "[x] sums.o x x --> x."
    "#ASSERT sums.o b (sums.o sums.a b) == sums.o b sums.a." "#ASSERT sums.o b (sums.o sums.a b) == sums.a.")
   ("a private symbol of another module" ""
    "#ASSERT sums.twice (sums.o sums.a b) == sums.o (sums.twice b) (sums.twice sums.a)."
    "#ASSERT sums.twice (sums.o sums.a b) == sums.o (sums.twice b) (sums.twice b).")))
!(test (let* (($before "b : sums.T.") ($table (elsewhere))) (tally (collapse (each-use $before $table)))) (3 ()))

; ---- What the reader refuses.
(= (names) (let* (($some (some-types)) ($symbols (symbols))) (
   ("a name that is not declared" $some "c : A." "c : C.")
   ("a name that is declared" $some "c : A." "a : A.")
   ("a full stop" $some "c : A." "c : A")
   ("a variable of a rule" $some "def f : A -> A. [x] f x --> x." "def f : A -> A. [x] f x --> y.")
   ("a constant that its module does not have" $some "c : first.A." "c : first.C.")
   ("no module is in a module" $some "{|C|} : Type. c : File.{|C|}. d : A." "{|C|} : Type. c : File.{|C|}.d : A.")
   ("the options of a command" $some "#EVAL[SNF, 3] p." "#EVAL[SNF, WHNF] p.")
   ("a pragma" $some "#PRAGMA any text -- 1.5 too. c : A." "#PRAGMA any text -- 1.5 too.c : A")
   ("a pragma is an entry" $some "#PRAGMA one. c : A." "c : #PRAGMA one. A.")
   ("a pragma has an end" $some "c : A. #PRAGMA one." "c : A. #PRAGMA one")
   ("a quotation mark behind a backslash" $some "#PRINT \"\\\"(;\"." "#PRINT \"\\\\\"(;\".")
   ("a quoted name ends on its line" $some
    "def f : A -> A. {r|} [x] f x --> x." "def f : A -> A. {|r} [x] f x --> x.")
   ("a place that mentions a variable bound around it" $some
    "x : A. def f : A -> (A -> A) -> A. [y] f y (x => {y}) --> y."
    "x : A. def f : A -> (A -> A) -> A. [y] f y (x => {x}) --> y.")
   ("a private name of another module" $some "#ASSERT first.a : first.A." "#ASSERT first.hidden : first.A.")
   ("a module that waits for itself" $some "#REQUIRE first." "#REQUIRE round.")
   ("a private symbol of another module" $some
    "#ASSERT sums.o sums.a : sums.T -> sums.T." "#ASSERT sums.h sums.a : sums.T -> sums.T.")
   ("a sum before its symbol" $symbols "defac c [T]. def e := c a b." "def e := c a b. defac c [T].")
   ("a symbol that is declared" $symbols "defac c [T]." "defac o [T].")
   ("a unit that is not declared" $symbols "defacu c [T, d]." "defacu c [T, c].")
   ("a rule without arguments" $symbols "[x] o (s x) --> y => o x y. #EVAL o." "[] o --> x => y => y. #EVAL o.")
   ("a variable has as many arguments at each place" $symbols
    "[h] k (x => o (h x) (s (h x))) --> h a." "[h] k (x => o (h x) (k h)) --> h a."))))
(= (each-name $table)
   (let* ((($what $before $right $wrong) (superpose $table)) ($good (after $before $right))
          ($bad (after $before $wrong)) ($a (said $good)) ($b (said $bad)))
     (case ($a $b) ((((Accepted $_n) (Refused $_i reader)) right) ($_ ($what $a $b))))))
!(test (let $table (names) (tally (collapse (each-name $table)))) (21 ()))
; A module that is not found says nothing about the file.
!(test (let* (($some (some-types)) ($entries ("c : other.A."))) (tally (collapse (each-unread $some $entries)))) (1 ()))
; ---- What stands in a comment or in a pragma is not read, and everything else is.
(= (hidden) (let* (($some (some-types))
                   ($multiline (after $some "#PRINT \"text.\n(; # ignored.\"."))
                   ($escaped (after $some "#PRINT \"a\\q\\\"|b\"."))) (
   ("a comment in a comment" $some "(; c : a. (; ;) ;) c : A." "(; c : A. (; ;) ;) c : a.")
   ("a pragma ends before a tab" $some "#PRAGMA one.\tc : A. #PRAGMA two." "#PRAGMA one.\tc : a. #PRAGMA two.")
   ("a pragma ends before the end of a line" $some
    "#PRAGMA one.\r\nc : A.\r\n#PRAGMA two.\r\n" "#PRAGMA one.\r\nc : a.\r\n#PRAGMA two.\r\n")
   ("no comment begins in a pragma" $some
    "#PRAGMA (; one. def c : A (; -> A ;) := a. #PRAGMA ;) two."
    "#PRAGMA (; one. def c : A (; -> A ;) := x => x. #PRAGMA ;) two.")
   ("no comment begins in a quoted name" $some "def {|(;|} : A := a (; ;)." "def {|(;|} : A := b (; ;).")
   ("a print message crosses a line" $multiline "c : A." "c : a.")
   ("a backslash protects any following character in a print message" $escaped "c : A." "c : a.")
   ("no string begins in a comment" $some "(; \" ;) c : A. (; \" ;)" "(; \" ;) c : a. (; \" ;)")
   ("a pragma of two lines" $some "#PRAGMA one\ntwo. c : A." "#PRAGMA one\ntwo. c : a.")
   ("a module is read when it is mentioned" $some "c : first.A." "c : first.a."))))
!(test (let $table (hidden) (tally (collapse (each $table)))) (10 ()))
; ---- Where a text is none of Dedukti's, and why.
(= (no-texts) (
   ("A : Type.\nx : ." (NoParse 2 5 (expected Name "(" "Type")))
   ("(; é ;) x : é.a. x : A." (NoParse 1 13 (expected Name "(" "Type")))
   ("A : Type. b : A. def f : A -> A.\n[x,] f x --> b." (NoParse 2 4 (expected Name)))
   ("A : Type.\nx : A. (; é\n(; b ;) c." (NoParse 2 8 "unterminated comment"))
   ("A : Type.\n(; é ;) {| a\n|} : A." (NoParse 2 9 "unterminated quoted name"))
   ("A : Type.\n(; é ;) #REQUIRE \"a" (NoParse 2 18 "unterminated string"))
   ("(; a ;) #PRAGMA one. #PRAGMA two" (NoParse 1 22 "unterminated pragma"))
   ("A : Type.\nx #PRAGMA one. : A." (NoParse 2 3 "a pragma inside an entry"))))
(= (each-why $table)
   (let* ((($text $why) (superpose $table)) ($definition (definition))
          ((Checked $verdict $_asked) (dk-session:check-by $definition (Text "File" $text))))
     (if (== $verdict (Refused "File" 0 $why)) right ($text $verdict))))
!(test (let $table (no-texts) (tally (collapse (each-why $table)))) (8 ()))
; Here ? stands for a byte that is no text in UTF-8. Behind it a column of its line is a byte.
(= (texts-with-a-byte) (
   ("A : Type.\n(; ? ;) #REQUIRE \"a" (Refused "File" 0 (NoParse 2 18 "unterminated string")))
   ("A : Type. #PRINT \"?" (Refused "File" 0 (NoParse 1 18 "unterminated string")))
   ("A : Type.\n#PRINT \"é?\"." (NotRead "File" 0 (NoText 2 10)))
   ("A : Type.\n#PRINT \"é\\\"?\"." (NotRead "File" 0 (NoText 2 12)))
   ("A : Type.\n#PRINT \"é\\\"\"." (Accepted 2))
   ("#PRAGMA ?.\nA : Type." (Accepted 1))))
(= (each-byte $table)
   (let* ((($text $said) (superpose $table)) ($byte (str:from-bytes (255))) ($parts (str:split "?" $text))
          ($whole (str:join $byte $parts)) ($definition (definition))
          ((Checked $verdict $_asked) (dk-session:check-by $definition (Text "File" $whole))))
     (if (== $verdict $said) right ($text $verdict))))
!(test (let $table (texts-with-a-byte) (tally (collapse (each-byte $table)))) (6 ()))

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
   (let* (($_this (change-state! &checker:budget $budget)) ($verdict (said $text))
          ($_usual (change-state! &checker:budget 1000000000)))
     $verdict))
!(test (let $powers (powers) (with-budget 2000 $powers)) (Limit "File" 14 budget))
!(test (let $powers (powers) (said $powers)) (Accepted 15))
