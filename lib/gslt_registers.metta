; A program over whole numbers and terms, written as equations, as a program of the
; processor.
;
;   (registers:native sum 2)
;
; puts the function sum of two parameters, as the program defines it at that moment, on the
; processor, together with all the functions that it leads to. From then on its calls run
; there. The answer is (Native sum), or (Stays sum) where nothing could be done this way.
;
;   (registers:program (quote (= (count $n $s) (if (== $n 0) $s (count (- $n 1) (+ $s $n))))))
;
; gives (Program KERNEL KINDS), a kernel for native/tcalc/words with the parameters in the
; region "frame", which has to be as large as the kernel says. A run answers
;   0  with the result in the first word of the frame,
;   1  when its allowance is used up: it goes on from the frame,
;   2  when a turn needs something that the processor does not know,
;   3  when the heap has no room for what it makes: it begins again in a larger one.
; The outcome OVERFLOW says the same as 2 of a result that is no signed 64-bit word.
; (registers:program-of EQUATION OTHERS) has the equations of other functions with it, as
; one expression.
;
; KINDS is (Kinds HOW PARAMETERS ANSWER). HOW is Turns for one function without a stack: at 2
; and OVERFLOW the frame is as it was at the start of the run, and a run with one unit less
; than was used pauses right before the turn that the language has to take. With several
; functions, or a stack, it is Whole: the language takes the whole call. There the frame has
; more words behind the parameters, all zero at the start: where to go on, and with a stack
; the value that comes back and the depth of the stack. The outcome INVALID_INPUT says then
; that the stack is full.
;
; Whatever is not known here is not refused: the language does it. A call goes there and does
; not come back, unless so much was done before that it is worth the way. So a program on the
; processor is never much slower than it was, however often it meets a number with a point.
;
; How this comes about say the definitions in langdef/basis: Registers.module, what turns,
; calls and several functions are; Division.module, a quotient and a remainder; and
; Records.module, a term. Here equations become a term of them, and its command a kernel.
!(import! &self (library collection))
!(import! &self (library binding))
!(import! &self (library tcalc))
!(import! &self (library str))
!(import! &self (library syntax))
!(let* (($here &self) ($compiler (new-space))
        ($_ (import! $compiler "gslt/petta/register_definition.metta")))
   (eval (gslt:define $here (registers:definition)) $compiler))

(= (registers:program $equation) (registers:program-of $equation ()))
(= (registers:program-of $equation $others) (registers:program-of-all ($equation) $others))
(= (registers:program-of-all $equations $others)
   (if (registers:is-loaded)
       (case (once (registers:compiled $equations $others)) ((Empty (Stays $equations)) ($program $program)))
       (Error (registers:program-of-all $equations $others) "the definition langdef/basis/Records.module is not loaded")))
(= (registers:is-loaded) (not (== (collapse (once (match &self (= (RegistersWithTerms:group $_program) $_does) here))) ())))
(= (registers:compiled $equations $others)
   (let* (($rows (map-atom $equations $e (registers:row $e))) ($called (registers:head-of $rows)) ((Called $self $count) $called)
          (False (syntax:intrinsic-head? $self)) (True (registers:suits $self $count)) ($first (Function $called $rows)) ($calls (registers:calls-of $rows))
          ($functions (registers:reached $calls ($first) $others)) ($entries (registers:entries 0 $functions $functions))
          ($known (registers:settled-kinds 4 (Known $others $entries))) ((Known $_o $table) $known)
          ($program (registers:program-term $known $table)) ((Command $command $stack $width $how) (registers:command $program))
          ($behind (registers:place (+ $width 3))) ($room (registers:room))
          ($placed (RegistersWithTerms:placed $command $room $behind)) ($size (registers:entry $placed)) ($sites (registers:sites $placed ()))
          ($kernel (registers:kernel (Entry $size $sites) $placed))
          ($words (registers:words-of $kernel)) ($heap (registers:heap-of $kernel))
          ($regions (union-atom $heap $stack)) ($all (cons-atom (WriteMin (Word) "frame" $words) $regions))
          ((Kinds $each $result) (registers:kinds-of $called $table)))
     (Program (Kernel $all $kernel) (Kinds $how $each $result))))
; The heap is there to be read, or to be written behind its end too.
(= (registers:heap-of $kernel)
   (if (registers:speaks-of Put "heap" $kernel) ((Write (Word) "heap") (WriteMin (Word) "end" 1))
       (if (registers:speaks-of Get "heap" $kernel) ((Read (Word) "heap")) ())))
(= (registers:speaks-of $does $region $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) False
           (let ($head $parts) (decons-atom $term)
             (if (== $head $does) (if (== (index-atom $parts 0) $region) True (registers:any-speaks-of $does $region $parts)) (registers:any-speaks-of $does $region $parts))))
       False))
(= (registers:any-speaks-of $does $region $terms)
   (if (== $terms ()) False
       (let ($first $rest) (decons-atom $terms) (if (registers:speaks-of $does $region $first) True (registers:any-speaks-of $does $region $rest)))))
; One function without a stack can stop after any turn, and what it has then are its
; arguments. A program of several functions, or one with a stack, is done or it is not.
(= (registers:command $program)
   (case (once (RegistersWithTerms:group $program))
     ((("Solo" $n $command) (let $width (registers:at $n) (Command $command () $width Turns)))
      (("TailGroup" $n $command) (let $width (registers:at $n) (Command $command () $width Whole)))
      (("StackGroup" $n $command) (let $width (registers:at $n) (Command $command ((Write (Word) "stack")) $width Whole))))))
; The words of an entry: one for each name that is kept, and one for the place where to go on
(= (registers:entry $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) 1
           (let ($head $parts) (decons-atom $term)
             (if (== $head "Index") (let* ((($place) $parts) ($at (registers:at $place))) (+ $at 2)) (registers:largest-entry $parts))))
       1))
(= (registers:largest-entry $terms)
   (if (== $terms ()) 1
       (let* ((($first $rest) (decons-atom $terms)) ($a (registers:entry $first)) ($b (registers:largest-entry $rest))) (max $a $b))))
; The names that get a register. The processor has eleven, and an operation needs some for
; its operands and for an address.
(= (registers:room) (registers:free 7))
(= (registers:free $n) (if (== $n 0) ("Full") (let* (($m (- $n 1)) ($more (registers:free $m))) ("Free" $more))))
(= (registers:place $n) (if (== $n 0) ("First") (let* (($m (- $n 1)) ($before (registers:place $m))) ("Next" $before))))
; How many words of the frame a kernel speaks of
(= (registers:words-of $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) 1
           (let* ((($head $parts) (decons-atom $term)) ($below (registers:words-of-all $parts)))
             (if (or (== $head Get) (== $head Put))
                 (if (== (index-atom $parts 0) "frame") (let* (($at (index-atom $parts 1)) ($own (+ $at 1))) (max $own $below)) $below)
                 $below)))
       1))
(= (registers:words-of-all $terms)
   (if (== $terms ()) 1
       (let* ((($first $rest) (decons-atom $terms)) ($a (registers:words-of $first)) ($b (registers:words-of-all $rest))) (max $a $b))))
; Whether these are variables, each another one
(= (registers:variables $terms)
   (if (== $terms ()) True
       (let ($first $rest) (decons-atom $terms)
         (if (== (get-metatype $first) Variable) (if (registers:has $first $rest) False (registers:variables $rest)) False))))
(= (registers:has $x $terms)
   (if (== $terms ()) False (let ($first $rest) (decons-atom $terms) (if (== $first $x) True (registers:has $x $rest)))))

; The text that native/tcalc/words/emit.c reads.
(= (registers:text (Program $kernel $_kinds))
   (let* (($named (binding:with-names $kernel)) ($text (repr $named))) (str:join "\n" ("(step unique)" $text ""))))

; ---- on the processor ----
; A program made ready to run, once. A call of it is (Answer VALUE); or (Rest (N ...)): the
; language goes on from there; or (Turn (N ...)): it takes one turn, and what comes then can
; go to the processor again. That is so when enough was done there to pay for the way. Or it
; is (Stale (N ...) SINCE): the equations of the program have changed since somebody looked.
(= (registers:load (Program $kernel $kinds))
   (let* (($text (registers:text (Program $kernel $kinds))) ((Kinds $how $each $result) $kinds) ($more (cons-atom $result $each)) ($all (cons-atom $how $more))) (tcalc:kernel $text $all)))
(= (registers:call $kernel $arguments) (tcalc:kernel-call $kernel $arguments))

; The equations go under two names of their own. NAME:turn takes one turn, and what it calls
; is the function again. NAME:rest is the function as it was: it calls itself. What cannot
; run on the processor stays: the answer is (Native NAME) or (Stays NAME).
;
; A kernel stands for the equations that it was made of, and for there being none of a word
; that is data in it. (NAME:needs) has them all. When the program has changed they are
; compared; if one of them is another now, the language does it.
(= (registers:native $function $count)
   (let $equations (collapse (registers:equations-of $function $count Here))
     (case (if (== $equations ()) stays (registers:program-of-all $equations Here))
       (((Program $kernel $kinds)
         (let $ready (registers:load (Program $kernel $kinds))
           (if (== (get-metatype $ready) Grounded) (registers:put-native $function $count $equations $ready) (Stays $function))))
        ((Error $what $why) (Error $what $why))
        ($_stays (Stays $function))))))
(= (registers:put-native $function $count $equations $kernel)
   (let* (($rows (map-atom $equations $e (registers:row $e))) ($words (registers:words-under ((Called $function $count)) () $rows))
          ($turn (registers:free-name $function ":turn" 1)) ($rest (registers:free-name $function ":rest" 1)) ($needs (registers:free-name $function ":needs" 1))
          ($types (registers:types-of $function)) ($_typed (collapse (let $name (superpose ($turn $rest)) (registers:declared-as $name $types))))
          ($places (registers:unknowns $count)) ($head (cons-atom $function $places)) ($run (cons-atom registers:run ($kernel $places $function $turn $rest $needs)))
          ($_moved (collapse (let $one (superpose $equations) (registers:under-names $function $count $turn $rest $one)))) ($new (cons-atom = ($head $run)))
          ($_new (add-atom &self $new)) ($now (registers:as-they-are $words)) ($asked (cons-atom $needs ())) ($held (cons-atom quote ($now)))
          ($all (cons-atom = ($asked $held))) ($_needs (add-atom &self $all)) ($_ready (tcalc:kernel-holds $kernel $function True now)))
     (Native $function)))
(= (registers:declared-as $name $types)
   (if (== $types (%Undefined%)) () (let* ((($type) $types) ($one (cons-atom : ($name $type)))) (add-atom &self $one))))
; A name that the program does not use for a function: NAME:turn, or NAME:turn2 and so on
(= (registers:free-name $function $more $number)
   (let* (($spelled (repr $function)) ($end (if (== $number 1) $more (let $digits (repr $number) (str:concat $more $digits)))) ($text (str:concat $spelled $end)) ($name (str:string->symbol $text)))
     (if (syntax:inert? ($name 0)) $name (registers:free-name $function $more (+ $number 1)))))
; Every word with so many arguments that the program comes to from these, and what the
; program says of each now
(= (registers:words-under $done $todo $rows)
   (let* (($calls (registers:calls-of $rows)) ($new (union-atom $todo $calls))) (registers:words-from $done $new)))
(= (registers:words-from $done $todo)
   (if (== $todo ()) $done
       (let ($called $rest) (decons-atom $todo)
         (if (registers:has $called $done) (registers:words-from $done $rest)
             (let* (($now (cons-atom $called $done)) ($rows (registers:rows-of $called Here))) (registers:words-under $now $rest $rows))))))
(= (registers:as-they-are $words)
   (map-atom $words $called (let* (((Called $f $count) $called) ($types (registers:types-of $f)) ($equations (collapse (registers:equations-of $f $count Here)))) (Need $called $types $equations))))
(= (registers:as-they-were $needs)
   (let* (($call (cons-atom $needs ())) ($then (eval $call)) ($words (map-atom $then $need (index-atom $need 1))) ($now (registers:as-they-are $words))) (=alpha $then $now)))
; An equation under both names. What a word that is not known here does with its operands is
; its own affair, so only a call that is surely made gets the other name.
(= (registers:under-names $function $count $turn $rest $equation)
   (let* ((($equals $head $body) $equation) (($_name $parameters) (decons-atom $head))
          ($one (cons-atom $turn $parameters)) ($taken (cons-atom = ($one $body)))
          ($all (cons-atom $rest $parameters)) ($itself (registers:calling-itself $function $count $rest $body)) ($kept (cons-atom = ($all $itself)))
          ($_removed (remove-atom &self $equation)) ($_taken (add-atom &self $taken)))
     (add-atom &self $kept)))
(= (registers:calling-itself $function $count $rest $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) ()
           (let* ((($head $parts) (decons-atom $term)) ($size (size-atom $parts)))
             (if (and (== $head $function) (== $size $count)) (let $all (registers:all-calling-itself $function $count $rest $parts) (cons-atom $rest $all))
             (if (and (== $head let) (== $size 3)) (let* (($x (index-atom $parts 0)) (($_x $more) (decons-atom $parts)) (($a $b) (registers:all-calling-itself $function $count $rest $more))) (cons-atom let ($x $a $b)))
             (if (and (== $head let*) (== $size 2))
                 (let* ((($pairs $b) $parts) ($each (registers:pairs-calling-itself $function $count $rest $pairs)) ($body (registers:calling-itself $function $count $rest $b))) (cons-atom let* ($each $body)))
             (if (registers:evaluates $head $size) (let $all (registers:all-calling-itself $function $count $rest $parts) (cons-atom $head $all)) $term))))))
       $term))
(= (registers:all-calling-itself $function $count $rest $terms)
   (if (== $terms ()) ()
       (let* ((($first $more) (decons-atom $terms)) ($one (registers:calling-itself $function $count $rest $first)) ($all (registers:all-calling-itself $function $count $rest $more)))
         (cons-atom $one $all))))
(= (registers:pairs-calling-itself $function $count $rest $pairs)
   (if (== $pairs ()) ()
       (let* ((($pair $more) (decons-atom $pairs)) (($x $a) $pair) ($value (registers:calling-itself $function $count $rest $a)) ($all (registers:pairs-calling-itself $function $count $rest $more)))
         (cons-atom ($x $value) $all))))
; Whether a word surely comes to the values of its operands
(= (registers:evaluates $head $size)
   (if (or (registers:operates $head $size) (or (registers:divides $head) (or (registers:compares $head) (registers:is-own-word $head $size)))) True
   (if (or (== $head if) (or (== $head and) (or (== $head or) (== $head not)))) True (registers:is-data $head $size (Known Here ())))))
(= (registers:run $kernel $arguments $function $turn $rest $needs)
   (case (registers:call $kernel $arguments)
     (((Answer $value) $value)
      ((Turn $these) (let $call (cons-atom $turn $these) (eval $call)))
      ((Rest $these) (let $call (cons-atom $rest $these) (eval $call)))
      ((Stale $these $since) (let* (($still (registers:as-they-were $needs)) ($_said (tcalc:kernel-holds $kernel $function $still $since))) (registers:run $kernel $these $function $turn $rest $needs))))))

; ---- a function as a term of the definition ----
; This is done in copies: the variables of an equation are those of whoever asks.
(= (registers:row $equation)
   (let* ((($equals $head $body) (copy_term $equation)) (($f $patterns) (decons-atom $head)) ($count (size-atom $patterns))) (Row (Called $f $count) $patterns $body)))
(= (registers:head-of $rows)
   (let* ((($first $_more) (decons-atom $rows)) ((Row $called $_patterns $_body) $first)
          ($others (collapse (let (Row $one $_p $_b) (superpose $rows) (if (== $one $called) (empty) $one)))) (() $others))
     $called))

; ---- the functions of a program ----
; The first one and all that it leads to: (Function (Called NAME COUNT) ROWS). A word of the
; language itself is more than the equations that a program adds to it, so it is none.
(= (registers:reached $todo $done $others)
   (if (== $todo ()) $done
       (let ($called $rest) (decons-atom $todo)
         (let $rows (if (registers:has-function $called $done) () (registers:rows-of $called $others))
           (if (== $rows ()) (registers:reached $rest $done $others)
               (let* (($calls (registers:calls-of $rows)) ($more (union-atom $rest $calls)) ($one ((Function $called $rows))) ($all (union-atom $done $one)))
                 (registers:reached $more $all $others)))))))
(= (registers:has-function $called $functions)
   (if (== $functions ()) False
       (let* ((($first $rest) (decons-atom $functions)) ((Function $one $_rows) $first)) (if (== $one $called) True (registers:has-function $called $rest)))))
(= (registers:rows-of (Called $f $count) $others)
   (if (or (syntax:intrinsic-head? $f) (not (registers:suits $f $count))) ()
       (let $equations (collapse (registers:equations-of $f $count $others)) (map-atom $equations $e (registers:row $e)))))
; A type that somebody has declared filters what comes in and goes out, and can hold an
; argument as it is written. Here numbers go in and out, or anything where nothing is said.
(= (registers:types-of $f) (collapse (get-type $f)))
(= (registers:suits $f $count)
   (let $types (registers:types-of $f)
     (if (== $types (%Undefined%)) True
         (let $numbers (registers:arrow-of-numbers $count) (== $types ($numbers))))))
(= (registers:arrow-of-numbers $count) (let* (($number (registers:many Number (+ $count 1)))) (cons-atom -> $number)))
(= (registers:calls-of $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) ()
           (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)) ($below (registers:calls-of-all $term)))
             (if (registers:is-word $head) (cons-atom (Called $head $count) $below) $below)))
       ()))
; A name, and one that is a function too: get-metatype says Grounded of that
(= (registers:is-word $head) (let $kind (get-metatype $head) (not (or (== $kind Variable) (== $kind Expression)))))
(= (registers:calls-of-all $terms)
   (if (== $terms ()) ()
       (let* ((($first $rest) (decons-atom $terms)) ($a (registers:calls-of $first)) ($b (registers:calls-of-all $rest))) (union-atom $a $b))))
; (Own CALLED ROWS CALLEE KINDS): a function with a place in the program, under a name of its
; own. (Read CALLED ROWS): one with a single equation for any values, that does not lead back
; to itself. It is read where it is called.
(= (registers:entries $number $functions $all)
   (if (== $functions ()) ()
       (let* ((($first $rest) (decons-atom $functions)) ((Function $called $rows) $first) ((Called $_f $count) $called))
         (if (and (> $number 0) (registers:is-read $called $rows $all))
             (let $more (registers:entries $number $rest $all) (cons-atom (Read $called $rows) $more))
             (let* (($nothing (registers:many Nothing $count)) ($callee (binding:name $number Callee)) ($more (registers:entries (+ $number 1) $rest $all)))
               (cons-atom (Own $called $rows $callee (Kinds $nothing Nothing)) $more))))))
(= (registers:many $x $count) (if (== $count 0) () (let $more (registers:many $x (- $count 1)) (cons-atom $x $more))))
(= (registers:is-read $called $rows $all)
   (if (== (size-atom $rows) 1)
       (let* ((($row) $rows) ((Row $_c $patterns $body) $row))
         (if (registers:variables $patterns) (let $calls (registers:calls-of $body) (not (registers:leads-to $calls $called () $all))) False))
       False))
(= (registers:leads-to $todo $goal $seen $all)
   (if (== $todo ()) False
       (let ($called $rest) (decons-atom $todo)
         (if (== $called $goal) True
         (if (registers:has $called $seen) (registers:leads-to $rest $goal $seen $all)
             (let* (($rows (registers:rows-in $called $all)) ($calls (registers:calls-of $rows)) ($more (union-atom $rest $calls)) ($now (cons-atom $called $seen)))
               (registers:leads-to $more $goal $now $all)))))))
(= (registers:rows-in $called $functions)
   (if (== $functions ()) ()
       (let* ((($first $rest) (decons-atom $functions)) ((Function $one $rows) $first)) (if (== $one $called) $rows (registers:rows-in $called $rest)))))
; The entry of a function in the table, or none
(= (registers:entry-of $called $table)
   (if (== $table ()) none
       (let* ((($first $rest) (decons-atom $table)) ($one (index-atom $first 1))) (if (== $one $called) $first (registers:entry-of $called $rest)))))
(= (registers:kinds-of $called $table) (let (Own $_c $_r $_n $kinds) (registers:entry-of $called $table) $kinds))
; The program as a term of the definition: names for the functions, and what each of them is
(= (registers:program-term $known $table)
   (let* (($own (registers:own-of $table)) (($first $_more) (decons-atom $own)) ((Own $_c $_r $main $_k) $first) ($defined (registers:defined $known $own $main))
          (("Is" $_main $function $_others) $defined) (True (registers:goes-on $function)))
     (registers:closed-over $own $defined)))
; Whether a function comes to an answer or to another turn in some way. One that only gives
; up is better left to the language.
(= (registers:goes-on $body)
   (case $body
     ((("Takes" (binding:scope $f)) (registers:goes-on $f))
      (("Does" $b) (registers:goes-on $b))
      (("Choose" $_t $a $b) (if (registers:goes-on $a) True (registers:goes-on $b)))
      (("Let" ("Other") $_scope) False)
      (("Let" $_a (binding:scope $b)) (registers:goes-on $b))
      (("Then" $_c $b) (registers:goes-on $b))
      (("Other") False)
      (("NoRoom") False)
      ($_ True))))
(= (registers:own-of $table)
   (if (== $table ()) ()
       (let* ((($first $rest) (decons-atom $table)) ($more (registers:own-of $rest))) (case $first (((Own $c $r $n $k) (cons-atom $first $more)) ($_read $more))))))
(= (registers:defined $known $own $main)
   (if (== $own ()) ("Main" $main)
       (let* ((($first $rest) (decons-atom $own)) ((Own (Called $self $count) $rows $callee (Kinds $each $result)) $first)
              ($written (registers:takes (Reading $self $count $known (Kinds $each $result $result)) $rows $each () 0))
              ($function (once (RegistersWithTerms:divided $written))) ($more (registers:defined $known $rest $main)))
         ("Is" $callee $function $more))))
(= (registers:closed-over $own $term)
   (if (== $own ()) $term
       (let* ((($first $rest) (decons-atom $own)) ((Own $_c $_r $callee $_k) $first) ($inner (registers:closed-over $rest $term)) ($scope (binding:close $callee $inner)))
         ("New" $scope))))

; ---- the kinds of values ----
; A parameter is a whole number in its register, or a term. What a function does with it
; says which: it is a term where a pattern asks what it is, or a name is compared with it,
; and a number where it is counted with. Where a function says nothing, those that call it do.
; What nobody says anything of is a term, unless all of the program is about numbers. The
; answer is a term where one of its forms is. All this is found by going around a few
; times; whatever is found, a value of another kind is the language's.
(= (registers:settled-kinds $rounds (Known $others $table))
   (if (== $rounds 0) (let $all (registers:decided $table) (Known $others $all))
       (let* (($known (Known $others $table)) ($next (map-atom $table $entry (registers:kinds-again $known $entry))))
         (if (== $next $table) (registers:settled-kinds 0 $known) (registers:settled-kinds (- $rounds 1) (Known $others $next))))))
(= (registers:decided $table)
   (let $default (if (registers:any-term $table) Term Whole)
     (map-atom $table $entry (case $entry
       (((Own $called $rows $callee (Kinds $each $result))
         (let* (($all (map-atom $each $k (registers:or-else $k $default))) ($answer (registers:or-else $result $default))) (Own $called $rows $callee (Kinds $all $answer))))
        ($_read $entry))))))
(= (registers:or-else $kind $default) (if (== $kind Nothing) $default $kind))
(= (registers:any-term $table)
   (if (== $table ()) False
       (let ($first $rest) (decons-atom $table)
         (case $first (((Own $_c $_r $_n (Kinds $each $result)) (if (or (== $result Term) (registers:has Term $each)) True (registers:any-term $rest))) ($_read (registers:any-term $rest)))))))
(= (registers:kinds-again $known $entry)
   (case $entry
     (((Own $called $rows $callee (Kinds $old $before))
       (let* (((Called $_f $count) $called) ($each (registers:parameters-again $known $called $rows 0 $count))
              ($forms (collapse (let (Row $_c $patterns $body) (superpose $rows) (registers:answer-kind $known (registers:known $patterns $each) $body)))))
         (if (== (registers:types-of $_f) (%Undefined%))
             (let $result (registers:joined-all $forms) (Own $called $rows $callee (Kinds $each $result)))
             (let $whole (registers:many Whole $count) (Own $called $rows $callee (Kinds $whole Whole))))))
      ($_read $entry))))
(= (registers:parameters-again $known $called $rows $at $count)
   (if (== $at $count) ()
       (let* (($uses (collapse (let (Row $_c $patterns $body) (superpose $rows) (registers:kind-said $known (index-atom $patterns $at) $body)))) ($own (registers:joined-all $uses))
              ((Known $_o $table) $known) ($given (registers:given-to $known $called $at $table))
              ($kind (if (or (== $own Term) (== $given Name)) Term (if (== $own Nothing) (registers:plain-kind $given) $own))) ($rest (registers:parameters-again $known $called $rows (+ $at 1) $count)))
         (cons-atom $kind $rest))))
(= (registers:plain-kind $kind) (if (== $kind Name) Term $kind))
(= (registers:joined $a $b)
   (if (or (== $a Name) (== $b Name)) Name (if (or (== $a Term) (== $b Term)) Term (if (or (== $a Whole) (== $b Whole)) Whole Nothing))))
(= (registers:joined-all $kinds) (if (== $kinds ()) Nothing (let* ((($first $rest) (decons-atom $kinds)) ($more (registers:joined-all $rest))) (registers:joined $first $more))))
(= (registers:kind-said $known $pattern $body)
   (if (== (get-metatype $pattern) Variable) (registers:use $known $pattern $body) (if (registers:fits $pattern) Nothing Term)))
; What a term does with X
(= (registers:use $known $x $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)) ($here (registers:use-here $known $x $head $count $parts)))
         (if (== $here Term) Term (let $below (registers:use-in-all $known $x $parts) (registers:joined $here $below))))
       Nothing))
(= (registers:use-in-all $known $x $terms)
   (if (== $terms ()) Nothing (let* ((($first $rest) (decons-atom $terms)) ($a (registers:use $known $x $first))) (if (== $a Term) Term (let $b (registers:use-in-all $known $x $rest) (registers:joined $a $b))))))
(= (registers:use-here $known $x $head $count $parts)
   (if (not (registers:has $x $parts)) Nothing
   (if (and (== $head ==) (== $count 2)) (let ($a $b) $parts (if (or (registers:a-name $a) (registers:a-name $b)) Term Whole))
   (if (or (registers:operates $head $count) (or (registers:divides $head) (or (registers:compares $head) (registers:is-own-word $head $count)))) Whole
       (let (Known $_o $table) $known
         (case (registers:entry-of (Called $head $count) $table)
           (((Own $_c $_r $_n (Kinds $each $_result)) (registers:kind-at $x $parts $each))
            ((Read $_c $rows) (let* ((($row) $rows) ((Row $_d $names $body) $row)) (registers:use-inside $known $x $parts $names $body)))
            ($_none Nothing))))))))
(= (registers:kind-at $x $terms $kinds)
   (if (== $terms ()) Nothing
       (let* ((($t $ts) (decons-atom $terms)) (($k $ks) (decons-atom $kinds)) ($more (registers:kind-at $x $ts $ks))) (if (== $t $x) (registers:joined $k $more) $more))))
(= (registers:use-inside $known $x $terms $names $body)
   (if (== $terms ()) Nothing
       (let* ((($t $ts) (decons-atom $terms)) (($n $ns) (decons-atom $names)) ($more (registers:use-inside $known $x $ts $ns $body)))
         (if (== $t $x) (let $use (registers:use $known $n $body) (registers:joined $use $more)) $more))))
; What the calls of a function give to one of its parameters: Name for a name or data
(= (registers:given-to $known $called $at $table)
   (if (== $table ()) Nothing
       (let* ((($first $rest) (decons-atom $table)) ($rows (index-atom $first 2)) ($here (registers:given-in-rows $known $called $at $first $rows)))
         (if (== $here Name) Name (let $more (registers:given-to $known $called $at $rest) (registers:joined $here $more))))))
(= (registers:given-in-rows $known $called $at $entry $rows)
   (if (== $rows ()) Nothing
       (let* ((($first $rest) (decons-atom $rows)) ((Row $_c $patterns $body) $first)
              ($values (case $entry (((Own $_d $_r $_n (Kinds $each $_result)) (registers:known $patterns $each)) ($_read ())))) ($here (registers:given $known $called $at $values $body)))
         (if (== $here Name) Name (let $more (registers:given-in-rows $known $called $at $entry $rest) (registers:joined $here $more))))))
(= (registers:given $known $called $at $values $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)) ($below (registers:given-in-all $known $called $at $values $parts)))
         (if (or (== $below Name) (not (== (Called $head $count) $called))) $below
             (let $here (registers:given-kind $known $values (index-atom $parts $at)) (registers:joined $here $below))))
       Nothing))
(= (registers:given-in-all $known $called $at $values $terms)
   (if (== $terms ()) Nothing
       (let* ((($first $rest) (decons-atom $terms)) ($here (registers:given $known $called $at $values $first)))
         (if (== $here Name) Name (let $more (registers:given-in-all $known $called $at $values $rest) (registers:joined $here $more))))))
(= (registers:given-kind $known $values $term)
   (if (== (get-metatype $term) Variable) (registers:kind-in $term $values)
       (let $kind (registers:answer-kind $known $values $term) (if (== $kind Term) (if (registers:is-given-name $known $term) Name Term) Nothing))))
(= (registers:is-given-name $known $term)
   (if (registers:compound $term) (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts))) (registers:is-data $head $count $known)) True))
; A term whose head is no function is data. Its parts are values. A function with fewer
; arguments than it takes is no data.
(= (registers:is-data $head $count (Known $others $table))
   (if (and (registers:is-word $head) (not (registers:names-one $head $table)))
       (if (== (collapse (registers:equations-of $head $count $others)) ())
           (let* (($zeros (registers:many 0 $count)) ($one (cons-atom $head $zeros))) (syntax:inert? $one))
           False)
       False))
(= (registers:names-one $head $table)
   (if (== $table ()) False
       (let* ((($first $rest) (decons-atom $table)) ((Called $f $_count) (index-atom $first 1))) (if (== $f $head) True (registers:names-one $head $rest)))))
(= (registers:a-name $term) (if (== (get-metatype $term) Symbol) True (or (== $term True) (== $term False))))
; What is known of variables: ((X KIND) ...). Below a pattern all are terms.
(= (registers:known $patterns $kinds)
   (if (== $patterns ()) ()
       (let* ((($p $ps) (decons-atom $patterns)) (($k $ks) (decons-atom $kinds)) ($more (registers:known $ps $ks)))
         (if (== (get-metatype $p) Variable) (cons-atom ($p $k) $more) $more))))
(= (registers:answer-kind $known $values $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($size (size-atom $parts)))
         (if (and (== $head if) (== $size 3))
             (let* (($a (registers:answer-kind $known $values (index-atom $parts 1))) ($b (registers:answer-kind $known $values (index-atom $parts 2)))) (registers:joined $a $b))
         (if (and (== $head let) (== $size 3))
             (let* (($k (registers:answer-kind $known $values (index-atom $parts 1))) ($x (index-atom $parts 0)) ($b (index-atom $parts 2)) ($more (cons-atom ($x $k) $values)))
               (registers:answer-kind $known $more $b))
         (if (and (== $head let*) (== $size 2)) (registers:answer-kind-behind $known $values (index-atom $parts 0) (index-atom $parts 1))
             (registers:call-kind $known $values $head $size $parts)))))
       (if (registers:is-value $term) (let (As $kind $_word) $term (if (== $kind Term) Term Whole))
       (if (== (get-metatype $term) Variable) (registers:kind-in $term $values)
           (if (registers:fits $term) Nothing Term)))))
(= (registers:answer-kind-behind $known $values $pairs $body)
   (if (== $pairs ()) (registers:answer-kind $known $values $body)
       (let* ((($pair $rest) (decons-atom $pairs)) (($x $a) $pair) ($k (registers:answer-kind $known $values $a)) ($more (cons-atom ($x $k) $values)))
         (registers:answer-kind-behind $known $more $rest $body))))
; What an operation gives is a number; what a function gives is what its body gives; and
; data is a term.
(= (registers:call-kind $known $values $head $size $parts)
   (let (Known $others $table) $known
     (case (registers:entry-of (Called $head $size) $table)
       (((Own $_c $_r $_n (Kinds $_each $result)) $result)
        ((Read $_c $rows)
         (let* ((($row) $rows) ((Row $_d $names $body) $row) ($kinds (map-atom $parts $p (registers:answer-kind $known $values $p))) ($inner (registers:pairs $names $kinds)))
           (registers:answer-kind $known $inner $body)))
        ($_none (if (registers:is-data $head $size $known) Term Whole))))))
(= (registers:kind-in $x $known)
   (if (== $known ()) Nothing (let* ((($first $rest) (decons-atom $known)) (($y $k) $first)) (if (== $x $y) $k (registers:kind-in $x $rest)))))

; A variable gets a name, and its scope closes over it.
;
; (Reading SELF COUNT (Known OTHERS TABLE) KINDS): the function and its number of parameters,
; what is known of the others, and the kinds of the parameters, of the answer and of the
; value that is wanted now. (As KIND WORD) is a value: Whole, a number; Term, the word of a
; term; Both, with the word of the term and the number that it is.
(= (registers:takes $how $rows $kinds $marks $level)
   (if (== $kinds ())
       (let* (($cases (map-atom $rows $row (registers:asked $marks $row))) ($does (registers:cases $how $cases $level))) ("Does" $does))
       (let* ((($kind $rest) (decons-atom $kinds)) ($name (binding:name $level Word)) ($mark ((As $kind $name))) ($all (union-atom $marks $mark))
              ($function (registers:takes $how $rows $rest $all (+ $level 1))) ($scope (binding:close $name $function)))
         ("Takes" $scope))))
(= (registers:asked $marks (Row $_called $patterns $body)) (let $tests (registers:pairs $marks $patterns) (Case $tests $body)))

; ---- several equations ----
; (Case TESTS BODY): the body, where each value of ((VALUE PATTERN) ...) is what its pattern
; says. One question after the other, and behind each only the equations that are still
; possible. Two that hold together would both answer, and no program here says that.
(= (registers:cases $how $cases $level)
   (if (== $cases ()) ("Other")
       (let* ((($first $rest) (decons-atom $cases)) ((Case $all $body) $first) ($tests (registers:open-tests $all)))
         (if (== $tests ())
             (if (== $rest ()) (registers:body $how $body $level) (empty))
             (let* ((($test $_more) (decons-atom $tests)) (($mark $pattern) $test) ($here (cons-atom (Case $tests $body) $rest)))
               (registers:question $how $mark $pattern $here $level))))))
; A variable is the value itself. One that stands twice in the patterns asks for more.
(= (registers:open-tests $tests)
   (if (== $tests ()) ()
       (let* ((($test $rest) (decons-atom $tests)) (($mark $pattern) $test))
         (if (== (get-metatype $pattern) Variable) (let $pattern $mark (registers:open-tests $rest))
             (if (registers:is-value $pattern) (empty) (let $more (registers:open-tests $rest) (cons-atom $test $more)))))))
(= (registers:question $how (As $kind $word) $pattern $cases $level)
   (let $mark (As $kind $word)
     (if (== $kind Whole)
         (if (registers:fits $pattern)
             (let* (($shape (Is $pattern)) ($yes (registers:cases $how (registers:those $mark $shape $cases) $level)) ($no (registers:cases $how (registers:others $mark $shape $cases) $level)))
               ("Choose" ("Compare" ("Eq") $word ("Number" $pattern)) $yes $no))
             (empty))
     (if (registers:is-tuple $pattern)
         (let* (($n (size-atom $pattern)) ($shape (Tuple $n)) ($place (binding:name $level Word))
                ($yes (registers:parts $how $mark $place $n 1 () (registers:holding $mark $shape $cases) (+ $level 1))) ($scope (binding:close $place $yes))
                ($no (registers:cases $how (registers:others $mark $shape $cases) $level)))
           ("Open" $word $n $scope $no))
         (let* (($shape (Is $pattern)) ($n (tcalc:term-word $pattern)) ($yes (registers:cases $how (registers:those $mark $shape $cases) $level))
                ($no (registers:cases $how (registers:others $mark $shape $cases) $level)))
           ("Same" $word ("Number" $n) $yes $no))))))
(= (registers:is-tuple $pattern) (== (get-metatype $pattern) Expression))
; The pattern that a case has for a value, and the case without it
(= (registers:asks $mark $tests)
   (if (== $tests ()) Nothing (let* ((($test $rest) (decons-atom $tests)) (($m $p) $test)) (if (== $m $mark) (if (== (get-metatype $p) Variable) Nothing (Asks $p)) (registers:asks $mark $rest)))))
; Each variable that remains is still the one in the body of the same equation.
(= (registers:unasked $mark $tests)
   (if (== $tests ()) ()
       (let* ((($one $rest) (decons-atom $tests)) (($m $p) $one) ($less (registers:unasked $mark $rest)))
         (if (and (== $m $mark) (not (== (get-metatype $p) Variable))) $less (cons-atom $one $less)))))
(= (registers:has-shape $shape $pattern)
   (case $shape (((Is $c) (if (registers:is-tuple $pattern) False (== $c $pattern))) ((Tuple $n) (if (registers:is-tuple $pattern) (== (size-atom $pattern) $n) False)))))
; Those that go on when the value has the shape, and those that go on when it has not. Each
; way gets variables of its own.
(= (registers:holding $mark $shape $cases)
   (copy_term (collapse (let (Case $tests $body) (superpose $cases)
     (case (registers:asks $mark $tests) ((Nothing (Case $tests $body)) ((Asks $p) (if (registers:has-shape $shape $p) (Case $tests $body) (empty)))))))))
(= (registers:those $mark $shape $cases)
   (let $held (registers:holding $mark $shape $cases) (map-atom $held $one (registers:settled $mark $one))))
(= (registers:settled $mark (Case $tests $body))
   (case (registers:asks $mark $tests) ((Nothing (Case $tests $body)) ($_asked (let $less (registers:unasked $mark $tests) (Case $less $body))))))
(= (registers:others $mark $shape $cases)
   (copy_term (collapse (let (Case $tests $body) (superpose $cases)
     (case (registers:asks $mark $tests) ((Nothing (Case $tests $body)) ((Asks $p) (if (registers:has-shape $shape $p) (empty) (Case $tests $body)))))))))
; The parts of an expression are values too. One that is needed more than once is read into a
; register first.
(= (registers:parts $how $mark $place $n $at $marks $cases $level)
   (if (> $at $n)
       (let $inside (map-atom $cases $one (registers:taken-apart $mark $marks $one)) (registers:cases $how $inside $level))
       (let* (($part ("Compute" ("Fetched") $place ("Number" $at))) ($uses (registers:uses-of-all $mark (- $at 1) $cases)))
         (if (< $uses 2)
             (let* (($one ((As Term $part))) ($all (union-atom $marks $one))) (registers:parts $how $mark $place $n (+ $at 1) $all $cases $level))
             (let* (($name (binding:name $level Word)) ($one ((As Term $name))) ($all (union-atom $marks $one))
                    ($inner (registers:parts $how $mark $place $n (+ $at 1) $all $cases (+ $level 1))) ($scope (binding:close $name $inner)))
               ("Let" ("Answer" $part) $scope))))))
(= (registers:taken-apart $mark $marks (Case $tests $body))
   (case (registers:asks $mark $tests)
     ((Nothing (Case $tests $body))
      ((Asks $p) (let* (($inner (registers:pairs $marks $p)) ($less (registers:unasked $mark $tests)) ($all (union-atom $inner $less))) (Case $all $body))))))
(= (registers:uses-of-all $mark $at $cases)
   (if (== $cases ()) 0
       (let* ((($one $rest) (decons-atom $cases)) ((Case $tests $body) $one) ($more (registers:uses-of-all $mark $at $rest))
              ($here (case (registers:asks $mark $tests) ((Nothing 0) ((Asks $p) (let $sub (index-atom $p $at) (registers:uses $sub $body)))))))
         (+ $here $more))))
(= (registers:uses $pattern $body)
   (if (== (get-metatype $pattern) Variable) (registers:times $pattern $body) (if (registers:is-tuple $pattern) 3 1)))
(= (registers:times $x $term)
   (if (== $term $x) 1
       (if (== (get-metatype $term) Expression)
           (if (== $term ()) 0 (let* ((($first $rest) (decons-atom $term)) ($a (registers:times $x $first)) ($b (registers:times $x $rest))) (+ $a $b)))
           0)))

; A word like if or let is a call, in a pattern too. So a term is looked at by its first
; part, and put together with cons-atom.
(= (registers:body $how $term $level)
   (case (once (registers:to-count $how $term))
     ((Empty (registers:plain-body $how $term $level))
      ($mark (registers:counted $how $mark $term $level)))))
(= (registers:plain-body $how $term $level)
   (if (registers:compound $term)
       (let ($head $parts) (decons-atom $term) (let $count (size-atom $parts) (registers:form $how $head $count $parts $term $level)))
       (if (== $term ()) (registers:made-of $how () $level) (registers:answer $how $term))))
(= (registers:compound $term)
   (if (== (get-metatype $term) Expression) (if (== $term ()) False (let ($head $parts) (decons-atom $term) (not (== $head As)))) False))
(= (registers:is-value $term)
   (if (== (get-metatype $term) Expression) (if (== $term ()) False (let ($head $parts) (decons-atom $term) (== $head As))) False))
(= (registers:answer $how $term)
   (let (Reading $_s $_a $_known (Kinds $_each $_result $wanted)) $how
     (case (once (registers:word-of-kind $wanted $term)) ((Empty ("Other")) ($word ("Answer" $word))))))
(= (registers:form (Reading $self $arity $known $kinds) $head $count $parts $term $level)
   (let $how (Reading $self $arity $known $kinds)
     (if (and (== $head $self) (== $count $arity)) (registers:again $how $parts $level)
     (if (and (== $head if) (== $count 3)) (registers:choice $how $parts $level)
     (if (and (== $head let) (== $count 3)) (let ($x $a $b) $parts (let $pair (cons-atom $x ($a)) (registers:scopes $how (($pair) $b) $level)))
     (if (and (== $head let*) (== $count 2)) (registers:scopes $how $parts $level)
     (if (and (registers:divides $head) (== $count 2)) (registers:quotient $how $head $parts $level)
     (if (registers:operates $head $count) (registers:computed $how $term $level)
         (registers:applying $how $head $count $parts $level)))))))))
; What a call answers is what the function answers. Where another kind of value is wanted, it
; gets a name first.
(= (registers:again $how $operands $level)
   (let (Reading $self $_arity $_known (Kinds $each $result $_wanted)) $how
     (registers:calling $how again (Kinds $each $result) $self $operands $level)))
(= (registers:calling $how $callee (Kinds $each $result) $head $operands $level)
   (let* (((Lifted $pairs $plain) (registers:lifted-all $operands)) ($call (cons-atom $head $plain)) ((Reading $_s $_a $_known (Kinds $_e $_r $wanted)) $how))
     (if (== $pairs ())
         (if (== $result $wanted)
             (case (once (registers:words-of-kinds $each $plain)) ((Empty ("Other")) ($words (if (== $callee again) ("Again" $words) ("Call" $callee $words)))))
             (registers:scopes $how ((($value $call)) $value) $level))
         (registers:scopes $how ($pairs $call) $level))))
; A term that is counted with. Behind the test that it is a number it is one.
(= (registers:to-count (Reading $_self $_arity (Known $_others $table) (Kinds $_each $_result $wanted)) $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)))
         (if (and (== $head if) (== $count 3)) (registers:condition-to-count (index-atom $parts 0))
         (if (and (== $head let) (== $count 3)) (registers:sum-to-count (index-atom $parts 1))
             (case (registers:entry-of (Called $head $count) $table)
               (((Own $_c $_r $_n (Kinds $its $_answer)) (registers:operand-to-count $its $parts))
                ($_other (registers:sum-to-count $term)))))))
       (if (== $wanted Whole) (registers:term-in $term) (empty))))
(= (registers:term-in $term) (if (registers:is-value $term) (let (As $kind $word) $term (if (== $kind Term) $term (empty))) (empty)))
(= (registers:operand-to-count $kinds $operands)
   (if (== $kinds ()) (empty)
       (let* ((($kind $_ks) (decons-atom $kinds)) (($first $_rest) (decons-atom $operands)))
         (if (== $kind Whole) (registers:sum-or-term $first) (registers:sum-to-count $first)))))
(= (registers:operand-to-count $kinds $operands)
   (if (== $kinds ()) (empty)
       (let* ((($_kind $ks) (decons-atom $kinds)) (($_first $rest) (decons-atom $operands))) (registers:operand-to-count $ks $rest))))
(= (registers:sum-or-term $term) (if (registers:compound $term) (registers:sum-to-count $term) (registers:term-in $term)))
(= (registers:sum-to-count $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)))
         (if (or (registers:operates $head $count) (and (== $count 2) (registers:divides $head))) (let $one (superpose $parts) (registers:sum-or-term $one)) (empty)))
       (empty)))
(= (registers:condition-to-count $c)
   (if (registers:compound $c)
       (let* ((($head $parts) (decons-atom $c)))
         (if (or (or (== $head and) (== $head or)) (== $head not)) (let $one (superpose $parts) (registers:condition-to-count $one))
         (if (== $head ==) (let ($a $b) $parts (if (or (registers:constant $a) (registers:constant $b)) (empty) (let $one (superpose $parts) (registers:sum-or-term $one))))
         (if (registers:compares $head) (let $one (superpose $parts) (registers:sum-or-term $one)) (empty)))))
       (empty)))
(= (registers:constant $term) (or (registers:a-name $term) (registers:fits $term)))
(= (registers:counted $how (As $kind $word) $term $level)
   (case $word
     (((binding:name $_l $_s)
       (let* (($name (binding:name $level Word)) ($both (As Both $word $name)) ($more (registers:put-for (As $kind $word) $both $term))
              ($body (registers:body $how $more (+ $level 1))) ($scope (binding:close $name $body)))
         ("Counted" $word $scope)))
      ($_part
       (let* (($name (binding:name $level Word)) ($same (As $kind $name)) ($more (registers:put-for (As $kind $word) $same $term))
              ($body (registers:body $how $more (+ $level 1))) ($scope (binding:close $name $body)))
         ("Let" ("Answer" $word) $scope))))))
(= (registers:put-for $old $new $term)
   (if (== $term $old) $new
       (if (== (get-metatype $term) Expression)
           (if (== $term ()) ()
               (let* ((($first $rest) (decons-atom $term)) ($a (registers:put-for $old $new $first)) ($b (registers:put-for $old $new $rest))) (cons-atom $a $b)))
           $term)))
(= (registers:computed $how $term $level)
   (let (Lifted $pairs $plain) (registers:lifted $term)
     (if (== $pairs ()) (registers:answer $how $plain) (registers:scopes $how ($pairs $plain) $level))))
; PeTTa's / has an answer here where it is a whole number, and its % has the sign of the
; divisor.
(= (registers:divides $head) (or (== $head /) (== $head %)))
(= (registers:kind /) ("ExactQuot"))
(= (registers:kind %) ("FloorRem"))
(= (registers:quotient $how $head $operands $level)
   (let (Lifted $pairs $plain) (registers:lifted-all $operands)
     (if (== $pairs ())
         (let (Reading $_s $_a $_known (Kinds $_each $_result $wanted)) $how
           (if (== $wanted Whole) (case (once (registers:divided $head $plain)) ((Empty ("Other")) ($body $body)))
               (let $term (cons-atom $head $plain) (registers:scopes $how ((($value $term)) $value) $level))))
         (let $call (cons-atom $head $plain) (registers:scopes $how ($pairs $call) $level)))))
(= (registers:divided $head ($a $b))
   (let* (($kind (registers:kind $head)) ($word (registers:word $a)) ($divisor (registers:divisor $b))) ("Divide" $kind $word $divisor)))
(= (registers:divisor $b)
   (if (registers:fits $b)
       (if (== $b 0) ("DivZero") (if (== $b 1) ("DivOne") (if (== $b -1) ("DivNegOne") (if (> $b 0) ("DivPos" $b) ("DivNeg" $b)))))
       (let $word (registers:word $b) ("DivWord" $word))))
(= (registers:choice $how ($c $a $b) $level)
   (case (once (registers:condition $how $c))
     ((Empty ("Other"))
      ((Lifted $pairs $plain)
       (if (== $pairs ())
           (case (once (registers:truth $plain))
             ((Empty ("Other"))
              ($truth (let* (($yes (registers:body $how $a $level)) ($no (registers:body $how $b $level))) ("Choose" $truth $yes $no)))))
           (let $chosen (cons-atom if ($plain $a $b)) (registers:scopes $how ($pairs $chosen) $level)))))))
; Each name with its value, one after the other. What is a name or a number already needs
; no other name.
(= (registers:has-value $term) (if (== $term ()) True (registers:compound $term)))
(= (registers:scopes $how ($pairs $b) $level)
   (if (== $pairs ()) (registers:body $how $b $level)
       (let (($x $a) $more) (decons-atom $pairs)
         (if (== (get-metatype $x) Variable)
             (if (registers:has-value $a) (registers:named $how $x $a $more $b $level)
                 (let $x $a (registers:scopes $how ($more $b) $level)))
             ("Other")))))
(= (registers:named $how $x $a $more $b $level)
   (let* (($kind (registers:kind-now $how $a)) ($expecting (registers:expecting $kind $how))
          ($value (registers:body $expecting $a $level)) ($name (binding:name $level Word)) ($x (As $kind $name))
          ($body (registers:scopes $how ($more $b) (+ $level 1))) ($scope (binding:close $name $body)))
     (registers:then $value $scope)))
; What is made has its name already.
(= (registers:then $value $scope)
   (case $value ((("Make" $n $words (binding:scope ("Answer" (idx 0)))) ("Make" $n $words $scope)) ($_other ("Let" $value $scope)))))

; The kind of a value: that of the function where it is a call of it, a term where one of its
; forms is one.
(= (registers:expecting $kind (Reading $self $arity $known (Kinds $each $result $_wanted))) (Reading $self $arity $known (Kinds $each $result $kind)))
(= (registers:kind-now (Reading $_s $_a $known $_kinds) $term)
   (let $kind (registers:answer-kind $known () $term) (if (== $kind Term) Term Whole)))

; ---- a call of another function ----
; It has a place in the program, or its body stands here, with the operands under names.
(= (registers:applying $how $head $count $operands $level)
   (let (Reading $_s $_a (Known $_others $table) $_kinds) $how
     (case (registers:entry-of (Called $head $count) $table)
       (((Own $_c $_r $callee $its) (registers:calling $how $callee $its $head $operands $level))
        ((Read $_c $rows) (let ($row) $rows (registers:in-place $how $row $operands $level)))
        ($_none
          (if (registers:is-own-word $head $count) (let $row (registers:own-word $head $count) (registers:in-place $how $row $operands $level))
              (registers:made $how $head $operands $level)))))))
(= (registers:in-place $how $row $operands $level)
   (let* (((Row $_c $names $body) (copy_term $row)) ($pairs (registers:pairs $names $operands))) (registers:scopes $how ($pairs $body) $level)))
; A term whose head is no function is a new expression.
(= (registers:made (Reading $self $arity (Known $others $table) (Kinds $each $result $wanted)) $head $operands $level)
   (if (and (== $wanted Term) (registers:is-data $head (size-atom $operands) (Known $others $table)))
       (let* (((Lifted $pairs $plain) (registers:lifted-all $operands)) ($whole (cons-atom $head $plain)))
         (if (== $pairs ()) (registers:made-of (Reading $self $arity (Known $others $table) (Kinds $each $result $wanted)) $whole $level)
             (registers:scopes (Reading $self $arity (Known $others $table) (Kinds $each $result $wanted)) ($pairs $whole) $level)))
       ("Other")))
(= (registers:made-of (Reading $_s $_a $_known (Kinds $_each $_result $wanted)) $whole $level)
   (case (if (== $wanted Term) (once (registers:words-of-terms $whole)) (empty))
     ((Empty ("Other"))
      ($words (let* (($name (binding:name $level Word)) ($n (size-atom $whole)) ($scope (binding:close $name ("Answer" $name)))) ("Make" $n $words $scope))))))
(= (registers:words-of-terms $terms)
   (if (== $terms ()) ("None")
       (let* ((($first $rest) (decons-atom $terms)) ($word (registers:term-word $first)) ($words (registers:words-of-terms $rest))) ("Some" $word $words))))
; What these words of PeTTa are for whole numbers
(= (registers:own-words)
   (quote ((= (max $a $b) (if (< $a $b) $b $a)) (= (min $a $b) (if (< $b $a) $b $a)) (= (abs-math $a) (if (< $a 0) (- 0 $a) $a)))))
(= (registers:is-own-word $head $count) (or (and (== $count 2) (or (== $head max) (== $head min))) (and (== $count 1) (== $head abs-math))))
(= (registers:own-word $head $count)
   (let* (($words (registers:own-words)) ($equation (once (registers:equations-of $head $count $words)))) (registers:row $equation)))
; OTHERS are written down, or they are Here: those of the program.
(= (registers:equations-of $head $count $others)
   (if (== $others Here)
       (let* (($places (registers:unknowns $count)) ($left (cons-atom $head $places)))
         (match &self (= $left $body) (cons-atom = ($left $body))))
       (let* (($one (superpose $others)) ($copy (copy_term $one)) ($left (index-atom $copy 1)) (True (== (get-metatype $left) Expression))
              (($f $parameters) (decons-atom $left)) (True (== $f $head)) (True (== (size-atom $parameters) $count)))
         $copy)))
(= (registers:unknowns $count)
   (if (== $count 0) () (let* (($less (- $count 1)) ($more (registers:unknowns $less))) (cons-atom $new $more))))
(= (registers:pairs $names $values)
   (if (== $names ()) ()
       (let* ((($x $xs) (decons-atom $names)) (($v $vs) (decons-atom $values)) ($more (registers:pairs $xs $vs)) ($pair (cons-atom $x ($v))))
         (cons-atom $pair $more))))

; ---- operands ----
; A word is made of names, numbers and operations, a few in each other. What else stands in
; it comes out, under a name of its own: (Lifted PAIRS TERM).
(= (registers:lifted $term) (registers:lifted-in 3 $term))
(= (registers:lifted-all $terms) (registers:lifted-all-in 3 $terms))
(= (registers:lifted-in $deep $term)
   (if (registers:compound $term)
       (let* ((($head $parts) (decons-atom $term)) ($count (size-atom $parts)))
         (if (and (registers:operates $head $count) (> $deep 0))
             (let* (($below (- $deep 1)) ((Lifted $pairs $plain) (registers:lifted-all-in $below $parts)) ($whole (cons-atom $head $plain))) (Lifted $pairs $whole))
             (Lifted (($value $term)) $value)))
       (if (== $term ()) (Lifted (($value ())) $value) (Lifted () $term))))
(= (registers:lifted-all-in $deep $terms)
   (if (== $terms ()) (Lifted () ())
       (let* ((($first $rest) (decons-atom $terms)) ((Lifted $p $x) (registers:lifted-in $deep $first)) ((Lifted $q $xs) (registers:lifted-all-in $deep $rest))
              ($pairs (union-atom $p $q)) ($plain (cons-atom $x $xs)))
         (Lifted $pairs $plain))))
(= (registers:condition $how $c)
   (let* ((($head $parts) (decons-atom $c)) ($count (size-atom $parts)))
     (if (or (== $head and) (== $head or))
         (let* ((($a $b) $parts) ((Lifted $p $x) (registers:condition $how $a)) ((Lifted $q $y) (registers:condition $how $b))
                ($pairs (union-atom $p $q)) ($whole (cons-atom $head ($x $y))))
           (Lifted $pairs $whole))
     (if (== $head not) (let* ((($a) $parts) ((Lifted $p $x) (registers:condition $how $a)) ($whole (cons-atom not ($x)))) (Lifted $p $whole))
     (if (registers:compares $head)
         (let* ((($a $b) $parts) (False (registers:has () $parts)) ((Lifted $p $x) (registers:lifted $a)) ((Lifted $q $y) (registers:lifted $b))
                ($pairs (union-atom $p $q)) ($whole (cons-atom $head ($x $y))))
           (Lifted $pairs $whole))
         (empty))))))

; ---- words ----
(= (registers:words-of-kinds $kinds $terms)
   (if (== $terms ()) ("None")
       (let* ((($first $rest) (decons-atom $terms)) (($kind $ks) (decons-atom $kinds)) ($word (registers:word-of-kind $kind $first)) ($words (registers:words-of-kinds $ks $rest)))
         ("Some" $word $words))))
(= (registers:word-of-kind $kind $term) (if (== $kind Whole) (registers:word $term) (registers:term-word $term)))
; The word of a term. That of a number is twice the number, and one that has no such word is
; the language's.
(= (registers:term-word $term)
   (if (registers:is-value $term)
       (case $term (((As Term $word) $word) ((As Both $word $_number) $word) ((As Whole $number) ("Compute" ("Plus") $number $number))))
   (if (registers:compound $term) (let $number (registers:word $term) ("Compute" ("Times") $number ("Number" 2)))
   (if (or (registers:a-name $term) (registers:halves $term)) (let $n (tcalc:term-word $term) ("Number" $n)) (empty)))))
; Whether a number has room beside the mark of a term's word
(= (registers:halves $n) (if (registers:fits $n) (and (<= -4611686018427387904 $n) (<= $n 4611686018427387903)) False))
(= (registers:word $term)
   (case $term
     (((As Whole $word) $word)
      ((As Both $_term $word) $word)
      ((As Term $_word) (empty))
      (($f $a $b)
       (let* (($operation (registers:operation $f)) ($v (registers:word $a)) ($w (registers:word $b))) ("Compute" $operation $v $w)))
      ($number (if (registers:fits $number) ("Number" (if (== $number 0) ("Zero") $number)) (empty))))))
(= (registers:fits $n)
   (if (== (get-type $n) Number)
       (if (== $n (floor-math $n)) (and (<= -9223372036854775808 $n) (<= $n 9223372036854775807)) False) False))
(= (registers:truth $c)
   (let ($head $parts) (decons-atom $c)
     (if (== $head not) (let* ((($a) $parts) ($t (registers:truth $a))) ("Not" $t))
         (let ($a $b) $parts
           (if (== $head and) (let* (($t (registers:truth $a)) ($u (registers:truth $b))) ("Both" $t $u))
           (if (== $head or) (let* (($t (registers:truth $a)) ($u (registers:truth $b))) ("Either" $t $u))
           (if (== $head ==) (registers:equal $a $b)
               (let* ((($order $x $y) (registers:order $head $a $b)) ($v (registers:word $x)) ($w (registers:word $y))) ("Compare" $order $v $w)))))))))
; A term is a name or a number when their words are the same. Two terms can be equal although
; they stand at different places, so that question is the language's.
(= (registers:equal $a $b)
   (if (or (registers:is-term $a) (registers:is-term $b))
       (if (or (registers:constant $a) (registers:constant $b)) (let* (($v (registers:term-word $a)) ($w (registers:term-word $b))) ("Compare" ("Eq") $v $w)) (empty))
       (let* (($v (registers:word $a)) ($w (registers:word $b))) ("Compare" ("Eq") $v $w))))
(= (registers:is-term $term) (if (registers:is-value $term) (let (As $kind $_word) $term (== $kind Term)) False))
(= (registers:operates $head $count) (and (== $count 2) (or (== $head +) (or (== $head -) (== $head *)))))
(= (registers:operation +) ("Plus"))
(= (registers:operation -) ("Minus"))
(= (registers:operation *) ("Times"))
(= (registers:compares $head) (or (or (== $head ==) (== $head <)) (or (== $head <=) (or (== $head >) (== $head >=)))))
(= (registers:order < $a $b) (("Less") $a $b))
(= (registers:order <= $a $b) (("AtMost") $a $b))
(= (registers:order > $a $b) (("Less") $b $a))
(= (registers:order >= $a $b) (("AtMost") $b $a))

; ---- a command as a kernel ----
; (Entry SIZE SITES): the number of words in an entry of the stack, and the places behind
; calls, each by the path to it.
(= (registers:kernel $size $term)
   (case $term
     ((("Number" $n) (registers:literal $size $n))
      (("Compute" ("Up") $a ("Number" ("Index" ("First")))) (registers:kernel $size $a))
      (("Compute" ("Fetched") $a ("Number" ("Zero"))) (let $place (registers:kernel $size $a) (Get "heap" $place)))
      (("Compute" ("Fetched") $a $n) (let* (($place (registers:kernel $size $a)) ($at (registers:kernel $size $n))) (Get "heap" (Add $place $at))))
      (("Compute" ("Without") $a $n) (let* (($word (registers:kernel $size $a)) ($by (registers:kernel $size $n))) (Shr $word $by)))
      (("Compute" ("Bits") $a $n) (let* (($word (registers:kernel $size $a)) ($mask (registers:kernel $size $n))) (And $word $mask)))
      (("Compute" ("Signed") $a $n) (let* (($word (registers:kernel $size $a)) ($by (registers:kernel $size $n))) (Sar $word $by)))
      (("Compute" ("Marked") $a $n) (let* (($place (registers:kernel $size $a)) ($by (registers:kernel $size $n))) (Add (Shl $place $by) $by)))
      (("Compute" ($operation) $a $b) (registers:applied $size $operation ($a $b)))
      (("Compare" ($order) $a $b) (registers:applied $size $order ($a $b)))
      (("Both" $t $u) (registers:applied $size "And" ($t $u)))
      (("Either" $t $u) (registers:applied $size "Or" ($t $u)))
      (("Not" $t) (let $truth (registers:kernel $size $t) (Eq $truth 0)))
      (("End") (Get "end" 0))
      (("Reach") (Size "heap"))
      (("Ends" $a) (let $word (registers:kernel $size $a) (Put "end" 0 $word)))
      (("Write" $at $a) (let* (($index (registers:kernel $size $at)) ($word (registers:kernel $size $a))) (Put "heap" $index $word)))
      (("Crowded") (Return 3))
      (("Kept" $place) (let $at (registers:at $place) (Get "frame" $at)))
      (("Keep" $place $a) (let* (($at (registers:at $place)) ($word (registers:kernel $size $a))) (Put "frame" $at $word)))
      (("Pushed" $at) (let $index (registers:kernel $size $at) (Get "stack" $index)))
      (("Push" $at $a) (let* (($index (registers:kernel $size $at)) ($word (registers:kernel $size $a))) (Put "stack" $index $word)))
      (("Turns" $c $pause) (let* (($turn (registers:kernel $size $c)) ($end (registers:kernel $size $pause))) (Paid 1 $turn $end)))
      (("Answered") (Return 0))
      (("Paused") (Return 1))
      (("Elsewhere") (Return 2))
      ((idx $n) $term)
      ((binding:scope $body) (let $inner (registers:kernel $size $body) (binding:scope $inner)))
      ($other (let ($label $parts) (decons-atom $other) (registers:applied $size $label $parts))))))
(= (registers:applied $size $label $parts)
   (let* (($head (registers:called $label)) ($all (map-atom $parts $part (registers:kernel $size $part)))) (cons-atom $head $all)))
; Addresses are counted without a check of their own: the access has one.
(= (registers:called $label) (if (== $label "Up") Add (if (== $label "Down") Sub (if (== $label "Within") Ult (str:string->symbol $label)))))
(= (registers:literal (Entry $size $sites) $n)
   (case $n
     ((("Zero") 0) (("One") 1) (("Unit") 1) (("Entry") $size) (("Top") (- $size 1))
      (("NegOne") 18446744073709551615) (("Least") 9223372036854775808)
      (("Single") 1) (("Lowest") 7) (("Three") 3)
      (("Index" $place) (registers:at $place))
      (("Named" $path) (registers:number $path $sites))
      ($_ (if (< $n 0) (+ $n 18446744073709551616) $n)))))
; Each place has a number of its own, from one on: zero is for a call. The path itself
; would do, but a word has no room for a long one.
(= (registers:sites $term $known)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) $known
           (let ($head $parts) (decons-atom $term)
             (if (== $head "Named") (let ($path) $parts (if (registers:among $path $known) $known (cons-atom $path $known)))
                 (registers:sites-of-all $parts $known))))
       $known))
(= (registers:sites-of-all $terms $known)
   (if (== $terms ()) $known
       (let* ((($first $rest) (decons-atom $terms)) ($more (registers:sites $first $known))) (registers:sites-of-all $rest $more))))
(= (registers:among $path $known)
   (if (== $known ()) False (let ($first $rest) (decons-atom $known) (if (== $first $path) True (registers:among $path $rest)))))
(= (registers:number $path $sites)
   (let ($first $rest) (decons-atom $sites) (if (== $first $path) (+ (size-atom $rest) 1) (registers:number $path $rest))))
(= (registers:at $place) (case $place ((("First") 0) (("Next" $before) (let $n (registers:at $before) (+ $n 1))))))
