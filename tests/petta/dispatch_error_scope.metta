; An error raised inside a call dispatched at run time fails that path alone;
; every other alternative of the call remains, in any exploration order.
; Argument errors are outside the dispatch and propagate, and an Error value
; is an answer like any other.

(= (boom) (/ 1 0))

(= (alt-a) (/ 1 0))
(= (alt-a) 1)
(= (alt-a) 2)

(= (alt-b) 1)
(= (alt-b) (/ 1 0))
(= (alt-b) 2)

(= (alt-c) 1)
(= (alt-c) 2)
(= (alt-c) (/ 1 0))

(= (id2 $x) $x)
(= (err-data) (Error a b))
(= (inner-catch) (catch (/ 1 0)))
(= (invoke $f) ($f))

; The raising path fails; the other alternatives remain, whatever the order.
!(let $f alt-a (msort (collapse ($f))))
!(let $f alt-b (msort (collapse ($f))))
!(let $f alt-c (msort (collapse ($f))))

; A body that only raises has no answer.
!(let $f boom (collapse ($f)))

; An error in an argument is outside the dispatch.
!(catch (let $f id2 ($f (/ 1 0))))

; An Error value is data, and a catch inside the body keeps its own scope.
!(let $f err-data (collapse ($f)))
!(let $f inner-catch (collapse ($f)))

; reduce dispatches at run time, written in place or held by a variable.
!(collapse (reduce (boom)))
!(let $e (quote (boom)) (collapse (reduce $e)))

; A list native's element call is a dispatch: a raising condition fails its
; element's test.
!(filter-atom (1 0 2) (|-> ($x) (> (/ 6 $x) 2)))

; A call specialized once its callee is known keeps the handler it had.
!(catch (collapse (let $f (superpose (boom)) (invoke $f))))
!(catch (collapse (invoke boom)))

; A direct call is not a dispatch: its error reaches the catch.
!(catch (collapse (boom)))

; A callable in an argument pattern runs inside the dispatch, before the
; RHS. Specialization must keep that handler, including its dependencies.
(= (pattern-boom (boom)) accepted)
(= (invoke-pattern $f $x) ($f $x))
!(catch (collapse (let $f (superpose (pattern-boom)) ($f $x))))
!(catch (collapse (invoke-pattern pattern-boom $x)))
!(catch (collapse (pattern-boom $x)))

(= (pattern-step $x) $x)
(= (pattern-call (pattern-step $x)) $x)
!(collapse (invoke-pattern pattern-call 7))
!(add-atom &self (= (pattern-step $x) (/ 1 0)))
!(msort (collapse (invoke-pattern pattern-call 7)))

; Static calls over computed values retain their handler boundary when the
; tier hands off; the same callable dispatched dynamically still recovers.
(= (divide-computed $x) (/ 10 (- $x 2)))
(= (sort-computed $x) (msort (+ $x 1)))
(= (dynamic-forward $f $x) (+ 1 ($f $x)))
(= (divide-or-value $x) (divide-computed $x))
(= (divide-or-value $x) 7)
!(catch (collapse (divide-computed 2)))
!(collapse (let $f (superpose (divide-computed)) ($f 2)))
!(catch (collapse (divide-computed 4)))
!(catch (sort-computed 2))
!(collapse (let $f (superpose (sort-computed)) ($f 2)))
!(catch (collapse (dynamic-forward (superpose (divide-or-value)) 2)))
!(catch (sort-atom (collapse (dynamic-forward (superpose (divide-or-value)) 1))))

; An Atom-typed position keeps syntax even during specialization. Mixed
; overloads, one holding the argument and one evaluating it, evaluate it once,
; and the call runs once for its value.
(: syntax-keep (-> Atom %Undefined%))
(= (syntax-keep $x) $x)
(: evaluated-keep (-> %Undefined% %Undefined%))
(= (evaluated-keep $x) $x)
(: mixed-keep (-> Atom %Undefined%))
(: mixed-keep (-> %Undefined% %Undefined%))
(= (mixed-keep $x) $x)
(= (increment $x) (+ $x 1))
(= (fail-in-body $x) (/ $x 0))
(= (hold-syntax $f $x) (syntax-keep ($f $x)))
(= (run-value $f $x) (evaluated-keep ($f $x)))
(= (mixed-use $f $x) (mixed-keep ($f $x)))
!(hold-syntax increment 2)
!(hold-syntax fail-in-body 2)
!(run-value increment 2)
!(catch (collapse (run-value fail-in-body 2)))
!(catch (sort-atom (collapse (mixed-use increment 2))))
!(catch (collapse (mixed-use fail-in-body 2)))

(: map-flat3 (-> Atom %Undefined%))
(= (map-flat3 ($f ())) ())
(= (map-flat3 ($f (cons $x $xs))) (cons ($f $x) (map-flat3 ($f $xs))))
(= (p1 $x) (+ 1 $x))
!(map-flat3 (p1 (1 2)))

; Whatever performs the dispatched operation, its error fails that path: with
; the function handed over, held as a partial application, or applied to each
; element of a list, and wherever in the body the application stands.
(= (some $f $x $y) (superpose (($f $x $y) other)))
(= (some-of $f $x) (superpose (($f $x) other)))
(= (gather $f $x $y) (collapse (superpose (($f $x $y) other))))
(= (choose $f $x $y) (superpose ((case ($f $x $y) (($r (got $r)))) other)))
(= (bound $f $x $y) (superpose ((let $r ($f $x $y) (got $r)) other)))
(= (asked $f $x $y) (superpose ((if ($f $x $y) yes no) other)))
(= (inner $f $x $y) (superpose ((+ 1 ($f $x $y)) other)))
(= (written-sum $x $y) (superpose ((+ $x $y) other)))
(= (formal-of (Error $formal $_context)) $formal)
!(collapse (some + a 1))
!(collapse (some / 1 0))
!(collapse (some % 1 0))
!(collapse (some < a 1))
!(collapse (some max a 1))
!(collapse (some min 1 a))
!(collapse (some min 1 2))
!(collapse (some pow-math a 2))
!(collapse (some-of sqrt-math a))
!(collapse (some-of length a))
!(collapse (some-of length (1 2)))
!(gather + a 1)
!(gather max a 1)
!(gather + 1 1)
!(collapse (choose + a 1))
!(collapse (choose max a 1))
!(collapse (choose + 1 1))
!(collapse (bound + a 1))
!(collapse (bound max a 1))
!(collapse (bound max 2 1))
!(collapse (asked < a 1))
!(collapse (asked < 0 1))
!(collapse (inner + a 1))
!(collapse (inner max a 1))
!(collapse (inner max 1 1))
!(collapse (let $f (+ a) (superpose (($f 1) other))))
!(collapse (let $f (max a) (superpose (($f 1) other))))
!(collapse (map-atom (1 2) (max a)))
!(collapse (map-atom (1 2) (max 1)))
; What the program wrote as a call has no handler of its own.
!(formal-of (catch (written-sum a 1)))
!(collapse (written-sum 1 1))
!(formal-of (catch (superpose ((max a 1) other))))
; The dispatch's own argument and the sum around it are outside it.
!(formal-of (catch (some + (max a 1) 1)))
!(formal-of (catch (+ a (some + 1 1))))

; A head that is an application which waits for more inputs, a lambda, or a
; form that answers one of these or a name, names its function where it is
; written: the call is a direct one, and its error reaches the catch.
(= (over $x $y) (/ $x $y))
(= (ratio $x $y) (/ $x $y))
(= (over3 $x $y $z) (/ $x (* $y $z)))
(= (one-over) (over 1))
(= (written $x) ((over 1) $x))
(= (computed $x) ((one-over) $x))
(= (curried $f $x $y) (($f $x) $y))
(= (with-lambda $x $y) ((|-> ($z) (/ $x $z)) $y))
(one 1)
!(formal-of (catch ((/ 1) 0)))
!(formal-of (catch ((over 1) 0)))
!(formal-of (catch (((over3 1) 2) 0)))
!(formal-of (catch ((over3 1 2) 0)))
!(formal-of (catch ((let $x 1 (over $x)) 0)))
!(formal-of (catch ((let* (($x 1) ($y 2)) (over3 $x $y)) 0)))
!(formal-of (catch ((progn 2 (over 1)) 0)))
!(formal-of (catch ((once over) 1 0)))
!(formal-of (catch ((match &self (one $x) (over $x)) 0)))
!(formal-of (catch (with-lambda 1 0)))
!(formal-of (catch (((|-> ($x $y) (/ $x $y)) 1) 0)))
!(formal-of (catch (written 0)))
!(formal-of (catch (map-atom (1 0) $x ((over 1) $x))))
!(let $c (quote ((over 1) 0)) (formal-of (catch (eval $c))))
; What a call, a choice or a variable gives is known only when it is there.
!(collapse ((one-over) 0))
!(collapse ((id2 (over 1)) 0))
!(collapse ((if True (over 1) (over 2)) 0))
!(msort (collapse ((superpose ((over 1) (+ 2))) 0)))
!(collapse (let $f (over 1) ($f 0)))
!(collapse (computed 0))
!(collapse (curried over 1 0))
; A function of one more number of inputs makes the head a call.
!(add-atom &self (= (over $x) (id2 (over3 1 $x))))
!(collapse (written 0))
!(collapse ((over 1) 0))
!(remove-atom &self (= (over $x) (id2 (over3 1 $x))))
!(formal-of (catch (written 0)))

; A declared function that is called through a value has the handler, too, and
; its arguments are outside it.
(: rate (-> Number Number Number))
(= (rate $x $y) (/ $x $y))
(: share (-> Number Number))
(= (share $x) 5)
(= (share $x) (/ 1 $x))
(= (one-rate) (rate 1))
(= (apply1 $f $x) ($f $x))
!(collapse (let $f rate ($f 1 0)))
!(collapse (let $f (rate 1) ($f 0)))
!(collapse ((one-rate) 0))
!(collapse ((id2 share) 0))
!(collapse (apply1 share 0))
!(collapse (apply1 (rate 1) 0))
!(collapse (map-atom (1 0) (rate 1)))
!(filter-atom (1 0) (|-> ($x) (> (share $x) 0)))
!(collapse (reduce (rate 1 0)))
!(formal-of (catch (let $f share ($f (/ 1 0)))))
!(formal-of (catch ((rate 1) 0)))

; The generator of forall is dispatched at run time, whatever its head, and so
; is an application that reduce is given.
!(forall ((ratio 1) 0) id2)
!(forall ((|-> ($x) (/ 1 $x)) 0) id2)
!(collapse (reduce (ratio 1 0)))
; A form that is taken apart before it runs keeps the errors of its parts.
!(cons (formal-of (catch ((ratio 1) 0))) ())
!(formal-of (catch (progn ((ratio 1) 0) 5)))
!(formal-of (catch ((quote ratio) 1 0)))

; A dispatch keeps its handler when its argument replaces a harmless
; definition by a raising alternative and a second successful one.
(= (replace-in-operand $f $x)
   ($f (let* (($_ (remove-atom &self (= (changing key) former)))
              ($_ (add-atom &self (= (changing key) (/ 1 0))))
              ($_ (add-atom &self (= (changing key) kept)))
              ($_ (add-atom &self (Replacement visited))))
         $x)))
(= (changing key) former)
!(catch (collapse (replace-in-operand changing key)))
!(collapse (match &self (Replacement $v) $v))
