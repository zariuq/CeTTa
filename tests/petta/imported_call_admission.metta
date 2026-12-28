; Check a prefix before the first full call has loaded the predicate.
; The held argument must not print, even through a variable head.
!(import_prolog_function delete)
(: delete (-> Atom Atom Expression))
!(TooMany (collapse (catch (delete (a b) a c))))
!(Cold (collapse (delete (progn (println! unexpected) (+ 1 2)))))
!(Held (collapse (let $f delete ($f (+ 1 2)))))
!(Loaded (collapse (delete (+ 1 2) 1)))
!(Warm (collapse (delete (progn (println! unexpected) (+ 1 2)))))

; Loading one predicate must not hide another arity of the same name.
!(import_prolog_function nth0)
(: nth0 (-> Number Expression Number))
(: nth0 (-> Number Expression Number Expression))
!(TooManyRows (collapse (catch (nth0 0 (a b) a extra))))
!(ColdInput (collapse (catch (nth0 "wrong"))))
!(Read (collapse (nth0 0 (10 20))))
!(WarmInput (collapse (catch (nth0 "wrong"))))
!(OtherArity (collapse (nth0 1 (10 20 30) 20)))

; Importing a name with no predicate leaves its arities open. An equation
; can supply one, and an excessive application must then be refused.
!(import_prolog_function named_no_predicate)
!(Open (collapse (named_no_predicate x)))
!(import_prolog_function named_by_equation)
(= (named_by_equation $n) (+ 10 $n))
!(Defined (collapse (named_by_equation 1)))
!(Excess (collapse (catch (named_by_equation 1 2))))

; A declaration can arrive on either side of an import. A name with
; a declaration alone still has no implementation.
!(import! &self (library lib_import))
(: libpl_opaque_head (-> Expression Number))
!(Before (libpl_opaque_head (marker)))
!(Unknown (collapse (let $f libpl_opaque_head ($f (+ 1 2)))))
!(import_prolog_functions_from_file "tests/petta/libpl_call_plan_fixture.pl"
    (libpl_opaque_head libpl_phase_value libpl_opaque_cons libpl_opaque_tail
     libpl_opaque_size libpl_choices libpl_call_count libpl_slots))
(: libpl_phase_value (-> Number))
(: libpl_opaque_size (-> Number Number))
(: libpl_opaque_cons (-> Number Expression Expression))
(: libpl_opaque_tail (-> Atom Expression))

; Guard the inputs before invoking the predicate and its outputs afterwards.
!(Good (collapse (libpl_opaque_head (cons 42 ()))))
!(Bad (collapse (catch (libpl_opaque_head ("bad")))))
!(Input (collapse (catch (libpl_opaque_size (1 2)))))
!(Zero (collapse (catch (libpl_phase_value))))

; The callee keeps its declarations through a variable and a partial value.
!(Dynamic (collapse (catch (let $f libpl_opaque_head ($f ("bad"))))))
!(Captured (collapse (catch (let $f (libpl_opaque_cons "bad") accepted))))
!(Complete (collapse (let $f (libpl_opaque_cons 2) ($f (3)))))
!(Nested (collapse (catch ((libpl_opaque_cons "bad") ()))))
!(Computed (collapse (libpl_opaque_cons (+ 1 2) (cons 4 ()))))
!(Held (collapse (libpl_opaque_tail (cons 4 ()))))
!(HeldByName (collapse (let $f libpl_opaque_tail ($f (cons 4 ())))))

; An input refusal stops the remaining arguments. With several declarations
; the callee and its operands still run once, and each answer is checked
; against the declarations left by that call.
!(Early (collapse (catch (libpl_opaque_cons "bad" (let $_ (add-atom &effects later) ())))))
!(Later (collapse (match &effects later later)))
(: libpl_choices (-> Number Number))
(: libpl_choices (-> Number String))
(: libpl_choices (-> String Expression))
!(Numeric (collapse (libpl_choices (let $_ (add-atom &log seen) 1))))
!(Ran (collapse (match &log seen seen)))
!(Calls (libpl_call_count))
!(Text (collapse (libpl_choices "a")))
!(Several (collapse (libpl_choices (superpose (1 "a" 2)))))
!(Total (libpl_call_count))

; This predicate has one or three inputs. The first call has no arrow
; at its arity. After a unary declaration, the longer arrow cannot
; admit a number as a complete unary call.
(: libpl_slots (-> Number String Atom Expression))
!(Fallback (collapse (libpl_slots (cons z ()))))
(: libpl_slots (-> String Expression))
!(Unary (collapse (libpl_slots "a")))
!(UnaryBad (collapse (catch (libpl_slots (+ 1 2)))))
!(Long (collapse (libpl_slots (+ 1 2) "a" (+ 3 4))))
!(Over (collapse (catch (libpl_slots 3 "a" 4 5))))

; Partial applications keep their evidence and the last argument's
; demand through both a written head and a run-time dispatch.
(= (via-name $f) ($f 3 "a" (+ 3 4)))
(= (via-body $x) ((let $z $x (libpl_slots $z "a")) (+ 3 4)))
!(Parameter (collapse (via-name libpl_slots)))
!(InBody (collapse (via-body 3)))
!(ThroughForm (collapse ((let $x 3 (libpl_slots $x "a")) (+ 3 4))))
!(ThroughValue (collapse (let $p (libpl_slots 3 "a") ($p (+ 3 4)))))
!(BadPrefix (collapse (catch (let $p (libpl_slots 3 4) accepted))))

; The last input shares its type with the second input of this arrow.
; The contract profile leaves bare type variables unchecked.
(: libpl_slots (-> String $t $t Expression))
!(Shared (collapse ((libpl_slots "pair" 3) (superpose (4 "four" 5)))))

; A declaration alone cannot make a binary function unary. Either
; arrow can accept a prefix, but only the binary one can complete it.
(: libpl_opaque_cons (-> String Number))
!(Prefix (collapse (let $p (libpl_opaque_cons "ok") accepted)))
!(Longer (collapse (let $p (libpl_opaque_cons 7) ($p (3)))))
!(Shorter (collapse (catch ((libpl_opaque_cons "ok") (3)))))

; The final result must satisfy the arrow that accepted this prefix.
(: libpl_opaque_cons (-> String Expression Number))
!(Final (collapse ((libpl_opaque_cons (superpose (7 "s"))) (3))))
