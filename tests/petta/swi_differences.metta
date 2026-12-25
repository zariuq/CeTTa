; Every place where plain PeTTa on CeTTa deliberately answers differently from
; SWI-PeTTa.  Each entry states SWI-PeTTa's answer, the reason CeTTa differs,
; and who decided it when.  CeTTa's answers are pinned in the .expected file,
; so an entry that drifts is noticed; a difference missing from this file is
; found only by running both engines.  SWI-PeTTa's answers are those of the
; in-house snapshot 9b016a39, re-verified 2026-09-29; entry 7's, the
; stable-fixed lines of entry 14, and entries 25 to 28's are those of
; stable-fixed e4e345f (re-verified 2026-11-26), which answers as CeTTa on
; entries 8, 10 and 20; entry 22 gives stable-fixed e4e345f's and upstream
; stable 76ae601's.  An entry leaves this file only when the two engines
; agree, and keeps its number.

(= (twice $x) (* 2 $x))
(= (alt-a) (/ 1 0))
(= (alt-a) 1)
(= (alt-a) 2)
(= (alt-b) 1)
(= (alt-b) (/ 1 0))
(= (alt-b) 2)
; 1. An error inside a run-time dispatch fails that path alone, whatever the
;    exploration order.  SWI-PeTTa's catch discards the alternatives after the
;    raising one, so its answer depends on the order: () here.
;    Decided: Zar, 2026-09-26 (goal.md §1.8, settled).
!(let $f alt-a (msort (collapse ($f))))
; SWI-PeTTa: (1)
!(let $f alt-b (msort (collapse ($f))))
; 2. Withdrawn 2026-11-29: a dispatch keeps its handler when its caller is
;    specialized in both engines.  The in-house snapshot 9b016a39's
;    specializer dropped it; stable-fixed e4e345f and upstream stable 76ae601
;    answer () as CeTTa does.  The handler's scope is pinned in
;    dispatch_error_scope.metta.
; 3. `let` and `let*` reached at run time are data, as `if`, `case` and `quote`
;    are in both engines, and running the data later runs the binding.
;    SWI-PeTTa registers them as functions without defining one, so it
;    returns a partial, which `eval` leaves as it is: (partial let ($_0 1 2)),
;    (partial let* ((($_0 1)) 2)), and the partial again under eval.  Only a
;    `let` equation taking more arguments, defined later, completes it:
;    (user a b c d) in the last query, where the data here stays data.
;    A program that defines `let` equations beforehand gets its function at
;    run time in both engines (runtime_program_functions.metta).
;    Decided: Zar, 2026-09-26 17:50 (goal.md §5).
!(let $f let ($f $y 1 2))
!(let $f let* ($f (($y 1)) 2))
!(let $f let (let $p ($f $y 1 2) (eval $p)))
!(let $f let (let $p ($f a b c) (progn (add-atom &self (= (let $a $b $c $d) (user $a $b $c $d))) ($p d))))
; 4. Withdrawn 2026-11-29: an import invalidates the specializations of its
;    space in both engines, so a specialized function sees equations
;    imported after it.  The in-house snapshot 9b016a39 kept the stale
;    specialization; stable-fixed e4e345f and upstream stable 76ae601 answer
;    (1 (extra 1)) after the import, as CeTTa does.  Pinned in
;    specialization_after_import.metta.
; 5. Retired 2026-11-04: data spelled `(cons h t)` is data in both engines.
;    `cons` is a constructor: code builds and splits list cells, a stored
;    `(cons a (cons b nil))` is a three-element expression whose head is
;    `cons`, and `nil` is a symbol, not the empty list.  Decided by Zar
;    (11/04: "do the swi one. It's a bit more homoiconic"); the answers are
;    gated in tier_spelled_cells on both routes.
; 6. Retired 2026-09-29: the pinned reference compares numbers by exact
;    value too, so (== 3 3.0) is true and (!= 3 3.0) false in both engines.
;    Recorded 2026-09-27 against revision ae66fa8e; retired by Oruži on
;    re-verifying every entry against the pinned snapshot.

; 7. `new-space` makes a fresh space with a generated name: it prints as
;    &space(N), its metatype is Symbol, and typed calls take it as one, as in
;    SWI-PeTTa.  The name is the space's identity, not its text.  Text that
;    spells it again, built or read, is an ordinary symbol: it names a space
;    of its own once written to and never reaches the generated one.  A
;    program reaches a space only through a name it was given, so a space no
;    value holds is collected without any answer showing it.  SWI-PeTTa's
;    names are text, so its spelled text reaches the space, which persists.
; SWI-PeTTa: (1)
!(let* (($s (new-space)) ($_ (add-atom $s (atom 1))) ($t (repr $s))
        ($spelled (atom_concat $t "")))
   (collapse (match $spelled (atom $x) $x)))
; 8. An `if` whose branch has goals and a variable for its value keeps that
;    variable to the branch.  SWI-PeTTa's translator unifies the `if`'s output
;    with the variable itself, so the other branch's value must equal it too:
;    `(pick 20)` below must return 1 there, and the query has no answer.
;    A branch with no goals keeps them apart in both engines.
;    Decided: Zar, 2026-09-27, as a bug of SWI-PeTTa's translator.
(= (seven) 7)
(= (pick $h) (if (> $h 10) (let $c (seven) $h) (pick 20)))
; SWI-PeTTa: ()
; stable-fixed e4e345f: as CeTTa
!(collapse (pick 1))
; 9. Retired 2026-09-29: variable spelling is not observable, in answers or
;    inside strings (Zar), so CeTTa's $V0 and SWI-PeTTa's $_0 name the same
;    answer. Recorded 2026-09-28; retired by Oruži on that decision.
; 10. A forward declaration does not provide an equation to execute before
;     that equation is installed. Preserve the unknown expression, then use
;     the equation once it is present. SWI-PeTTa 9b016a39 predeclares the
;     function but aborts the first query with Unknown procedure, exit 2.
;     Decided: Zar, 2026-09-28, as a reference bug under the rule that unknown
;     expressions remain uninterpreted. Normal forward references after the
;     definitions are installed agree in both engines.
; stable-fixed e4e345f: as CeTTa
(= (before-install) (installed-later 5))
!(before-install)
(= (installed-later $n) (+ $n 1))
!(before-install)
; 11. A binding that would make a term cyclic has no answer: unification
;     checks, as it binds a variable, that the variable does not occur in
;     its value.  SWI-PeTTa runs with occurs_check=false and builds the
;     rational tree, so the query below answers there.  CeTTa reads a
;     cyclic term that arrives from Prolog as the term it is, but its own
;     bindings keep terms finite (swi_differences_prolog.metta).
;     Recorded: Oruži, 2026-09-29 (the check at the bind dates from
;     2026-09-22).  The contract is Zar's to set.
; SWI-PeTTa: done
!(let $x (f $x) done)
; 12. and 13., on cyclic terms SWI's unification builds, are in
;     swi_differences_prolog.metta.
; 14. A call uses the declarations present when it starts, including a
;     call whose head is resolved from a variable. SWI's translated caller
;     retains its earlier argument/guard plan: a later direct call sees
;     only the first signature here, so it rejects a value of the second
;     one, while eval at the same point sees both. A let-bound head can
;     omit the declaration's guards entirely in SWI.
;     These are reference translation bugs; refreshing the call plan on
;     declaration-generation changes is a repair candidate.
;     Decided: Zar, 2026-10-01, preserve live declarations.
(: visibility-a VisibilityA)
(: visibility-b VisibilityB)
(: visibility-f (-> VisibilityA %Undefined%))
(= (visibility-f $x) (Visible $x))
(= (visibility-caller)
   (progn (add-atom &self (: visibility-f (-> VisibilityB %Undefined%)))
          (collapse (visibility-f visibility-b))))
; SWI-PeTTa stable-fixed e4e345f: ()
!(visibility-caller)
; SWI-PeTTa, both qualified pins: ((Visible rejected))
!(let $f visibility-f (collapse ($f rejected)))
(: visibility-raw (-> Atom %Undefined%))
(= (visibility-raw $x) (Raw $x))
; SWI-PeTTa, both qualified pins: (Raw 3)
!(let $f visibility-raw ($f (+ 1 2)))
; A head held by a variable or a parameter, foldl's step included, also
; meets the declaration's result check.  Stable-fixed SWI-PeTTa c3adb86
; (2026-11-05) answers the unchecked result on these routes, while the
; direct call (visibility-step 1 0) answers nothing in both engines.
(: visibility-step (-> Number Number Number))
(= (visibility-step $item $acc) rejected)
(= (visibility-apply $f $a $b) ($f $a $b))
; SWI-PeTTa stable-fixed c3adb86 and e4e345f: (rejected)
!(collapse (let $f visibility-step ($f 1 0)))
; SWI-PeTTa stable-fixed c3adb86 and e4e345f: (rejected)
!(collapse (visibility-apply visibility-step 1 0))
; SWI-PeTTa stable-fixed c3adb86 and e4e345f: (rejected)
!(collapse (foldl visibility-step (1) 0))
; 15. Atoms that repeat one declaration are one declaration.  A call answers
;     once for them in both implementations; SWI's get-type lists every atom,
;     CeTTa's lists the declaration once, so the version a typed relation
;     keeps does not depend on a repeated atom.
;     Decided: Zar, 2026-11-05 ("duplicated declarations should probably be
;     idempotent. Different declarations are another matter").
(: repeated-atom (-> Number Number))
(: repeated-atom (-> Number Number))
; SWI-PeTTa: ((-> Number Number) (-> Number Number))
!(collapse (get-type repeated-atom))
; 16. The atom -inf is the constant minus infinity, the dual of inf: the
;     identity of max, as inf is of min.  SWI-PeTTa's reader leaves it an
;     atom its arithmetic evaluator rejects ('-inf'/0 is not a function), an
;     accident no program relies on.
;     Decided: Zar, 2026-11-06 ("we should not treat stupid conformance to
;     every silly edge case almost no one writes programs over").
; SWI-PeTTa: an evaluation error for each
!(min -inf 1)
!(max -inf 1)
!(< -inf 1)
; 17. min and max select one of their operands by the numeric value it
;     stands for: a constant stays itself, integers and floats compare
;     exactly, a NaN operand propagates, and on a tie min answers its first
;     operand and max its second, so (min a b) and (max a b) are a stable
;     sort of a and b by value: by what the operands stand for, not by the
;     standard order of terms, which orders terms without evaluating them (a
;     constant is a symbol there, and 1.0 stands before 1).  SWI-PeTTa
;     computes them as arithmetic (R is min(A,B)): a constant becomes its
;     float, and a tie of an integer and a float is the float for both.
;     Decided: Zar, 2026-11-06 ("(== pi (min pi 4)) --> false ... We must
;     dynamically maintain our living petta specs and divergence graph"),
;     and 2026-11-22 ("committed is best").
; SWI-PeTTa: 3.141592653589793, false, 2.0, 2.0
!(min pi 4)
!(== pi (min pi 4))
!(min 2 2.0)
!(max 2.0 2)
; 18. A constructor field declared _ is unchecked by get-type, as one
;     declared %Undefined% is, and as an argument declared _ is unguarded in
;     a typed call: _ reads the same to the call protocol and to the type
;     relation.  SWI-PeTTa's get-type reads it there as the type named _, so
;     only a value declared _ fills the field, and (LooseBox "w") is typed by
;     its tuple alone.  The reference's own comment on that check reads "As in
;     typed calls, an argument declared %Undefined% is not checked", and its
;     typed calls leave _ unguarded as they leave %Undefined%; the check tests
;     %Undefined% alone.  Decided by the coherence rule (Zar, 2026-11-06).
; SWI-PeTTa: ((-> _ LooseBoxT) String), ()
(: LooseBoxT Type)
(: LooseBox (-> _ LooseBoxT))
(: loose-size (-> LooseBoxT Number))
(= (loose-size (LooseBox $x)) 1)
!(get-type (LooseBox "w"))
!(collapse (loose-size (LooseBox "w")))
; 19. Every tabled declaration holds for its relation, whatever relations are
;     declared after it: declarations of distinct relations commute, and a
;     tabled relation answers each distinct answer of its least fixed point
;     once.  SWI-PeTTa's lib_tabling loads each declaration from one source
;     named user, so a later declaration replaces the earlier table and dt-t
;     runs untabled, answering once per derivation (z = c1 and z = c0).
;     Decided by the coherence rule (2026-11-06); upstream repair candidate:
;     load each declaration from its own source.
; SWI-PeTTa: true, true, true, (true true)
!(import! &self (library lib_tabling))
!(tabled (dt-t $x $y))
!(tabled (dt-i $x $y))
(= (dt-p c0 c1) True)
(= (dt-p c1 c1) True)
(= (dt-t $x $y) (let True (dt-i $x $z) (dt-i $z $y)))
(= (dt-i $x $y) (dt-t $y $x))
(= (dt-i $x $y) (dt-p $y $x))
!(collapse (dt-t c1 c0))
; 20. A conjunctive match answers from its space as the space stood when the
;     match was called, whatever its answers add or remove: its answers are
;     the join of its patterns over the atoms present at the call, so they
;     do not depend on the order the atoms were stored in, and atoms never in
;     the space together do not answer.  SWI-PeTTa reads each later pattern
;     when the search reaches it: one application of the two-hop rule below,
;     the edges stored backwards, also adds (edge a d) from an edge it has
;     just added, and the second match answers b from (right b), added after
;     (left b) was removed.  Logged as a known divergence whether or not the
;     reference is repaired (Zar, 2026-11-12).
; SWI-PeTTa: (true true true), ((a b) (a c) (a d) (b c) (b d) (c d)), (a b)
; stable-fixed e4e345f: as CeTTa
!(bind! &diff20 (new-space))
!(add-atom &diff20 (edge c d))
!(add-atom &diff20 (edge b c))
!(add-atom &diff20 (edge a b))
!(collapse (match &diff20 (, (edge $x $y) (edge $y $z))
             (add-atom &diff20 (edge $x $z))))
!(sort-atom (collapse (match &diff20 (edge $x $y) ($x $y))))
!(bind! &diff20-times (new-space))
!(add-atom &diff20-times (left a))
!(add-atom &diff20-times (left b))
!(add-atom &diff20-times (right a))
!(sort-atom (collapse
  (let $answer (match &diff20-times (, (left $x) (right $x)) $x)
    (let $gone (remove-atom &diff20-times (left b))
      (let $new (add-atom &diff20-times (right b)) $answer)))))
; 21. Withdrawn 2026-11-19, the day it was written: it was measured on an old
;     stable-fixed export (c3adb86), and the reference's head has no such
;     difference.
; 22. A program is read when it is used: an occurrence is decided when it is
;     reached, against the function definitions present then, so a head
;     symbol that gains a function definition while a query, an equation's
;     body or a lambda's body runs is called by the next occurrence that
;     reaches it.  A call already entered keeps the alternatives it selected.
;     This is the intended PeTTa semantics (P-DEF-4 and [DIFF-22] of the PeTTa
;     spec).  SWI-PeTTa reads the program at the grain stock SWI-Prolog
;     allows: at best a call runs the program as it stood when the call was
;     entered (SWI-Prolog's logical update view), and upstream stable 76ae601
;     translates each function definition once and keeps that translation.
;     Stable-fixed e4e345f keeps the decisions a unit (a query, an equation's
;     body, a lambda's body) made when it was translated: an occurrence
;     translated as data stays data in that unit after add-atom defines its
;     head, and `eval` translates its operand when it runs.  An edit to a
;     function definition, a declaration or a translator rule translates
;     again the stored clauses whose recorded decisions it changes, and a
;     lambda entered after the edit is translated then.  Its README's example
;     of this staging is the corpus program callquoteevalreduce, a recorded
;     difference under this entry.
;     Decided: Zar, 2026-11-19 (an occurrence is decided when it is reached)
;     and 2026-11-26 ("This is what SWI-PeTTa SHOULD be, but the real
;     SWI-PeTTa matches the limitations of SWI-Prolog").
;     Answers of stable-fixed e4e345f on SWI-Prolog main-fixed 34f4339 and of
;     upstream stable 76ae601 on stock SWI-Prolog 10.1.9:
(= (reading-caller) (reading-late 1))
; SWI-PeTTa stable-fixed e4e345f: (reading-late 1); upstream: (reading-late 1)
!(let $u (add-atom &self (= (reading-late $x) (reading-called $x))) (reading-late 1))
; SWI-PeTTa stable-fixed e4e345f: (reading-called 1); upstream: (reading-late 1)
!(reading-caller)
; SWI-PeTTa stable-fixed e4e345f and upstream: (reading-called 2)
!(let $u (add-atom &self (= (reading-eval $x) (reading-called $x)))
   (eval (reading-eval 2)))
(= (reading-body)
   (let $u (add-atom &self (= (reading-in-body $x) (reading-called $x)))
     (reading-in-body 3)))
; SWI-PeTTa stable-fixed e4e345f and upstream: (reading-in-body 3)
!(reading-body)
; SWI-PeTTa stable-fixed e4e345f and upstream: (reading-in-lambda 4)
!((|-> () (let $u (add-atom &self (= (reading-in-lambda $x) (reading-called $x)))
            (reading-in-lambda 4))))
; SWI-PeTTa stable-fixed e4e345f: (reading-called 5); upstream: (reading-wrapped 5)
!(let $u (add-atom &self (= (reading-wrapped $x) (reading-called $x)))
   ((|-> () (reading-wrapped 5))))
;     A tabled relation's call reads the program too: a table computed before
;     a clause was added answers no later call.  Both SWI-PeTTa lines keep a
;     completed table until table control clears it (SWI-Prolog's tables are
;     not incremental), so the call reached after the addition replays it.
(= (reading-tabled $x) (reading-direct $x))
!(tabled (reading-tabled $x))
!(collapse (reading-tabled 6))
; SWI-PeTTa stable-fixed e4e345f and upstream: ((reading-direct 6))
!(let $u (add-atom &self (= (reading-tabled $x) (reading-called $x)))
   (sort-atom (collapse (reading-tabled 6))))
;     The body of an alternative a call keeps pending is decided when the
;     call resumes it, here after the consumer of the first answer has added
;     a marker and defined reading-resumed.  Both read the marker; SWI-PeTTa
;     keeps the translation of (reading-resumed a) it made when the call was
;     entered, while CeTTa decides it when the pending body is resumed.
!(bind! &reading-seen (new-space))
(= (reading-probe) (quote editor))
(= (reading-probe)
   (let* (($_ (println! entered-second))
          ($marker (collapse (match &reading-seen marker found))))
         (pair $marker (reading-resumed a))))
; SWI-PeTTa stable-fixed e4e345f: (observed (changed (pair (found) (reading-resumed a))))
!(observed (collapse (let $v (reading-probe)
   (if (== $v editor)
       (let* (($_ (println! consuming-first))
              ($_ (add-atom &reading-seen marker))
              ($_ (add-atom &self (= (reading-resumed $x) (reading-called $x)))))
             changed)
       $v))))
!(fresh (collapse (reading-probe)))
; 23. pow-math keeps floating-point arithmetic in floats whenever either
;     operand is a float, while exact integer/rational powers stay exact
;     (so (pow-math 2 0) is 1, while (pow-math 2.718281828459045 0.0),
;     (pow-math 2.5 0), (pow-math 1 2.5) and (pow-math 0 0.5) are floats).
;     SWI-Prolog's non-ISO ** returns integer 1 for any zero exponent and
;     for integer base 1, and integer 0 for integer base 0 with positive
;     float exponent, downcasting float expressions such as (math:exp 0.0)
;     to an integer.
;     Decided: Zar, 2026-11-06 ("we should not treat stupid conformance to
;     every silly edge case almost no one writes programs over") and
;     2026-11-22 ("swipl handles float vs int in weird, stupid ways that make
;     for less correct math").
; SWI-PeTTa: 1, 1, 1, 0, 1
!(pow-math 2.718281828459045 0.0)
!(pow-math 2.5 0)
!(pow-math 1 2.5)
!(pow-math 0 0.5)
!(pow-math 2 0)
; 24. -0.0 has the value of 0 and 0.0, so in min and max it ties them and
;     the tie decides as in entry 17: min answers its first operand, max its
;     second.  SWI-PeTTa's arithmetic puts -0.0 below 0 and 0.0 (min answers
;     -0.0, max the other); SWI-PeTTa's answers are SWI-Prolog's own min and
;     max, which it calls (checked 2026-11-22).  This is a rule of the
;     numeric selections alone: the standard order of terms (msort, sort,
;     @< and the rest) is SWI's, a float before an integer of equal value
;     and -0.0 before 0.0, as a total order on terms must tell apart terms
;     that are not identical.
;     Decided: Zar, 2026-11-22 ("committed is best").
; SWI-PeTTa: -0.0, 0.0, -0.0, 0
!(min 0.0 -0.0)
!(max 0.0 -0.0)
!(min 0 -0.0)
!(max 0 -0.0)
; 25. () is the empty expression, not a space: a space operation whose
;     operand is () raises the term it raises for any expression that names
;     no space, (Error (type_error atom ()) (context (: system (/ =.. 2)) _))
;     for an expression to add, remove or match and current_predicate/1's
;     term for get-atoms, and is-space () is false in both engines.
;     SWI-PeTTa keeps a space's atoms under predicates named after the
;     operand, and () is SWI-Prolog's [], an atom =../2 takes as a name: it
;     adds, matches, gets and removes expressions under (), and refuses only
;     an atom that is no expression, with (type_error atom ()), as CeTTa does.
;     Decided 2026-11-26 by P-ERR-5's law: a space operand is a symbol.
; SWI-PeTTa: true, (1), ((unit-item 1)), true
!(catch (add-atom () (unit-item 1)))
!(catch (collapse (match () (unit-item $x) $x)))
!(catch (collapse (get-atoms ())))
!(catch (remove-atom () (unit-item 1)))
; 26. static-import! of an operand that names no space is in
;     swi_differences_prolog.metta: it needs lib_import's Prolog.
; 27. import! refuses a destination that names no space once the document is
;     found and read, before any of the document runs: it raises add-atom's
;     term for the document's first atom, an expression (P-ERR-5), so a
;     refused import has no effects, whether or not the document holds an
;     atom.  SWI-PeTTa loads the document into the operand and meets the
;     operand only at the first atom it adds: the queries before that atom
;     have run when it raises, and a document that holds no atom loads, its
;     queries run, and the import answers true.  Both read the whole
;     document first, so one that does not read raises its syntax error
;     whatever the destination.
;     Decided 2026-11-26 by P-ERR-5's law: a refused write has no effects.
; SWI-PeTTa: (import-ran queries-first) printed, then the same error;
; (import-ran queries-only) printed, then true
!(catch (import! 42 lib/import_queries_first))
!(catch (import! (, &a &b) lib/import_queries_only))
; 28. A partial value keeps the type evidence of the arguments it has taken,
;     and a completion reached by a dispatch decided at run time continues
;     the partial's typed call from that evidence: the taken arguments are
;     not checked again, and the later ones are checked against it.  So a
;     completion does not change when a taken argument's declaration changes
;     after the partial was made, and every dispatch answers as the written
;     partial head it stands for (P-TYPE-8).  SWI-PeTTa's run-time dispatch
;     reads no declaration (entry 14), so it completes both partials below;
;     its eval translates the call it is given as written, checking the taken
;     argument again against the declarations of the moment, so there it
;     refuses the first and completes the second.
;     Decided: P-TYPE-8 (Zar, 2026-10-01); the evidence's lifetime is the
;     spec's classification of typed_partial_arguments (2026-11-26).
(: ev-mark A)
(: ev-witness A)
(: ev-three (-> $t $t Number Number))
(= (ev-three $x $y $n) 9)
; SWI-PeTTa stable-fixed e4e345f: (9)
!(collapse (let $p (ev-three ev-mark)
  (let $_ (remove-atom &self (: ev-mark A)) ($p ev-witness 0))))
!(add-atom &self (: ev-mark A))
; SWI-PeTTa stable-fixed e4e345f: (9)
!(collapse (let $p (ev-three ev-late)
  (let $_ (add-atom &self (: ev-late A)) ($p ev-witness 0))))
!(remove-atom &self (: ev-late A))
; SWI-PeTTa stable-fixed e4e345f: ()
!(collapse (let $p (ev-three ev-mark)
  (let $_ (remove-atom &self (: ev-mark A)) (eval ($p ev-witness 0)))))
!(add-atom &self (: ev-mark A))
; SWI-PeTTa stable-fixed e4e345f: (9)
!(collapse (let $p (ev-three ev-late)
  (let $_ (add-atom &self (: ev-late A)) (eval ($p ev-witness 0)))))
; 29. An equation defines its function in the space that holds it: a call
;     evaluated in &self runs &self's equations, and an equation added to
;     any other space is that space's, read by match there and run where
;     that space is the evaluation's context (eval_in_space.metta).  A
;     write changes the space it names and no other, so writing equations
;     into a named or a new space never changes what the program's own calls
;     do, and a module instance or a sealed head keeps its functions as they
;     stand.  SWI-PeTTa keeps every function as one global Prolog predicate:
;     an equation added to any space defines its function for every call,
;     and adds alternatives to a function &self defines.
;     Decided 2026-11-29 by the definition entries (P-DEF-1, P-DEF-4: a
;     definition is an equation of the program, &self) and the spaces' law:
;     a write changes the space it names (P-SPACE-4, P-SPACE-5).
; SWI-PeTTa: true, (3), (3), true, (7 8)
!(add-atom &diff29 (= (diff29-f $x) 3))
!(collapse (diff29-f 5))
!(collapse (match &diff29 (= (diff29-f $x) $y) $y))
(= (diff29-h $x) 7)
!(add-atom &diff29-more (= (diff29-h $x) 8))
!(sort-atom (collapse (diff29-h 1)))
; 30. When the Range of term_hash/3 is below one, the error names the Range,
;     the operand at fault.  SWI-Prolog names the Depth in its place.
;     Decided 2026-11-22, with the native term_hash.
; SWI-PeTTa: (Error (domain_error not_less_than_one 7) (context (: system (/ term_hash 4)) $V0))
!(catch (term_hash foo 7 0))

; 31. A head whose last equation is removed is data, as a head that never had
;     one is: how many arguments a function takes is a fact of its equations.
;     SWI-PeTTa keeps that number in a table that a removal leaves as it is,
;     so a call with too few arguments stays a partial value of a function
;     without clauses, while one with enough of them is data, as here.
;     Decided 2026-12-25 by the definition entries (P-DEF-1, P-DEF-4: a
;     definition is an equation of the program, &self).
; SWI-PeTTa: (partial diff30-f (2)), true, (partial diff30-f (2)), (diff30-f 2 3 4)
(= (diff30-f $x $y $z) 1)
!(diff30-f 2)
!(remove-atom &self (= (diff30-f $x $y $z) 1))
!(diff30-f 2)
!(diff30-f 2 3 4)
; 32. A quote in the pattern of an equation or of a case arm keeps what it
;     quotes, as it does everywhere else: a call inside it is met by the same
;     call, and its variables take that call's arguments.  SWI-PeTTa runs the
;     call when it reaches the pattern: the pattern below is (quote 2) there,
;     and a call with a variable raises an error.
;     Decided 2026-12-25 by the rule of quote: what is quoted is data.
; SWI-PeTTa: (), (kept), and an instantiation_error
(= (diff31-f (quote (max 1 2))) kept)
!(collapse (diff31-f (quote (quote (max 1 2)))))
!(collapse (diff31-f (quote (quote 2))))
!(case (quote (quote (max 1 2))) (((quote (max $x $y)) ($x $y)) ($_ other)))
; 33. foldl and maplist with a name that is no function build data, as
;     foldl-atom and map-atom do in both engines.  SWI-PeTTa hands the name
;     to Prolog's foldl/4 and maplist/3, which raise (existence_error
;     procedure ..) for it.
;     Decided 2026-12-25 by the rule of data: a call whose head no equation
;     defines is the expression it is.
; SWI-PeTTa: an existence_error for both
!(foldl diff32-pair (1 2) 0)
!(maplist diff32-pair (1 2))
; 34. index-atom with an unknown index and a list whose end is unknown is not
;     evaluated.  SWI-PeTTa's nth0/3 answers without end, each index of the
;     elements known and then each index of every longer list.  With the
;     index or the end known, both answer alike.
;     Decided 2026-12-25: a question that is left as it stands is no answer.
; SWI-PeTTa: (0 a), (0 a), ((0 a) (1 b))
!(once (let $e (index-atom (cons a $o) $i) (found $i $e)))
!(let $e (index-atom (cons a $o) 0) (0 $e))
!(collapse (let $e (index-atom (a b) $i) ($i $e)))
