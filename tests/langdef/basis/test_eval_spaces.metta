; Standalone verification of `langdef/basis/EvalSpaces.module`:
; - `evalc`/2, 2-arg `eval` (`eval-in`), `metta`/3 (`Atom` vs evaluated), and
;   `get-type-space`/2 (intrinsic kinds, direct declarations, arrow calls,
;   ill-typed arrow rejection -> empty, unknown fallback -> `%Undefined%`).
; - Shadowing check: ambient `(= (foo $x) 999)` in `&self` does NOT fire
;   before `(evalc (foo 5) $sp)` or `(get-type-space $sp (foo 5))` runs.
!(import! &self (library gslt_petta))
!(import! &self (library binding))
!(import! &self system)

!(let $m (gslt:to-metta "es" petta "tests/langdef/basis/EvalSpacesPrograms.module" "EvalSpacesWithLet" LNil)
   (gslt:define &self $m))

!(bind! &es-spaces (new-space))
!(bind! &es-seq (new-state 0))
!(bind! &es-pass (new-state 0))

(= (check-eq $name $got $expected)
   (if (binding:same $got $expected)
       (let $_ (change-state! &es-pass (+ (get-state &es-pass) 1))
         (println! (PASS $name)))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

; ---- Integer helpers ----
(= (pos-to-int ("Zero")) 0)
(= (pos-to-int ("Even" $p)) (* 2 (pos-to-int $p)))
(= (pos-to-int ("Odd" $p)) (+ 1 (* 2 (pos-to-int $p))))
(= (z-to-int ("zZero")) 0)
(= (z-to-int ("zPos" $p)) (pos-to-int $p))
(= (z-to-int ("zNeg" $p)) (- 0 (pos-to-int $p)))

(= (int-to-pos $n)
   (if (== $n 0) ("Zero")
       (if (== (% $n 2) 0) ("Even" (int-to-pos (/ $n 2))) ("Odd" (int-to-pos (/ (- $n 1) 2))))))
(= (int-to-z $n)
   (if (== $n 0) ("zZero") (if (> $n 0) ("zPos" (int-to-pos $n)) ("zNeg" (int-to-pos (- 0 $n))))))

(= (to-host $x)
   (if (is-var $x) $x
       (case $x
         ((("True") True)
          (("False") False)
          (("Lit" ("Int" $z)) (z-to-int $z))
          (("Lit" ("Str" $s)) (parse $s))
          (("Lit" ("Symbol" $s)) (parse $s))
          (("Lit" ("Plus")) +)
          (("Lit" ("ArrowSym")) ->)
          (("Lit" ("UndefType")) %Undefined%)
          (("Lit" ("NumberType")) Number)
          (("Lit" ("StringType")) String)
          (("Lit" ("BoolType")) Bool)
          (("Expr" $xs) (to-host-list $xs))
          ($_ $x)))))
(= (to-host-list ("Nil")) ())
(= (to-host-list ("Cons" $h $t)) (cons-atom (to-host $h) (to-host-list $t)))

(= (to-def $x)
   (if (is-var $x) $x
       (if (== $x True) ("True")
           (if (== $x False) ("False")
               (if (== (get-type $x) Number) ("Lit" ("Int" (int-to-z $x)))
                   (if (== (get-type $x) String) ("Lit" ("Str" (repr $x)))
                       (if (== (get-metatype $x) Expression)
                           ("Expr" (to-def-list $x))
                           (case $x
                             ((-> ("Lit" ("ArrowSym")))
                              (%Undefined% ("Lit" ("UndefType")))
                              (Number ("Lit" ("NumberType")))
                              (String ("Lit" ("StringType")))
                              (Bool ("Lit" ("BoolType")))
                              (+ ("Lit" ("Plus")))
                              ($_ ("Lit" ("Symbol" (repr $x)))))))))))))
(= (to-def-list $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs) ("Cons" (to-def $h) (to-def-list $t)))))

; ---- Space hooks ----
(= (find-space $k)
   (let $hits (collapse (match &es-spaces (sp $k $s) $s))
     (if (== $hits ()) none (some (car-atom $hits)))))

(= (ensure-space $k)
   (case (find-space $k)
     (((some $s) $s)
      (none (let* (($s (new-space)) ($_ (add-atom &es-spaces (sp $k $s)))) $s)))))

(= (es:holds $k)
   (case (find-space $k) (((some $s) (copy_term (get-atoms $s))) (none (empty)))))
(= (es:added $k $a)
   (let* (($s (ensure-space $k)) ($_ (add-atom $s $a))) True))
(= (es:removed $k $a) (False))
(= (es:freshSpace ("Nil"))
   (let* (($n (+ 1 (get-state &es-seq)))
          ($_ (change-state! &es-seq $n))
          ($tag (str:concat "&es-" (repr $n)))
          ($k ("Lit" ("Symbol" $tag)))
          ($s (new-space))
          ($_2 (add-atom &es-spaces (sp $k $s))))
     $k))

(= (es:declared $x) (empty))
(= (es:registered $x) (empty))
(= (es:program $u) $u)
(= (es:termRepr $x) (repr (to-host $x)))
(= (es:termRepra $x) (repr (repra (to-host $x))))
(= (es:made ("Nil")) "lam_0")

; ---- EvalSpaces hooks ----
(= (es:isAtomTypeSym ("Lit" ("Symbol" "Atom"))) True)
(= (es:isAtomTypeSym $_) (empty))

(= (es:declaredIn $space $x)
   (case (find-space $space)
     (((some $sp)
       (match $sp ("Expr" ("Cons" ("Lit" ("Symbol" ":")) ("Cons" $subj ("Cons" $ty ("Nil")))))
         (let ($s2 $t2) (copy_term ($subj $ty))
           (let $x $s2 $t2))))
      (none (empty)))))

(= (es:evalInSpace $space $u)
   (case (find-space $space)
     (((some $sp)
       (let* (($tmp (new-space))
              ($_ (collapse (let* (($a (copy_term (get-atoms $sp))) ($ha (to-host $a))) (add-atom $tmp $ha))))
              ($hu (to-host $u))
              ($res (evalc $hu $tmp)))
         (to-def $res)))
      (none $u))))

; Ambient `foo` returning "ambient" (String) in the language (proves shadowing
; does not fire before `evalc` -> 15 or `get-type-space` -> Number!)
(= (es:arity ("Lit" ("Symbol" "foo"))) ("Operand" ("NoMore")))
(= (es:call ("Lit" ("Symbol" "foo")) ("Cons" ("Quote" $x) ("Nil"))) ("Lit" ("Str" "\"ambient\"")))

; ---- Seed target space &sp1 with equations & declarations ----
!(let* (($sp1 (es:freshSpace ("Nil")))
        ($_1 (es:added $sp1 (to-def (quote (= (foo $x) (+ $x 10))))))
        ($_2 (es:added $sp1 (to-def (quote (: foo (-> Number Number))))))
        ($_3 (es:added $sp1 (to-def (quote (: bar (-> Number String))))))
        ($_4 (es:added $sp1 (to-def (quote (: tok MyTok))))))
   (progn
     ; 1. Ambient call (foo 5) returns "ambient"
     (check-eq ambient-foo
       (collapse (es:value ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil"))))))
       (("Lit" ("Str" "\"ambient\""))))
     ; 2. evalc holds (foo 5) unevaluated -> evaluates in &sp1 to 15 (NOT 999!)
     (check-eq evalc-shadowed
       (collapse (es:value ("EvalC" ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))) ("Quote" $sp1))))
       (("Lit" ("Int" (int-to-z 15)))))
     ; 3. evalc with let-bound variable substitutes caller value before entering &sp1
     (check-eq evalc-bound-var
       (collapse (es:value
         ("Bind" ("Lit" ("Int" (int-to-z 7)))
                (binding:scope ("EvalC" ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" (idx 0) ("Nil")))) ("Quote" $sp1))))))
       (("Lit" ("Int" (int-to-z 17)))))
     ; 4. 2-arg eval (EvalIn) evaluates in &sp1 identically
     (check-eq eval-in-shadowed
       (collapse (es:value ("EvalIn" ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))) ("Quote" $sp1))))
       (("Lit" ("Int" (int-to-z 15)))))
     ; 5. metta with Atom returns unevaluated (foo 5) without evaluating in &self or &sp1
     (check-eq metta-atom
       (collapse (es:value ("MettaIn" ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))) ("Lit" ("Symbol" "Atom")) ("Quote" $sp1))))
       (("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil"))))))
     ; 6. metta with %Undefined% evaluates in &sp1 to 15
     (check-eq metta-undef
       (collapse (es:value ("MettaIn" ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))) ("Lit" ("UndefType")) ("Quote" $sp1))))
       (("Lit" ("Int" (int-to-z 15)))))
     ; 7. get-type-space holds (foo 5) unevaluated -> Number (NOT String from "ambient"!)
     (check-eq gts-shadowed-arrow
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Expr" ("Cons" ("Lit" ("Symbol" "foo")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))))))
       (("Lit" ("NumberType"))))
     ; 8. get-type-space well-typed arrow (bar 5) -> String
     (check-eq gts-bar-ok
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Expr" ("Cons" ("Lit" ("Symbol" "bar")) ("Cons" ("Lit" ("Int" (int-to-z 5))) ("Nil")))))))
       (("Lit" ("StringType"))))
     ; 9. get-type-space ill-typed arrow (bar "hi") -> () (empty, NOT %Undefined%!)
     (check-eq gts-bar-bad
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Expr" ("Cons" ("Lit" ("Symbol" "bar")) ("Cons" ("Lit" ("Str" "\"hi\"")) ("Nil")))))))
       ())
     ; 10. get-type-space undeclared expression (unk 1 2) -> %Undefined%
     (check-eq gts-unk-expr
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Expr" ("Cons" ("Lit" ("Symbol" "unk")) ("Cons" ("Lit" ("Int" (int-to-z 1))) ("Cons" ("Lit" ("Int" (int-to-z 2))) ("Nil"))))))))
       (("Lit" ("UndefType"))))
     ; 11. get-type-space direct symbol declaration tok -> MyTok
     (check-eq gts-sym-decl
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Lit" ("Symbol" "tok")))))
       (("Lit" ("Symbol" "MyTok"))))
     ; 12. get-type-space undeclared symbol -> %Undefined%
     (check-eq gts-sym-unk
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Lit" ("Symbol" "missing")))))
       (("Lit" ("UndefType"))))
     ; 13. get-type-space intrinsic Int / Str / Bool
     (check-eq gts-int
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Lit" ("Int" (int-to-z 42))))))
       (("Lit" ("NumberType"))))
     (check-eq gts-str
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("Lit" ("Str" "\"hi\"")))))
       (("Lit" ("StringType"))))
     (check-eq gts-bool
       (collapse (es:value ("GetTypeSpace" ("Quote" $sp1) ("True"))))
       (("Lit" ("BoolType"))))
     ; 14. Pass-count guard (15 checks)
     (check-eq es-total-pass (get-state &es-pass) 15)
     (println! (EVAL_SPACES_PASSED))))
