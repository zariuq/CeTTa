; --lang petta --no-results tests/tcalc/guest_form_plan.metta MODE
; MODE is original, source, table, overlap, or special.
;
; Independent experiment on the form judgment of PeTTa.Language. This
; inspects one open call in the lowered clauses. It does not claim that
; the entire language has been admitted or that the guest loader uses
; this plan. Both mutations of the semantics and mutations of unrelated
; compiler hints are tested against the same executable observation.
!(import! &self "../../lib/metta_il.metta")
!(import! &self fs)
!(import! &self system)

; In a free constructor signature, differing fixed heads or arities
; prove disjointness. A specific pattern, e.g. if true, is a possible
; competitor at a symbolic slot, even though it cannot match the slot's
; rigid marker. Anything else stays in consideration.
(= (branch:possible $pat $arg)
   (if (or (is-space $arg) (not (mil-core:has-head $pat mil:app))) true
       (if (not (mil-core:is-nonempty-expr $arg)) true
           (let* (($label (mil-core:tuple-nth 1 $pat))
                  ($ps (mil-core:tuple-nth 2 $pat))
                  (($head $xs) (decons-atom $arg)))
             (case (mil-r4:match-ctor-head $label $head)
               (((Some $_) (branch:possible-list $ps $xs))
                (None false)))))))
(= (branch:possible-list $ps $args)
   (if (== $ps ()) (== $args ())
       (if (== $args ()) false
           (let* ((($p $pt) (decons-atom $ps))
                  (($a $at) (decons-atom $args)))
             (if (branch:possible $p $a) (branch:possible-list $pt $at) false)))))

; A failed, completely known premise rules out its whole clause. In this
; experiment only a closed fact relation on a nullary input qualifies.
(= (branch:facts $rows)
   (if (== $rows ()) true
       (let ($row $rest) (decons-atom $rows)
         (if (and (== (mil-core:tuple-nth 2 $row) ()) (== (mil-core:tuple-nth 3 $row) ()))
             (branch:facts $rest) false))))
(= (branch:guard $idx $prems $env $name)
   (let $p (car-atom $prems)
     (if (not (mil-core:has-head $p mil:query)) (guarded $name)
         (let* (($rel (mil-core:tuple-nth 1 $p))
                ($args (mil-core:tuple-nth 2 $p))
                ($clauses (mil-nat:clauses-for $rel $idx))
                ($decl (mil-nat:find-judgment $rel $idx))
                ($actual (mil-r4:eval-rhs-list $args $env)))
           (case ($decl $actual)
             ((((Some (mil:judgment $head (0) () $types ordinary)) (($label)))
               (if (and (== (get-type $label) String)
                        (and (not (== $clauses ())) (branch:facts $clauses)))
                   (let* (($part (cons-atom (mil-core:tuple-nth 1 $decl) $clauses))
                          ($prog (mil:compile $part ()))
                          ($result (mil-r4:run-subquery $prog $rel $args $env 100)))
                     (case $result
                       (((SubQOk () 0 () $style) skip)
                        ($other (guarded $name)))))
                   (guarded $name)))
              ($unknown (guarded $name))))))))

(= (branch:inspect $idx $row $world $term)
   (let* (($name (mil-core:tuple-nth 1 $row))
          ($guards (mil-core:tuple-nth 3 $row))
          ($q (mil-core:tuple-nth 4 $row))
          (($wp $lp $rp) (mil-core:tuple-nth 2 $q)))
     (case (mil-r4:match-pat-list ($wp $lp) ($world $term) ())
       (((Some $env)
         (if (== $guards ())
             (candidate $name (mil-r4:eval-rhs $rp $env))
             (branch:guard $idx $guards $env $name)))
        ($none (if (branch:possible $lp $term) (specialized $name) skip))))))

; One slot per operand and distinct result/world/continuation markers.
; Check the whole continuation up to renaming before selecting an arm.
(= (branch:slot $arg ($d $a $b))
   (if (== $arg $d) 0 (if (== $arg $a) 1 (if (== $arg $b) 2 external))))
(= (branch:recognize $slots $out $next $rhs)
   (case $rhs
     ((("New" ($ub ("Gives" $d $v
          ("Later" ($qb ("Choose" $cond ("Gives" $a $ra $ka) ("Gives" $b $rb $kb))) $p))))
       (let $shape ("New" (u_. ("Gives" $d u_
                     ("Later" (q_. ("Choose" u_ ("Gives" $a $out ("Go" q_))
                                                 ("Gives" $b $out ("Go" q_)))) $next))))
         (if (mil-r4:alpha-eq $rhs $shape ())
             (branch (branch:slot $d $slots) (branch:slot $a $slots) (branch:slot $b $slots))
             different-continuation)))
      ($other different-body))))
(= (branch:term $h $a $b $c $result $next)
   ("Gives" ("Cons" ("Basic" ("Place" ("Word" ($h))))
                    ("Cons" $a ("Cons" $b ("Cons" $c ("Basic" ("Nil"))))))
            $result $next))
(= (branch:observe $ir $op)
   (let* (($idx (new-space))
          ($_0 (mil-nat:index-ir-items! $idx $ir))
          ($fs (mil-nat:clauses-for "form" (MilProgIdx $idx)))
          ($world (new-space)) ($d (new-space)) ($l (new-space)) ($r (new-space))
          ($out (new-space)) ($next (new-space))
          ($term (branch:term $op $d $l $r $out $next))
          ($tested (map-atom $fs $one (branch:inspect (MilProgIdx $idx) $one $world $term)))
          ($hits (collapse (let $form (superpose $tested)
                             (if (== $form skip) (empty) (quote $form))))))
     (if (or (not (== (size-atom $fs) (size-atom $tested)))
             (_minimal-space-contains-exact $idx (has-eq)))
         indeterminate
         (case $hits
           ((((candidate $rule $rhs)) (branch:recognize ($d $l $r) $out $next $rhs))
            ($other (competing $other)))))))

; Run the selected continuation in the existing machine. The two
; effects are distinct and only one may happen.
(= (branch:lower (branch $i $j $k) $args)
   (let* (($condition (mil-core:tuple-nth $i $args))
          ($then (mil-core:tuple-nth $j $args))
          ($else (mil-core:tuple-nth $k $args)))
     (quote (if $condition $then $else))))
(= (branch:run $plan)
   (let* (($s (new-space))
          ($args (quote (true (progn (add-atom $s left) first) (progn (add-atom $s right) second))))
          ($app (branch:lower $plan $args))
          ($lit (branch:lower $plan (quote (false first second))))
          ($result (collapse (eval $app $s)))
          ($again (collapse (eval $lit $s))))
     (result $plan $result $again (collapse (get-atoms $s)))))

(= (branch:edit source $src)
   (str:join "if u then (b gives c. go q) else (a gives c. go q)"
     (str:split "if u then (a gives c. go q) else (b gives c. go q)" $src)))
(= (branch:edit table $src)
   (str:join "delay a. delay b. select c b a" (str:split "delay a. delay b. select c a b" $src)))
(= (branch:edit overlap $src)
   (str:join "InlineFilter . |- inlineList(filter-atom); Inject . |- inlineList(if);"
     (str:split "InlineFilter . |- inlineList(filter-atom);" $src)))
(= (branch:edit special $src)
   (str:join "IfTrue . |- W ⊢ if :: true :: a :: b :: () gives c. p ↦ b gives c. p; IfThen . |-"
     (str:split "IfThen . |-" $src)))
(= (branch:edit original $src) $src)
(= (branch:copy $dir $name $edit)
   (let* (($file (str:concat $name ".module"))
          ($src (fs:read-text (str:concat "langdef/definitions/ho/" $file)))
          ($out (branch:edit $edit $src)))
     (if (or (== $edit original) (not (== $src $out)))
         (fs:write (str:concat $dir $file) $out)
         (system:exit 2))))
(= (branch:read $path)
   (let* (((gslt:theory-document $name (gvalue $items $ex $or $co $no) $blocks)
           (gslt:read-theory-in $path "Language" LNil))
          ($all (mil-core:lcons-to-tuple $items))
          ($ns (mil-lower:collect-nullaries $all))
          ($bag (mil-lower:find-bag-carrier $all))
          ($ir (mil-lower:items $ns $bag $all)))
     (if (== (size-atom $all) (size-atom $ir))
         (branch:observe $ir "if") indeterminate)))
(= (branch:trial $mode)
   (let* (($dir (format-args "runtime/guest-branch-{}-{}/" ($mode (system:getpid))))
          ($_new (if (fs:exists $dir) (system:exit 2) (fs:make-directories $dir 448)))
          ($_num (branch:copy $dir "BinArithText" original))
          ($_fp (branch:copy $dir "BinaryFloat" original))
          ($_common (branch:copy $dir "MeTTa" (if (== $mode table) table original)))
          ($_lang (branch:copy $dir "PeTTa" (if (== $mode table) original $mode)))
          ($path (str:concat $dir "PeTTa.module"))
          ($attempts (collapse (branch:read $path)))
          ($_a (fs:remove $path))
          ($_b (fs:remove (str:concat $dir "MeTTa.module")))
          ($_c (fs:remove (str:concat $dir "BinaryFloat.module")))
          ($_d (fs:remove (str:concat $dir "BinArithText.module")))
          ($_e (fs:remove-directory $dir)))
     (case $attempts
       ((((branch 0 1 2)) (branch:run (branch 0 1 2)))
        (((branch 0 2 1)) (branch:run (branch 0 2 1)))
        (((competing $hits))
         (let $names (map-atom $hits $hit (mil-core:tuple-nth 1 $hit))
           (competing (msort $names))))
        ($other (unexpected $other))))))
(= (branch:expect original) (quote (result (branch 0 1 2) (first) (second) (left))))
(= (branch:expect table) (branch:expect original))
(= (branch:expect source) (quote (result (branch 0 2 1) (second) (first) (right))))
(= (branch:expect overlap) (competing ("IfElse" "ListBody")))
(= (branch:expect special) (competing ("IfElse" "IfTrue")))

!(let* ((($mode) (system:args))
        ($actual (collapse (branch:trial $mode)))
        ($expected (branch:expect $mode)))
   (if (== $actual ($expected))
       (println! (PASS $mode $expected))
       (let $_ (println! (FAIL $mode $actual)) (system:exit 1))))
