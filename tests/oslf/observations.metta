; A changed declaration can invalidate both a witness and a refutation.
(= (example:edit $bin $path ($body $old $new $q $t $before $after))
   (let* (($text (format-args "Module Example { Theory T { {} } theory T }" ($body)))
          ($_save (exam:save $path $text))
          ($proof (exam:one $bin $path () $q $t 4 $before))
          ($_edit (exam:save $path (exam:replace $text $old $new)))
          ($_new (exam:one $bin $path () $q $t 4 $after)))
     (exam:reject-old $bin $path () $q $t 4 $proof)))

(= (example:edits $bin $dir)
   (map-atom (
     ("Types { Button; Light; } Terms { Button ::= \"Press\"; Light ::= \"On\" | \"Off\"; }
         Rewrites { Start: Press ~> On; Fail: Press ~> Off; }"
       "Fail: Press ~> Off;" "" "(box (is On))" "Press" "refuted" "established")
     ("Types { T; } Terms { C . |- : T; F . ^p:[T -> T] |- : T; Run . x:T, y:T |- : T; }
         Rewrites { Apply . arg:T |- \"Run\"(\"F\"(^.body), arg) ~> [arg/#0]body; }"
       "[arg/#0]body" "arg" "(dia (is C))" "(Run (F (lam (F (lam (bvar 1))))) C)" "refuted" "established")
     ("Types { Input; Request; } Terms { Input ::= \"Up\" | \"Down\"; Ask . a:Input |- : Request; }
         Rewrites { Send: (Ask Up) ~> Up; }"
       "Send: (Ask Up)" "Send . v:Input |- (Ask v)" "(everyOf Request (dia top))" "(Ask Down)" "refuted" "established")
     ("Types { Room; } Terms { Room ::= \"Lobby\" | \"Hall\" | \"Porch\"; }
         Equations { Same . |- \"Lobby\" = \"Hall\"; }"
       "= \"Hall\";" "= \"Porch\";" "(is Hall)" "Lobby" "established" "refuted"))
     $example (example:edit $bin (str:concat $dir "/Edit.module") $example)))

; An observation can choose equal spellings independently for the
; two ports. A premise at an actual firing asks about that exact term.
(= (example:spellings $bin)
   (exam:batch $bin "tests/oslf/Spellings.module" ()
     (("(judges (good ?))" "A" 4 "established")
      ("(judges (good ?))" "C" 4 "established")
      ("(judges (bad ?))" "A" 4 "established")
      ("(judges (bad ?))" "C" 4 "established")
      ("(judges (known ? ?))" "A" 4 "established")
      ("(judges (known ? ?))" "C" 4 "established")
      ("(judges (known ? A))" "B" 4 "refuted")
      ("(before (is B))" "C" 4 "established")
      ("(dia (is A))" "B" 4 "established")
      ("(box (or (is Yes) (is No)))" "(Test C)" 4 "established")
      ("(atLeast 2 top)" "(Test A)" 4 "established"))))

; The two graphs are small enough to decide by hand. At the outer
; least fixed point the empty set is stable in each case.
(= (example:recurrence $bin)
   (let* (($page "tests/oslf/Recurrence.module")
          ($q "(mu Z (and (or (nu Z (and (nu X (and Z (alwaysBefore X))) (before Z))) (alwaysBefore (someOf State Z))) (alwaysBefore Z)))")
          ($article (exam:one $bin $page () $q "A5" 14 "refuted"))
          ($uses (json:parse-at $article ("visits")))
          ($count (size-atom (json:array-items (json:parse-at $article ("proof" "nodes")))))
          (ok (exam:check sharing (< $count $uses) True))
          ; Same occurrence, subject and depth. Moving a closed cycle
          ; outside its enclosing recursive assumptions must fail.
          ($leaf "[8,1,0,2]")
          (ok (exam:contains cycle $article $leaf))
          ($prefix "[8,1,0,1,")
          (ok (exam:contains premise $article $prefix))
          ($edge (index-atom (str:split $prefix $article) 1))
          ($node (format-args "{}{}]" ($prefix (car-atom (str:split "]" $edge)))))
          (ok (exam:reject-old $bin $page () $q "A5" 14 (exam:replace $article $node $leaf)))
          ($again "(mu Z (and (or (someOf State Z) (someOf State Z)) (dia Z)))"))
      (exam:one $bin (str:concat $page "#Repeated") () $again "A2" 14 "refuted")))

; Search for predecessors of the whole equality class. The premise
; of the equation continues to ask for a forward step in either search.
(= (example:direction $bin $dir)
   (let* (($file "tests/oslf/Directional.module")
          ($other (exam:save (str:concat $dir "/Opposite.module")
                    (exam:replace (fs:read-text $file) "Match: A ~> B" "Match: B ~> A")))
          ($q "(holds (F A) (before (rule Choose) (is Start)))")
          ($proofs (map-atom ($file $other) $path
             (let* (($hit (== $file $path)) ($yes (exam:verdict $hit))
                    ($rows (exam:batch $bin $path ()
                      (($q "" 4 $yes)
                       ("(equal (Pad (F A) End) (Pad (G A) End))" "" 4 $yes)
                       ("(holds Start (dia (rule Choose) (is (F A))))" "" 4 $yes)
                       ("(holds (F A) (alwaysBefore (is End)))" "" 4 (exam:verdict (not $hit)))
                       ("(holds (G A) (before (is End)))" "" 4 $yes)
                       ("(holds (F A) (before (is End)))" "" 4 "established")
                       ("(holds (F A) (atLeast 2 backward top))" "" 4 $yes)
                       ("(holds (F A) (atLeast 3 backward top))" "" 4 "refuted")
                       ("(holds (F A) (before (rule Direct) (is Start)))" "" 4 "refuted"))))
                    ($first (car-atom $rows))
                    ($obs (json:parse-at $first ("observations" 0)))
                    (ok (exam:check covered (json:get $obs "complete") True))
                    ($pre (json:array-items (json:get $obs "inverse_sources")))
                    ($actual (map-atom $pre $x (json:get $x "term")))
                    ($f "(\"F\" (\"A\"))") ($g "(\"G\" (\"A\"))")
                    (ok (exam:check sources $actual (if $hit ($f $g) ($f))))
                    (ok (exam:check edges (foldl-atom $pre 0 $n $x (+ $n (json:get $x "count")))
                                 (size-atom (json:array-items (json:get $obs "edges"))))))
               $first)))
          ($proof (car-atom $proofs))
          (ok (exam:reject-old $bin $other () $q "" 4 $proof))
          ($_open (exam:pending $bin $file ("work=1") $q "" 4)))
     (exam:reject-old $bin $file () $q "" 4 (exam:replace $proof "\"count\":1" "\"count\":0"))))

(= (example:absence $bin $dir)
   (let* (($text "Module Guard {
      Theory Once {
        Types { A; R; }
        Terms { A ::= \"Request\" | \"Unavailable\"; R ::= \"Refuse\" | \"Allow\"; }
        Judgments { canInvoke(R); }
        Inferences { Yes: canInvoke((Allow)); }
        Rewrites { Missing: Request ~> Unavailable; }
        Layer Permit . B ::= A \"under\" g:R {
          Missing: if not canInvoke(g) then g ~> g;
        }
      }
      theory Once()
    }")
          ($file (exam:save (str:concat $dir "/Guard.module") $text))
          ($q "(dia (is (Permit Unavailable Refuse)))") ($t "(Permit Request Refuse)")
          (($proof $_other) (exam:batch $bin $file ()
             (($q $t 4 "established") ("(dia top)" "(Permit Request Allow)" 4 "refuted"))))
          ($_change (exam:save $file (exam:replace $text "Yes: canInvoke((Allow));" "Yes: canInvoke((Refuse));")))
          (ok (exam:reject-old $bin $file () $q $t 4 $proof))
          (ok (exam:checked $bin $file () (($q $t 4 "refuted")))))
     (exam:all guards (map-atom ("not canInvoke(undeclared)" "not canInvoke(Request)" "not missing(g)") $bad
           (exam:refuse $bin ("--ntt" (exam:save $file (exam:replace $text "not canInvoke(g)" $bad))) "refused")) 3)))

; A presentation may be incomplete while individual conclusions are
; independent of all missing cases.
(= (example:partial $bin)
   (let* (($p "langdef/oslf/Processes.module#MobileAmbientsNu")
          ($t "(ARep (AAmb (fvar c) AZero))")
          (ok (exam:checked $bin $p ()
               (("top" $t 4 "established") ("bot" $t 4 "refuted") ("(not top)" $t 4 "refuted")
                ("(dia bot)" $t 4 "refuted") ("(box top)" $t 4 "established")
                ((format-args "(is {})" ($t)) $t 4 "established")
                ("(or (dia top) top)" $t 4 "established") ("(and (box bot) bot)" $t 4 "refuted")))))
     (exam:all partial (map-atom ("(or (dia top) bot)" "(is AZero)" "(dia top)" "(box bot)") $q
          (let* (($open (exam:pending $bin $p () $q $t 4))
                 (ok (exam:check $q (exam:count $open "\"proof\"") 0)))
            (exam:contains $q $open "structural-coverage"))) 4)))

; A context is formed before looking for a single instance of its binder.
(= (example:contexts $bin $dir)
   (let* (($text "Module Occurrences {
      Theory Actions {
        Types { State; Empty; }
        Terms {
          State ::= \"A\" | \"B\" | \"C\";
          Wrap . p:State |- : State;
          Together . xs:HashBag(State) |- : State;
        }
        Rewrites {
          Fire: B ~> C;
          Erase . p:State |- (Wrap p) ~> A;
          Lift: if S ~> T then {S, ...rest} ~> {T, ...rest};
        }
      }
      theory Actions
    }")
          ($source (exam:save (str:concat $dir "/Scopes.module") $text))
          (ok (exam:checked $bin $source ()
               (("(forall x Empty (dia (in h (fvar h) any) top))" "" 4 "established")
                ("(or top (dia (in h (Wrap (fvar h)) any) top))" "A" 4 "established")
                ("(dia (in h (Together ...h) any) top)" "(Together (bag B))" 4 "established"))))
          ($bad ("Typo" "A" "(fvar q)" "(Typo (fvar h))" "(Wrap (fvar q))"
                 "(Together (fvar h) (fvar h))" "(Together ...h A)"))
          ($cases (map-atom ("forall x Empty" "countOf 0 x State" "or top") $pre
             (let $terms (if (== $pre "forall x Empty") (append $bad ("(Wrap (fvar h))" "(Together ...h)")) $bad)
                (exam:all $pre (map-atom $terms $hole
                   (let $q (format-args "({} (dia (in h {} any) top))" ($pre $hole))
                       (exam:refuse $bin (if (== $pre "or top") ($source $q "A") ("--ask" $source $q)) "refused")))
                     (size-atom $terms))))))
     (exam:all contexts $cases 3)))

(= (example:weather $bin $root)
   (let* (($file (str:concat $root "/world/WorldModel.module"))
          ($rain "(Extract (Revise Dawn Dusk) Rain)")
          ($wind "(Extract (Revise Dawn Dusk) Wind)")
          ($q "(reach (Combine Support Oppose))")
          ($rows (exam:batch $bin $file ("work=3000")
            (("(dia (rule WM_EvidenceAdd) (is (Combine (Extract Dawn Rain) (Extract Dusk Rain))))" $rain 6 "established")
             ("(dia (is Support))" $rain 6 "refuted")
             ($q $rain 6 "established")
             ($q $wind 6 "refuted")
             ("(reach Oppose)" $wind 6 "established")
             ("(reach (Combine Support Support))" "(Extract (Revise Dawn Dawn) Rain)" 6 "established")
             ("(dia (is (Revise Dusk Dawn)))" "(Revise Dawn Dusk)" 6 "established")
             ("(box (is Support))" "(Extract Dawn Wind)" 6 "refuted")
             ("(dia (is EvidenceZero))" "(Extract Dusk Wind)" 6 "established")
             ("(exists q Query (and (at (Extract (Revise Dawn Dusk) (var q)) (reach (Combine Support Oppose))) (at (Extract Dawn (var q)) (reach Support))))" "" 12 "established")
             ("(forall q Query (at (Extract (Revise Dawn Dusk) (var q)) (reach (Combine Support Oppose))))" "" 12 "refuted")
             ("(forall q Query (at (Extract (Revise Dawn Dusk) (var q)) (or (reach (Combine Support Oppose)) (reach Oppose))))" "" 12 "established")
             ("(exists q Query (and (at (Extract Dusk (var q)) (dia (is EvidenceZero))) (at (Extract Dawn (var q)) (dia (is Support)))))" "" 12 "refuted"))))
          (ok (exam:check path (json:parse-at (index-atom $rows 2) ("path" "length")) 3)))
     (exam:reject-old $bin $file ("work=3000") $q $wind 6 (index-atom $rows 2))))

; A malformed second request must never publish a later answer.
(= (example:ordered $bin)
   (let* (($page "tests/tcalc/modules/oslf/Coins.module")
          ($rows (("(box (is H))" "Toss" 4 "refuted") ("(dia (is H))" "Toss" 4 "established")
                  ("(someOf Side top)" "" 4 "established")))
          ($proofs (exam:batch $bin $page ("threads=1") $rows))
          (ok (exam:check order (exam:batch $bin $page ("threads=4") $rows) $proofs))
          (($first $second $last) (map-atom (list:range 3) $i
              (format-args "{} | {}" ((exam:line (index-atom $rows $i)) (index-atom $proofs $i)))))
          ($broken ((exam:line (index-atom $rows 1)) (exam:first $second "| 4 |" "| 3 |")
                    (exam:first $second "Toss" "H") (exam:first $second "dia" "box")
                    (str:concat $second " extra") (exam:replace $second "established" "refuted"))))
     (exam:all order (map-atom ("threads=1" "threads=4") $workers
        (let* (($cmd (append $bin ("--replay-batch" $page $workers)))
               ($expected (exam:process $cmd (exam:lines ($first)) 0)))
           (exam:all $workers (map-atom $broken $middle
              (let* ((($out $err) (exam:invoke $cmd (exam:lines ($first $middle $last)) 2))
                     (ok (exam:contains $middle $err "refused")))
                (exam:check prefix $out $expected))) 6))) 2)))

(= (example:guards $bin $dir)
   (let* (($file (str:concat $dir "/Guarded.module"))
          ($template "Module Guarded {
        Theory Steps {
          Types { T; }
          Terms { A . |- : T; B . |- : T; F . x:T |- : T; G . x:T |- : T; \"{}\" . |- : T; }
          Judgments { good(T); }
          Inferences { Good . |- good(\"A\"); Extra . |- good(\"{}\"); }
          Rewrites { Go . x:T | good(x) |- (F x) ~> (G x); }
        }
        theory Steps
      }")
          ($labels ("simple" "not (object-signature data" "a ~> b" "a ~>* b" "(observe ~>"))
          ($checks (map-atom $labels $name
             (exam:checked $bin (exam:save $file (format-args $template ($name $name))) ()
                (("(before top)" "(G A)" 4 "established") ("(before top)" "(G B)" 4 "refuted")
                 ("(before any top)" "(G A)" 4 "established") ("(before any top)" "(G B)" 4 "refuted")
                 ("(before (rule Go) top)" "(G A)" 4 "established") ("(before (rule Go) top)" "(G B)" 4 "refuted")))))
          (ok (exam:all guards $checks 5))
          ($_write (exam:save $file "Module Changing {
        Theory Steps {
          Types { T; }
          Terms { T ::= \"A\" | \"B\"; F . x:T |- : T; G . x:T |- : T; }
          Judgments { moves(T); }
          Inferences { Test . x:T,y:T | [T] x ~> y |- moves(x); }
          Rewrites { Move: A ~> B; Go . x:T | moves(x) |- (F x) ~> (G x); }
        }
        theory Steps
      }"))
          (ok (exam:checked $bin $file ()
               (("(dia (is (G A)))" "(F A)" 4 "established")
                ("(before (is (F A)))" "(G A)" 4 "established"))))
          ($result (exam:run $bin ($file "(before top)" "(G B)"))))
     (case (json:parse-at $result ("answer"))
       (("refuted" ok) ("suspended" ok) ($_ (exam:fail reverse-guard))))))

(= (example:addresses $bin $dir)
   (let* (($source (exam:run $bin ("--transform" "tests/oslf/SmallLanguages.module#Soup")))
          ($one "(context \"Par\" each once)") ($all "(context \"Par\" each)")
          (ok (exam:check once (exam:count $source $one) 1))
          ($ask "\n(derivations \"Proc\" (\"Par\" (\"A\") (\"B\") (\"C\") (\"Idle\" (\"Z\"))))\n")
          ($path (str:concat $dir "/Parts.tcalc"))
          ($modes (($one 1) ($all 4) ((exam:lines ($one $one)) 1) ((exam:lines ($all $all)) 4)))
          (ok (exam:all frames (map-atom $modes $row
             (let* ((($mode $expected) $row)
                    ($file (exam:save $path (str:concat (exam:replace $source $one $mode) $ask)))
                    ($report (exam:run $bin ("--run" $file)))
                    (ok (exam:contains $mode $report "(derivations complete")))
               (exam:check $mode (exam:count $report "(edge ") $expected))) 4)))
     (exam:all clash (map-atom (($one $all) ($all $one)) $pair
         (let $file (exam:save $path (str:concat (exam:replace $source $one (exam:lines $pair)) $ask))
           (exam:refuse $bin ("--run" $file) "conflicting frame formations"))) 2)))

; Twenty-seven interchangeable spellings yield over a hundred million
; tuples. A closed table has just one row to inspect.
(= (example:wide $bin $dir)
   (let* (($file "tests/oslf/SmallLanguages.module#Written")
          ($as (str:join " " (map-atom (list:range 27) $_a "A")))
          ($cs (str:join " " (map-atom (list:range 27) $_c "C")))
          ($data (format-args "(Assoc {} B)\n" ($as)))
          ($table (exam:save (str:concat $dir "/Words.table") (str:concat $data "closed Assoc Absent\n")))
          ($flags ((str:concat "tables=" $table) "work=1000"))
          ($miss (format-args "(rel Assoc {} C)" ($cs)))
          (ok (exam:checked $bin $file $flags
                (((format-args "(rel Assoc {} B)" ($cs)) "" 4 "established")
                 ($miss "" 4 "refuted")
                 ((format-args "(rel Absent {} B)" ($cs)) "" 4 "refuted")
                 ((format-args "(rel Absent {} C)" ($cs)) "" 4 "established"))))
          ($_edit (exam:save $table $data))
          ($_table (exam:pending $bin $file $flags $miss "" 4))
          ($ports (str:join ", " (map-atom (list:range 28) $_p "S")))
          ($args (str:join ", " (map-atom (list:range 27) $_x "\"A\"()")))
          ($body (format-args "Module Wide { Theory T {
             Types { S; } Terms { S ::= \"A\" | \"B\" | \"C\"; }
             Equations { same . |- \"A\"() = \"C\"(); }
             Judgments { seen({}); }
             Inferences { Fact . |- seen({}, \"B\"()); }
           } theory T }" ($ports $args)))
          ($source (exam:save (str:concat $dir "/Wide.module") $body))
          ($_open (exam:pending $bin $source ("work=1000") (format-args "(judges (seen ? {}))" ($cs)) "C" 4))
          ($q (format-args "(judges (seen ? {} B))" ((str:byte-slice $as 2 (str:byte-length $as))))))
     (exam:checked $bin $source ("work=1000") (($q "A" 4 "established")))))

(= (example:fill $s $n)
   (if (>= (str:byte-length $s) $n) (str:byte-slice $s 0 $n) (example:fill (str:concat $s $s) $n)))
(= (example:label $file $n)
   (exam:save $file (format-args "Module Test { Theory X { Types { T; } Terms { T ::= \"A\" | \"B\"; }
            Rewrites { {} : A ~> B; } } theory X }" ((example:fill "R" $n)))))
(= (example:listing $bin $dir)
   (let* (($file (example:label (str:concat $dir "/Listing.module") 1))
          ($program (str:concat (exam:run $bin ("--transform" $file)) "\n(derivations \"T\" (\"A\"))\n"))
          ($listing (exam:run $bin ("--run" (exam:save (str:concat $dir "/Listing.tcalc") $program))))
          (ok (exam:contains complete $listing "derivations complete"))
          (ok (exam:check single (exam:count $listing "\"R\"") 1))
          ($n (+ (- (* 64 32) (str:byte-length $listing)) 1))
          ($q "(box (is B))")
          (ok (exam:checked $bin (example:label $file $n) ("work=32") (($q "A" 4 "established"))))
          ($open (exam:pending $bin (example:label $file (+ $n 1)) ("work=32") $q "A" 4))
          (ok (exam:check edge (json:parse-at $open ("observations" 0 "status")) "(derivations unfinished (size))"))
          (ok (exam:checked $bin $file ("work=32")
                 (("(dia (is B))" "A" 4 "established") ("(box bot)" "A" 4 "refuted"))))
          (ok (exam:checked $bin $file ("work=33") (($q "A" 4 "established"))))
          ($_cut (exam:pending $bin (example:label $file (* 10 $n)) ("work=32") "(dia top)" "A" 4)))
     ok))

(= (example:cyclic $bin $dir)
   (let $path (exam:save (str:concat $dir "/Cyclic.tcalc") "(step one)
(native-binder lam)
(result-sort \"Go\" \"A\")
(object-signature)
(mode can (in $n) (sorts \"A\"))
(infer Loop (($n \"A\")) (absent (can $n)) --- (can $n))
(derive (can (\"Go\")))
")
     (exam:check loop (str:trim (exam:run $bin ("--run" $path))) "(queried can undecided)")))

(= (example:all $bin $dir $worlds)
   (let* ((ok (example:direction $bin $dir))
          (ok (example:absence $bin $dir))
          (ok (example:partial $bin))
          (ok (example:contexts $bin $dir))
          (ok (example:ordered $bin))
          (ok (example:guards $bin $dir))
          (ok (example:addresses $bin $dir))
          (ok (example:wide $bin $dir))
          (ok (example:listing $bin $dir))
          (ok (example:cyclic $bin $dir)))
     (if (== $worlds none) ok (example:weather $bin (str:concat $worlds "")))))
