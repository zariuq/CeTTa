; A definable unary function is an abstraction over one extra variable.
; Keep a judgment over all mathematical functions separate from this test.
(= (domain:count $from $to $n)
   (format-args "(countOf:AnySubject {} (code:Arrow {} {}) (lam f (equal:AnySubject f f)))" ($n $from $to)))
(= (domain:bounds $bin $dir)
   (let* (($path "tests/gslt/IndexedFibre.module")
          ($source (exam:select $path "Products"))
          ($types (("value:Gate" 3) ("value:Shade" 2)
                   ("(code:HashSet value:Gate)" 8) ("(value:Pair_ value:Gate value:Gate)" 9)))
          ($rows (foldl-atom $types () $all $row
              (let ($sort $count) $row
               (append $all (((domain:count "value:Gate" $sort $count) "" 4 "established")
                             ((domain:count "value:Gate" $sort (+ $count 1)) "" 4 "refuted"))))))
          ($articles (exam:batch $bin $source () $rows))
          ($q (domain:count "value:Gate" "value:Gate" 4))
          ($text (fs:read-text $path))
          ($changed (str:concat $dir "/Extra.module"))
          ($add (exam:replace $text "Shut . |-" "Ajar . |- : Gate; Shut . |-"))
          ($new (exam:select (exam:save $changed $add) "Products"))
          (ok (exam:checked $bin $new () (($q "" 4 "established"))))
          (ok (exam:reject-old $bin $new () $q "" 4 (index-atom $articles 1)))
          ($_extend (exam:save $changed (exam:replace $text "Shut . |-" "TurnOver . g:Gate |- : Gate; Shut . |-")))
          ($_open (exam:pending $bin $new () $q "" 4))
          ($_small (exam:pending $bin $source ("work=1") $q "" 4))
          ; Nested scopes can project the outer variable. An inner scope
          ; alone cannot justify excluding such an abstraction.
          ($_nested (exam:pending $bin $source () (domain:count "value:Gate" "(code:Arrow value:Gate value:Gate)" 4) "" 4)))
     (exam:check bounds (size-atom $articles) 8)))

; Implicit arguments are constrained by their occurrences in both
; the input and result. Infix arrows can also be guest terms.
(= (domain:applications $bin $dir)
   (let* (($text "Module Applications {
      Theory Actions {
        Types { T; U; Maybe(X); Fact; }
        Terms {
          A . |- : T; B . |- : U;
          None[X] . |- : Maybe(X);
          Map[X,Y] . r:Maybe(X), ^x.b:[X -> Y] |- : Maybe(Y);
          \"~>\" . p:T, q:T |- : Fact;
        }
        Judgments { report(T) -> (Fact); }
        Inferences { Quote . p:T |- report(p, (p ~> p)); }
        Rewrites { Empty[X,Y] . f:X -> Y |- (Map None ^t.?f[t]) ~> None; }
      }
      theory Actions
    }")
          ($file (exam:save (str:concat $dir "/Applications.module") $text))
          ($source "(Map T U (None T) (lam x B))")
          (ok (exam:checked $bin $file ()
               (("(dia (is (None U)))" $source 4 "established")
                ("(dia (is (None T)))" $source 4 "refuted")
                ("(judges (report ? (\"~>\" A A)))" "A" 4 "established"))))
          (ok (exam:refuse $bin ("--ntt" (exam:save $file (exam:replace $text "(p ~> p)" "(p ~> B)"))) "at byte"))
          ($first "(Clean Word (Cons Word W (Nil Word)))")
          ($twice "(Clean Word (Cons Word W (Cons Word W (Nil Word))))")
          (ok (exam:checked $bin "tests/tcalc/absent_judgments.module#Lists" ()
               (("(dia (rule Once) top)" $first 4 "established")
                ("(dia (rule Once) top)" $twice 4 "refuted")
                ("(dia (rule Twice) top)" $first 4 "refuted")
                ("(dia (rule Twice) top)" $twice 4 "established"))))
          (ok (exam:checked $bin "tests/tcalc/absent_judgments.module#Members" ()
               (("(dia (is Free))" "(All C)" 4 "established")
                ("(dia (is Free))" "(All A)" 4 "refuted")
                ("(dia (is (Mixed One)))" "(All A C)" 4 "established")))))
     (exam:checked $bin "tests/tcalc/notation.module#Colors" ()
       (("(dia (is Blue))" "Red" 4 "established") ("(dia (is Red))" "Red" 4 "refuted")))))

(= (domain:field $name) (str:concat "tests/oslf/Fields.module#" $name))
(= (domain:refuse $bin $page $why)
   (let ok (exam:refuse $bin ("--ntt" $page) $why)
     (exam:refuse $bin ("--transform" $page) $why)))

(= (domain:interfaces $bin $dir)
   (let* ((ok (exam:all families (map-atom ("Packets" "Layers" "Sections" "Readings" "Projections" "Open" "Closed") $key
                 (exam:roundtrip $bin (domain:field $key) () $dir)) 7))
          (ok (exam:all families (map-atom ("Mixed" "Mismatch" "MixedArity" "MixedDomain" "Unresolved") $key
                 (domain:refuse $bin (domain:field $key) "at byte")) 5))
          ($open (domain:field "Open"))
          ($r (exam:pending $bin $open () "(everyOf Size bot)" "" 4))
          (ok (exam:contains incomplete $r "\"operation-interface\""))
          ($req (json:array-items (json:parse-at $r ("interface" "required_families"))))
          (ok (exam:check signature (map-atom $req $item
               ((json:get $item "name") (json:array-items (json:get $item "domains"))))
             (("Size" ()) ("Row" ("Type" "Size")))))
          ($q "(dia (is One))") ($t "(Join One One)")
          ($proof (exam:one $bin (domain:field "Closed") () $q $t 4 "established"))
          (ok (exam:check supplied (exam:count $proof "\"interface\"") 0)))
     (exam:reject-old $bin $open () $q $t 4 $proof)))

(= (domain:fields $bin)
   (let* (($packets (domain:field "Packets"))
          (ok (exam:checked $bin $packets ()
               (("(dia (is Safe))" "(Bundle Cold (bag Ice Ice))" 4 "established")
                ("(dia (is Safe))" "(Keys Hot (set Steam))" 4 "refuted")
                ("(dia (is Safe))" "(Bundle Hot (bag))" 4 "established")
                ("(dia (is Safe))" "(Keys Cold (set Ice Ice))" 4 "established")
                ("(rel keep Cold (bag Ice))" "" 4 "established")
                ("(rel keep Hot (bag Steam))" "" 4 "refuted")
                ("(forall k Kind (someOf (bag (Cell (var k))) (not (empty bag))))" "" 4 "established")
                ("(forall k Kind (someOf (set (Cell (var k))) (single set (is Ice))))" "" 4 "refuted")
                ("(forall k Kind (countOf 2 s (set (Cell (var k))) top))" "" 4 "established")
                ("(forall k Kind (countOf 3 s (set (Cell (var k))) top))" "" 4 "refuted")
                ("(countOf 4 s (set (set (Cell Hot))) top)" "" 4 "established")
                ("(countOf 5 s (set (set (Cell Hot))) top)" "" 4 "refuted")
                ("(judges (keep Cold ?))" "(as (bag (Cell Cold)) (bag Ice))" 4 "established"))))
          ((ok ok ok) (map-atom ("(Bundle Hot (bag Ice))" "(Keys Cold (set Steam Ice))"
                      "(as (bag (Cell Cold)) (bag Steam))") $bad
                        (exam:refuse $bin ($packets "top" $bad) "at byte")))
          (ok (exam:checked $bin (domain:field "Sections") ()
               (("(dia (rule Take) top)" "(Bind (lam x (Keep (lam y (Mark x)))))" 4 "established"))))
          (ok (exam:checked $bin (domain:field "ParameterScope") ()
               (("(dia (is Yes))" "(Under Truth (lam x (Hold Truth Truth (lam y x))))" 4 "established")
                ("(dia (is Yes))" "(Close (lam x x))" 4 "established")))))
     (exam:checked $bin (domain:field "Layers") ()
       (("(dia top)" "(Batch Truth (bag (bag)))" 4 "established")
        ("(dia top)" "(Batch Truth (bag (bag Yes)))" 4 "refuted")
        ("(dia top)" "(Batch Truth (bag (bag) (bag No)))" 4 "refuted")
        ("(dia top)" "(Apart Truth (fvar k) (bag No))" 4 "established")
        ("(dia top)" "(Apart Truth (fvar k) (bag (fvar k)))" 4 "refuted")
        ("(dia top)" "(Apart Truth (fvar k) (bag (Under (lam k k))))" 4 "established")
        ("(dia top)" "(Apart Truth (fvar k) (bag (Under (lam z (fvar k)))))" 4 "refuted")))))

(= (domain:readings $bin)
   (let* (($names ("Drawer" "Basket" "BagOfItem"))
          ($terms ("(Store Coin)" "(Pack Coin)" "(as BagOfItem (bag Coin))"))
          ((ok ok ok) (map-atom (list:range 3) $i
            (let* (($rows (map-atom $names $name
                            ((format-args "(dia (rule Stay:{}:{}) top)" ($name $name)) (index-atom $terms $i)
                             4 (exam:verdict (== $name (index-atom $names $i))))))
                   ($proof (index-atom (exam:batch $bin (domain:field "Readings") () $rows) $i)))
               (exam:check $i (size-atom (json:array-items (json:parse-at $proof ("observations" 0 "edges")))) 1)))))
     (exam:checked $bin (domain:field "Projections") ()
       (foldl-atom ("X" "Y") () $all $v
         (let* (($single (format-args "From{}ToFrom{}To{}" ($v $v $v)))
                ($block (format-args "FromBlock{}To{}" ($v $v))))
           (append $all
             (((format-args "(is (as {} (lam a (lam b a))))" ($single))
               (format-args "(as {} (lam a (lam b b)))" ($single)) 4 "established")
              ((format-args "(is (as {} (@bind 2 (lam a (lam b a)))))" ($block))
               (format-args "(as {} (@bind 2 (lam a (lam b b))))" ($block)) 4 "established"))))))))

(= (domain:tails $bin $dir)
   (let* (($base "tests/tcalc/undeclared_names.module#Lists")
          ($fn "tests/tcalc/undeclared_names.module#Indexed")
          (ok (exam:check section (exam:run $bin ("--transform" (str:concat $fn "Declared")))
                                  (exam:run $bin ("--transform" (str:concat $fn "Undeclared")))))
          ((ok ok ok) (map-atom ("TwoParameters" "UsedParameter" "NoSort") $key
               (exam:refuse $bin ("--ntt" (exam:select "tests/tcalc/undeclared_names.module" $key)) "missing sort")))
          ; A row can have only one variable and it can be a tail.
          ($tail (exam:save (str:concat $dir "/Tail.module") "Module Tail {
            Theory Words {
              Types { Letter; }
              Terms { Letter ::= \"A\" | \"B\"; }
              Judgments { listed(Vec(Letter)); }
            }
            Theory Auto { Words Inferences { Start . |- listed([(A), ...rest]); } }
            Theory Full { Words Inferences { Start . rest:Vec(Letter) |- listed([(A), ...rest]); } }
            theory Auto
          }"))
          (ok (exam:check tail (exam:run $bin ("--transform" (exam:select $tail "Full")))
                               (exam:run $bin ("--transform" (exam:select $tail "Auto")))))
          (ok (exam:checked $bin $tail ()
               (("(judges (listed ?))" "(as (vec Letter) (vec A B))" 4 "established")
                ("(judges (listed ?))" "(as (vec Letter) (vec B A))" 4 "refuted"))))
          ($one (str:concat $base "Declared"))
          ($two (str:concat $base "Undeclared"))
          (ok (exam:check tails (exam:run $bin ("--transform" $one)) (exam:run $bin ("--transform" $two))))
          ((ok ok) (map-atom ($one $two) $p
                    (exam:checked $bin $p ()
                      (("(judges (quiet ?))" "(Row (vec W V) Zero)" 4 "established")
                       ("(judges (quiet ?))" "(Row (vec) Zero)" 4 "refuted")
                       ("(judges (in ? (bag W V)))" "W" 4 "established")
                       ("(judges (in ? (bag V V)))" "W" 4 "refuted"))))))
     (exam:refuse $bin ("--ntt" "tests/tcalc/short_forms.module#RestBelow") "at byte")))

(= (domain:dependencies $bin $dir)
   (let* (($base "tests/tcalc/absent_judgments.module#")
          ($cyclic ("Circle" "CircleOfTwo" "CircleOfSteps" "CircleOfEquations" "CircleOfResults"))
          ((ok ok ok) (map-atom ("NoValue" "ValueLater" "NoValueAssumed") $name
               (domain:refuse $bin (str:concat $base $name) "no value for m")))
          (ok (exam:all cycles (map-atom $cyclic $name
                (domain:refuse $bin (str:concat $base $name) "depends on its caller")) 5))
          (ok (exam:checked $bin (str:concat $base "ValueBefore") () (("(judges (kindOf ? Other))" "C" 4 "established"))))
          ($q "(judges (free ?))")
          ($proof (exam:one $bin (str:concat $base "Free") () $q "B" 4 "established"))
          ($more (str:concat $base "FreeAndMore"))
          (ok (exam:checked $bin $more () (($q "B" 4 "refuted"))))
          (ok (exam:reject-old $bin $more () $q "B" 4 $proof))
          ($text "Module Local {
      Theory Checks() {
        Types { T; }
        Terms { A . |- \"a\" : T; }
        Judgments { p(T); q(T); }
        Inferences { Here . n:T, m:T | fresh m:T in { not p(m) } |- q(n); }
      }
      theory Checks()
    }")
          ($file (exam:save (str:concat $dir "/ScopedLocal.module") $text))
          ($_accept (exam:run $bin ("--ntt" $file)))
          (ok (exam:refuse $bin ("--ntt" (exam:save $file (exam:replace $text "} |- q(n)" "}, not p(m) |- q(n)"))) "no value for m"))
          ($_good (exam:run $bin ("--ntt" (exam:save $file (exam:replace $text "not p(m)" "not p(m), q(m)"))))))
     (exam:refuse $bin ("--ntt" (exam:save $file (exam:replace $text "not p(m)" "not q(m)"))) "depends on its caller")))

(= (domain:arguments $bin $dir)
   (let* (($file "tests/oslf/FiniteWitness.module")
          ($q "(judges (missing ?))")
          ($rows (exam:batch $bin $file ()
                (($q "Dot" 4 "established")
                 ($q "Other" 4 "refuted")
                 ("(judges (inhabits ?))" "Plain" 4 "established")
                 ("(judges (inhabits ?))" "Other" 4 "established")
                 ("(judges (inhabits ?))" "Dot" 4 "refuted")
                 ("(judges (pair ?))" "Other" 4 "established")
                 ("(judges (pair ?))" "Plain" 4 "refuted")
                 ("(judges (voidLabel ?))" "Plain" 4 "refuted")
                 ("(judges (carries ? Low High))" "Plain" 4 "established")
                 ("(judges (bits ? High))" "Plain" 4 "established")
                 ("(judges (noBit ?))" "Plain" 4 "refuted")
                 ("(judges (noBit ?))" "Dot" 4 "established"))))
          ($new (exam:replace (fs:read-text $file) "Label ::= \"Plain\"" "More . |- : Token; Label ::= \"Plain\""))
          ($added (exam:save (str:concat $dir "/More.module")
             (exam:replace $new "First: mark" "New: mark((More), (Dot)); First: mark")))
          (ok (exam:reject-old $bin $added () $q "Dot" 4 (car-atom $rows)))
          (ok (exam:checked $bin $added () (($q "Dot" 4 "refuted"))))
          ($_limited (exam:pending $bin $file ("work=1") $q "Other" 4))
          ; The only tick is for Plain, whatever the number. A search
          ; through all successors of a number has no end.
          ($_open (exam:pending $bin $file ("work=6000") "(judges (endless ?))" "Zero" 4)))
     (exam:checked $bin $file ("work=6000") (("(judges (unbounded ?))" "Plain" 4 "established")
                                             ("(judges (unbounded ?))" "Dot" 4 "refuted")))))

(= (domain:all $bin $dir)
   (let* ((ok (domain:bounds $bin $dir))
          (ok (domain:applications $bin $dir))
          (ok (domain:interfaces $bin $dir))
          (ok (domain:fields $bin))
          (ok (domain:readings $bin))
          (ok (domain:tails $bin $dir))
          (ok (domain:dependencies $bin $dir)))
     (domain:arguments $bin $dir)))
