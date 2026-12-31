; A spelling, a binding rule and the choice of a collection all matter.
(= (spelling:examples $bin)
   (let* (($rules "tests/langdef/notation/rules.module")
          ((ok ok) (map-atom ("Written" "Spelled") $name
             (exam:checked $bin (exam:select $rules $name) ()
               (("(dia (is Type))" "(App (Lam Type (lam z z)) Type)" 4 "established")
                ("(dia (is Type))" "(App Type Type)" 4 "refuted")))))
          ((ok ok) (map-atom ("AtOnce" "OneByOne") $name
             (exam:checked $bin (exam:select "tests/langdef/notation/constants.module" $name) ()
               (("(dia (is (Pair (Word \"==\") (Word \"let*\"))))" "(Pair (Word \"let\") (Word \"begins with\"))" 4 "established")
                ("(dia top)" "(Pair (Word \"==\") (Word \"let*\"))" 4 "refuted")))))
          (ok (exam:checked $bin (exam:select $rules "TwoPools") ()
                (("(atLeast 4 (under Part (rule Fill)) top)" "(Pool A)" 4 "established")
                 ("(atLeast 5 (under Part (rule Fill)) top)" "(Pool A)" 4 "refuted")
                 ("(atLeast 4 (under Part:SetOfItem (rule Fill)) top)" "(as (set Item) (set A))" 4 "established")
                 ("(atLeast 5 (under Part:SetOfItem (rule Fill)) top)" "(as (set Item) (set A))" 4 "refuted")
                 ("(dia top)" "(Lake A)" 4 "refuted")))))
     (exam:checked $bin "tests/tcalc/absent_judgments_in_words.module#Sentences" ()
       (("(judges (fails ?))" "(Not True)" 4 "established")
        ("(judges (fails ?))" "True" 4 "refuted")))))

(= (spelling:layers $bin)
   (let* (($p "examples/Purses.module")
          ($rho "(Par (bag (Receive (fvar a) (lam x (Drop x))) (Send (fvar a) Nil)))")
          ($comm "(dia (rule Comm) (is (Paid (Drop (Quote Nil)) None)))")
          (ok (exam:checked $bin (exam:select $p "PaidRho") ()
                (($comm (format-args "(Paid {} (Coin None))" ($rho)) 4 "established")
                 ($comm (format-args "(Paid {} None)" ($rho)) 4 "refuted"))))
          (ok (exam:checked $bin (exam:select $p "GuardedCommands") ()
                (("(dia top)" "(Guarded (Write diary) (Key diary NoKey))" 4 "established")
                 ("(dia top)" "(Guarded (Write diary) (Key letter NoKey))" 4 "refuted"))))
          (ok (exam:checked $bin (exam:select $p "CountedCommands") ()
                (("(dia top)" "(Counted (Guarded (Write diary) (Key diary NoKey)) (Succ Zero))" 4 "established")
                 ("(dia top)" "(Counted (Guarded (Write diary) (Key letter NoKey)) (Succ Zero))" 4 "refuted")
                 ("(dia top)" "(Counted (Guarded (Write diary) (Key diary NoKey)) Zero)" 4 "refuted")
                 ("(dia top)" "(Counted (Guarded (Write diary) (Key letter NoKey)) Zero)" 4 "refuted"))))
          ($layers "tests/tcalc/purse_layers_in_words.module#")
          ($spent "(Paid (Par (bag (Input (fvar a) (lam z (Drop z))) (Output (fvar a) Zero))) (Coin (For (fvar a) None)))")
          ((ok ok) (map-atom ("" "ByHand") $s
             (let ok (exam:checked $bin (format-args "{}Paid{}" ($layers $s)) () (("(dia (rule Comm) top)" $spent 4 "established")))
               (exam:checked $bin (format-args "{}Purse{}" ($layers $s)) ()
                 (("(dia (rule Buy) (is (Buying Done (Money Free Empty))))" "(Buying (Buy bread one) (Money (AsPrice one) Empty))" 4 "established"))))))
          ($page "tests/tcalc/short_forms_in_words.module")
          (ok (exam:check short (exam:run $bin ("--transform" (exam:select $page "Short")))
                                (exam:run $bin ("--transform" (exam:select $page "InFull")))))
          (ok (exam:contains ports (exam:run $bin ("--transform" (exam:select $page "Nameless"))) "\"data((a ...b))\"")))
     (exam:all labels (map-atom ("Short" "InFull" "Nameless") $name
         (exam:checked $bin (exam:select $page $name) ()
            (("(judges (data ?))" "(Cons (Basic Nil) (Basic Nil))" 4 "established")
             ("(judges (data ?))" "(Basic Nil)" 4 "refuted")
             ("(judges (data ?))" "(Cons (Basic Nil) (Basic (Word if)))" 4 (exam:verdict (== $name "Nameless")))))) 3)))

(= (spelling:operator $file $order $form)
   (exam:save $file (format-args "Module Operators {
      Theory Algebra() {
        Types { T; }
        Terms {
          One . |- \"1\" : T;
          Plus . x:T, y:T |- x \"+\" y : T;
          Times . x:T, y:T |- x \"*\" y : T;
          {}
        }
        Rewrites { Select . |- {} ~> 1; }
      }
      theory Algebra()
    }" ($order $form))))
(= (spelling:priorities $bin $dir)
   (let* (($op (str:concat $dir "/Operators.module"))
          ($a "(Plus One (Times One One))")
          ($b "(Times (Plus One One) One)")
          ((ok ok) (map-atom ("left Times > left Plus" "left Plus > left Times") $order
             (let* (($first (== $order "left Times > left Plus"))
                    ($_saved (spelling:operator $op (format-args "priorities {};" ($order)) "1 + 1 * 1")))
               (exam:checked $bin $op () (("(dia (is One))" $a 4 (exam:verdict $first))
                                          ("(dia (is One))" $b 4 (exam:verdict (not $first))))))))
          ((ok ok ok ok) (map-atom ("1+1*1" "1+1+1" "1+" "1+*1") $bad
               (exam:refuse $bin ("--ntt" (spelling:operator $op "" $bad)) "at byte")))
          ($q (("(dia top)" $a 4 "established")))
          (ok (exam:checked $bin (spelling:operator $op "" "1+(1*1)") () $q))
          ($commented (exam:replace (fs:read-text $op) "Rewrites {" "Rewrites {- { ; -} -- }\n { "))
          (ok (exam:checked $bin (exam:save $op $commented) () $q))
          ($chain (str:join " + " (map-atom (list:range 28) $_i "1"))))
     (exam:all chains (map-atom ("left" "right") $side
          (let* (($_write (spelling:operator $op (format-args "priorities {} Plus;" ($side)) $chain))
                 ($tree (foldl-atom (list:range 27) "One" $prev $_j
                          (format-args (if (== $side "left") "(Plus {} One)" "(Plus One {})") ($prev)))))
             (exam:checked $bin $op () (("(dia top)" $tree 4 "established"))))) 2)))

(= (spelling:replies $bin $dir)
   (let* (($source "Module Lexicon {
      Theory Words() {
        Types { TokenProfileData; }
        Terms { GetTokenProfile . |- \"read\" : TokenProfileData; }
        Rewrites { Load : (GetTokenProfile) ~> \"TokenProfileV2\"(\"Field\"(\"Once\"), \"Field\"(\"Twice\",\"Twice\")); }
      }
      theory Words()
    }")
          ($p (exam:save (str:concat $dir "/Words.module") $source))
          ($program (exam:run $bin ("--transform" $p)))
          (ok (exam:check label (exam:count $program "(collection \"Field\" vec ") 1))
          (ok (exam:checked $bin $p ()
                (("(dia (is (TokenProfileV2 (Field (Once)) (Field (Twice) (Twice)))))" "GetTokenProfile" 4 "established")
                 ("(dia (is (TokenProfileV2 (Field (Once)) (Field (Twice)))))" "GetTokenProfile" 4 "refuted")
                 ("(dia (is (TokenProfileV2 (Field (Twice) (Twice)) (Field (Once)))))" "GetTokenProfile" 4 "refuted")))))
     (exam:all malformed
       (map-atom (("TokenProfileData" "Other") ("GetTokenProfile" "GetWords") ("TokenProfileV2" "Wrong")
                  ("\"Twice\"" "x") ("\"Twice\"" "\"GetTokenProfile\"")) $pair
          (let ($old $new) $pair (exam:refuse $bin ("--ntt" (exam:save $p (exam:replace $source $old $new))) "at byte"))) 5)))

; A use of Box must keep the original argument under any new binders.
(= (spelling:terms $bin $dir)
   (let* (($file (exam:save (str:concat $dir "/Letters.module") "Module Letters {
  Theory Scope {
    Types { T; }
    Terms {
      T ::= \"Z\" | \"First\" | \"Second\" | \"Third\" | \"Fourth\" | \"Fifth\" | \"Sixth\";
      Fn . ^x.p:[T -> T] |- : T;
      Pair . a:T, b:T |- : T;
    }
    Rewrites {
      R1: First ~> (Fn ^x.(Box x));
      R2: Second ~> (Fn ^a.(Box #0));
      R3: Third ~> (Fn ^y.(Both y));
      R4: Fourth ~> (Do ^x.(Pair x (Z)) (Z));
      R5: Fifth ~> (Fn ^x.(Box (Fn ^y.(Pair #1 #0))));
      R6: Sixth ~> (Fn ^x.(Higher x));
    }
  }
  theory Scope
}"))
          ($terms "((definition \"Box\" (\"t\") \"(Fn ^x.t)\") (definition \"Both\" (\"x\") \"(Pair (Box x) (Box x))\") (definition \"Do\" (\"f\" \"a\") \"?f[a]\") (definition \"Higher\" (\"a\") \"(Fn ^x.(Pair a x))\"))")
          ($opt (str:concat "notation=" $terms))
          ($q "(dia (is (Fn (lam a (Fn (lam b b))))))")
          ($rows (exam:batch $bin $file ($opt)
                    (($q "First" 4 "refuted")
                     ("(dia (is (Fn (lam a (Fn (lam b a))))))" "First" 4 "established")
                     ("(dia (is (Fn (lam a (Fn (lam b a))))))" "Second" 4 "established")
                     ("(dia (is (Fn (lam a (Pair (Fn (lam b a)) (Fn (lam c a)))))))" "Third" 4 "established")
                     ("(dia (is (Pair Z Z)))" "Fourth" 4 "established")
                     ("(dia (is (Fn (lam a (Fn (lam b (Fn (lam c (Pair a c)))))))))" "Fifth" 4 "established")
                     ("(dia (is (Fn (lam a (Fn (lam b (Pair a b)))))))" "Sixth" 4 "established"))))
          (ok (exam:all scope (map-atom $rows $row (exam:check scope (json:parse-at $row ("notation")) $terms)) 7))
          ($changed (exam:replace $opt "^x.t" "^x.x"))
          (ok (exam:reject-old $bin $file ($changed) $q "First" 4 (car-atom $rows)))
          (ok (exam:checked $bin $file ($changed) (($q "First" 4 "established"))))
          (ok (exam:refuse $bin ("--ntt" $file) "at byte")))
      (exam:all malformed
        (map-atom (("^x.t" "^x.other") ("^x.t" "^x.#1") ("^x.t" "(Foreign t)")
                   ("\"Box\" (\"t\")" "\"Box\" (\"t\" \"t\")") ("\"Box\"" "\"Fn\"") ("\"Box\"" "\"T\"")
                   ("\"Both\"" "\"Box\"") ("(\"t\")" "(\"t\" \"x\")") ("\"Box\"" "Box") ("?f[a]" "?unknown[a]"))
          $pair (let ($old $new) $pair (exam:refuse $bin ("--ntt" $file (exam:replace $opt $old $new)) "at byte"))) 10)))

(= (spelling:fold-terms $name)
   (if (== $name "Notation")
       ((definition "Delay" ("t") "^x.t"))
       ((definition "Apply" ("f" "x") "?f[x]") (definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))))
(= (spelling:fold-page) "tests/tcalc/indexed_folds.module")
(= (spelling:fold-options $base $key)
   ((str:concat "library=" (str:concat $base "/module"))
    (str:concat "library=" (str:concat $base "/examples"))
    (str:concat "notation=" (repr (spelling:fold-terms $key)))))
(= (spelling:fold-goals $key $node)
   (case $key
     (("Notation" (("(dia (is (Hold (lam a (lam b a)))))" "Start" 4 "established")))
      ("Search" (("(dia (is Yes))" "(Fold Answer Answer (lam x x) (lam xs No) (solved Answer Yes))" 4 "established")
                 ("(dia (is No))" "(Fold Answer Answer (lam x x) (lam xs No) (branch Answer (lnil (SearchTree Answer))))" 4 "established")))
      ("VectorTree" (("(dia (is Yes))" "(Fold Answer (lam x x) (lam n (lam ts (lam results No))) (solved Yes))" 4 "established")
                     ("(dia (is No))" $node 4 "established"))))))
(= (spelling:folds $bin $dir $base)
   (let* (($file (spelling:fold-page))
          ($node "(Fold Answer (lam x x) (lam n (lam ts (lam results No))) (branch (Succ Zero) (vcons Zero VectorTree (solved Yes) (vnil VectorTree))))")
          ($result (map-atom ("Search" "VectorTree" "Notation") $key
             (let* (($path (exam:select $file $key))
                    ($opts (spelling:fold-options $base $key))
                    ($image (exam:run $bin (append ("--ntt" $path) $opts)))
                    (ok (exam:check $path (json:parse-at $image ("theory")) $key))
                    (ok (exam:check $path (json:parse-at $image ("notation")) (repr (spelling:fold-terms $key))))
                    (ok (exam:roundtrip $bin $path $opts $dir)))
               (exam:checked $bin $path $opts (spelling:fold-goals $key $node)))))
          (ok (exam:all folds $result 3))
          ($app (spelling:fold-options $base "VectorTree"))
          (ok (exam:refuse $bin (append ((exam:select $file "VectorTree") "top" (exam:replace $node "(Succ Zero)" "Zero")) $app) "at byte")))
     (exam:refuse $bin (append ("--ntt" (exam:select $file "WrongIndex")) $app) "WrongAllFoldBody")))

; Valid and deliberately invalid selections. Shared by the predicate
; round trip and the separate declaration comparison.
(= (spelling:pages)
   (("tests/langdef/notation/rules.module"
       "Calculus Written Spelled Bodies Families Boxes MoreBoxes Pools TwoPools"
       "Negated Unfinished NoBodies WrongSort Formal Mixed MixedUp")
    ("tests/langdef/notation/families.module" "Numbers Adding" "")
    ("tests/langdef/notation/constants.module" "OneByOne AtOnce" "Twice TwoSorts")
    ("tests/langdef/notation/mixed_names.module" "Calculus Before After Undeclared" "")
    ("tests/langdef/notation/guide.module" "Calculus Unordered" "")
    ("tests/tcalc/absent_judgments_in_words.module" "Words Sentences" "OutputInWords PlaceWithoutNot TwoReadings")
    ("tests/tcalc/undeclared_names_in_words.module"
       "Core Declared Undeclared AllClash BasicClash WrittenOut AsWords" "TwoSorts Several")
    ("examples/Purses.module" "Rho PaidRho Commands GuardedCommands CountedCommands" "")
    ("tests/tcalc/purse_layers_in_words.module" "Rho Steps Paid PaidByHand Coined Shop Purse PurseByHand" "")
    ("tests/tcalc/short_forms_in_words.module" "Atoms Judged Short InFull Nameless" "Mentioned Outside")))
(= (spelling:names $words) (if (== $words "") () (str:split " " $words)))
(= (spelling:page $bin $dir ($source $yes $no))
   (let* (($allowed (spelling:names $yes))
          ($refused (spelling:names $no))
          ($ok (map-atom $allowed $name
               (let* (($entry (exam:select $source $name))
                      ($view (exam:run $bin ("--ntt" $entry)))
                      (ok (exam:check $entry (json:parse-at $view ("theory")) $name)))
                 (exam:roundtrip $bin $entry () $dir))))
          (ok (exam:all $source $ok (size-atom $allowed))))
     (exam:all $source (map-atom $refused $name
              (exam:refuse $bin ("--ntt" (exam:select $source $name)) "at byte")) (size-atom $refused))))
(= (spelling:pages $bin $dir)
   (exam:all pages (map-atom (spelling:pages) $entry (spelling:page $bin $dir $entry)) 10))
