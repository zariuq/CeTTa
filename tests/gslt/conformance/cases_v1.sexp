(gslt-conformance-suite-v1
  (fixtures
    (gslt-language-fixture ChoiceNatV1
      (GSLTLanguageDefWireV1
        "ChoiceNatV1"
        (LCons (TypeDecl "Nat" CarrierAst) LNil)
        (LCons (GrammarRule "Zero" "Nat" LNil LNil EvalNone)
          (LCons (GrammarRule "Succ" "Nat"
                   (LCons (TermSimple "n" (TBase "Nat")) LNil) LNil EvalNone)
            (LCons (GrammarRule "Choice" "Nat"
                     (LCons (TermSimple "x" (TBase "Nat")) LNil) LNil EvalNone)
              (LCons (GrammarRule "Left" "Nat"
                       (LCons (TermSimple "x" (TBase "Nat")) LNil) LNil EvalNone)
                (LCons (GrammarRule "Right" "Nat"
                         (LCons (TermSimple "x" (TBase "Nat")) LNil) LNil EvalNone)
                  (LCons (GrammarRule "Wrap" "Nat"
                           (LCons (TermSimple "x" (TBase "Nat")) LNil) LNil EvalNone)
                    LNil))))))
        LNil
        (LCons
          (RewriteRule "step-left"
            (LCons (TypeBinding "x" (TBase "Nat")) LNil)
            LNil
            (PApp "Choice" (LCons (FVar "x") LNil))
            (PApp "Left" (LCons (FVar "x") LNil)))
          (LCons
            (RewriteRule "step-right"
              (LCons (TypeBinding "x" (TBase "Nat")) LNil)
              LNil
              (PApp "Choice" (LCons (FVar "x") LNil))
              (PApp "Right" (LCons (FVar "x") LNil)))
            (LCons
              (RewriteRule "step-wrap-cong"
                (LCons (TypeBinding "x" (TBase "Nat"))
                  (LCons (TypeBinding "y" (TBase "Nat")) LNil))
                (LCons (Congruence (FVar "x") (FVar "y")) LNil)
                (PApp "Wrap" (LCons (FVar "x") LNil))
                (PApp "Wrap" (LCons (FVar "y") LNil)))
              LNil))))))

  (cases
    (gslt-case parse-bnf-valid parse
      ("langdef/bnf/plain_bnf_source_v1.metta"
       "langdef/bnf/plain_bnf_parser_profile_v1.metta"
       "<s> ::= \"x\"\n")
      (expect-parse-accepted PlainBnfSourceV1))

    (gslt-case parse-bnf-rejected parse
      ("langdef/bnf/plain_bnf_source_v1.metta"
       "langdef/bnf/plain_bnf_parser_profile_v1.metta"
       "not valid bnf")
      (expect-parse-rejected PlainBnfSourceV1))

    (gslt-case parse-refuse-non-string parse
      ("langdef/bnf/plain_bnf_source_v1.metta"
       "langdef/bnf/plain_bnf_parser_profile_v1.metta"
       42)
      (expect-refused request))

    (gslt-case parse-refuse-bad-handle parse-raw
      (NotAParser "<s> ::= \"x\"\n")
      (expect-refused request))

    (gslt-case admit-pattern-valid admit-pattern
      (ChoiceNatV1 "Nat"
       (PApp "Succ" (LCons (PApp "Zero" LNil) LNil)))
      (expect-ok (Gslt:Admitted)))

    (gslt-case admit-pattern-unknown-ctor admit-pattern
      (ChoiceNatV1 "Nat"
       (PApp "Bogus" LNil))
      (expect-ok-rejected))

    (gslt-case admit-pattern-refuse-malformed admit-pattern
      (ChoiceNatV1 "Nat"
       (NotAPattern 1))
      (expect-refused request))

    (gslt-case admit-term-valid admit-term
      (ChoiceNatV1 "Nat" (Succ (Zero)))
      (expect-ok (Gslt:Admitted)))

    (gslt-case admit-term-invalid admit-term
      (ChoiceNatV1 "Nat" (Bogus))
      (expect-ok-rejected))

    (gslt-case admit-term-refuse-bad-handle admit-term-raw
      (NotALanguage "Nat" (Zero))
      (expect-refused request))

    (gslt-case alpha-equal-renamed-lambda alpha-equal
      ((PLam (BSome "x") (Var 0))
       (PLam (BSome "y") (Var 0)))
      (expect-bool true))

    (gslt-case alpha-equal-renamed-multilam alpha-equal
      ((PMultiLam 2 (LCons "a" (LCons "b" LNil))
         (PApp "Pair" (LCons (Var 0) (LCons (Var 1) LNil))))
       (PMultiLam 2 (LCons "u" (LCons "v" LNil))
         (PApp "Pair" (LCons (Var 0) (LCons (Var 1) LNil)))))
      (expect-bool true))

    (gslt-case alpha-equal-free-var-differs alpha-equal
      ((PLam (BSome "x") (FVar "x"))
       (PLam (BSome "y") (FVar "y")))
      (expect-bool false))

    (gslt-case alpha-equal-bvar-index-differs alpha-equal
      ((PLam (BSome "x") (Var 0))
       (PLam (BSome "x") (Var 1)))
      (expect-bool false))

    (gslt-case alpha-equal-multilam-arity-differs alpha-equal
      ((PMultiLam 2 (LCons "a" (LCons "b" LNil)) (Var 0))
       (PMultiLam 3 (LCons "a" (LCons "b" (LCons "c" LNil))) (Var 0)))
      (expect-bool false))

    (gslt-case alpha-equal-refuse-malformed alpha-equal
      ((NotAPattern 1) (FVar "x"))
      (expect-refused request))

    (gslt-case free-names-closed free-names
      ((PLam (BSome "x") (Var 0)))
      (expect-ok ()))

    (gslt-case free-names-distinct-ordered free-names
      ((PApp "Triple"
         (LCons (FVar "x")
           (LCons (PLam (BSome "y")
                    (PApp "Pair" (LCons (Var 0) (LCons (FVar "z") LNil))))
             (LCons (FVar "x") LNil)))))
      (expect-ok ("x" "z")))

    (gslt-case free-names-subst free-names
      ((PSubst
         (PApp "App" (LCons (Var 0) (LCons (FVar "a") LNil)))
         (FVar "b")))
      (expect-ok ("a" "b")))

    (gslt-case free-names-refuse-malformed free-names
      ((NotAPattern))
      (expect-refused request))

    (gslt-case compose-two-presentations compose
      (((gslt-presentation-v1 CoreOneV1
           (signature (operator mk 1) (operator step 2))
           (equations)
           (rewrites
             (rule step-mk (head (step (mk ?x) ?x)) (body))))
        (gslt-presentation-v1 CoreTwoV1
           (signature (operator wrap 1))
           (equations)
           (rewrites
             (rule step-wrap (head (step (wrap ?x) ?y)) (body (step ?x ?y)))))))
      (expect-composition 2 3 0 2))

    (gslt-case compose-empty-refused compose
      (())
      (expect-refused request))

    (gslt-case compose-malformed-refused compose
      (((not-a-presentation)))
      (expect-refused request))

    (gslt-case rewrite-steps-nondet-two-outcomes rewrite-steps
      (ChoiceNatV1 1 10000 (LangDef:RelationRows)
       (PApp "Choice" (LCons (FVar "x") LNil)))
      (expect-cursor
        ((Gslt:RewriteOutcome (PApp "Left" (LCons (FVar "x") LNil)) "step-left")
         (Gslt:RewriteOutcome (PApp "Right" (LCons (FVar "x") LNil)) "step-right"))
        false))

    (gslt-case rewrite-steps-no-match-empty-cursor rewrite-steps
      (ChoiceNatV1 1 10000 (LangDef:RelationRows)
       (PApp "Zero" LNil))
      (expect-cursor () false))

    (gslt-case rewrite-steps-congruence-fuel-two rewrite-steps
      (ChoiceNatV1 2 10000 (LangDef:RelationRows)
       (PApp "Wrap" (LCons (PApp "Choice" (LCons (PApp "Zero" LNil) LNil)) LNil)))
      (expect-cursor
        ((Gslt:RewriteOutcome
           (PApp "Wrap" (LCons (PApp "Left" (LCons (PApp "Zero" LNil) LNil)) LNil))
           "step-wrap-cong")
         (Gslt:RewriteOutcome
           (PApp "Wrap" (LCons (PApp "Right" (LCons (PApp "Zero" LNil) LNil)) LNil))
           "step-wrap-cong"))
        false))

    (gslt-case rewrite-steps-congruence-fuel-exhausted rewrite-steps
      (ChoiceNatV1 1 10000 (LangDef:RelationRows)
       (PApp "Wrap" (LCons (PApp "Choice" (LCons (PApp "Zero" LNil) LNil)) LNil)))
      (expect-cursor () true))

    (gslt-case rewrite-steps-refuse-negative-fuel rewrite-steps
      (ChoiceNatV1 -1 10000 (LangDef:RelationRows)
       (PApp "Zero" LNil))
      (expect-refused request))

    (gslt-case rewrite-steps-refuse-malformed-wire rewrite-steps
      (ChoiceNatV1 1 10000 (LangDef:RelationRows)
       (NotAPattern))
      (expect-refused request))

    (gslt-case gslt-tcalc-valid gslt-tcalc
      (((gslt-presentation-v1 TcalcIdV1
           (signature (operator Box 1) (operator Unbox 2))
           (equations)
           (rewrites
             (rule unbox-v1 (head (Unbox (Box ?x) ?x)) (body)))))
       ("Unbox:10"))
      (expect-tcalc-ok))

    (gslt-case gslt-tcalc-refuse-unrealized gslt-tcalc
      (((gslt-presentation-v1 TcalcRefusedV1
           (signature
             (operator mystery 1)
             (operator Ask 2)
             (operator oslf-external-relation-decl-v1 2))
           (equations)
           (rewrites
             (rule mystery-cap (head (oslf-external-relation-decl-v1 mystery 1)) (body))
             (rule ask-v1 (head (Ask ?x Yes)) (body (mystery ?x))))))
       ("Ask:10"))
      (expect-refused request))

    (gslt-case gslt-tcalc-refuse-empty-modes gslt-tcalc
      (((gslt-presentation-v1 TcalcIdV1
           (signature (operator Box 1) (operator Unbox 2))
           (equations)
           (rewrites
             (rule unbox-v1 (head (Unbox (Box ?x) ?x)) (body)))))
       ())
      (expect-refused request))))
