(GSLTLanguageDefWireV1 "AstCoreV1"
  (LCons (TypeDecl "Integer" CarrierBuiltinInt)
  (LCons (TypeDecl "String" CarrierBuiltinString)
  (LCons (TypeDecl "AstTerm" CarrierAst)
  (LCons (TypeDecl "AstLabel" CarrierAst)
  (LCons (TypeDecl "AstCollKind" CarrierAst)
  (LCons (TypeDecl "AstTermList" CarrierAst)
  (LCons (TypeDecl "AstStringList" CarrierAst)
  (LCons (TypeDecl "AstOptString" CarrierAst)
  (LCons (TypeDecl "AstSpan" CarrierAst)
  LNil)))))))))

  (LCons (GrammarRule "ast-v1:fvar" "AstTerm"
    (LCons (TermSimple "name" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:bvar" "AstTerm"
    (LCons (TermSimple "index" (TBase "Integer")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:apply" "AstTerm"
    (LCons (TermSimple "label" (TBase "AstLabel"))
    (LCons (TermSimple "args" (TBase "AstTermList")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:coll" "AstTerm"
    (LCons (TermSimple "kind" (TBase "AstCollKind"))
    (LCons (TermSimple "elems" (TBase "AstTermList"))
    (LCons (TermSimple "rest" (TBase "AstOptString")) LNil)))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:lambda" "AstTerm"
    (LCons (TermSimple "hint" (TBase "AstOptString"))
    (LCons (TermSimple "body" (TBase "AstTerm")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:mlambda" "AstTerm"
    (LCons (TermSimple "arity" (TBase "Integer"))
    (LCons (TermSimple "hints" (TBase "AstStringList"))
    (LCons (TermSimple "body" (TBase "AstTerm")) LNil)))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:subst" "AstTerm"
    (LCons (TermSimple "body" (TBase "AstTerm"))
    (LCons (TermSimple "value" (TBase "AstTerm")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:spanned" "AstTerm"
    (LCons (TermSimple "term" (TBase "AstTerm"))
    (LCons (TermSimple "span" (TBase "AstSpan")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:lit-int" "AstTerm"
    (LCons (TermSimple "value" (TBase "Integer")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:lit-string" "AstTerm"
    (LCons (TermSimple "value" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:lit-symbol" "AstTerm"
    (LCons (TermSimple "value" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:label-string" "AstLabel"
    (LCons (TermSimple "text" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:label-symbol" "AstLabel"
    (LCons (TermSimple "text" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:kind-bag" "AstCollKind"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:kind-set" "AstCollKind"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:kind-vec" "AstCollKind"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:terms-nil" "AstTermList"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:terms-cons" "AstTermList"
    (LCons (TermSimple "head" (TBase "AstTerm"))
    (LCons (TermSimple "tail" (TBase "AstTermList")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:strings-nil" "AstStringList"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:strings-cons" "AstStringList"
    (LCons (TermSimple "head" (TBase "String"))
    (LCons (TermSimple "tail" (TBase "AstStringList")) LNil))
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:opt-none" "AstOptString"
    LNil LNil EvalNone)
  (LCons (GrammarRule "ast-v1:opt-some" "AstOptString"
    (LCons (TermSimple "value" (TBase "String")) LNil)
    LNil EvalNone)
  (LCons (GrammarRule "ast-v1:span" "AstSpan"
    (LCons (TermSimple "start" (TBase "Integer"))
    (LCons (TermSimple "stop" (TBase "Integer")) LNil))
    LNil EvalNone)
  LNil)))))))))))))))))))))))
  LNil
  LNil)
