; Rules of HE.module made wrong, one at a time (lib/definition_mutations.metta).
(= (he:mutations) (
  (mutation "an-Atom-argument-is-evaluated" "HE.module"
    "\"distinct\"(m, \"Variable\"()) |- \"passes\"(m, \"symbol\"(\"Atom\"())) ~> \"tt\"();"
    "\"distinct\"(m, \"Variable\"()) |- \"passes\"(m, \"symbol\"(\"Atom\"())) ~> \"ff\"();")
  (mutation "errors-beside-successes" "HE.module"
    "\"filtered\"(\"::\"(s, ss), rs) ~> \"::\"(s, ss);" "\"filtered\"(\"::\"(s, ss), rs) ~> rs;")
  (mutation "an-error-in-an-argument-is-passed-on" "HE.module"
    "\"different\"(h, a), \"isEmptyOrError\"(h) ~> r |- \"changedError\"(h, a) ~> r;"
    "\"different\"(h, a), \"isEmptyOrError\"(h) ~> r |- \"changedError\"(h, a) ~> \"ff\"();")
  (mutation "a-wrong-type-is-no-error" "HE.module"
    "\"badTypes\"(a, t, us) ~> es |- \"cast\"(\"ff\"(), a, t, us) ~> es;"
    "\"badTypes\"(a, t, us) ~> es |- \"cast\"(\"ff\"(), a, t, us) ~> \"::\"(a, \"[]\"());")
  (mutation "the-position-of-a-wrong-argument" "HE.module"
    "\"int-add\"(i, \"1\"(), j), \"checkArguments\"" "\"int-add\"(i, \"0\"(), j), \"checkArguments\"")
  (mutation "one-equation-only" "HE.module"
    "\"instanceBody\"(m, r, n, bs) ~> cs, \"queryEquations\"(es, a, cs) ~> all"
    "\"instanceBody\"(m, r, n, bs) ~> cs, \"queryEquations\"(\"no-equation\"(), a, cs) ~> all")
  (mutation "the-type-variables-of-a-call-are-forgotten" "HE.module"
    "\"solved\"(b, r) ~> r1, \"apart\"(r1) ~> r2" "\"solved\"(\"unbound\"(), r) ~> r1, \"apart\"(r1) ~> r2")
  (mutation "a-program-goes-on-after-an-error" "HE.module"
    "\"afterwards\"(\"tt\"(), w) ~> \"ended\"();" "\"afterwards\"(\"tt\"(), w) ~> w;")
  (mutation "Empty-is-an-answer" "HE.module"
    "\"withoutEmpty\"(rs) ~> ss |- \"withoutEmpty\"(\"::\"(\"symbol\"(\"Empty\"()), rs)) ~> ss;"
    "\"withoutEmpty\"(rs) ~> ss |- \"withoutEmpty\"(\"::\"(\"symbol\"(\"Empty\"()), rs)) ~> \"::\"(\"symbol\"(\"Empty\"()), ss);")
  (mutation "unify-takes-the-wrong-branch" "HE.module"
    "\"evalAtom\"(w, no, t) ~> rs |- \"unifyResult\"(\"mismatch\"(), w, yes, no, t) ~> rs;"
    "\"evalAtom\"(w, yes, t) ~> rs |- \"unifyResult\"(\"mismatch\"(), w, yes, no, t) ~> rs;")
  (mutation "a-result-of-type-Expression-is-held" "HE.module"
    "\"returnType\"(\"symbol\"(\"Expression\"())) ~> \"symbol\"(\"%Undefined%\"());"
    "\"returnType\"(\"symbol\"(\"Expression\"())) ~> \"symbol\"(\"Expression\"());")
  (mutation "different-atoms-are-equal" "HE.module"
    "\"different\"(x, y) |- \"sameAtom\"(\"ff\"(), x, y) ~> \"native-ok\"(\"::\"(\"grounded\"(\"bool\"(\"ff\"())), \"[]\"()));"
    "\"different\"(x, y) |- \"sameAtom\"(\"ff\"(), x, y) ~> \"native-ok\"(\"::\"(\"grounded\"(\"bool\"(\"tt\"())), \"[]\"()));")))
