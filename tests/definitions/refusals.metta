; Faults of writing that a definition is refused for: Heap.module with one text replaced by another, and a word of the
; report.  (fault NAME OLD NEW WORD)
(= (heap:faults) (
  (fault "a-term-of-another-sort" "\"load\"(\"heap\"(xs), a) ~> \"heap\"(\"::\"(a, xs));" "\"load\"(\"heap\"(xs), a) ~> \"heap\"(a);" "load")
  (fault "a-constructor-that-is-not-declared" "|- \"initial\"() ~> \"heap\"(\"[]\"());" "|- \"initial\"() ~> \"pile\"(\"[]\"());" "pile")
  (fault "another-number-of-arguments" "|- \"initial\"() ~> \"heap\"(\"[]\"());" "|- \"initial\"() ~> \"heap\"(\"[]\"(), \"[]\"());" "heap")
  (fault "a-constructor-declared-twice" "\"any\". |- \"any\" : Name;" "\"any\". |- \"any\" : Name; \"any\". |- \"any\" : Name;" "twice")
  (fault "a-relation-that-is-not-built-in" "\"int-add\"(n, \"1\"(), m)" "\"int-power\"(n, \"1\"(), m)" "int-power")
  (fault "a-variable-of-another-sort" "\"member.here\". x:Atom, xs:Atoms |-" "\"member.here\". x:Name, xs:Atoms |-" "member.here")
  (fault "a-definition-with-equations" "    Rewrites {" "    Equations {
      \"heap.order\". x:Atom, y:Atom, xs:Atoms |- \"heap\"(\"::\"(x, \"::\"(y, xs))) = \"heap\"(\"::\"(y, \"::\"(x, xs)));
    }
    Rewrites {" "are not compiled")
  (fault "a-text-that-is-no-module" "Rewrites {" "Rewrites (" "cannot be read")))
