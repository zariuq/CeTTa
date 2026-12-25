; A list goes on with its separator until a word closes it. A list at the
; end of an operator goes on wherever its separator follows, until an outer
; operator takes its operator. Another operator that would go on with the
; same word needs brackets there: a text without them is refused, and what
; is printed has them.
!(import! &self (library lang))
(= (comes-back $l $term)
   (let $text (lang:repr $l $term)
     (if (== (lang:parse $l $text) $term) $text (changed $term $text))))

!(lang:use program "tests/langdef/notation/lists.module" "Program")
(= (rule) (lang:at program ("Rule")))
(= (statement) (lang:at program ("Statement")))
!(println! (before-an-operator (lang:parse (statement) r#"print 1, 1 then print 1, 1"#)))
!(println! (lists-at-both-ends (lang:parse (rule) r#"1, 1 |- 1 & 1 |- 1, 1"#)))
!(println! (no-members (lang:parse (rule) r#"|- & 1 |-"#)))
!(println! (order-in-a-member (lang:parse (statement) r#"print 1 + 1, 1 then print 1"#)))
!(println! (separator-in-brackets (lang:parse (statement) r#"print (1, 1), 1"#)))
!(println! (separator-of-another-list (lang:parse (statement) r#"print 1; 1, 1"#)))
!(println! (one-statement (lang:parse (lang:at program ("Program")) r#"print (1; 1)"#)))
!(println! (two-statements (lang:parse (lang:at program ("Program")) r#"print 1; print 1"#)))
!(println! (no-statement (lang:parse (lang:at program ("Program")) r#"print 1; 1"#)))
!(println! (come-back
  (comes-back (statement) ("Then" ("Then" ("Print" ("One") ("One")) ("Print" ("One"))) ("Print" ("Pair" ("One") ("One")) ("One"))))
  (comes-back (rule) ("Both" ("Entails" ((Vec "Expr") ("One") ("Pair" ("One") ("One"))) ((Vec "Expr") ("One") ("One"))) ("Entails" ((Vec "Expr")) ((Vec "Expr") ("One")))))
  (comes-back (lang:at program ("Program")) ("Program" ("Print" ("Later" ("One") ("One")))))
  (comes-back (lang:at program ("Program")) ("Program" ("Print" ("One") ("Later" ("One") ("One"))) ("Print" ("One"))))))

; The list that began last goes on, and a list in brackets has only one member of a list around with the same separator.
!(lang:use nested "tests/langdef/notation/lists.module" "Nested")
!(println! (the-last-list (lang:parse nested r#"do do skip, skip"#)))
!(println! (list-in-brackets (lang:parse nested r#"do (do skip), skip"#)))
!(println! (list-in-a-list (lang:parse nested r#"{do skip, skip}"#)))
!(println! (order-behind-a-list (lang:parse nested r#"do skip, skip then skip, skip"#)))
!(println! (come-back
  (comes-back nested ("Block" ((Vec "Statement") ("Do" ((Vec "Statement") ("Skip") ("Skip"))) ("Do" ((Vec "Statement") ("Skip"))))))
  (comes-back nested ("Do" ((Vec "Statement") ("Do" ((Vec "Statement") ("Skip"))) ("Do" ((Vec "Statement") ("Skip") ("Skip"))))))
  (comes-back nested ("Then" ("Do" ((Vec "Statement") ("Skip") ("Skip"))) ("Do" ((Vec "Statement") ("Then" ("Skip") ("Skip")) ("Skip")))))))

!(lang:use repeated "tests/langdef/notation/lists.module" "Repeated")
!(println! (goes-on-with-its-list (lang:parse repeated r#"b, i, i"#)))
!(println! (once-more (lang:parse repeated r#"b, i,"#)))
!(println! (once-more-in-brackets (lang:parse repeated r#"(b, i),"#)))
!(println! (come-back
  (comes-back repeated ("With" ("With" ("Base") ((HashSet "Item") ("Item"))) ((HashSet "Item") ("Item"))))
  (comes-back repeated ("With" ("With" ("Base") ((HashSet "Item"))) ((HashSet "Item"))))))

!(lang:use commas "tests/langdef/notation/lists.module" "Commas")
!(println! (operands (lang:parse commas r#""Pair"(x, x)"#)))
!(println! (operands-with-a-comma (lang:parse commas r#""Pair"(x (, x), , x)"#)))
!(println! (operand-too-few (lang:parse commas r#""Pair"(x , x , x)"#)))
!(println! (row (lang:parse commas r#"x , x"#)))
!(println! (come-back
  (comes-back commas ("Pair" ("Apply" ("X") ("Comma" ("X"))) ("Comma" ("X"))))
  (comes-back commas ("Apply" ("Comma" ("X")) ("Comma" ("X"))))))

!(lang:use conditions "tests/langdef/notation/lists.module" "Conditions")
!(println! (before-a-word (lang:parse conditions r#"f(if x then x, x else x)"#)))
!(println! (before-a-separator (lang:parse conditions r#"f(if x then x, x)"#)))
!(println! (without-a-list (lang:parse conditions r#"if x then x, x"#)))
!(println! (come-back
  (comes-back conditions ("Call" ("IfElse" ("X") ("Pair" ("X") ("X")) ("Pair" ("X") ("X"))) ("X")))
  (comes-back conditions ("Call" ("If" ("Pair" ("X") ("X")) ("Pair" ("X") ("X")))))))

!(lang:use functions "tests/langdef/notation/lists.module" "Functions")
!(println! (two-functions (lang:parse (lang:at functions ("Statement")) r#"each x. x, y. y"#)))
!(println! (functions-with-a-pair (lang:parse (lang:at functions ("Statement")) r#"each x. (x, x), y. y"#)))
!(println! (come-back
  (comes-back (lang:at functions ("Statement")) (lang:parse (lang:at functions ("Statement")) r#"(each (x. x), (y. (y, y))) then each x. y. x"#))))

; The body of the only member goes on to the end, also over the separator.
!(lang:use arguments "tests/langdef/notation/lists.module" "Arguments")
(= (arguments-text) (lang:at arguments ("Arguments")))
!(println! (without-a-word (lang:parse (arguments-text) r#"x, y"#)))
!(println! (only-a-function (lang:parse (arguments-text) r#"x. x, x"#)))
!(println! (function-between (lang:parse (arguments-text) r#"x, y. y, z"#)))
!(println! (function-in-brackets (lang:parse (arguments-text) r#"(x. x), y"#)))
!(println! (pair-or-list (lang:parse (arguments-text) r#"(x, y)"#)))
!(println! (come-back
  (comes-back (arguments-text) (lang:parse (arguments-text) r#"x, y"#))
  (comes-back (arguments-text) (lang:parse (arguments-text) r#""Arguments"([(x, y)])"#))
  (comes-back (arguments-text) (lang:parse (arguments-text) r#"x. x, x"#))
  (comes-back (arguments-text) (lang:parse (arguments-text) r#"(x. x), (y, z)"#))))

!(lang:use clauses "tests/langdef/notation/lists.module" "Clauses")
!(println! (list-before-a-clause (lang:parse clauses r#"do x ,x"#)))
!(println! (clause-behind-brackets (lang:parse clauses r#"(do x) ,x"#)))
!(println! (clause-behind-no-list (lang:parse clauses r#"do ,x"#)))
!(println! (come-back
  (comes-back clauses ("With" ("With" ("Do" ("X") ("X")) ("Clause" ("X"))) ("Clause" ("X"))))
  (comes-back clauses ("With" ("Do") ("Clause" ("X"))))))

!(lang:use blocks "tests/langdef/notation/lists.module" "Blocks")
!(println! (only-member (lang:parse (lang:at blocks ("Block")) r#"(skip ,x)"#)))
!(println! (only-member-without-brackets (lang:parse (lang:at blocks ("Block")) r#"skip ,x"#)))
!(println! (come-back
  (comes-back (lang:at blocks ("Block")) ("Block" ("With" ("Skip") ("Clause" ("X")))))
  (comes-back (lang:at blocks ("Block")) ("Block" ("With" ("Do" ("X")) ("Clause" ("X"))) ("Skip")))))

!(lang:use beside "tests/langdef/notation/lists.module" "Beside")
!(println! (first-list (lang:parse (lang:at beside ("Row")) r#"row 1, 1"#)))
!(println! (both-lists (lang:parse (lang:at beside ("Row")) r#"row 1, 1 1, - 1"#)))
!(println! (a-list-of-them (lang:parse (lang:at beside ("Row")) r#"[line 1, line i, line 1 i]"#)))
!(println! (only-one-member (lang:parse (lang:at beside ("Row")) r#"[line 1, 1]"#)))
!(println! (which-list (lang:parse (lang:at beside ("Row")) r#"[row 1, row 1 1]"#)))
!(println! (come-back
  (comes-back (lang:at beside ("Row")) ("Row" ((Vec "Expr") ("Not" ("One")) ("One")) ((Vec "Expr") ("Not" ("One")) ("One"))))
  (comes-back (lang:at beside ("Row")) ("Row" ((Vec "Expr")) ((Vec "Expr") ("One"))))
  (comes-back (lang:at beside ("Row")) ("Rows" ("Row" ((Vec "Expr") ("One") ("One")) ((Vec "Expr"))) ("Row" ((Vec "Expr") ("One")) ((Vec "Expr")))))
  (comes-back (lang:at beside ("Row")) ("Rows" ("Line" ((Vec "Expr") ("One") ("One")) ((Vec "Item"))) ("Line" ((Vec "Expr") ("One")) ((Vec "Item")))))))
