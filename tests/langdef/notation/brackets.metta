; Brackets group, but where a term can stand that the page itself writes in
; brackets, they mean this term.
!(import! &self (library lang))

(= (comes-back $l $term)
   (let $text (lang:repr $l $term)
     (if (== (lang:parse $l $text) $term) same (changed $term $text))))

!(lang:use annotated "tests/langdef/notation/brackets.module" "Annotated")
!(println! (grouped-type (lang:parse annotated r#"x : (int -> int) -> int"#)))
!(println! (kept-brackets (lang:parse annotated r#"((x : int)) @ (x)"#)))
!(println! (type-alone (lang:parse (lang:at annotated "Type") r#"((int -> int)) -> int"#)))
!(println! (no-type (lang:parse annotated r#"x : (x @ x : int)"#) (lang:parse annotated r#"(int)"#)))
!(println! (printed-type (lang:repr annotated ("Has" ("X") ("To" ("To" ("Int") ("Int")) ("Int"))))))
!(println! (come-back
  (comes-back annotated ("Has" ("Group" ("Has" ("X") ("Int"))) ("To" ("To" ("Int") ("Int")) ("Int"))))
  (comes-back annotated ("Apply" ("X") ("Apply" ("X") ("X"))))
  (comes-back annotated ("Apply" ("X") ("Has" ("X") ("Int"))))))

!(lang:use arrows "tests/langdef/notation/brackets.module" "Arrows")
!(println! (type-beside-names (lang:parse arrows r#"y => y : (int -> int) -> int"#)))
!(println! (no-name-in-brackets (lang:parse arrows r#"(y) => y"#)))

!(lang:use listed "tests/langdef/notation/brackets.module" "Listed")
!(println! (one-member (lang:parse listed r#"(x)"#)))
!(println! (members (lang:parse listed r#"((), (x, x : (int -> int) -> int))"#)))
!(println! (types-make-no-list (lang:parse listed r#"x : (int, int)"#)))

!(lang:use sections "tests/langdef/notation/brackets.module" "Sections")
!(println! (grouped-beside-a-word (lang:parse sections r#"x + (x + (+))"#)))
!(println! (come-back (comes-back sections ("Add" ("Plus") ("Add" ("Plus") ("X"))))))

!(lang:use functions "tests/langdef/notation/brackets.module" "Functions")
!(println! (function-in-front (lang:parse functions r#"(x. x) y"#)))
!(println! (functions-within (lang:repr functions (lang:parse functions r#"x. y. x y (z. z)"#))))
!(lang:use two-functions "tests/langdef/notation/brackets.module" "TwoFunctions")
!(println! (which-function (lang:parse (lang:at two-functions "Term") r#"x. y"#)))

!(lang:use handed "tests/langdef/notation/brackets.module" "Handed")
!(println! (function-in-brackets (lang:parse handed r#"(x. (x)) @ (y)"#)))
!(println! (no-function (lang:parse handed r#"((x. x) @ y) @ y"#)))

!(lang:use guillemets "tests/langdef/notation/brackets.module" "Guillemets")
!(println! (a-name (lang:parse guillemets r#"« one »"#)))
!(println! (as-a-tree (lang:repr guillemets ("Quote" ("One")))))
!(println! (come-back (comes-back guillemets ("Quote" ("Quote" ("One"))))))

!(lang:use points "tests/langdef/notation/brackets.module" "Points")
!(println! (function-without-brackets (lang:parse points r#"fun x. x"#)))
!(println! (function-as-a-member (lang:parse points r#"(one . fun ^x. x . one)"#)))
!(println! (point-in-brackets (lang:parse points r#"(fun x. x)"#)))
!(println! (come-back (comes-back points ("Fun" (x. ("Path" ("Fun" (y. y)) x))))))

; The shortest way from one sort to another is meant.
!(lang:use circle "tests/langdef/notation/brackets.module" "Circle")
!(println! (at-each-sort (lang:parse (lang:at circle "Word") "a") (lang:parse (lang:at circle "Phrase") "a") (lang:parse (lang:at circle "Text") "a")))
!(println! (round-the-circle (lang:repr (lang:at circle "Phrase") ("Phrase" ("Quote" ("Text" ("Phrase" ("A"))))))))
!(println! (come-back (comes-back (lang:at circle "Phrase") ("Phrase" ("Quote" ("Text" ("Phrase" ("A"))))))))
