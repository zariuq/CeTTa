!(import! &self (library lang))
!(lang:use calc "tests/langdef/notation/guide.module" "Calculus")

; A text as a term, and a term as a text
!(println! (a-term (lang:parse calc "1 + 1 * 1")))
!(println! (a-text (lang:repr calc ("Mul" ("Add" ("One") ("One")) ("One")))))

; Texts as patterns and templates: $a is a variable of the program, and $b[x] is the whole abstraction x. b.
(= (twice calc#"$a"#) calc#"$a + $a"#)
(= (called calc#"fun x => $b[x]"# $a) calc#"(fun x => $b[x])($a)"#)
!(println! (a-sum (lang:repr calc (twice calc#"1 * 1"#))))
!(println! (a-call (lang:repr calc (called calc#"fun y => y * y"# calc#"1 + 1"#))))

; What cannot be read, or can be read in two ways, is refused.
!(println! (no-term (lang:parse calc "1 + * 1")))
!(lang:use loose "tests/langdef/notation/guide.module" "Unordered")
!(println! (without-an-order (lang:parse loose "1 + 1 * 1")))
!(println! (with-brackets (lang:parse loose "1 + (1 * 1)")))
