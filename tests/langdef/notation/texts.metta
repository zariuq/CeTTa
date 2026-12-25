; Texts of a language in a program. A text is a term where it stands, $x in it
; is a variable of the program, and $b[x] a variable for a term that may use x.
!(import! &self (library lang))
!(lang:use sum "tests/langdef/notation/orders.module" "Ordered")
!(lang:use calc "tests/langdef/notation/rules.module" "Calculus")
!(lang:use boxes "tests/langdef/notation/orders.module" "Boxes")
!(lang:use price "tests/langdef/notation/texts.module" "Prices")

; Facts, patterns, and both sides of equations
!(println! (a-term sum#"1 + 1 * 1"#))
(known sum#"1 + 1"#)
(known sum#"1 * 1 + 1"#)
(known sum#"1 * (1 + 1)"#)
!(println! (a-pattern (collapse (match &self (known sum#"$a * ($b + $c)"#) ($a $b $c)))))
!(println! (one-variable-twice (collapse (match &self (known sum#"$a + $a"#) $a))))
(= (turned sum#"$a + $b"#) sum#"$b + $a"#)
(= (turned sum#"$a * $b"#) sum#"$b * $a"#)
!(println! (a-template (lang:repr sum (turned sum#"1 * 1 + 1"#))))
!(println! (brackets-where-needed (let $x sum#"1 + 1"# (lang:repr sum sum#"$x * 1 + $x"#))))

; $b[x] stands for every body of a binder, whatever its variable is called.
(= (argument calc#"fun x : $A => $b[x]"#) $A)
(= (body calc#"fun x : $A => $b[x]"#) $b)
!(println! (a-domain (lang:repr calc (argument calc#"fun y : Type Type => y"#))))
!(println! (a-body (lang:repr calc (body calc#"fun y : Type => fun x : y => y x"#))))
(some-function calc#"fun y : Type => y"#)
(some-function calc#"fun y : Type Type => Type"#)
!(println! (a-body-with-the-name (collapse (match &self (some-function calc#"fun x : Type => $b[x]"#) (lang:repr calc $b)))))
!(println! (a-body-without-it (collapse (match &self (some-function calc#"fun x : Type Type => $b[x]"#) (lang:repr calc $b)))))
; A free name is not caught by a binder of the same name.
!(println! (not-caught (lang:repr calc (let $b calc#"y"# calc#"fun y : Type => $b y"#))))

; The other members of a collection are a variable too.
!(println! (the-others (lang:repr boxes boxes#"box "Bag"({one, ...$others})"#)))

; A language with a $ of its own writes a variable #$x.
!(println! (its-own-sign price#"$5 + $7"#))
!(println! (a-variable-beside-it (let price#"#$p + $7"# price#"$5 + $7"# (lang:repr price $p))))

; Terms of the language are shown as its texts, other data stays as it is.
!(println! (shown (lang:show sum (answer sum#"1 + 1"# (from sum#"1 * 1"#) 7))))
!(println! (no-term (lang:parse sum r#"1 + $x $y"#)))
!(println! (no-variable-here (lang:parse price r#"$5 + $p"#)))
; A sign that no word begins with stands where others could, and the first fault of a text is the one to know.
!(println! (no-such-sign (lang:parse sum r#"1 + & 1"#)))
!(println! (nor-here (lang:parse sum r#"1 & 1"#)))
!(println! (the-first-fault (lang:parse sum r#"1 + + 1 & 1"#)))
