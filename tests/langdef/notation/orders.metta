; A text is read as every term it can stand for. The sorts decide between
; them, then the order that the page gives its operators. A text that is
; left with two readings is refused with both. To print a term and to read
; it again gives the term.
!(import! &self (library lang))
!(lang:use plain "tests/langdef/notation/orders.module" "Plain")
!(lang:use ordered "tests/langdef/notation/orders.module" "Ordered")
!(lang:use alike "tests/langdef/notation/orders.module" "Alike")

!(println! (no-order (lang:parse plain r#"1 + 1 * 1"#)))
!(println! (no-side (lang:parse plain r#"1 + 1 + 1"#)))
!(println! (brackets (lang:parse plain r#"1 + (1 * 1)"#)))
!(println! (order (lang:parse ordered r#"1 + 1 * 1 ^ 1 ^ 1 + 1"#)))
!(println! (printed (lang:repr ordered (lang:parse ordered r#"(1 + 1) * (1 * 1)"#))))
!(println! (contradiction (lang:use turned "tests/langdef/notation/orders.module" "Turned")))
!(lang:use compared "tests/langdef/notation/orders.module" "Compared")
!(println! (one-comparison (lang:parse compared r#"1 + 1 < 1 * 1"#)))
!(println! (not-twice (lang:parse compared r#"1 < 1 < 1"#)))
!(println! (twice-in-brackets (lang:repr compared (lang:parse compared r#"(1 < 1) < 1"#))))

!(println! (by-sort (lang:parse alike r#"one + one"#) (lang:parse alike r#"word + word"#)))
!(println! (no-sort (lang:parse alike r#"one + word"#)))
!(println! (open-sort (lang:parse alike r#"a + b"#)))
!(println! (one-sort (lang:parse alike r#"one & one"#)))
!(println! (by-name (lang:parse alike r#""Copy"(one, one)"#)))
!(println! (named (lang:repr alike ("Copy" ("One") ("One")))))

(= (comes-back $language $term) (if (== (lang:parse $language (lang:repr $language $term)) $term) same another))

; An operator restricts an operand only on the side where it is open.
!(lang:use signed "tests/langdef/notation/orders.module" "Signed")
!(lang:use safe "tests/langdef/notation/orders.module" "Safe")
!(println! (both-sides-open (lang:parse signed r#"- 1 !"#)))
!(println! (behind-first (lang:parse safe r#"- 1 !"#)))
!(println! (before-first (lang:parse safe r#"1 * - 1 * 1 + 1"#)))
!(println! (between (lang:parse safe r#"1 ^ - 1 ^ 1 * 1"#)))
!(println! (open-behind (lang:parse safe r#"1 * if 1 then 1 else 1 + 1"#)))
!(println! (needs-brackets (lang:repr safe ("Mul" ("If" ("One") ("One") ("One")) ("One")))))
!(println! (needs-none (lang:repr safe ("Mul" ("One") ("If" ("One") ("One") ("One"))))))
!(println! (come-back
  (comes-back safe ("Fact" ("Neg" ("One")))) (comes-back safe ("Neg" ("Fact" ("One"))))
  (comes-back safe ("Mul" ("If" ("One") ("One") ("One")) ("One")))
  (comes-back safe ("Pow" ("Pow" ("One") ("One")) ("Neg" ("One"))))))

; A name that stands behind the term it is bound in
!(println! (names-behind (lang:parse safe r#"y * z where y = z where z = 1"#)))
!(println! (names-within (lang:parse safe r#"1 + (y where y = 1)"#)))
!(println! (names-printed (lang:repr safe (lang:parse safe r#"(y where y = 1) + 1"#))))
!(println! (no-name (lang:parse safe r#"y where 1 = 1"#)))

; Each operator is taken with its own sorts and its own side.
!(lang:use signs "tests/langdef/notation/orders.module" "Signs")
!(println! (from-the-left (lang:parse signs r#"one + one + one"#)))
!(println! (from-the-right (lang:parse signs r#"word + word + word"#)))
!(println! (both-signs (lang:parse signs r#"# word + word + one"#)))
!(println! (wrong-sort (lang:parse signs r#"# one + one"#)))
!(println! (which-sign (lang:parse signs r#"# a + b + one"#)))
!(println! (come-back
  (comes-back signs ("Add" ("Size" ("Join" ("Word") ("Word"))) ("One")))
  (comes-back signs ("Add" ("One") ("Add" ("Size" ("Word")) ("One"))))
  (comes-back signs ("Join" ("Join" ("Word") ("Word")) ("Word")))))

; A row without words: a closed text needs no order. How far a list of names
; goes needs one, and the end of a list that is not written stays open.
!(lang:use joined "tests/langdef/notation/orders.module" "Joined")
!(lang:use sequence "tests/langdef/notation/orders.module" "Sequence")
!(println! (closed-row (lang:parse joined r#"nil par nil nil end nil stop"#)))
!(println! (row-of-names (lang:parse joined r#"par a b end"#)))
!(println! (ordered-row (lang:parse sequence r#"par a b end"#)))
!(println! (order-at-a-sort (lang:parse (lang:at sequence ("Processes")) r#"par a b end"#)))
!(println! (no-end (lang:parse sequence r#"par a b stop"#)))
!(println! (come-back
  (comes-back joined ("More" ("Par" ("End")) ("End")))
  (comes-back sequence ("Then" ("Par" ("More" ("Nil") ("End"))) ("Then" ("Nil") ("Stop"))))
  (comes-back sequence ("More" ("Par" ("More" ("Nil") ("End"))) ("More" ("Nil") ("End"))))))
!(println! (printed-row (lang:repr sequence ("Then" ("Nil") ("Then" ("Nil") ("Then" ("Nil") ("Stop")))))))
!(lang:use steps "tests/langdef/notation/orders.module" "Steps")
!(println! (row-in-brackets (lang:repr steps (lang:parse steps r#"(do go (do go) go)"#))))

!(lang:use paths "tests/langdef/notation/orders.module" "Paths")
!(println! (point-between (lang:parse paths r#"<one . fun ^x. x . x>"#)))
!(println! (point-of-no-binder (lang:parse paths r#"<x. one>"#)))
!(println! (no-point-in-brackets (lang:parse paths r#"<(fun x. x) . one>"#)))
!(println! (points-printed (lang:repr paths (lang:parse paths r#"<fun ^x. x . one>"#)) (lang:repr paths (lang:parse paths r#"fun x. x"#))))
!(println! (no-member (lang:parse paths r#"<one . >"#)))

!(lang:use agreeing "tests/langdef/notation/orders.module" "Agreeing")
!(println! (joined-orders (lang:parse agreeing r#"1 + 1 * 1 + 1"#)))
!(println! (joined-in-a-circle (lang:use circular "tests/langdef/notation/orders.module" "Circular")))
!(println! (joined-from-two-sides (lang:use two-sided "tests/langdef/notation/orders.module" "TwoSided")))

; Operands side by side. Two trees of a text are enough to refuse it, however many it has. Where an order and
; the sorts of the names leave one of them, the text is read.
!(lang:use calls "tests/langdef/notation/orders.module" "Calls")
!(lang:use ordered-calls "tests/langdef/notation/orders.module" "OrderedCalls")
!(println! (two-trees (lang:parse calls r#"a b c"#)))
!(println! (many-trees (lang:parse calls r#"a b c d e f g h i j k l m n o p q r s t"#)))
!(println! (names-without-a-sort (lang:parse ordered-calls r#"a b c"#)))
!(println! (names-with-a-sort (lang:parse ordered-calls r#"when c => each x => x c c x x x"#)))
!(println! (no-tree (lang:parse ordered-calls r#"when c => each x => x c x x"#)))

; What the notation cannot tell apart is written as a tree. In the brackets
; of a tree a collection is itself, and no constructor that is written alike.
!(lang:use boxes "tests/langdef/notation/orders.module" "Boxes")
!(println! (alike-in-a-box (lang:parse boxes r#"box {one}"#)))
!(println! (collection-in-a-box (lang:parse boxes r#""Box"({one})"#)))
!(println! (constructor-in-a-box (lang:parse boxes r#"box "Bag"({one})"#)))
!(println! (printed-in-a-box (lang:repr boxes
  ("Box" (HashBag ("Item")) ((HashBag "Item") ("Copy" ((HashBag "Item") ("One"))) ("One"))))))
!(println! (come-back
  (comes-back boxes ("Box" (HashBag ("Item")) ((HashBag "Item") ("Copy" ((HashBag "Item") ("One"))) ("One"))))
  (comes-back boxes ("Box" ("Item") ("Bag" ((HashBag "Item") ("One")))))
  (comes-back boxes ("Box" ("Item") ("Copy" ((HashBag "Item")))))
  (comes-back (lang:at boxes (HashBag ("Item"))) ((HashBag "Item") ("One")))))
!(println! (no-such-sort (lang:parse (lang:at boxes (HashSet ("Item"))) r#"{one}"#)))

; What a page leaves open is found before a text is read, each time with the
; shortest text and its two readings. That an operator does not repeat is not
; left open.
(= (left-open $theory)
   (let* (((gslt:theory-document $name $value $blocks)
           (gslt:read-theory-in "tests/langdef/notation/orders.module" $theory ()))
          ((note:conflicts $route $missing $found) (concrete:conflicts $value)))
     (open-texts $found)))
(= (open-texts LNil) ())
(= (open-texts (LCons $conflict $more))
   (let $rest (open-texts $more)
     (case $conflict
       (((note:undecided $p $q $text $one $two) (cons-atom ($text $one $two) $rest)) ($other $rest)))))
!(println! (open-operators (left-open "Safe") (left-open "Signs") (left-open "Sequence") (left-open "Compared")))
