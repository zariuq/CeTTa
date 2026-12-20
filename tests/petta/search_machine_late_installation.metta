; A head that gains a meaning while a query runs is called by the next
; occurrence that reaches it: an equation that add-atom installs, and a
; builtin that an import enables, in code translated before and in the
; running query's own code alike.  A value the query bound before the change
; stays the value it was.  Before the import, work-new is an unknown name, so
; its arguments are evaluated and the call stays data.
(= (old-data) (late 5))
(= (late-take) (let $after (work-new (+ 1 1)) (work-take $after 1)))
!(Installed (let $u (add-atom &self (= (late $n) (+ $n 1))) (old-data)))
!(Direct (let $u (add-atom &self (= (t3 $x) v)) (t3 1)))
!(Later (t3 1))
!(Imported
   (let $before (work-new (+ 1 1))
     (let $u (import! &self (library work))
       ($before (late-take) (work-take (work-new (+ 1 1)) 1)))))
!(AfterImport (work-take (work-new (+ 2 2)) 1))

; A translator emits code once when an equation is installed. Quotation,
; held arguments, and reading the source syntax have no translation effects.
!(bind! &translations (new-state 0))
(= (emit-double $x)
   (let $_ (change-state! &translations (+ (get-state &translations) 1))
        (quote (+ $x $x))))
!(add-translator-rule! emit-double)
(: just-data (-> Atom %Undefined%))
(= (just-data $x) $x)
(= (staged $x $y)
   (triple $y (emit-double $x) (just-data (emit-double $y))))
!(Before (get-state &translations))
!(staged 3 2)
!(staged 4 5)
!(collapse (match &self (= (staged $x $y) (triple $y (emit-double $x) $end)) found))
!(After (get-state &translations))
!(remove-atom &self (= (staged $x $y) (triple $y (emit-double $x) (just-data (emit-double $y)))))
(= (record-visit $x) (let $_ (add-atom &self (visited $x)) $x))
!(add-atom &self (= (staged $a $b) (other $b (emit-double (record-visit $a)) $b)))
!(Replaced (get-state &translations))
!(staged 5 1)
!(staged 7 3)
!(collapse (match &self (visited $v) $v))
!(AfterCalls (get-state &translations))

; A rule that adds a definition must not run again when another name arrives.
!(add-translator-rule! publish)
(= (publish) (let $_ (add-atom &self (= (published) unit)) (quote here)))
(= (use-publish) (pair (publish) (arriving)))
!(collapse (published))
!(add-atom &self (= (arriving) now))
!(use-publish)
!(use-publish)
!(collapse (published))
