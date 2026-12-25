; A prefix gives the module's names the importer's spellings.  Where the
; importer holds a symbol already spelled as a name the prefix gives, the two
; would be one and no renaming would present the module: the import is
; refused and links nothing, and so is a later write that would spell a
; name a prefix gives.
; No collision: the module's names under t and under u, one instance.
!(import-as! &self import_as_lib t)
!(t:twice 21)
!(import-as! &self import_as_lib u)
!(u:quad 2)
; The importer's own v:twice, then an import-as! under v: refused.
(= (v:twice $x) (* 3 $x))
!(catch (import-as! &self import_as_lib v))
!(v:twice 21)
!(v:quad 2)
; Later writes that spell a name t gives, as a definition or as data:
; refused, nothing written.
!(catch (add-atom &self (= (t:twice $x) 0)))
!(t:twice 21)
!(catch (add-atom &self (note t:quad)))
!(catch (add-atoms &self ((note fine) (note u:twice))))
!(collapse (match &self (note $x) $x))
; A symbol no prefix gives is written, and a removal spells nothing new.
!(add-atom &self (note t:other))
!(add-atom &self (note u:twice-not))
!(collapse (match &self (note $x) $x))
!(remove-atom &self (note t:other))
!(collapse (match &self (note $x) $x))
; A definition uses the names a prefix gives, called, quoted or passed on;
; only the names it defines are its own.
(= (both $x) (u:quad (t:twice $x)))
!(both 3)
(= (code $x) (quote (t:twice $x)))
!(code 3)
(= (apply-to $f $x) ($f $x))
!(apply-to t:twice 5)
!(add-atom &self (= (thrice $x) (+ $x (t:twice $x))))
!(thrice 2)
!(catch (add-atom &self (= (u:quad $x) (t:twice $x))))
