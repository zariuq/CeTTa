; A held part is the syntax it holds.  A variable an equation head names twice
; meets a held occurrence and a plain one as the same syntax, and a part held
; again when it is passed on stays held once.
(: lk (-> Atom Atom %Undefined%))
(= (lk $h (E $h $v)) (found $v))
(: from-held (-> Atom %Undefined%))
(= (from-held $k) (lk 115 (E $k leaf)))
(: both-held (-> Atom %Undefined%))
(= (both-held $k) (lk $k (E $k leaf)))
!(from-held 115)
!(both-held s)
!(from-held 116)

(: acc (-> Atom Atom %Undefined%))
(= (acc BNil $seen) (done $seen))
(= (acc (BCons $x $tail) $seen) (acc $tail (Seen $x $seen)))
(: start (-> Atom Atom %Undefined%))
(= (start $first $list) (acc $list $first))
!(start a BNil)
!(start a (BCons b BNil))
