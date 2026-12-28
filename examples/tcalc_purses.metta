; Run from the repository root with ./cetta --lang petta examples/tcalc_purses.metta
; A layer lays coins, keys or a number beside the terms of a language (examples/Purses.module).
; - Rho pays one coin for each communication. With enough coins it does what it does without them. Without a coin it waits.
; - Commands write a file with its key, and the key is there afterwards. In a sequence each one asks the keys of all.
; - A second layer over the first one limits the number of commands. Each of them asks the number and counts it down.
!(import! &self "../lib/tcalc_gslt_transform.metta")
!(import! &self (library lang))

(= (p:module) "examples/Purses.module")
(= (p:program $theory) (let (Compiled $rewrites $contexts $text) (gslt:compile-transform (p:module) $theory LNil) $text))
(= (p:render $language LNil) ())
(= (p:render $language (LCons $end $rest))
   (let* (($text (lang:repr $language $end)) ($more (p:render $language $rest)))
     (cons-atom $text $more)))
(= (p:run $language $sort $program $text)
   (let* (($start (lang:parse $language $text))
          ($found (gslt:focus-ends $program $sort $start "budget=100000"))
          ($ends (case $found (((complete $xs) (p:render $language $xs)) ($other $other)))))
     (println! ($text $ends))))
(= (p:each $language $sort $program $texts)
   (if (== $texts ()) (empty)
       (let* ((($text $more) (decons-atom $texts)) ($_ (p:run $language $sort $program $text)))
         (p:each $language $sort $program $more))))

; The language with a layer reads and prints the terms of the one below, too.
!(lang:use paid "examples/Purses.module" "PaidRho")
!(lang:use counted "examples/Purses.module" "CountedCommands")

; The first message goes to one of the two receivers. The first of them sends another one.
(= (p:start) "{for(x <- @0) x!(0) | for(y <- @0) 0 | @0!(0)}")
!(let* (($program (p:program "Rho")) ($start (p:start))) (p:each paid "Proc" $program ($start)))
!(let* (($program (p:program "PaidRho")) ($start (p:start))
        ($texts (map-atom (" with none" " with coin.none" " with coin.coin.none" " with coin.coin.coin.none") $purse (str:concat $start $purse))))
   (p:each paid "Account" $program $texts))
; Two layers at once: keys and a number
!(let $program (p:program "CountedCommands")
   (p:each counted "Budget" $program
     ("read diary then write letter holding key letter, nothing within succ succ succ zero"
      "read diary then write letter holding key diary, nothing within succ succ succ zero"
      "read diary then write letter holding key letter, nothing within succ zero"
      "read diary then write letter holding key letter, nothing within zero")))
