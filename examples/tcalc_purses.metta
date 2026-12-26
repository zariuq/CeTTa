; Run from the repository root with ./cetta --lang petta examples/tcalc_purses.metta
; A layer lays coins, keys or a number beside the terms of a language (examples/Purses.module).
; - Rho pays one coin for each communication. With enough coins it does what it does without them. Without a coin it waits.
; - Commands write a file with its key, and the key is there afterwards. In a sequence each one asks the keys of all.
; - A second layer over the first one limits the number of commands. Each of them asks the number and counts it down.
!(import! &self "../lib/tcalc_gslt_family.metta")
!(import! &self "../lib/tcalc_gslt_transport.metta")
!(import! &self (library lang))

(= (p:module) "examples/Purses.module")
(= (p:program $theory) (let (Compiled $rewrites $contexts $text) (gslt:compile-transform (p:module) $theory LNil) $text))
; All ends of a run, each as a text, and whether the run has seen everything
(= (p:ends $language LNil) ())
(= (p:ends $language (LCons $line $lines))
   (let $more (p:ends $language $lines)
     (case $line
       (((outcome $end) (let $text (lang:repr $language $end) (cons-atom $text $more)))
        ((explored $states $work (finished False) $cycle) (cons-atom unfinished $more))
        ($other $more)))))
(= (p:run $language $program $text)
   (let $start (lang:parse $language $text)
     (let $told (gslt:tuple-list (gslt:run-stage-goal $program $start "budget=100000"))
       (let $ends (p:ends $language $told) (println! ($text $ends))))))
(= (p:each $language $program $texts)
   (if (== $texts ()) (empty)
       (let* ((($text $more) (decons-atom $texts)) ($_ (p:run $language $program $text))) (p:each $language $program $more))))

; The language with a layer reads and prints the terms of the one below, too.
!(lang:use paid "examples/Purses.module" "PaidRho")
!(lang:use counted "examples/Purses.module" "CountedCommands")

; The first message goes to one of the two receivers. The first of them sends another one.
(= (p:start) "{for(x <- @0) x!(0) | for(y <- @0) 0 | @0!(0)}")
!(let* (($program (p:program "Rho")) ($start (p:start))) (p:each paid $program ($start)))
!(let* (($program (p:program "PaidRho")) ($start (p:start))
        ($texts (map-atom (" with none" " with coin.none" " with coin.coin.none" " with coin.coin.coin.none") $purse (str:concat $start $purse))))
   (p:each paid $program $texts))
; Two layers at once: keys and a number
!(let $program (p:program "CountedCommands")
   (p:each counted $program
     ("read diary then write letter holding key letter, nothing within succ succ succ zero"
      "read diary then write letter holding key diary, nothing within succ succ succ zero"
      "read diary then write letter holding key letter, nothing within succ zero"
      "read diary then write letter holding key letter, nothing within zero")))
