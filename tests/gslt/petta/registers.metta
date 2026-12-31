; What has to stay as it is when a function goes to the processor, besides its answers to
; ordinary calls. Every question is asked before and after.
!(import! &self (library gslt_registers))

; A function that it calls gets another equation later, and then the old one back.
(= (raised $n) (+ $n 1))
(= (between $n) (raised $n))
(= (counted $n) (between $n))
!(println! ("counted" (collapse (counted 2)) (collapse (counted 2.5))))
!(println! (registers:native counted 1))
!(println! ("counted" (collapse (counted 2)) (collapse (counted 2.5))))
!(remove-atom &self (= (raised $n) (+ $n 1)))
!(add-atom &self (= (raised $n) (+ $n 101)))
!(println! ("counted" (collapse (counted 2)) (collapse (counted 2.5))))
!(remove-atom &self (= (raised $n) (+ $n 101)))
!(add-atom &self (= (raised $n) (+ $n 1)))
!(println! ("counted" (collapse (counted 2)) (collapse (counted 2.5))))

; So does the function itself: then it has both answers, also where it calls itself.
(= (down $n) (if (< $n 1) end (down (- $n 1))))
!(println! (registers:native down 1))
!(println! ("down" (collapse (down 3))))
(= (down 1) here)
!(println! ("down" (collapse (down 3))))

; A word is data until it has an equation.
(= (wrapped $n) (Later $n))
!(println! (registers:native wrapped 1))
!(println! ("wrapped" (collapse (wrapped 7))))
!(add-atom &self (= (Later $n) (+ 100 $n)))
!(println! ("wrapped" (collapse (wrapped 7))))

; What stands under quote is no call, and keeps its name.
(= (itself $n) (if (== $n 0) (quote (itself 7)) (itself (- $n 1))))
!(println! ("itself" (collapse (itself 2))))
!(println! (registers:native itself 1))
!(println! ("itself" (collapse (itself 2))))

; The names that are made for the two other forms of the function can be there already.
(= (titled $x) (+ $x 1))
(= (titled:turn $x) 711)
(= (titled:rest $x) 377)
!(println! (registers:native titled 1))
!(println! ("titled" (titled 1) (titled 1.5) (titled:turn 1) (titled:rest 1)))

; Words that the compiler of the definitions uses for its own data are free for a program.
(= (named $x) (+ $x 1))
(= (some $x) (+ $x 2))
!(println! ("named" (named 1) (some 1)))

; A type filters what comes in and goes out, and can hold an argument as it is written.
(: less (-> Number Number))
(= (less $x) (if (< $x 1) none (if (== $x 1) 0 (less (- $x 1)))))
(: held (-> Atom Number))
(= (held $x) (if (== $x 3) 1 2))
(= (holds $x) (+ (held (+ 1 2)) $x))
!(println! ("typed" (collapse (less 3)) (collapse (less 0)) (collapse (less a)) (collapse (less 2.5)) (collapse (held (+ 1 2))) (holds 1)))
!(println! ((registers:native less 1) (registers:native held 1) (registers:native holds 1)))
!(println! ("typed" (collapse (less 3)) (collapse (less 0)) (collapse (less a)) (collapse (less 2.5)) (collapse (held (+ 1 2))) (holds 1)))

; A word of the language itself has more answers than the equations that are added to it.
(= (last Nil) none)
!(println! (registers:native last 1))
!(println! ("last" (collapse (last Nil)) (collapse (last (1 2 3)))))
