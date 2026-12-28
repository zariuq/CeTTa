; The first equations of a program are added by a transaction.  The functions
; they define are called in it and after it, by name and as arguments.
!(transaction
   (let* (($_ (add-atom &self (= (double $x) (* 2 $x))))
          ($_ (add-atom &self (= (plus $x $y) (+ $x $y))))
          ($_ (add-atom &self (= (doubled $do $x) (double ($do $x))))))
     (doubled (plus 1) 2)))
!(double 4)
!(doubled (plus 1) 2)
