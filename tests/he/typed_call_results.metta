; A function with several equations hands on each of its results as the
; evaluation at the declared type does: a call has the range of its head, and
; one that does not fit answers the errors of all its typings.
(: h (-> T1 T2))
(: (h S) T4)
(: S T1)
(:< T1 T5)
(= (g $x) (h $x))
(= (g $x) (other $x))
; a type declared for the whole call is not its range
!(collapse (metta (h S) T4 &self))
!(collapse (metta (g S) T4 &self))
!(collapse (metta (g S) T2 &self))
; the same for the declared range of a function
(: q (-> Atom T4))
(= (q $x) (h S))
(= (q $x) (other $x))
!(collapse (q 1))
; without a success, the errors of each result
(= (e $x) (h $x))
(= (e $x) (h $x))
!(collapse (metta (h S) T3 &self))
!(collapse (metta (e S) T3 &self))
