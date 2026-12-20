; For any interpretation with these two laws: each set belongs to its
; enclosing universe, which is closed under powersets. There is no
; enumeration of Power or choice of a particular universe here.
!(type:check
  (fn S (fn In (fn U (fn Power (fn contains (fn closed (fn N
    (App (App (App closed N) N) (App contains N)))))))))
  (Pi S (Sort 1)
    (Pi In (Pi x S (Pi y S (Sort 0)))
      (Pi U (Pi x S S)
        (Pi Power (Pi x S S)
          (Pi contains (Pi x S (App (App In x) (App U x)))
            (Pi closed
                (Pi x S (Pi y S
                  (Pi h (App (App In y) (App U x))
                    (App (App In (App Power y)) (App U x)))))
                (Pi N S (App (App In (App Power N)) (App U N))))))))))
