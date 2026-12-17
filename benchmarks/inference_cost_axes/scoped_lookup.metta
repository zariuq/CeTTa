; One value is shared by two entries within an environment. Only the
; caller binds it, after the recursive lookup has returned.
(= (resolve $pairs $key)
  (if (== $pairs ()) $key
    (let (($name $value) $rest) ((car-atom $pairs) (cdr-atom $pairs))
      (if (== $key $name) $value (resolve $rest $key)))))
(= (read-local $n)
  (let $pairs (quote ((a 1) (b 2) (c $v) (d 4) (e 5) (f 6) (g 7) (target $v)))
    (let $answer (resolve $pairs target)
      (if (== (get-metatype $answer) Variable)
        (let $answer $n (resolve $pairs c))
        captured))))
(= (check-locals $n)
  (if (== $n 0) done
      (if (== (read-local $n) $n)
          (check-locals (- $n 1))
          (wrong $n))))
!(check-locals 250)
