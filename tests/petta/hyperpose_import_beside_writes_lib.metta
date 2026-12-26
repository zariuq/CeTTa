(= (from-the-file $n) (+ $n 1))
!(wait 3000)
(the-file-is read)
