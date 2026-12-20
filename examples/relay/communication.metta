; Send and Receive are ordinary data. The rule opens the received
; continuation under its binder, then substitutes the sent value.
!(bind! &cell (world:new (quote ((Send ch 42) (Receive ch (fn x (Value x)))))))
!(bind! &comm (world:grant &cell (quote (Rule (, (take (Send $name $arg)) (take (Receive $name (Lam (ctx $body (idx 0)))))) (ctx $body $arg)))))
!(bind! &p (propose &comm))
!(preview &p)
!(commit &comm &p)
!(world:facts &cell)
