(= (control-example:atoms one) (Packet one 7))
(= (control-example:atoms one) (Packet one 7))
(= (control-example:atoms two) (Packet two 8))
!(let $value (control-example:atoms $key)
  (case $value
    (((Packet $same $number) ($key $same $number)))))
