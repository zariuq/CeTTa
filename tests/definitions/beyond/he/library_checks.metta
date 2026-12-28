; What HE's library writes in HE: equality and error checks.
!(if-equal (a $x) (a $y) yes no)
!(if-equal (a $x $x) (a $y $z) yes no)
!(if-error (Error a b) yes no)
