(= (f $a $b) (unify ($a $b $b) ((plus $n Z) $n Z) ok no))
!(let $r (f $a $b) ($r $a $b))
