; Positive closure on the same data in extended HE. This is the data
; fragment only. The contextual experiment itself is a native function
; in predicates.tcalc.
(Or no no no) (Or yes no yes) (Or no yes yes) (Or yes yes yes)
(Needs no no no) (Needs no yes yes) (Needs yes no no) (Needs yes yes no)
(Row no no) (Row yes no) (Row no yes)
(Input done no no) (Input ask no yes) (Input act yes no)
!(saturate &self
  ((rule parallel
     (read (Row $l $a) (Row $r $b) (Or $l $r $n) (Or $a $b $k))
     (make (Row $n $k)))
   (rule serial
     (read (Row $l $a) (Row $r $b) (Needs $a $r $o) (Or $l $o $n) (Or $a $b $k))
     (make (Row $n $k)))
   (rule before-act
     (read (Input $p $l $a) (Needs $a yes $o) (Or $l $o $n))
     (make (BeforeAct $p $n)))
   (rule distinguish (read (BeforeAct done yes) (BeforeAct ask no)) (make (Test then-act)))
   (rule hurry (read (Input $p $l $a) (Input $q $r $b)
                     (Needs $a $r $o) (Or $l $o no) (Or $l $r yes))
     (make (Counter $p $q))))
  4)
!(collapse (match &self (Row $n $a) ($n $a)))
!(let $results (collapse (match &self (Test $c) $c)) (Experiments $results))
!(collapse (match &self (Counter $p $q) (then $p $q)))
