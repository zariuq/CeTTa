; Binary integers from langdef/definitions/ho/BinArithText.module, asked with
; pairs of numbers and compared with the arithmetic of the host.
!(import! &self (library gslt_petta))
!(let (MeTTa $count $equations) (gslt:to-metta "langdef/definitions/ho/BinArithText.module" "ArithText" LNil)
   (let $done (gslt:define &self (MeTTa $count $equations)) (println! (inferences $count))))

(= (digits $n) (if (== $n 0) ("Zero")
   (let* (($r (% $n 2)) ($h (/ (- $n $r) 2)) ($d (digits $h))) (if (== $r 0) ("Even" $d) ("Odd" $d)))))
(= (integer $n) (if (== $n 0) ("zZero")
   (if (> $n 0) (let $d (digits $n) ("zPos" $d)) (let* (($m (- 0 $n)) ($d (digits $m))) ("zNeg" $d)))))
(= (truth-value $b) (if $b ("On") ("Off")))
(= (number) (superpose (0 1 -1 12 -13 256 98765432109876543210 -31415926535897932384626433)))
(= (agree $operation $answers $expected) (if (== $answers ($expected)) (empty) ($operation $answers $expected)))
(= (compared $x $y)
   (let* (($a (integer $x)) ($b (integer $y)))
     (superpose (
       (let* (($s (+ $x $y)) ($z (integer $s)) ($r (collapse (ArithText:zAdd $a $b)))) (agree zAdd $r $z))
       (let* (($s (- $x $y)) ($z (integer $s)) ($r (collapse (ArithText:zSub $a $b)))) (agree zSub $r $z))
       (let* (($s (* $x $y)) ($z (integer $s)) ($r (collapse (ArithText:zMul $a $b)))) (agree zMul $r $z))))))
!(let $wrong (collapse (let* (($x (number)) ($y (number))) (compared $x $y))) (println! (disagreements-of-192 $wrong)))
; The comparison does notice a difference.
!(let* (($a (integer 2)) ($r (collapse (ArithText:zAdd $a $a))) ($z (integer 5))) (println! (two-and-two-is-not-five (agree zAdd $r $z))))
