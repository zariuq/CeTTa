; What the receivers of the memory library accept. Honest answers pass. An
; answer passes only if every part of it is checked; anything else is
; refused, whatever its form, and nothing in it runs. What a program calls
; its own things changes no answer.
!(import! &self memory)
(= (consent) (quote ((= (withdraw (grant $x)) $x) (= (withdraw (never)) (never)))))
(= (switch) (quote ((= (press (press $x)) $x))))
(= (s) (quote (never)))
(= (t) (quote (grant (never))))
!(bind! &c (memory:keep (consent) (quote ((grant (grant (never))))) s 40))
!(bind! &why (memory:forced &c 40))
!(bind! &few (memory:least &c 40))
!(bind! &total (memory:apart? (consent) (s) (t) s 40))
!(bind! &light (memory:apart? (switch) (quote (off)) (quote (press (off))) s 40))
!(bind! &same (memory:apart? (switch) (quote (off)) (quote (press (press (off)))) s 40))
!(Honest (memory:check-forced (consent) &c &why) (memory:check-least (consent) &c &few)
   (memory:check-apart (consent) (s) (t) &total)
   (memory:check-apart (switch) (quote (off)) (quote (press (off))) &light)
   (memory:check-apart (switch) (quote (off)) (quote (press (press (off)))) &same))

; Impossible says that no finite memory without gaps keeps S and T apart, and
; that its memory keeps them apart with gaps. Without a memory it says only
; the first. A proof of equality also shows the first.
!(let ((memory:Impossible $p $m) (memory:Total $other) (memory:Same $q)) (&total &light &same)
   (Impossible (memory:check-apart (consent) (s) (t) (memory:Impossible $p (memory:Undetermined rounds)))
     (memory:check-apart (consent) (s) (t) (memory:Impossible $p junk))
     (memory:check-apart (consent) (s) (t) (memory:Impossible $p $other))
     (memory:check-apart (consent) (s) (t) (memory:Impossible $p (memory:keep (consent) (quote ((never))) s 40)))
     (memory:check-apart (switch) (quote (off)) (quote (press (press (off)))) (memory:Impossible $q junk))
     (memory:check-apart (switch) (quote (off)) (quote (press (press (off))))
       (memory:Impossible $q (memory:Undetermined rounds)))))

; The constants of a lower bound stand for any states, so they are new: no
; rule and no name of the memory uses them.
!(let (memory:AtLeast $k ((memory:Part $call $places ($x $y) $merges $never))) &few
   (New (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places (s0 s1) $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places (grant never) $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places ($x $x) $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places ($x) $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places ($x (a b)) $merges $never))))))
; A proof about two particular states says nothing about any two.
!(let* (($one (memory:merges &c (s0 s1) (s0 s1) (quote (= (grant s0) (grant s1))) 40))
        ($two (memory:merges &c (s0 s1) (s0 s1 s2) (quote (= (grant s0) s0)) 40)))
   (Particular (car-atom $one) (car-atom $two)
     (memory:check-least (consent) &c (memory:AtLeast 1 ((memory:Part (grant s0) (1) (s0 s1) ($one) ((memory:Never s0 $two))))))))
!(let (memory:AtLeast $k ((memory:Part $call $places $any $merges $never))) &few
   (Parts (memory:check-least (consent) &c (memory:AtLeast 2 ((memory:Part $call $places $any $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast 0 ((memory:Part $call $places $any $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part (withdraw s0) $places $any $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call (7) $any $merges $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places $any () $never))))
     (memory:check-least (consent) &c (memory:AtLeast $k ((memory:Part $call $places $any $merges ()))))
     (memory:check-least (consent) &c
       (memory:AtLeast $k ((memory:Part $call $places $any $merges $never) (memory:Part $call $places $any $merges $never))))))

; A part counted twice, and a memory with gaps offered as one without.
!(let ((memory:AtLeast $k ($part)) (memory:Impossible $p $m)) (&few &total)
   (Counted (memory:check-least (consent) &c (memory:AtLeast 2 ($part $part)))
     (memory:check-apart (consent) (s) (t) (memory:Total $m))))

; Answers of the wrong form, and code in an answer.
!(Forms (memory:check-least (consent) &c junk) (memory:check-least (consent) &c (memory:AtLeast 0 junk))
   (memory:check-least (consent) &c (memory:AtLeast 1 (junk))) (memory:check-least (consent) &c (memory:AtLeast -1 ()))
   (memory:check-forced (consent) &c junk) (memory:check-forced (consent) &c (junk))
   (memory:check-apart (consent) (s) (t) junk) (memory:check-apart (consent) (s) (t) (memory:Total junk))
   (memory:check-apart (consent) (s) (t) (memory:Same junk)) (memory:check-apart (consent) (s) (t) (memory:Impossible junk junk)))
!(let (memory:Memory $r $p $d $h $l $v) &c
   (Memories (memory:check (consent) junk) (memory:check junk &c)
     (memory:check (consent) (memory:Memory $r $p junk $h $l $v)) (memory:check (consent) (memory:Memory $r $p $d junk $l $v))
     (memory:check (consent) (memory:Memory $r $p $d $h $l junk)) (memory:check (consent) (memory:Memory $r $p ((= () s0)) $h $l $v))))
!(Code (memory:check-apart (consent) (s) (t) (quote (memory:Same ((println! "not run")))))
   (memory:check-forced (consent) &c
     (quote ((memory:Forced (println! "not run") ((memory:Merges s0 s1 ((println! "not run")))))))))

!(Variables (memory:check-apart (consent) (s) (t) (memory:Impossible $p (memory:Undetermined rounds)))
   (memory:check-apart (consent) (s) (t) (memory:Same $q)) (memory:check-least (consent) &c (memory:AtLeast 1 $parts))
   (memory:check-least (consent) &c (quote (memory:AtLeast 1 ((memory:Part (grant s2) (1) ($x $y) ($m) ())))))
   (memory:check-forced (consent) &c $answer) (memory:check-forced (consent) &c ((memory:Forced (grant s2) $all)))
   (let (memory:Memory $r $p $d $h $l $v) &c (memory:check (consent) (memory:Memory $r $p $d $h $lines $v)))
   (memory:check-forced (consent) &c (quote ((memory:Forced (grant s2) ($a $b $c)))))
   (memory:check-apart (switch) (quote (off)) (quote (press (press (off)))) (quote (memory:Same ((Line $r $c))))))

; The same questions with the program's things named like those of the library.
(= (summary $rules $situations $s $t)
   (let* (($m (memory:keep $rules $situations s 40)) ($a (memory:apart? $rules $s $t s 40))
          ((memory:AtLeast $k $parts) (memory:least $m 40)))
     ((size-atom (memory:states $m)) (size-atom (memory:gaps $m)) (car-atom (memory:check $rules $m))
      (memory:check-forced $rules $m (memory:forced $m 40))
      $k (memory:check-least $rules $m (memory:AtLeast $k $parts))
      (car-atom $a) (memory:check-apart $rules $s $t $a))))
(= (named $w $g $n)
   (summary (quote ((= ($w ($g $x)) $x) (= ($w ($n)) ($n))))
            (quote (($g ($g ($n))))) (quote ($n)) (quote ($g ($n)))))
!(Names (named withdraw grant never))
!(Names (named Impossible Total Same))
!(Names (named Accepted Refuted Signature))
!(Names (named Pos Contextual Neg))
!(Names (named memory:Memory memory:any0 memory:A))
!(Names (named Trimmed s0 s1))
; The library calls equality eq. A program's function of that name is another.
(= (paired $f)
   (summary (quote ((= (first ($f $x $y)) $x) (= (first (none)) (none))))
            (quote (($f (none) ($f (none) (none))))) (quote (none)) (quote ($f (none) (none)))))
!(Names (paired pair))
!(Names (paired eq))
