; Supply langdef/definitions/Relay.module as the text named source.
!(import! &self guest)
!(bind! &book (guest:book (document:text &source)))
!(bind! &language (let (Book $open) &book ($open (Open "Ordinary"))))
(= (observe (Program $program))
   (let (Guest $id $grammar $ask) &language
     (case ($ask (quote (Query Infer (run EmptyTable Start $program) 600000)))
       (((Inferred $key (run $w $reads $p $answer) $proof)
          (let* (($valid ($ask (quote (Query (Replay $proof)
                              (run EmptyTable Start $program $answer) 600000))))
                 ($wrong ($ask (quote (Query (Replay $proof)
                              (run EmptyTable Start $program (Both $answer $answer)) 600000)))))
             (Observed $answer (== $valid (Checked $id)) $wrong)))
        ($other $other)))))

; Read the definition from the same Space used by the direct call.
(= (double $n) (case $n ((zero zero) ((succ $k) (succ (succ (double $k)))))))
!(double (succ (succ zero)))
!(match &self (= (double $n) $rhs)
   (observe (guest:invoke (quote (= (double $n) $rhs)) (quote (succ (succ zero))))))

!(bind! &diagonal (quote (let $item (amb zero (succ zero)) (Pair $item $item))))
!(let $q &diagonal (run $q))
!(observe (guest:program &diagonal))
!(observe (guest:program (quote (App (App (fn x (fn y x)) zero) (succ zero)))))
!(observe (guest:program (quote (if False zero (empty)))))
!(observe (guest:program (quote (if zero (amb True False) (empty)))))
!(guest:program (quote (unfamiliar (succ zero))))

; The function has already been selected when its argument asks for a reply.
!(let* (((Guest $stamp $syntax $ask) &language)
        ((Program $f) (guest:program (quote (fn value (succ value)))))
        ($program (quote (Call $f (AskFor zero (fn x (Return x))))))
        ((Inferred $id (run $world Start $code $wait) $first)
             ($ask (quote (Query Infer (run EmptyTable Start $program) 600000))))
        ($fresh (quote (Bind zero (succ zero) EmptyTable)))
        ((Inferred $key $goal $proof) ($ask (quote (Query Infer
            (revisit EmptyTable $program $wait $fresh) 600000))))
        ($last (index-atom $goal 5)))
   (Resumed (car-atom $wait) $last
      (== (Checked $stamp) ($ask (quote (Query (Replay $proof) $goal 600000))))))

; A client has two identical function occurrences and one blocked argument.
; Compare the two declarations on that very same program.
(= (inspect-call (Guest $id $grammar $ask) $code)
   (let (Inferred $key (run $w $r $p $answer) $proof)
        ($ask (quote (Query Infer (run EmptyTable Start $code) 600000)))
     (quote (Observed $answer $proof))))
(= (questions (Wait $q $k $r)) 1)
(= (questions (Both $a $b)) (+ (questions $a) (questions $b)))
!(let* (((Book $open) &book)
        ((Guest $other $signature $ask) ($open (Open "ArgumentFirst")))
        ($alternate (Guest $other $signature $ask))
        ((Program $methods) (guest:program (quote (amb (fn x x) (fn x x)))))
        ($p (quote (Call $methods (AskFor zero (fn x (Return x))))))
        ((Observed $first $proof) (inspect-call &language $p))
        ((Observed $last $second) (inspect-call $alternate $p))
        ($cross ($ask (quote (Query (Replay $proof) (run EmptyTable Start $p $first) 600000))))
        ($full (quote (Call $methods (Return (succ zero)))))
        ((Observed $left $a) (inspect-call &language $full))
        ((Observed $right $b) (inspect-call $alternate $full)))
   (Order (questions $first) (questions $last) $cross (== $left $right) $left))

!(import! &self relay (with-demand twice))
(= (sample $use) (($use (quote (amb zero (succ zero)))) twice))
!(with-demand name sample)
!(with-demand need sample)
!(with-demand eager sample)
