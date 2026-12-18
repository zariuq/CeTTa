; Programs are ordinary inhabitants of a declared dependent family.
; Supply program syntax to handle with quote. Interpreting a request
; calls the selected handler. No reply is substituted into a continuation
; unless it checks at that request's reply type.
(: Program (Inductive 3 (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Sort 0))))
  (Constructors
    (Return (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi a A (Program Q R A))))))
    (Fail (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Program Q R A)))))
    (Choose (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi l (Program Q R A) (Pi r (Program Q R A) (Program Q R A)))))))
    (AskFor (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Pi q Q (Pi k (Pi x (App R q) (Program Q R A)) (Program Q R A)))))))
  )))

(= (handle $handler $program)
   (case (type:normal $program)
     (((Normal (Program $Q $R $A) $checked) (program:walk $handler $checked))
      ((Normal $other $value) (NotAProgram $other))
      ($obligation $obligation))))
(= (program:walk $h (Return $Q $R $A $x)) (Result $x))
(= (program:walk $h (Fail $Q $R $A)) (fail))
(= (program:walk $h (Choose $Q $R $A $p $q)) (amb (program:walk $h $p) (program:walk $h $q)))
(= (program:walk $h (AskFor $Q $R $A $q $k))
   (let $reply ($h $q)
     (case (type:check $reply (App $R $q))
       (((Checked $T) (handle $h
          (quote (App (Ann (Pi answer (App $R $q) (Program $Q $R $A)) $k) $reply))))
        ((Rejected $why $term) (BadReply $q $why))
        ($open (Waiting $q $open))))))

; Bind is induction on the client's syntax. An AskFor method receives
; a whole function of recursive results; no handler is called here.
(: chainProgram (Definition
   (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0))
     (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Program Q R A)
        (Pi f (Pi a A (Program Q R B)) (Program Q R B)))))))
   (fn Q (fn R (fn A (fn B (fn p (fn f
     (IndG Program (Params Q R A) (fn code (Program Q R B))
       (Cases (Case Return f)
              (Case Fail (Fail Q R B))
              (Case Choose (fn l (fn r (fn u (fn v (Choose Q R B u v))))))
              (Case AskFor (fn q (fn k (fn answers (AskFor Q R B q answers))))))
       (Indices) p)))))))))

(= (program:bind $client $B $f)
   (case (type:infer $client)
     (((Typed (Program $Q $R $A))
        (type:normal (Ref chainProgram $Q $R $A $B $client $f)))
      ($else (Obligation $else)))))
