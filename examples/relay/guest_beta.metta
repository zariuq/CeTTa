; The argument is the outer x. The result below the inner binder must
; still refer to that outer variable.
!(import! &self guest)
!(bind! &language "Module Mini { Theory Core() {
 Types { Expr; }
 Terms {
   One . |- \"one\" : Expr;
   Fn . ^x.p:[Expr -> Expr] |- \"fn\" p : Expr;
   Call . a:Expr, b:Expr |- \"call\" a b : Expr;
 }
 Rewrites {
   Under : if P ~> Q then \"Fn\"(^x.P) ~> \"Fn\"(^x.Q);
   Beta . b:Expr -> Expr, x:Expr |- \"Call\"(\"Fn\"(^y.?b[y]),x) ~> ?b[x]; }
} }")
!(bind! &src (quote (Fn (fn x (Call (Fn (fn y (Fn (fn z y)))) x)))))
!(bind! &result (quote (Fn (fn x (Fn (fn y x))))))
!(bind! &capture (quote (Fn (fn x (Fn (fn y y))))))

!(let* (((Guest $stamp $syntax $ask) (guest:open &language "Core"))
        ($from &src) ($to &result) ($other &capture)
        ((Proved $key $w) ($ask (quote (Proof Find "Expr" $from ~> $to 60000))))
        ($good ($ask (quote (Proof (Replay $w) "Expr" $from ~> $to 60000))))
        ($bad ($ask (quote (Proof (Replay $w) "Expr" $from ~> $other 60000)))))
   (Beta (== $good (Checked $stamp)) $bad))
