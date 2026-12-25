"""Cross the observation boundary with periods and signed questions."""
from runner import EX, HERE, example, exact

exact("stream and recurrence", example("period") + """
!(wave:replay &good &first)
!(wave:replay &good (Loop &good () (req idle idle)))
!(wave:replay &good (Loop &good () (req idle ans req idle ans)))
""", [
    "[(Page (req idle) more)]", "[(Page (ans req idle) more)]", "[(SoFar (req idle))]",
    "[(Rejected stale)]", "[(Period (forever (then req (then idle ans))))]",
    "[(Period (then req (forever idle)))]", "[True]", "[False]", "[(Rejected not-loop)]",
    "[(Rejected period)]", "[(Rejected stale)]", "[(Rejected trace)]", "[(Rejected event)]",
    "[(Period (forever (then req (then idle (then ans (then req (then idle ans)))))))]",
])

exact("exchange", example("exchange") + """
!(let (Evidence $q $proof) &not-separable
   (observe:replay (unary:ask SomeFinite &x) (unary:send SomeFinite &x $proof) 0))
!(observe:replay (unary:ask SomeFinite &y) (unary:send SomeFinite &y (Witness (unary:swap))) 0)
!(bind! &laws (observe:reduce (unary:ask &nf &x) 40))
(= (sent $lines $live $u $v)
   (observe:replay (unary:ask &nf &x) (unary:send &nf &x (Reduced $lines $live $u $v)) 0))
!(let (Evidence $q (Reduced $lines $live $u $v)) &laws (sent $lines $live c c))
!(let (Evidence $q (Reduced $lines $live $u $v)) &laws (sent $lines (cdr-atom $live) $u $v))
!(let (Evidence $q (Reduced $lines $live $u $v)) &laws
    (sent (quote ((Line (Delete 0 0) (Contextual 0 ())))) $live $u $v))
!(let (Evidence $q (Reduced $lines $live $u $v)) &laws (sent $lines (cons-atom 2 $live) $u $v))
!(observe:replay (unary:ask (Normal LPO) &x) &laws 0)
!(observe:replay (unary:ask Entails &y) &not-separable 0)
!(observe:replay (unary:ask SomeFinite &x) (unary:send SomeFinite &x
    (Witness (Model 2 ((a (0 1)) (b (1 0)) (f (0 1)) (g (0 1)) (c (0))) ()))) 0)
""", [
    "[(Checked (InNormal True))]", "[(Checked (InNormal True))]",
    "[(Checked (SomeFinite True))]", "[(Checked (SomeFinite False))]", "[(Rejected stale)]",
    "[(Checked Countermodel)]", "[(Checked Countermodel)]", "[(Checked (InModel False))]",
    "[(Checked (SomeFinite False))]",
    "[(Rejected refutation)]", "[(Rejected polarity)]", "[(Rejected reduction)]",
    "[(Rejected inputs)]", "[(Rejected derivation)]", "[(Rejected order)]",
    "[(Rejected stale)]", "[(Rejected stale)]", "[(Rejected (Falsified 2 4))]",
])

# Preserve the signature and both law lists in the ordinary STAMP example.
# Cell (0,0) is not inspected by either probe but is part of the law check.
stamp = (EX.parent / "finite_image.metta").read_text().split("!(reading:replay")[0]
exact("STAMP reduct", """
!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
!(import-as! &self model-reading reading)
!(import! &self observe)
""" + stamp + """
!(observe:replay &goal (reading:start &goal 0 0) 0)
!(observe:replay &probe (reading:start &probe 0 0) 0)
!(Result (fm:value 11 ((a (1)) (m &op)) &u) (fm:value 11 ((a (1)) (m &op)) &t))
!(bind! &err (Model 11 ((a (1)) (m (cons-atom 1 (cdr-atom &op)))) ()))
!(let (Model $n $op $ps) &err (Result (fm:value $n $op &u) (fm:value $n $op &t)))
!(bind! &changed (observe:ask stamp &sig &roots &laws (In &err) (Pos (eq &u &t))))
!(observe:replay &changed (reading:start &probe 0 0) 0)
!(reading:start &changed 0 0)
""", ["[(Checked (InModel False))]", "[(Checked (InModel True))]",
      "[(Result 9 9)]", "[(Result 9 9)]", "[(Rejected stale)]", "[(Rejected (Falsified 44 375))]"])

# Read only data from the pinned five-line exchange. Receiver requests
# are supplied separately and do not depend on the proposal contents.
fixture = (HERE / "exchange.sexp").read_text().splitlines()
requests = [("(Normal UnitKBO)", "first"), ("(Normal UnitKBO)", "second"),
            ("SomeFinite", "first"), ("SomeFinite", "second"), ("SomeFinite", "first")]
program = '!(import! &self clauses (eq))\n!(import! &self observe)\n' + example("exchange_world")
for (scope, pair), packet in zip(requests, fixture, strict=True):
    program += f"!(observe:replay (unary:ask {scope} (unary:{pair})) (quote {packet}) 0)\n"
exact("pinned exchange", program, [
    "[(Checked (InNormal True))]", "[(Checked (InNormal True))]",
    "[(Checked (SomeFinite True))]", "[(Checked (SomeFinite False))]", "[(Rejected refutation)]",
])
