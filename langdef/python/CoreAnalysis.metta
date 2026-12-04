; Python 3.15 Core-IR static analysis as a declarative GSLT Horn presentation.
; Lower.module's CODE rule asks it of each code object it lowers, and it is
; compiled with the lowering (petta-direct --target c, rulec): a code object
; that does not suspend becomes a C function.
;
; Entry mode: `core-analyze:code:10`
;   Input : a Python Core-IR `(c:code ...)` term emitted by `Core.module`
;   Output: `(core-info KIND HAS-CELLS HAS-EH HAS-LOOP HAS-YIELD FAST-CALL)`
;     - KIND      in {k-fn, k-gen, k-coro, k-agen, k-mod, k-cls}
;     - HAS-CELLS in {yes, no}  (non-empty cells or freevars)
;     - HAS-EH    in {yes, no}  (body contains try / try-finally / with)
;     - HAS-LOOP  in {yes, no}  (body contains c:loop)
;     - HAS-YIELD in {yes, no}  (the code suspends: a generator, a coroutine or an
;                                 async generator, or its body contains yield /
;                                 yield-from / await / send-loop)
;     - FAST-CALL in {yes, no}  (plain function with nk=0, no **: called with its
;                                 positional arguments (and its *args tuple
;                                 after them), its cells made and its closure's
;                                 cells given by the call)

(gslt-presentation-v1 CoreAnalysis
  (signature
    (operator core-analyze:code 2)
    (operator ca:kind 2)
    (operator ca:list-nonempty 2)
    (operator ca:or 3)
    (operator ca:is-zero 2)
    (operator ca:fast-call 5)
    (operator ca:stmt-info 2)
    (operator ca:suspends 3)
    (operator ca:list-info 2)
    (operator ca:join-info 3)
    (operator core-info 6)
    (operator stmt-info 3)
    (operator k-fn 0)
    (operator k-gen 0)
    (operator k-coro 0)
    (operator k-agen 0)
    (operator k-mod 0)
    (operator k-cls 0)
    (operator yes 0)
    (operator no 0)
    (operator oslf-external-relation-decl-v1 2)
    (operator different 2)
    (operator LNil 0)
    (operator LCons 2)
    (operator py:True 0)
    (operator py:False 0)
    (operator c:code 9)
    (operator c:args 6)
    (operator c:function 1)
    (operator c:generator 1)
    (operator c:coroutine 1)
    (operator c:async-generator 1)
    (operator c:module 0)
    (operator c:class 0)
    (operator c:stmts 1)
    (operator c:seq 1)
    (operator c:at 2)
    (operator c:if 3)
    (operator c:block 2)
    (operator c:loop 2)
    (operator c:try 4)
    (operator c:try-finally 2)
    (operator c:with 3)
    (operator c:yield 2)
    (operator c:yield-from 2)
    (operator c:await 3)
    (operator c:send-loop 2)
    (operator c:assign 2)
    (operator c:do 1)
    (operator c:set-item 3)
    (operator c:set-attr 3)
    (operator c:del-item 2)
    (operator c:del-attr 2)
    (operator c:delete 1)
    (operator c:break 1)
    (operator c:continue 1)
    (operator c:return 1)
    (operator c:throw 2)
    (operator c:throw-from 4)
    (operator c:rethrow 0)
    (operator c:reraise 1))
  (equations)
  (rewrites
    ; Declare `different/2` as a ground capability so tcalc-direct lowers it to `(/= ...)`
    (rule DECL-DIFFERENT
      (head (oslf-external-relation-decl-v1 different 2))
      (body))

    ; Top-level c:code analysis
    (rule CA-CODE
      (head (core-analyze:code
              (c:code ?nm ?q (c:args ?npo ?np ?nk ?star ?dstar ?names) ?ns ?cs ?fs ?fl ?body ?cf)
              (core-info ?kind ?has_cells ?eh ?loop ?yld ?fast)))
      (body (ca:kind ?fl ?kind)
            (ca:list-nonempty ?cs ?c1)
            (ca:list-nonempty ?fs ?c2)
            (ca:or ?c1 ?c2 ?has_cells)
            (ca:stmt-info ?body (stmt-info ?eh ?loop ?y))
            (ca:suspends ?kind ?y ?yld)
            (ca:is-zero ?nk ?nk0)
            (ca:fast-call ?kind ?nk0 ?star ?dstar ?fast)))

    ; Code kind classification
    (rule CA-KIND-FN     (head (ca:kind (c:function ?doc) (k-fn))) (body))
    (rule CA-KIND-GEN    (head (ca:kind (c:generator ?doc) (k-gen))) (body))
    (rule CA-KIND-CORO   (head (ca:kind (c:coroutine ?doc) (k-coro))) (body))
    (rule CA-KIND-AGEN   (head (ca:kind (c:async-generator ?doc) (k-agen))) (body))
    (rule CA-KIND-MOD    (head (ca:kind (c:module) (k-mod))) (body))
    (rule CA-KIND-CLS    (head (ca:kind (c:class) (k-cls))) (body))

    ; Whether the code suspends: a generator, coroutine or async generator always
    ; does (an async def need not await), any other code when its body yields
    (rule CA-SUSPENDS-FN   (head (ca:suspends (k-fn) ?y ?y)) (body))
    (rule CA-SUSPENDS-MOD  (head (ca:suspends (k-mod) ?y ?y)) (body))
    (rule CA-SUSPENDS-CLS  (head (ca:suspends (k-cls) ?y ?y)) (body))
    (rule CA-SUSPENDS-GEN  (head (ca:suspends (k-gen) ?y (yes))) (body))
    (rule CA-SUSPENDS-CORO (head (ca:suspends (k-coro) ?y (yes))) (body))
    (rule CA-SUSPENDS-AGEN (head (ca:suspends (k-agen) ?y (yes))) (body))

    ; List emptiness & boolean combinators
    (rule CA-LNE-NIL     (head (ca:list-nonempty (LNil) (no))) (body))
    (rule CA-LNE-CONS    (head (ca:list-nonempty (LCons ?x ?xs) (yes))) (body))
    (rule CA-OR-NN       (head (ca:or (no) (no) (no))) (body))
    (rule CA-OR-NY       (head (ca:or (no) (yes) (yes))) (body))
    (rule CA-OR-YN       (head (ca:or (yes) (no) (yes))) (body))
    (rule CA-OR-YY       (head (ca:or (yes) (yes) (yes))) (body))
    (rule CA-ZERO-YES    (head (ca:is-zero 0 (yes))) (body))
    (rule CA-ZERO-NO     (head (ca:is-zero ?n (no))) (body (different ?n 0)))

    ; Fast positional-call eligibility
    (rule CA-FAST-YES
      (head (ca:fast-call (k-fn) (yes) (py:False) (py:False) (yes)))
      (body))
    (rule CA-FAST-GEN    (head (ca:fast-call (k-gen) ?nk0 ?s ?ds (no))) (body))
    (rule CA-FAST-CORO   (head (ca:fast-call (k-coro) ?nk0 ?s ?ds (no))) (body))
    (rule CA-FAST-AGEN   (head (ca:fast-call (k-agen) ?nk0 ?s ?ds (no))) (body))
    (rule CA-FAST-MOD    (head (ca:fast-call (k-mod) ?nk0 ?s ?ds (no))) (body))
    (rule CA-FAST-CLS    (head (ca:fast-call (k-cls) ?nk0 ?s ?ds (no))) (body))
    (rule CA-FAST-KWONLY
      (head (ca:fast-call (k-fn) (no) ?s ?ds (no)))
      (body))
    ; *args: its tuple the argument after the parameters (the caller packs it)
    (rule CA-FAST-STAR
      (head (ca:fast-call (k-fn) (yes) (py:True) (py:False) (yes)))
      (body))
    (rule CA-FAST-DSTAR
      (head (ca:fast-call (k-fn) (yes) ?s (py:True) (no)))
      (body))

    ; Info join over 3 booleans
    (rule CA-JOIN
      (head (ca:join-info (stmt-info ?e1 ?l1 ?y1) (stmt-info ?e2 ?l2 ?y2) (stmt-info ?e3 ?l3 ?y3)))
      (body (ca:or ?e1 ?e2 ?e3)
            (ca:or ?l1 ?l2 ?l3)
            (ca:or ?y1 ?y2 ?y3)))

    ; Statement list traversal
    (rule CA-LIST-NIL
      (head (ca:list-info (LNil) (stmt-info (no) (no) (no))))
      (body))
    (rule CA-LIST-CONS
      (head (ca:list-info (LCons ?s ?rest) ?out))
      (body (ca:stmt-info ?s ?i1)
            (ca:list-info ?rest ?i2)
            (ca:join-info ?i1 ?i2 ?out)))

    ; Statement structural traversal
    (rule CA-STMT-STMTS
      (head (ca:stmt-info (c:stmts ?xs) ?out))
      (body (ca:list-info ?xs ?out)))
    (rule CA-STMT-SEQ
      (head (ca:stmt-info (c:seq ?xs) ?out))
      (body (ca:list-info ?xs ?out)))
    (rule CA-STMT-AT
      (head (ca:stmt-info (c:at ?sp ?s) ?out))
      (body (ca:stmt-info ?s ?out)))
    (rule CA-STMT-IF
      (head (ca:stmt-info (c:if ?a ?s1 ?s2) ?out))
      (body (ca:stmt-info ?s1 ?i1)
            (ca:stmt-info ?s2 ?i2)
            (ca:join-info ?i1 ?i2 ?out)))
    (rule CA-STMT-BLOCK
      (head (ca:stmt-info (c:block ?l ?s) ?out))
      (body (ca:stmt-info ?s ?out)))
    (rule CA-STMT-LOOP
      (head (ca:stmt-info (c:loop ?l ?s) (stmt-info ?eh (yes) ?yld)))
      (body (ca:stmt-info ?s (stmt-info ?eh ?lp ?yld))))
    (rule CA-STMT-TRY
      (head (ca:stmt-info (c:try ?b ?t ?h ?el) (stmt-info (yes) ?lp ?yld)))
      (body (ca:stmt-info ?b ?ib)
            (ca:stmt-info ?h ?ih)
            (ca:stmt-info ?el ?ie)
            (ca:join-info ?ib ?ih ?i1)
            (ca:join-info ?i1 ?ie (stmt-info ?eh ?lp ?yld))))
    (rule CA-STMT-TRY-FINALLY
      (head (ca:stmt-info (c:try-finally ?b ?fin) (stmt-info (yes) ?lp ?yld)))
      (body (ca:stmt-info ?b ?ib)
            (ca:stmt-info ?fin ?if)
            (ca:join-info ?ib ?if (stmt-info ?eh ?lp ?yld))))
    (rule CA-STMT-WITH
      (head (ca:stmt-info (c:with ?m ?tv ?b) (stmt-info (yes) ?lp ?yld)))
      (body (ca:stmt-info ?b (stmt-info ?eh ?lp ?yld))))
    (rule CA-STMT-YIELD       (head (ca:stmt-info (c:yield ?t ?a) (stmt-info (no) (no) (yes)))) (body))
    (rule CA-STMT-YIELD-FROM  (head (ca:stmt-info (c:yield-from ?t ?a) (stmt-info (no) (no) (yes)))) (body))
    (rule CA-STMT-AWAIT       (head (ca:stmt-info (c:await ?t ?a ?op) (stmt-info (no) (no) (yes)))) (body))
    (rule CA-STMT-SEND-LOOP   (head (ca:stmt-info (c:send-loop ?t ?a) (stmt-info (no) (no) (yes)))) (body))
    (rule CA-STMT-ASSIGN      (head (ca:stmt-info (c:assign ?t ?op) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-DO          (head (ca:stmt-info (c:do ?op) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-SET-ITEM    (head (ca:stmt-info (c:set-item ?o ?k ?v) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-SET-ATTR    (head (ca:stmt-info (c:set-attr ?o ?a ?v) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-DEL-ITEM    (head (ca:stmt-info (c:del-item ?o ?k) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-DEL-ATTR    (head (ca:stmt-info (c:del-attr ?o ?a) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-DELETE      (head (ca:stmt-info (c:delete ?t) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-BREAK       (head (ca:stmt-info (c:break ?l) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-CONTINUE    (head (ca:stmt-info (c:continue ?l) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-RETURN      (head (ca:stmt-info (c:return ?a) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-THROW       (head (ca:stmt-info (c:throw ?t ?a) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-THROW-FROM  (head (ca:stmt-info (c:throw-from ?t ?a ?tc ?ca) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-RETHROW     (head (ca:stmt-info (c:rethrow) (stmt-info (no) (no) (no)))) (body))
    (rule CA-STMT-RERAISE     (head (ca:stmt-info (c:reraise ?a) (stmt-info (no) (no) (no)))) (body))))
