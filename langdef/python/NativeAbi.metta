; The native interface of lowered Python: what the C that Lower.module writes
; (compiled to a shared object and loaded) shares with the runtime it runs on,
; the native lane of the compiled machine host
; (native/rule_components/rc_native_lane.h).
;
; tools/native_abi_v1.metta writes from it
;   native/python/generated/py_native_abi_v1.h  what lowered code includes:
;       the value word's names, the records, the pending-completion codes, the
;       function types, the operator codes, the runtime's table of operations,
;       and the operations on machine integers lowered code does itself;
;   native/python/generated/py_native_rt_v1.inc  the runtime: the machine
;       host's functions and terms the native lane asks and reads, the heap's
;       representations it reads, the singletons' readings, then the native
;       lane itself and each operation realized as declared here, and their
;       table;
; the lowering's templates (host_lower.metta) read the operator codes.

(abi:version 9)

; ---------------------------------------------------------------- the value word
; NativeValueWord (langdef/layouts/runtime_words.module): its tag says which
; of the three a word is, by the layout's constants.
(abi:word NativeValueWord
  (atom TagAtom)                 ; an atom, the payload its address
  (integer TagInt IntBias)       ; a machine integer, the payload it plus the bias
  (singleton TagSingleton))      ; a singleton, the payload its code

; The singletons: NAME (NW_NAME), the layout's code, and the forms read as it,
; the first the one it is written as: an expression of the one symbol, the
; boolean, the symbol named.  NONE, TRUE, FALSE, UNBOUND and EXHAUSTED are the
; native lane's own (rc_native_lane.h).
(abi:singleton NONE SingletonNone (expression py:None))
(abi:singleton FALSE SingletonFalse (bool false) (expression py:False) (symbol "false") (symbol "False"))
(abi:singleton TRUE SingletonTrue (bool true) (expression py:True) (symbol "true") (symbol "True"))
(abi:singleton UNBOUND SingletonUnbound (expression m:unbound))
(abi:singleton EXHAUSTED SingletonExhausted (expression m:exhausted))

; ---------------------------------------------------------------- records
; A record: its C name, then its fields, each a name and a C type.
(abi:record NativeRet "a result: the call's outcome, and its value word when it is a value"
  (outcome "CettaCallOutcome") (nv "NativeWord"))

; The pending abrupt completion of a try-finally or with, while its cleanup runs.
(abi:codes NATIVE_PEND NONE RAISE RETURN BREAK CONTINUE)

(abi:record NativeFrame "a lowered function's activation, on the C stack; its locals go to the store only when read there"
  (prev "struct NativeFrame *")
  (code_atom "Atom *")
  (g "Atom *")
  (ns "Atom *")
  (locals_nv "NativeWord *" "NULL when the locals are the store's vector locals_id")
  (nslots "uint32_t")
  (locals_id "uint64_t" "0 until the locals are put in the store")
  (spans "Atom *const *" "the module's span table")
  (cur_span "int32_t" "the span being run, an index of spans, or -1")
  (iters_mark "uint32_t" "the runtime's: its loops' iterators begin there"))

(abi:record NativeGlobalIC "a global's inline cache"
  (rcache "MutReadCache" "where the name was last found in the globals")
  (dict_id "uint64_t" "the globals it was last read from (marked when it was read from the builtins)")
  (dict_ver "uint64_t" "their version then")
  (builtins_ver "uint64_t" "and the builtins' version then, when it was read from them")
  (val "NativeWord" "the value read"))

(abi:record NativeAttrIC "an attribute's inline cache"
  (plan "void *" "the plan the runtime made for the receiver's class")
  (rcache "MutReadCache" "where the name was last found in the receiver's own dict")
  (acache "MutAddCache" "where the name was last put there"))

(abi:record NativeCallIC "a call's inline cache"
  (plan "void *" "the plan the runtime made for the callee"))

; The functions lowered code is: each one lowered function, and the module's
; two entry points (native_module_bind registers its functions,
; native_module_entry runs it).  A function is called with the frame the host
; made (EXISTING_LOCALS_ID, its locals in the heap, its cells made), or
; directly: its NPOS positional arguments POS_ARGS and, for a closure, FREES,
; the cells of its closure in its free names' order.
(abi:function-type NativeFn "NativeRet"
  ((vm "NativeVM *") (rt "const NativeRuntime *") (consts "Atom *const *") (spans "Atom *const *")
   (g "Atom *") (ns "Atom *") (code_atom "Atom *") (npos "int") (pos_args "const NativeWord *")
   (frees "Atom *const *") (existing_locals_id "uint64_t")))
; What each lowered function begins with, NATIVE_FN_BEGIN: its parameters
; marked read (a function need not read them all), then what it keeps itself,
; each a name, a C type and its first value: its loops' turns (a safepoint every
; 4096), the exception in flight, and the pending completion of a try-finally
; or a with (NATIVE_PEND_*, its value, its label).
(abi:function-begin NATIVE_FN_BEGIN NativeFn "what each lowered function begins with"
  ((gc_tick "uint32_t" "0u") (eh_exc "Atom *" "NULL") (pend_k "int" "NATIVE_PEND_NONE") (pend_v "NativeWord" "NW_NONE")
   (pend_l "int" "0")))
(abi:function-type NativeBindFn "void"
  ((vm "NativeVM *") (rt "const NativeRuntime *") (consts "Atom *const *") (spans "Atom *const *")))
(abi:function-type NativeEntryFn "NativeRet"
  ((vm "NativeVM *") (rt "const NativeRuntime *") (consts "Atom *const *") (spans "Atom *const *")
   (g "Atom *") (ns "Atom *") (code_atom "Atom *") (locals_id "uint64_t")))

; ---------------------------------------------------------------- operator codes
; Core.module's operators as the runtime numbers them, -1 for none.
(= (abi:binary-code $op)
   (case $op
     (((py:Add) 0) ((py:Sub) 1) ((py:Mult) 2) ((py:Div) 3) ((py:FloorDiv) 4) ((py:Mod) 5) ((py:Pow) 6)
      ((py:MatMult) 7) ((py:LShift) 8) ((py:RShift) 9) ((py:BitAnd) 10) ((py:BitOr) 11) ((py:BitXor) 12)
      ($other -1))))
(= (abi:compare-code $op)
   (case $op
     (((py:Eq) 0) ((py:NotEq) 1) ((py:Lt) 2) ((py:LtE) 3) ((py:Gt) 4) ((py:GtE) 5) ((py:Is) 6) ((py:IsNot) 7)
      ((py:In) 8) ((py:NotIn) 9) ($other -1))))
(= (abi:unary-code $op)
   (case $op (((py:USub) 0) ((py:UAdd) 1) ((py:Invert) 2) ((py:Not) 3) ($other -1))))
; their enumerations: the code function, the C prefix of each code's name
(abi:operators binary abi:binary-code NATIVE_BOP)
(abi:operators compare abi:compare-code NATIVE_CMP)
(abi:operators unary abi:unary-code NATIVE_UOP)

; What lowered code does itself on two machine integers (the runtime's
; operation when an operand is no machine integer, or the result leaves them):
; Python's int operations agree with the machine's there.  Each operator its
; machine operation: checked-add, checked-sub, checked-mul (the exact result
; while it is a machine integer), and, or, xor; eq, ne, lt, le, gt, ge; and is
; / is-not of two singletons, which are their own identities.  A word's truth:
; a machine integer's is whether it is nonzero, a singleton's as listed.
(abi:fast binary ((py:Add checked-add) (py:Sub checked-sub) (py:Mult checked-mul)
                  (py:BitAnd and) (py:BitOr or) (py:BitXor xor)))
(abi:fast inplace ((py:Add checked-add) (py:Sub checked-sub) (py:Mult checked-mul)))
(abi:fast compare ((py:Eq eq) (py:NotEq ne) (py:Lt lt) (py:LtE le) (py:Gt gt) (py:GtE ge)
                   (py:Is same-singleton) (py:IsNot other-singleton)))
(abi:fast truth ((TRUE 1) (FALSE 0) (NONE 0)))

; ---------------------------------------------------------------- the machine host
; The machine host's functions the native lane asks, each by its role:
; (abi:host ROLE NAME ARITY), NAME#ARITY a function compiled into the host.
(abi:host eval pyrt:eval 2)                     ; a core operation in a frame
(abi:host atom pyrt:atom 2)                     ; a core atom (a name, a cell) in a frame
(abi:host store pyrt:store 3)                   ; a target given a value in a frame
(abi:host delete pyrt:delete 2)                 ; a target deleted in a frame
(abi:host truth pyrt:truth 2)                   ; a value's truth in a frame
(abi:host raise pyrt:native-raise 3)            ; an exception raised where a frame stands
(abi:host propagating pyrt:propagating 1)       ; an exception leaving a frame
(abi:host tb-again pyrt:tb-here-again 3)        ; an exception come out of a callee, here again
(abi:host handle pyrt:handle 1)                 ; an exception being handled
(abi:host unhandle pyrt:unhandle 0)             ; and no longer
(abi:host handled-now pyrt:handled-now 0)       ; the exception being handled
(abi:host enter-manager pyrt:enter-manager 1)  ; a context manager entered
(abi:host with-exit pyrt:with-exit 2)           ; and left by its bound __exit__
(abi:host with-exit-method pyrt:with-exit-method 3) ; or by the function its type found
(abi:host module-frame pyrt:module-frame 1)     ; the module's frame
(abi:host report pyrt:report 1)                 ; an uncaught exception reported: the status
(abi:host local-value pyrt:local-value 3)       ; a local's value, or its error
(abi:host run-to-value pyrt:run-to-value 2)     ; a code's body run by the machine
(abi:host frame-at pyrt:frame-at 3)             ; a frame asked for (sys._getframe)
(abi:host warn-at pyrt:warn-at 4)               ; a warning issued where a frame stands
(abi:host exc pyrt:exc 2)                       ; an exception of the runtime's (a type's name, a message)
(abi:host plan-getattr pyrt:plan-getattr 2)     ; the plans (below)
(abi:host plan-setattr pyrt:plan-setattr 2)
(abi:host plan-method pyrt:plan-method 2)
(abi:host plan-call pyrt:plan-call 2)
(abi:host call pyrt:call 2)                     ; a callee called on its arguments' values
(abi:host plan-with pyrt:plan-with 2)
(abi:host isinstance-fixed pyrt:isinstance-fixed 2)  ; isinstance(X, T) for every value of X's form, or (m:none)
(abi:host init-result-error pyrt:init-result-error 1)  ; an __init__ that answered other than None
(abi:host after-collection pyrt:after-collection 0)    ; the heap collected: the host's caches by id forgotten

; The runtime's own fault: the exception type it raises for one (made by the
; host's exc), and the words a fatal one is reported with.
(abi:fault "SystemError" "Fatal Python error")
; Lowered modules: the lowering's entry (a module's code to its C text and
; tables, native/rule_components/rc_lowered_module.h), the directory under the
; tree its compiled shared objects are kept in, the directory under the tree
; the build keeps the objects of the images it writes in (the prelude's and
; the held modules'), the root under which an image keeps a module's lowered
; tables (the term lowered, below), and the environment's settings,
; PREFIX_CACHE_DIR (another directory for them), PREFIX_KEEP_C (the C text
; kept beside them), PREFIX_CC (the C compiler) and PREFIX_MODE ("machine": no
; module run natively; "eager": every imported module lowered and compiled at
; its import, as the main module is, instead of when it has paid for it).
(abi:lowering cetta_py_lower_module)
(abi:cache "runtime/cache/python")
(abi:build-cache "runtime/generated/python/native")
(abi:image-root "native")
(abi:environment CETTA_PY)
; The host's state that holds its heap (a heap number of heap:load / heap:new).
(abi:heap-state &py-store)

; The machine's terms the native lane reads and makes, each by its role:
; (abi:term ROLE CONSTRUCTOR ARITY).
(abi:term frame m:frame 4)          ; (m:frame LOCALS GLOBALS NAMESPACE CODE), LOCALS the heap's vector
(abi:term where k:at 2)             ; where a frame stands: (k:at SPAN BELOW)
(abi:term native k:native 1)        ; BELOW: the frames of lowered code after it
(abi:term no-span c:no-span 0)
(abi:term frame-entry c:fr 2)       ; a frame of lowered code and its span
(abi:term value m:val 1)            ; the host's answers: a value
(abi:term error m:err 1)            ; an exception
(abi:term call m:call 2)            ; a call of CODE with the frame it made
(abi:term want-frame m:want-frame 1) ; a question about the frames
(abi:term warn m:warn 3)            ; a warning, then the answer
(abi:term true m:true 0)            ; a truth
(abi:term false m:false 0)
(abi:term no-code m:none 0)         ; no lowered function
(abi:term exit m:exit 1)            ; a module run to its end: its status
(abi:term lowered m:lowered 3) ; a module's lowered tables: (m:lowered CONSTS SPANS OBJECT-NAME)
(abi:term via m:via 2)              ; a store that is an operation: (m:via OPERATION FRAME)
(abi:term entered c:entered 2)      ; a context manager entered: (c:entered EXIT VALUE)
(abi:term no-exc c:no-exc 0)        ; a with left without an exception
(abi:term exc c:exc 1)              ; or with one
(abi:term const c:const 1)          ; a value as an operand
(abi:term cons LCons 2)             ; a list
(abi:term nil LNil 0)
(abi:term code c:code 9)            ; a code object
(abi:code-body 7)                   ; its body: the code's eighth part

; The heap's representations the native lane reads itself, each by its role
; (its operations' plans name the rest: pyrt:plan-* in host_runtime.metta): a
; value of the form (HEAD ID), or one whose second element is (HEAD ID).
(abi:representation dict py:dict "a dict, (py:dict ID): ID the heap's keyed container of its entries")
(abi:representation list py:list "a list, (py:list ID): ID the heap's vector of its items")
(abi:representation host-only lazy "a lazy import's placeholder, (py:obj (lazy ID)): only the runtime reads it")
(abi:representation range py:range "a range, (py:range START STOP STEP)")
(abi:representation tuple py:tuple "a tuple, (py:tuple ITEM...): a value, not in the heap")
(abi:representation bytes py:Bytes "bytes, (py:Bytes VIEW): VIEW a string of one code point 0..255 per byte")
(abi:representation object py:obj "a program's object, (py:obj ID): ID the heap's record")
(abi:representation object-class class "the field of an object's record that holds its type")
(abi:representation cell py:cell "a cell, (py:cell ID): ID the heap's cell of its content")
(abi:representation loop-iterator native:iter "a loop's own iterator over a range or a list, (native:iter K): the runtime keeps it while only the loop's temporary holds it")
; The heap's references, for its collector: a value (HEAD ID ...) whose HEAD is
; one of these refers to the heap's object ID, and so does the number a record
; keeps in one of these fields.
(abi:references heads "the heads of the values that refer to the heap's objects"
  (py:list py:dict py:set py:frozenset py:obj lazy py:type py:func py:gen py:coro py:agen py:iter py:cell m:frame))
(abi:references fields "the record fields that hold the ids of the heap's objects (a set's table)"
  (ents slots))

; ---------------------------------------------------------------- operations
; The runtime's table: (abi:operation NAME RESULT PARAMETERS REALIZATION), in
; the table's order.  Each takes the runtime's state (NativeVM *vm) first, then
; its PARAMETERS, each a name and a C type.  A REALIZATION is
;   (lane)                 the native lane's own (rc_native_lane.h: nh_NAME)
;   (fast F R)             the native lane's fast path nh_fast_F first, then R (which
;                          may be another fast path)
;   (evaluate FORM [locals]) the core operation FORM evaluated (host eval) in
;                          the operation's frame NF, or the innermost when it
;                          has none; locals: the frame's locals put in the heap
;   (atom FORM [locals])   the core atom FORM read (host atom)
;   (store FORM V [locals]) the target FORM given V (host store)
;   (delete FORM locals)   the target FORM deleted (host delete)
;   (ask ROLE ARG...)      the host's ROLE asked, its answer finished
;   (truth ROLE ARG...)    a truth: (m:true), (m:false), or an answer
;   (exception ROLE P ARG...) the exception the host answers, P when none
;   (do ROLE ARG...)       the host's ROLE asked, its answer unread
;   (enter ROLE P ARG...)  a context manager entered: its exit in *P
;   (leave ROLE P E ARG...) and left (E its exception or NULL): *P whether
;                          the exception is suppressed
; and a FORM or ARG is (const V) a word as an operand, (consts XS N) N of them
; as a list, (word V) a word as a value, (atom A) an atom, (int N) a number,
; (binary OP) (compare OP) (unary OP) an operator by its code, (frame [locals])
; the operation's frame, (where) where it stands, (exc-or-none E), (choose K
; FORM...) the FORM numbered K, or a constructor of the host applied to them.
(abi:operation frame_push "void" ((nf "NativeFrame *")) (lane))
(abi:operation frame_pop "void" ((nf "NativeFrame *")) (lane))
(abi:operation frame_materialize "uint64_t" ((nf "NativeFrame *")) (lane))
(abi:operation frame_sync_from_vec "void" ((nf "NativeFrame *")) (lane))

(abi:operation nv_from_atom "NativeWord" ((a "Atom *")) (lane))
(abi:operation nv_to_atom "Atom *" ((v "NativeWord")) (lane))
(abi:operation truth "NativeRet" ((v "NativeWord")) (truth truth (const v) (frame)))
(abi:operation is_exhausted "bool" ((v "NativeWord")) (lane))

(abi:operation unbound_local "NativeRet" ((code_atom "Atom *") (slot "int64_t"))
  (ask local-value (m:unbound) (int slot) (atom code_atom)))
(abi:operation load_vec_local "NativeRet" ((nf "NativeFrame *") (slot "int64_t")) (lane))
(abi:operation load_vec_tmp "NativeRet" ((nf "NativeFrame *") (slot "int64_t")) (lane))
(abi:operation store_vec_slot "void" ((nf "NativeFrame *") (slot "int64_t") (v "NativeWord")) (lane))
(abi:operation load_cell "NativeRet" ((nf "NativeFrame *") (slot "int64_t"))
  (fast cell-get (atom (c:cell (int slot)) locals)))
(abi:operation load_cellref "NativeRet" ((nf "NativeFrame *") (slot "int64_t")) (lane))
(abi:operation store_cell "void" ((nf "NativeFrame *") (slot "int64_t") (v "NativeWord"))
  (fast cell-put (store (c:cell (int slot)) (word v) locals)))
; a new cell holding V (a direct call's cell of a captured local: MAKE_CELL)
(abi:operation make_cell "NativeWord" ((v "NativeWord")) (lane))
(abi:operation load_global "NativeRet" ((nf "NativeFrame *") (name "Atom *") (ic "NativeGlobalIC *"))
  (fast global-get (fast global-builtin (atom (c:global (atom name))))))
(abi:operation store_global "void" ((nf "NativeFrame *") (name "Atom *") (v "NativeWord"))
  (fast global-put (store (c:global (atom name)) (word v))))
(abi:operation load_name "NativeRet" ((nf "NativeFrame *") (name "Atom *") (rc "MutReadCache *"))
  (fast name-get (fast name-builtin (atom (c:name (atom name))))))
(abi:operation store_name "NativeRet" ((nf "NativeFrame *") (name "Atom *") (v "NativeWord") (ac "MutAddCache *"))
  (fast name-put (store (c:name (atom name)) (word v))))
(abi:operation load_dict_or_cell "NativeRet" ((nf "NativeFrame *") (slot "int64_t") (name "Atom *"))
  (atom (c:dict-or-cell (int slot) (atom name)) locals))
(abi:operation load_dict_or_global "NativeRet" ((nf "NativeFrame *") (slot "int64_t") (name "Atom *"))
  (atom (c:dict-or-global (int slot) (atom name)) locals))
; del of a local (0), a cell (1), a global (2), a name (3)
(abi:operation del_target "NativeRet" ((nf "NativeFrame *") (kind "int") (slot "int64_t") (name "Atom *"))
  (delete (choose kind (c:local (int slot)) (c:cell (int slot)) (c:global (atom name)) (c:name (atom name))) locals))

(abi:operation binop "NativeRet" ((op "int") (a "NativeWord") (b "NativeWord"))
  (evaluate (c:binop (binary op) (const a) (const b))))
(abi:operation inplace "NativeRet" ((op "int") (a "NativeWord") (b "NativeWord"))
  (evaluate (c:inplace (binary op) (const a) (const b))))
(abi:operation compare "NativeRet" ((op "int") (a "NativeWord") (b "NativeWord"))
  (evaluate (c:compare (compare op) (const a) (const b))))
(abi:operation unary "NativeRet" ((op "int") (a "NativeWord")) (evaluate (c:unary (unary op) (const a))))

(abi:operation getattr "NativeRet" ((obj "NativeWord") (name "Atom *") (ic "NativeAttrIC *"))
  (fast attr-get (evaluate (c:getattr (const obj) (atom name)))))
(abi:operation setattr "NativeRet" ((obj "NativeWord") (name "Atom *") (val "NativeWord") (ic "NativeAttrIC *"))
  (fast attr-put (evaluate (c:set-attr (const obj) (atom name) (const val)))))
(abi:operation delattr "NativeRet" ((obj "NativeWord") (name "Atom *")) (evaluate (c:del-attr (const obj) (atom name))))
(abi:operation getitem "NativeRet" ((obj "NativeWord") (key "NativeWord"))
  (fast item-get (evaluate (c:getitem (const obj) (const key)))))
(abi:operation setitem "NativeRet" ((obj "NativeWord") (key "NativeWord") (val "NativeWord"))
  (fast item-put (evaluate (c:set-item (const obj) (const key) (const val)))))
(abi:operation delitem "NativeRet" ((obj "NativeWord") (key "NativeWord")) (evaluate (c:del-item (const obj) (const key))))

(abi:operation iter "NativeRet" ((obj "NativeWord")) (evaluate (c:iter (const obj))))
(abi:operation next "NativeRet" ((it "NativeWord")) (evaluate (c:next (const it))))
; a for loop's own iterator (its temporary only that loop iterates: the
; lowering's pyhost:private-iters), which only for_next reads
(abi:operation for_iter "NativeRet" ((obj "NativeWord")) (fast loop-iter (evaluate (c:iter (const obj)))))
(abi:operation for_next "NativeRet" ((it "NativeWord")) (fast loop-next (evaluate (c:next (const it)))))
(abi:operation build_list "NativeRet" ((items "const NativeWord *") (n "int"))
  (fast list-make (evaluate (c:list (consts items n)))))
(abi:operation build_tuple "NativeRet" ((items "const NativeWord *") (n "int")) (lane))
(abi:operation build_dict_empty "NativeRet" () (fast dict-make (evaluate (c:dict (LNil)))))
(abi:operation list_append "NativeRet" ((lst "NativeWord") (val "NativeWord"))
  (fast list-push (evaluate (c:list-append (const lst) (const val)))))

(abi:operation call_pos "NativeRet"
  ((nf "NativeFrame *") (fn "NativeWord") (args "const NativeWord *") (nargs "int") (ic "NativeCallIC *"))
  (fast call (evaluate (c:call (const fn) (consts args nargs) (LNil)) locals)))
(abi:operation resolve_method "NativeRet"
  ((obj "NativeWord") (name "Atom *") (ic "NativeAttrIC *") (is_unbound_out "bool *"))
  (fast method (evaluate (c:getattr (const obj) (atom name)))))
(abi:operation call_method "NativeRet"
  ((nf "NativeFrame *") (meth "NativeWord") (is_unbound "bool") (self_obj "NativeWord") (args "const NativeWord *")
   (nargs "int") (cic "NativeCallIC *")) (lane))

(abi:operation eval_core_op "NativeRet" ((nf "NativeFrame *") (op_atom "Atom *")) (evaluate (atom op_atom) locals))
(abi:operation eval_core_atom "NativeRet" ((nf "NativeFrame *") (atom_expr "Atom *")) (atom (atom atom_expr) locals))

(abi:operation raise_start "Atom *" ((nf "NativeFrame *") (exc "Atom *"))
  (exception raise exc (atom exc) (frame locals) (where)))
(abi:operation tb_here "Atom *" ((nf "NativeFrame *") (exc "Atom *"))
  (exception tb-again exc (atom exc) (frame locals) (where)))
(abi:operation traceback_leave "Atom *" ((nf "NativeFrame *") (exc "Atom *")) (exception propagating exc (atom exc)))
(abi:operation check_exc "NativeRet" ((nf "NativeFrame *") (ta "Atom *") (aa "Atom *"))
  (evaluate (c:check-exc (atom ta) (atom aa)) locals))
(abi:operation with_cause "NativeRet" ((nf "NativeFrame *") (ta "Atom *") (aa "Atom *") (tca "Atom *") (caa "Atom *"))
  (evaluate (c:with-cause (atom ta) (atom aa) (atom tca) (atom caa)) locals))
(abi:operation handled_now "NativeRet" () (ask handled-now))
(abi:operation handle_push "void" ((exc "Atom *")) (do handle (atom exc)))
(abi:operation handle_pop "void" () (do unhandle))
; with M: entered by the plan made for M's class (its __enter__ called; *PLAN_OUT
; the plan, which leaves it), else by the host (*EXIT_OUT its bound __exit__);
; left by that plan's __exit__ (with the manager first) or that bound one
(abi:operation with_enter "NativeRet"
  ((nf "NativeFrame *") (mgr "NativeWord") (ic "NativeAttrIC *") (exit_out "Atom **") (plan_out "void **"))
  (lane))
(abi:operation with_leave "NativeRet"
  ((nf "NativeFrame *") (mgr "NativeWord") (exit_fn "Atom *") (plan "void *") (exc_or_null "Atom *")
   (suppress_out "bool *"))
  (lane))

(abi:operation register_fn "void"
  ((code_atom "Atom *") (fn "NativeFn") (consts "Atom *const *") (spans "Atom *const *") (fast_call "uint8_t")) (lane))
(abi:operation gc_safepoint "void" () (lane))
