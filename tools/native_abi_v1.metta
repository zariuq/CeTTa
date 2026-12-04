; A native interface of lowered code (a language's NativeAbi.metta, e.g.
; langdef/python/NativeAbi.metta): the header lowered code includes, and the
; runtime the interface's operations are, over the native lane of a compiled
; machine host (native/rule_components/rc_native_lane.h).
;   arguments: HEADER RUNTIME DECLARATION
; The header names the value word's tags, singletons and integer range by the
; layout's constants (NativeValueWord, langdef/layouts/runtime_words.module),
; and holds each record, the pending-completion codes, each function type,
; operator enumeration, the table's type, and the operations on machine
; integers lowered code does itself, as the declaration's (abi:fast ...) say.
; The runtime part holds the host's functions and terms by role, the heap's
; representations and references, the singletons' forms, the constructors the
; operations' forms name, then the native lane itself, each operation realized
; as declared, and the table of them.

!(import! &self fs)
!(import! &self str)
!(import! &self system)

; ── text ──

(= (g:s $x)
   (if (== (get-metatype $x) Symbol) (str:symbol->string $x)
       (if (== (get-type $x) Number) (str:number->string $x) $x)))
(= (g:cat $parts) (str:join "" (g:strings $parts)))
(= (g:strings $xs)
   (if (== (size-atom $xs) 0) ()
       (let* ((($x $rest) (decons-atom $xs)) ($s (g:s $x)) ($more (g:strings $rest))) (cons-atom $s $more))))
(= (g:star $t) (if (str:ends-with $t "*") "" " "))

; TEXT with its letters in upper or lower case, and with every character that
; is no letter or digit an underscore (a C name of it)
(= (g:upper $text) (str:from-codepoints (g:upper-codes (str:codepoint-values $text))))
(= (g:upper-codes $cs)
   (if (== (size-atom $cs) 0) ()
       (let* ((($c $rest) (decons-atom $cs))
              ($u (if (and (>= $c 97) (<= $c 122)) (- $c 32) $c))
              ($more (g:upper-codes $rest)))
         (cons-atom $u $more))))
(= (g:lower $text) (str:from-codepoints (g:lower-codes (str:codepoint-values $text))))
(= (g:lower-codes $cs)
   (if (== (size-atom $cs) 0) ()
       (let* ((($c $rest) (decons-atom $cs))
              ($u (if (and (>= $c 65) (<= $c 90)) (+ $c 32) $c))
              ($more (g:lower-codes $rest)))
         (cons-atom $u $more))))
(= (g:c-name $text) (str:from-codepoints (g:c-name-codes (str:codepoint-values $text))))
(= (g:c-name-codes $cs)
   (if (== (size-atom $cs) 0) ()
       (let* ((($c $rest) (decons-atom $cs))
              ($u (if (or (and (>= $c 97) (<= $c 122)) (or (and (>= $c 65) (<= $c 90)) (and (>= $c 48) (<= $c 57)))) $c 95))
              ($more (g:c-name-codes $rest)))
         (cons-atom $u $more))))
; a role's C name: eval is EVAL, before-with BEFORE_WITH
(= (g:role $r) (g:upper (g:c-name (g:s $r))))

; an operator's name without its prefix: py:NotEq is NotEq
(= (g:bare $text) (g:last (str:split ":" $text)))
(= (g:last $xs) (let ($x $rest) (decons-atom $xs) (if (== (size-atom $rest) 0) $x (g:last $rest))))
(= (g:code-name $prefix $op) (g:cat ($prefix "_" (g:upper (g:bare (g:s $op))))))

; a C declaration of NAME of TYPE: "T *" NAME is "T *NAME"
(= (g:declare $type $name) (let $t (g:s $type) (g:cat ($t (g:star $t) $name))))
(= (g:params $params) (if (== (size-atom $params) 0) "void" (str:join ", " (g:param-list $params))))
(= (g:param-list $ps)
   (if (== (size-atom $ps) 0) ()
       (let* ((($p $rest) (decons-atom $ps)) (($name $type) $p) ($d (g:declare $type $name)) ($more (g:param-list $rest)))
         (cons-atom $d $more))))
(= (g:comma-params $ps) (if (== (size-atom $ps) 0) "" (str:concat ", " (str:join ", " (g:param-list $ps)))))
(= (g:comma-names $ps)
   (if (== (size-atom $ps) 0) ""
       (let* ((($p $rest) (decons-atom $ps)) (($name $type) $p)) (g:cat (", " $name (g:comma-names $rest))))))
; the parameters' names, and whether one is NAME
(= (g:has-param $ps $name)
   (if (== (size-atom $ps) 0) false
       (let* ((($p $rest) (decons-atom $ps)) (($n $type) $p)) (if (== $n $name) true (g:has-param $rest $name)))))
(= (g:voids $ps)
   (if (== (size-atom $ps) 0) "(void)vm;"
       (let* ((($p $rest) (decons-atom $ps)) (($name $type) $p)) (g:cat ("(void)" $name "; " (g:voids $rest))))))

; ── the declaration ──

(= (g:read $path)
   (let* (($space (new-space)) ($file (fs:canonical-path $path)) ($loaded (import! $space $file))) $space))
; the declarations headed HEAD, in order (of any length)
(= (g:declared $space $head) (g:of-head $head (collapse (match $space $r $r))))
(= (g:of-head $head $xs)
   (if (== (size-atom $xs) 0) ()
       (let* ((($x $rest) (decons-atom $xs)) ($more (g:of-head $head $rest)))
         (if (g:headed $x $head) (cons-atom $x $more) $more))))
(= (g:headed $x $head)
   (if (== (get-metatype $x) Expression) (if (== (size-atom $x) 0) False (== (car-atom $x) $head)) False))
(= (g:singletons $space) (g:declared $space abi:singleton))
(= (g:singleton-name $s) (car-atom (cdr-atom $s)))
(= (g:singleton-code $s) (car-atom (cdr-atom (cdr-atom $s))))
(= (g:singleton-forms $s) (cdr-atom (cdr-atom (cdr-atom $s))))
(= (g:operations $space) (g:declared $space abi:operation))
(= (g:operator-kinds $space) (g:declared $space abi:operators))
; a code function's case table, its rows of an operator: ((OP CODE) ...)
(= (g:cases $space $fn)
   (g:named-cases (car-atom (collapse (match $space (= ($fn $op) (case $v $cases)) $cases)))))
(= (g:named-cases $cases)
   (if (== (size-atom $cases) 0) ()
       (let* ((($c $rest) (decons-atom $cases)) (($pattern $code) $c) ($more (g:named-cases $rest)))
         (if (== (get-metatype $pattern) Expression) (cons-atom ((car-atom $pattern) $code) $more) $more))))
; the operator code of OP in the code function of KIND's enumeration
(= (g:kind-prefix $space $kind)
   (car-atom (collapse (match $space (abi:operators $kind $fn $prefix) $prefix))))
(= (g:fast-rows $space $kind) (car-atom (collapse (match $space (abi:fast $kind $rows) $rows))))

; ── the header ──

(= (g:word $space)
   (let* (((abi:word $w (atom $ta) (integer $ti $bias) (singleton $ts))
           (car-atom (collapse (match $space (abi:word $w1 $a $i $s) (abi:word $w1 $a $i $s)))))
          ($ss (g:singletons $space)))
     (g:cat ("/* The value word: " $w " (langdef/layouts/runtime_words.module). */\n"
             "typedef uint64_t NativeWord;\n\n"
             "#define NW_TAG_ATOM " $w "_" $ta "\n"
             "#define NW_TAG_INT " $w "_" $ti "\n"
             "#define NW_TAG_SINGLETON " $w "_" $ts "\n"
             "#define NW_INT_MIN (-(int64_t)" $w "_" $bias ")\n"
             "#define NW_INT_MAX ((int64_t)(" $w "_PayloadMax - " $w "_" $bias "))\n"
             (g:singleton-defines $w $ss)
             "\nstatic inline bool nw_is_atom(NativeWord v) {\n"
             "    return " $w "_tag(v) == NW_TAG_ATOM && v != UINT64_C(0);\n}\n"
             "static inline bool nw_is_int(NativeWord v) {\n"
             "    return " $w "_tag(v) == NW_TAG_INT;\n}\n"
             "static inline bool nw_fits_i64(int64_t n) {\n"
             "    return n >= NW_INT_MIN && n <= NW_INT_MAX;\n}\n"
             "static inline NativeWord nw_from_i64(int64_t n) {\n"
             "    return " $w "_pack((uint64_t)n + " $w "_" $bias ", NW_TAG_INT);\n}\n"
             "static inline int64_t nw_to_i64(NativeWord v) {\n"
             "    return (int64_t)(" $w "_payload(v) - " $w "_" $bias ");\n}\n"
             "static inline NativeWord nw_from_atom_ptr(Atom *a) {\n"
             "    return " $w "_pack((uint64_t)(uintptr_t)a, NW_TAG_ATOM);\n}\n"
             "static inline Atom *nw_atom_ptr(NativeWord v) {\n"
             "    return (Atom *)(uintptr_t)" $w "_payload(v);\n}\n"
             (g:singleton-tests $ss)))))
(= (g:singleton-defines $w $ss)
   (if (== (size-atom $ss) 0) ""
       (let* ((($s $rest) (decons-atom $ss)))
         (g:cat ("#define NW_" (g:singleton-name $s) " " $w "_pack(" $w "_" (g:singleton-code $s)
                 ", NW_TAG_SINGLETON)\n" (g:singleton-defines $w $rest))))))
(= (g:singleton-tests $ss)
   (if (== (size-atom $ss) 0) ""
       (let* ((($s $rest) (decons-atom $ss)) ($n (g:singleton-name $s)))
         (g:cat ("static inline bool nw_is_" (g:lower (g:s $n)) "(NativeWord v) {\n    return v == NW_" $n ";\n}\n"
                 (g:singleton-tests $rest))))))

; records: typedef struct NAME { FIELDS } NAME;
(= (g:records $rs)
   (if (== (size-atom $rs) 0) ""
       (let* ((($r $rest) (decons-atom $rs)) (($head $r1) (decons-atom $r)) (($name $r2) (decons-atom $r1))
              (($doc $fields) (decons-atom $r2)))
         (g:cat ("/* " $doc " */\ntypedef struct " $name " {\n" (g:fields $fields) "} " $name ";\n\n"
                 (g:records $rest))))))
(= (g:fields $fs)
   (if (== (size-atom $fs) 0) ""
       (let* ((($f $rest) (decons-atom $fs)) (($name $f1) (decons-atom $f)) (($type $notes) (decons-atom $f1)))
         (g:cat ("    " (g:declare $type $name) ";"
                 (if (== (size-atom $notes) 0) "" (g:cat ("   /* " (car-atom $notes) " */"))) "\n"
                 (g:fields $rest))))))

(= (g:code-sets $cs)
   (if (== (size-atom $cs) 0) ""
       (let* ((($c $rest) (decons-atom $cs)) (($head $c1) (decons-atom $c)) (($prefix $names) (decons-atom $c1)))
         (g:cat ("enum {\n" (str:join ",\n" (g:code-lines $prefix $names 0)) "\n};\n\n" (g:code-sets $rest))))))
(= (g:code-lines $prefix $names $i)
   (if (== (size-atom $names) 0) ()
       (let* ((($n $rest) (decons-atom $names)) ($line (g:cat ("    " $prefix "_" $n " = " $i)))
              ($more (g:code-lines $prefix $rest (+ $i 1))))
         (cons-atom $line $more))))

(= (g:function-types $ts)
   (if (== (size-atom $ts) 0) ""
       (let* ((($t $rest) (decons-atom $ts)) ((abi:function-type $name $result $params) $t))
         (g:cat ("typedef " $result " (*" $name ")(" (g:params $params) ");\n" (g:function-types $rest))))))

; the beginnings of the functions of a type, (abi:function-begin MACRO TYPE DOC
; LOCALS): MACRO what each begins with, its parameters marked read, then its
; LOCALS, each (NAME TYPE FIRST) declared with its first value and marked read
(= (g:function-begins $space $bs)
   (if (== (size-atom $bs) 0) ""
       (let* ((($b $rest) (decons-atom $bs)) ((abi:function-begin $macro $type $doc $locals) $b)
              ($params (car-atom (collapse (match $space (abi:function-type $type $r $ps) $ps)))))
         (g:cat ("/* " $doc " */\n#define " $macro " \\\n    " (g:param-voids $params) " \\\n" (g:begin-locals $locals)
                 "\n" (g:function-begins $space $rest))))))
(= (g:param-voids $ps)
   (if (== (size-atom $ps) 0) ""
       (let* ((($p $rest) (decons-atom $ps)) (($name $type) $p))
         (g:cat ("(void)" $name ";" (if (== (size-atom $rest) 0) "" " ") (g:param-voids $rest))))))
(= (g:begin-locals $ls)
   (if (== (size-atom $ls) 0) ""
       (let* ((($l $rest) (decons-atom $ls)) (($name $type $first) $l))
         (g:cat ("    " (g:declare $type $name) " = " $first "; (void)" $name ";" (if (== (size-atom $rest) 0) "\n" " \\\n")
                 (g:begin-locals $rest))))))

(= (g:operator-enums $space $os)
   (if (== (size-atom $os) 0) ""
       (let* ((($o $rest) (decons-atom $os)) ((abi:operators $kind $fn $prefix) $o))
         (g:cat ("enum {\n" (str:join ",\n" (g:operator-codes $prefix (g:cases $space $fn))) "\n};\n\n"
                 (g:operator-enums $space $rest))))))
(= (g:operator-codes $prefix $cases)
   (if (== (size-atom $cases) 0) ()
       (let* ((($c $rest) (decons-atom $cases)) (($op $code) $c)
              ($line (g:cat ("    " (g:code-name $prefix $op) " = " $code)))
              ($more (g:operator-codes $prefix $rest)))
         (cons-atom $line $more))))

(= (g:table-fields $ops)
   (if (== (size-atom $ops) 0) ""
       (let* ((($o $rest) (decons-atom $ops)) ((abi:operation $name $result $params $how) $o))
         (g:cat ("    " $result (g:star $result) "(*" $name ")(NativeVM *vm" (g:comma-params $params) ");\n"
                 (g:table-fields $rest))))))

; the operations on machine integers lowered code does itself: a case of the
; switch for each declared operator, its machine operation's C
(= (g:int-case $space $kind $row)
   (let* ((($op $how) $row) ($name (g:code-name (g:kind-prefix $space $kind) $op)))
     (case $how
       ((checked-add (g:cat ("        case " $name ":\n            if (!__builtin_add_overflow(x, y, &r) && nw_fits_i64(r)) return native_ok(nw_from_i64(r));\n            break;\n")))
        (checked-sub (g:cat ("        case " $name ":\n            if (!__builtin_sub_overflow(x, y, &r) && nw_fits_i64(r)) return native_ok(nw_from_i64(r));\n            break;\n")))
        (checked-mul (g:cat ("        case " $name ":\n            if (!__builtin_mul_overflow(x, y, &r) && nw_fits_i64(r)) return native_ok(nw_from_i64(r));\n            break;\n")))
        (and (g:cat ("        case " $name ": return native_ok(nw_from_i64(x & y));\n")))
        (or (g:cat ("        case " $name ": return native_ok(nw_from_i64(x | y));\n")))
        (xor (g:cat ("        case " $name ": return native_ok(nw_from_i64(x ^ y));\n")))
        (eq (g:cat ("        case " $name ": return native_ok(x == y ? NW_TRUE : NW_FALSE);\n")))
        (ne (g:cat ("        case " $name ": return native_ok(x != y ? NW_TRUE : NW_FALSE);\n")))
        (lt (g:cat ("        case " $name ": return native_ok(x < y ? NW_TRUE : NW_FALSE);\n")))
        (le (g:cat ("        case " $name ": return native_ok(x <= y ? NW_TRUE : NW_FALSE);\n")))
        (gt (g:cat ("        case " $name ": return native_ok(x > y ? NW_TRUE : NW_FALSE);\n")))
        (ge (g:cat ("        case " $name ": return native_ok(x >= y ? NW_TRUE : NW_FALSE);\n")))
        ($other "")))))
(= (g:int-cases $space $kind $rows)
   (if (== (size-atom $rows) 0) ""
       (let* ((($r $rest) (decons-atom $rows))) (g:cat ((g:int-case $space $kind $r) (g:int-cases $space $kind $rest))))))
; is and is not of two singletons
(= (g:singleton-cases $space $rows)
   (if (== (size-atom $rows) 0) ""
       (let* ((($r $rest) (decons-atom $rows)) (($op $how) $r) ($name (g:code-name (g:kind-prefix $space compare) $op))
              ($more (g:singleton-cases $space $rest)))
         (case $how
           ((same-singleton (g:cat ("    if (op == " $name " && !nw_is_atom(a) && !nw_is_atom(b) && !nw_is_int(a) && !nw_is_int(b))\n        return native_ok(a == b ? NW_TRUE : NW_FALSE);\n" $more)))
            (other-singleton (g:cat ("    if (op == " $name " && !nw_is_atom(a) && !nw_is_atom(b) && !nw_is_int(a) && !nw_is_int(b))\n        return native_ok(a != b ? NW_TRUE : NW_FALSE);\n" $more)))
            ($other $more))))))
(= (g:truth-cases $rows)
   (if (== (size-atom $rows) 0) ""
       (let* ((($r $rest) (decons-atom $rows)) (($name $t) $r))
         (g:cat ("    if (v == NW_" $name ") return " $t ";\n" (g:truth-cases $rest))))))
(= (g:int-fast $space)
   (g:cat ("/* a binary operator on two machine integers, done here as the declaration's (abi:fast ...) say */\n"
           "static inline NativeRet native_binop_fast(NativeVM *vm, const NativeRuntime *rt, int op, NativeWord a, NativeWord b) {\n"
           "    if (nw_is_int(a) && nw_is_int(b)) {\n        int64_t x = nw_to_i64(a), y = nw_to_i64(b), r = 0;\n        (void)r;\n        switch (op) {\n"
           (g:int-cases $space binary (g:fast-rows $space binary))
           "        default: break;\n        }\n    }\n    return rt->binop(vm, op, a, b);\n}\n"
           "/* an augmented assignment's operator on two machine integers */\n"
           "static inline NativeRet native_inplace_fast(NativeVM *vm, const NativeRuntime *rt, int op, NativeWord a, NativeWord b) {\n"
           "    if (nw_is_int(a) && nw_is_int(b)) {\n        int64_t x = nw_to_i64(a), y = nw_to_i64(b), r = 0;\n        (void)r;\n        switch (op) {\n"
           (g:int-cases $space binary (g:fast-rows $space inplace))
           "        default: break;\n        }\n    }\n    return rt->inplace(vm, op, a, b);\n}\n"
           "/* a comparison of two machine integers, and is / is not of two singletons */\n"
           "static inline NativeRet native_cmp_fast(NativeVM *vm, const NativeRuntime *rt, int op, NativeWord a, NativeWord b) {\n"
           "    if (nw_is_int(a) && nw_is_int(b)) {\n        int64_t x = nw_to_i64(a), y = nw_to_i64(b);\n        switch (op) {\n"
           (g:int-cases $space compare (g:fast-rows $space compare))
           "        default: break;\n        }\n    }\n"
           (g:singleton-cases $space (g:fast-rows $space compare))
           "    return rt->compare(vm, op, a, b);\n}\n"
           "/* a word's truth: 1, 0, or -1 with the exception in *ERR_OUT */\n"
           "static inline int native_truth_fast(NativeVM *vm, const NativeRuntime *rt, NativeWord v, Atom **err_out) {\n"
           (g:truth-cases (g:fast-rows $space truth))
           "    if (nw_is_int(v)) return nw_to_i64(v) != 0 ? 1 : 0;\n"
           "    NativeRet r = rt->truth(vm, v);\n"
           "    if (!native_is_ok(r)) {\n        *err_out = r.outcome.term;\n        return -1;\n    }\n"
           "    return r.nv == NW_TRUE ? 1 : 0;\n}\n")))

; the header's guard, from its path: its name, upper case
(= (g:guard $path) (g:cat ("CETTA_" (g:upper (g:c-name (g:last (str:split "/" $path)))))))

(= (g:header $space $path $source)
   (let* (($version (car-atom (collapse (match $space (abi:version $v) $v))))
          ($records (g:records (g:declared $space abi:record)))
          ($codes (g:declared $space abi:codes))
          ($types (g:declared $space abi:function-type))
          ($guard (g:guard $path)))
     (g:cat ("/* Generated by tools/native_abi_v1.metta from " $source "; do not edit.\n"
             " * The native interface of lowered code: the types it shares with the runtime, the\n"
             " * runtime's table of the operations it calls, and what it does itself on machine\n"
             " * integers. */\n"
             "#ifndef " $guard "\n#define " $guard "\n\n"
             "#include \"src/generated/cetta_layout_words.generated.h\"\n"
             "#include \"src/call_outcome_record.h\"\n"
             "#include \"native/mutstore/mutstore_caches.h\"\n\n"
             "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n"
             "#define NATIVE_ABI_VERSION " $version "u\n\n"
             "typedef struct NativeVM NativeVM;\ntypedef struct NativeRuntime NativeRuntime;\n\n"
             (g:word $space) "\n"
             $records
             "static inline NativeRet native_ok(NativeWord v) {\n"
             "    NativeRet r;\n"
             "    r.outcome = (CettaCallOutcome){.kind = CETTA_CALL_VALUE, .term = NULL,\n"
             "                                   .delayed = NULL, .result_form = CETTA_CALL_RESULT_COMPLETED_VALUE};\n"
             "    r.nv = v;\n    return r;\n}\n"
             "static inline NativeRet native_err(Atom *exc) {\n"
             "    NativeRet r;\n    r.outcome = cetta_call_raised(exc);\n    r.nv = NW_NONE;\n    return r;\n}\n"
             "static inline bool native_is_ok(NativeRet r) {\n    return r.outcome.kind == CETTA_CALL_VALUE;\n}\n\n"
             (g:code-sets $codes)
             (g:function-types $types) "\n"
             (g:function-begins $space (g:declared $space abi:function-begin))
             (g:operator-enums $space (g:operator-kinds $space))
             "struct NativeRuntime {\n    uint32_t abi_version;\n"
             (g:table-fields (g:operations $space))
             "};\n\n"
             (g:int-fast $space)
             "\n#endif /* " $guard " */\n"))))

; ── the runtime ──
; The machine host's functions and terms by role, the representations and
; references, the singletons' forms, the operations' constructors; then
; rc_native_lane.h, the operations as declared, and the table.

(= (g:operator-names $space $os)
   (if (== (size-atom $os) 0) ""
       (let* ((($o $rest) (decons-atom $os)) ((abi:operators $kind $fn $prefix) $o))
         (g:cat ("static const char *const native_" $kind "_names[] = {" (g:quoted-ops (g:cases $space $fn)) "};\n"
                 (g:operator-names $space $rest))))))
(= (g:quoted-ops $cases)
   (if (== (size-atom $cases) 0) ""
       (let* ((($c $rest) (decons-atom $cases)) (($op $code) $c))
         (g:cat ("\"" (g:s $op) "\"" (if (== (size-atom $rest) 0) "" ", ") (g:quoted-ops $rest))))))
(= (g:quoted-list $xs)
   (if (== (size-atom $xs) 0) ""
       (let* ((($x $rest) (decons-atom $xs)))
         (g:cat ("\"" $x "\"" (if (== (size-atom $rest) 0) "" ", ") (g:quoted-list $rest))))))

; the host's functions by role: an enumeration and their judgments' names
(= (g:hosts $space)
   (let $hs (g:declared $space abi:host)
     (g:cat ("enum {\n" (g:host-enum $hs) "    NH_HOSTS\n};\n"
             "static const char *const nh_host_name[NH_HOSTS] = {\n" (g:host-names $hs) "};\n"))))
(= (g:host-enum $hs)
   (if (== (size-atom $hs) 0) ""
       (let* ((($h $rest) (decons-atom $hs)) ((abi:host $role $name $arity) $h))
         (g:cat ("    NH_H_" (g:role $role) ",\n" (g:host-enum $rest))))))
(= (g:host-names $hs)
   (if (== (size-atom $hs) 0) ""
       (let* ((($h $rest) (decons-atom $hs)) ((abi:host $role $name $arity) $h))
         (g:cat ("    \"" $name "#" $arity "\",\n" (g:host-names $rest))))))
; the machine's terms by role
(= (g:terms $space)
   (let* (($ts (g:declared $space abi:term)) ($body (car-atom (collapse (match $space (abi:code-body $b) $b)))))
     (g:cat ("enum {\n" (g:term-enum $ts) "    NH_TERMS\n};\n"
             "static const char *const nh_term_name[NH_TERMS] = {" (g:term-names $ts) "};\n"
             "static const uint8_t nh_term_arity[NH_TERMS] = {" (g:term-arities $ts) "};\n"
             "/* the body's position among a code's parts */\n#define NH_CODE_BODY " $body "\n"))))
(= (g:term-enum $ts)
   (if (== (size-atom $ts) 0) ""
       (let* ((($t $rest) (decons-atom $ts)) ((abi:term $role $name $arity) $t))
         (g:cat ("    NH_T_" (g:role $role) ",\n" (g:term-enum $rest))))))
(= (g:term-names $ts)
   (if (== (size-atom $ts) 0) ""
       (let* ((($t $rest) (decons-atom $ts)) ((abi:term $role $name $arity) $t))
         (g:cat ("\"" $name "\"" (if (== (size-atom $rest) 0) "" ", ") (g:term-names $rest))))))
(= (g:term-arities $ts)
   (if (== (size-atom $ts) 0) ""
       (let* ((($t $rest) (decons-atom $ts)) ((abi:term $role $name $arity) $t))
         (g:cat ($arity (if (== (size-atom $rest) 0) "" ", ") (g:term-arities $rest))))))
; the representations by role, the references
(= (g:representations $rs)
   (if (== (size-atom $rs) 0) ""
       (let* ((($r $rest) (decons-atom $rs)) ((abi:representation $role $head $doc) $r))
         (g:cat ("/* " $doc " */\n#define NH_REP_" (g:role $role) " \"" $head "\"\n" (g:representations $rest))))))
(= (g:reference-lists $rs)
   (if (== (size-atom $rs) 0) ""
       (let* ((($r $rest) (decons-atom $rs)) ((abi:references $role $doc $heads) $r))
         (g:cat ("/* " $doc " */\n#define NH_REFERENCE_" (g:role $role) " " (g:quoted-list $heads) "\n" (g:reference-lists $rest))))))
; the singletons' forms: each (WORD KIND NAME), its first the one it is written as
(= (g:singleton-forms-table $w $ss)
   (if (== (size-atom $ss) 0) ""
       (let* ((($s $rest) (decons-atom $ss)))
         (g:cat ((g:forms-of (g:cat ($w "_" (g:singleton-code $s))) (g:singleton-forms $s) 1) (g:singleton-forms-table $w $rest))))))
(= (g:forms-of $n $fs $first)
   (if (== (size-atom $fs) 0) ""
       (let* ((($f $rest) (decons-atom $fs)) ($more (g:forms-of $n $rest 0)))
         (case $f
           (((expression $sym) (g:cat ("    {" $n ", NH_FORM_EXPRESSION, \"" $sym "\", " $first "},\n" $more)))
            ((bool $b) (g:cat ("    {" $n ", NH_FORM_BOOL, \"" $b "\", " $first "},\n" $more)))
            ((symbol $x) (g:cat ("    {" $n ", NH_FORM_SYMBOL, \"" $x "\", " $first "},\n" $more)))
            ($other $more))))))

; ── the operations' forms ──
; a form's heads that are no template words: the host's constructors, each
; (NAME ARITY) once
(= (g:keyword $h)
   (if (== (get-metatype $h) Symbol)
       (is-member $h (const consts word atom int binary compare unary frame where exc-or-none choose locals))
       false))
(= (g:ctors-in $f $acc)
   (if (== (get-metatype $f) Expression)
       (if (== (size-atom $f) 0) $acc
         (let* ((($h $args) (decons-atom $f)))
           (if (g:keyword $h)
               (if (or (== $h choose) (== $h exc-or-none)) (g:ctors-in-each $args $acc) $acc)
               (g:ctors-in-each $args (g:add-ctor ($h (size-atom $args)) $acc)))))
       $acc))
(= (g:ctors-in-each $fs $acc)
   (if (== (size-atom $fs) 0) $acc
       (let* ((($f $rest) (decons-atom $fs))) (g:ctors-in-each $rest (g:ctors-in $f $acc)))))
(= (g:add-ctor $c $acc) (if (is-member $c $acc) $acc (cons-atom $c $acc)))
; the forms of a realization
(= (g:forms-of-how $how)
   (case $how
     (((fast $f $r) (g:forms-of-how $r))
      ((evaluate $form) ($form)) ((evaluate $form $l) ($form))
      ((atom $form) ($form)) ((atom $form $l) ($form))
      ((store $form $v) ($form $v)) ((store $form $v $l) ($form $v))
      ((delete $form $l) ($form))
      ($other (if (== (size-atom $how) 0) () (cdr-atom $how))))))
(= (g:all-ctors $ops $acc)
   (if (== (size-atom $ops) 0) $acc
       (let* ((($o $rest) (decons-atom $ops)) ((abi:operation $name $result $params $how) $o))
         (g:all-ctors $rest (g:ctors-in-each (g:forms-of-how $how) $acc)))))
(= (g:rev $xs $acc) (if (== (size-atom $xs) 0) $acc (let* ((($x $rest) (decons-atom $xs))) (g:rev $rest (cons-atom $x $acc)))))
(= (g:ctor-decls $cs)
   (if (== (size-atom $cs) 0) ""
       (let* ((($c $rest) (decons-atom $cs)) (($name $arity) $c))
         (g:cat ("    {\"" $name "\", " $arity "},\n" (g:ctor-decls $rest))))))
(= (g:ctor-index $c $cs $i)
   (let* ((($x $rest) (decons-atom $cs))) (if (== $x $c) $i (g:ctor-index $c $rest (+ $i 1)))))

; a form as a C term, where NF names the operation's frame ("nf" or "NULL")
(= (g:term $f $ctors $nf)
   (if (== (get-metatype $f) Expression)
       (let* ((($h $args) (decons-atom $f)))
         (case $h
           ((const (g:cat ("nh_const(vm, " (car-atom $args) ")")))
            (consts (g:cat ("nh_const_list(vm, " (car-atom $args) ", " (car-atom (cdr-atom $args)) ")")))
            (word (g:cat ("nh_t(vm, " (car-atom $args) ")")))
            (atom (g:cat ("rc_metta_lift(" (car-atom $args) ")")))
            (int (g:cat ("rc_bridge_mk_int((int64_t)(" (car-atom $args) "))")))
            (binary (g:cat ("nh_nul(nh_bop[" (car-atom $args) "])")))
            (compare (g:cat ("nh_nul(nh_cmp[" (car-atom $args) "])")))
            (unary (g:cat ("nh_nul(nh_uop[" (car-atom $args) "])")))
            (frame (g:cat ("nh_frame_of(vm, " $nf ", " (if (== (size-atom $args) 0) "false" "true") ")")))
            (where (g:cat ("nh_where(vm, " $nf ")")))
            (exc-or-none (let $e (car-atom $args)
                           (g:cat ("(" $e " ? rc_mk1((uint16_t)nh_term[NH_T_EXC], rc_metta_lift(" $e ")) : nh_nul(nh_term[NH_T_NO_EXC]))"))))
            (choose (let* ((($k $alts) (decons-atom $args))) (g:choose $k $alts 0 $ctors $nf)))
            ($ctor (g:app (g:ctor-index ($h (size-atom $args)) $ctors 0) $args $ctors $nf)))))
       (g:s $f)))
(= (g:choose $k $alts $i $ctors $nf)
   (let* ((($a $rest) (decons-atom $alts)))
     (if (== (size-atom $rest) 0) (g:term $a $ctors $nf)
         (g:cat ("(" $k " == " $i " ? " (g:term $a $ctors $nf) " : " (g:choose $k $rest (+ $i 1) $ctors $nf) ")")))))
(= (g:app $k $args $ctors $nf)
   (let $n (size-atom $args)
     (if (== $n 0) (g:cat ("nh_nul(nh_ctor[" $k "])"))
         (if (<= $n 4)
             (g:cat ("rc_mk" $n "((uint16_t)nh_ctor[" $k "], " (g:terms $args $ctors $nf) ")"))
             (g:cat ("rc_mkv((uint16_t)nh_ctor[" $k "], " $n "u, (T *[]){" (g:terms $args $ctors $nf) "})"))))))
(= (g:terms $fs $ctors $nf)
   (if (== (size-atom $fs) 0) ""
       (let* ((($f $rest) (decons-atom $fs)))
         (g:cat ((g:term $f $ctors $nf) (if (== (size-atom $rest) 0) "" ", ") (g:terms $rest $ctors $nf))))))
; the arguments of a host function, as an array (NULL when none)
(= (g:args-array $args $ctors $nf)
   (if (== (size-atom $args) 0) "    T **nh_a_ = NULL;\n"
       (g:cat ("    T *nh_a_[" (size-atom $args) "] = {" (g:terms $args $ctors $nf) "};\n"))))
(= (g:locals $rest) (if (== (size-atom $rest) 0) "false" "true"))

; an operation's body by its realization: R the result type's C text
(= (g:body $how $params $result $ctors $nf)
   (case $how
     (((fast $f $r)
       (g:cat ((if (== $result "void")
                   (g:cat ("    if (nh_fast_" (g:c-name (g:s $f)) "(vm" (g:comma-names $params) ")) return;\n"))
                   (g:cat ("    { " $result " nh_f_; if (nh_fast_" (g:c-name (g:s $f)) "(vm" (g:comma-names $params) ", &nh_f_)) return nh_f_; }\n")))
               (g:body $r $params $result $ctors $nf))))
      ((evaluate $form) (g:eval-body "nh_eval_in" $form "false" $ctors $nf))
      ((evaluate $form $l) (g:eval-body "nh_eval_in" $form "true" $ctors $nf))
      ((atom $form) (g:eval-body "nh_atom_in" $form "false" $ctors $nf))
      ((atom $form $l) (g:eval-body "nh_atom_in" $form "true" $ctors $nf))
      ((store $form $v) (g:store-body $form $v "false" $result $ctors $nf))
      ((store $form $v $l) (g:store-body $form $v "true" $result $ctors $nf))
      ((delete $form $l) (g:eval-body "nh_delete_in" $form "true" $ctors $nf))
      ($other
       (let* ((($kind $rest) (decons-atom $how)))
         (case $kind
           ((ask (let* ((($role $args) (decons-atom $rest)))
                   (g:cat ("    NH_BEGIN;\n" (g:args-array $args $ctors $nf)
                           "    NH_END(nh_ask(vm, " $nf ", NH_H_" (g:role $role) ", nh_a_));\n"))))
            (truth (let* ((($role $args) (decons-atom $rest)))
                     (g:cat ("    NH_BEGIN;\n" (g:args-array $args $ctors $nf)
                             "    NH_END(nh_truth_ask(vm, " $nf ", NH_H_" (g:role $role) ", nh_a_));\n"))))
            (exception (let* ((($role $r2) (decons-atom $rest)) (($p $args) (decons-atom $r2)))
                         (g:cat ("    RcRegion nh_rg_ = rc_region_begin();\n" (g:args-array $args $ctors $nf)
                                 "    Atom *nh_x_ = nh_exception_ask(vm, NH_H_" (g:role $role) ", nh_a_, " $p ");\n"
                                 "    (void)rc_region_end(&nh_rg_, NULL);\n    return nh_x_;\n"))))
            (do (let* ((($role $args) (decons-atom $rest)))
                  (g:cat ("    RcRegion nh_rg_ = rc_region_begin();\n" (g:args-array $args $ctors $nf)
                          "    (void)nh_call(nh_host[NH_H_" (g:role $role) "], nh_a_);\n"
                          "    (void)rc_region_end(&nh_rg_, NULL);\n"))))
            (enter (let* ((($role $r2) (decons-atom $rest)) (($p $args) (decons-atom $r2)))
                     (g:cat ("    NH_BEGIN;\n" (g:args-array $args $ctors $nf)
                             "    NH_END(nh_enter_ask(vm, " $nf ", NH_H_" (g:role $role) ", nh_a_, " $p "));\n"))))
            (leave (let* ((($role $r2) (decons-atom $rest)) (($p $r3) (decons-atom $r2)) (($e $args) (decons-atom $r3)))
                     (g:cat ("    NH_BEGIN;\n" (g:args-array $args $ctors $nf)
                             "    NH_END(nh_leave_ask(vm, " $nf ", NH_H_" (g:role $role) ", nh_a_, " $e ", " $p "));\n"))))
            ($unknown "#error an operation's realization this generator has no reading of\n"))))))))
(= (g:eval-body $helper $form $locals $ctors $nf)
   (g:cat ("    NH_BEGIN;\n    T *nh_o_ = " (g:term $form $ctors $nf) ";\n"
           "    NH_END(" $helper "(vm, " $nf ", nh_o_, " $locals "));\n")))
(= (g:store-body $form $v $locals $result $ctors $nf)
   (if (== $result "void")
       (g:cat ("    NH_BEGIN;\n    T *nh_o_ = " (g:term $form $ctors $nf) ";\n"
               "    (void)nh_store_in(vm, " $nf ", nh_o_, " (g:term $v $ctors $nf) ", " $locals ");\n"
               "    (void)rc_region_end(&nh_rg_, NULL);\n"))
       (g:cat ("    NH_BEGIN;\n    T *nh_o_ = " (g:term $form $ctors $nf) ";\n"
               "    NH_END(nh_store_in(vm, " $nf ", nh_o_, " (g:term $v $ctors $nf) ", " $locals "));\n"))))

; each operation the lane does not realize itself, as its declaration says
(= (g:realized $ops $ctors)
   (if (== (size-atom $ops) 0) ""
       (let* ((($o $rest) (decons-atom $ops)) ((abi:operation $name $result $params $how) $o)
              ($more (g:realized $rest $ctors)))
         (if (== $how (lane)) $more
             (g:cat ("static " $result (g:star $result) "nh_" $name "(NativeVM *vm" (g:comma-params $params) ") {\n"
                     "    " (g:voids $params) "\n"
                     (g:body $how $params $result $ctors (if (g:has-param $params nf) "nf" "NULL"))
                     "}\n"
                     $more))))))

(= (g:prototypes $ops)
   (if (== (size-atom $ops) 0) ""
       (let* ((($o $rest) (decons-atom $ops)) ((abi:operation $name $result $params $how) $o))
         (g:cat ("static " $result (g:star $result) "nh_" $name "(NativeVM *vm" (g:comma-params $params) ");\n"
                 (g:prototypes $rest))))))
(= (g:table-entries $ops)
   (if (== (size-atom $ops) 0) ""
       (let* ((($o $rest) (decons-atom $ops)) ((abi:operation $name $result $params $how) $o))
         (g:cat ("    ." $name " = nh_" $name ",\n" (g:table-entries $rest))))))

(= (g:runtime $space $header $source)
   (let* (($ops (g:operations $space)) ($ctors (g:rev (g:all-ctors $ops ()) ())))
     (g:cat ("/* Generated by tools/native_abi_v1.metta from " $source "; do not edit.\n"
             " * The runtime of the native interface: the machine host's functions and terms the native\n"
             " * lane asks and reads, the heap's representations and references, the singletons'\n"
             " * forms, the constructors the operations' forms name; the native lane\n"
             " * (native/rule_components/rc_native_lane.h); each operation as the declaration\n"
             " * realizes it, and their table.  Included by the compiled host's instance. */\n\n"
             "#include \"" $header "\"\n\n"
             (g:operator-names $space (g:operator-kinds $space)) "\n"
             (g:hosts $space) "\n"
             (g:terms $space) "\n"
             (g:representations (g:declared $space abi:representation))
             (g:reference-lists (g:declared $space abi:references)) "\n"
             (g:lane-settings $space $header)
             "/* the singletons' forms: the singleton's code, the form, its name, whether it is the one written */\n"
             (g:singleton-forms-macro $space) "\n"
             "/* the host's constructors the operations' forms name */\n"
             "#define NH_CTORS " (size-atom $ctors) "\n"
             "#define NH_CTOR_DECLS \\\n" (g:ctor-macro $ctors) "\n"
             (g:prototypes $ops) "\n"
             "#include \"native/rule_components/rc_native_lane.h\"\n\n"
             (g:realized $ops $ctors) "\n"
             "static const NativeRuntime nh_rt = {\n    .abi_version = NATIVE_ABI_VERSION,\n"
             (g:table-entries $ops)
             "};\n"))))
; the runtime's fault, the lowering, the cache, the environment's settings
(= (g:lane-settings $space $header)
   (let* (((abi:fault $type $fatal) (car-atom (collapse (match $space (abi:fault $t $f) (abi:fault $t $f)))))
          ($lower (car-atom (collapse (match $space (abi:lowering $l) $l))))
          ($cache (car-atom (collapse (match $space (abi:cache $c) $c))))
          ($build-cache (car-atom (collapse (match $space (abi:build-cache $bc) $bc))))
          ($image-root (car-atom (collapse (match $space (abi:image-root $ir) $ir))))
          ($env (car-atom (collapse (match $space (abi:environment $e) $e))))
          ($heap (car-atom (collapse (match $space (abi:heap-state $hs) $hs)))))
     (g:cat ("/* the runtime's fault: its exception type, and the words a fatal one is reported with */\n"
             "#define NH_FAULT_TYPE \"" $type "\"\n#define NH_FATAL \"" $fatal "\"\n"
             "/* the interface's header, as lowered code includes it from the tree */\n"
             "#define NH_ABI_HEADER \"" $header "\"\n"
             "/* the lowering of a module's code to C, the cache of the compiled modules, the settings */\n"
             "#include \"native/rule_components/rc_lowered_module.h\"\n"
             "bool " $lower "(Atom *core_code, RcLoweredModule *out);\n"
             "#define NH_LOWER " $lower "\n"
             "#define NH_CACHE \"" $cache "\"\n"
             "#define NH_BUILD_CACHE \"" $build-cache "\"\n"
             "#define NH_IMAGE_ROOT \"" $image-root "\"\n"
             "#define NH_ENV_CACHE_DIR \"" $env "_CACHE_DIR\"\n"
             "#define NH_ENV_KEEP_C \"" $env "_KEEP_C\"\n"
             "#define NH_ENV_CC \"" $env "_CC\"\n"
             "#define NH_ENV_MODE \"" $env "_MODE\"\n"
             "/* the host's state that holds its heap */\n#define NH_HEAP_STATE \"" $heap "\"\n\n"))))
(= (g:singleton-forms-macro $space)
   (let* (((abi:word $w $a $i $sg) (car-atom (collapse (match $space (abi:word $w1 $a1 $i1 $s1) (abi:word $w1 $a1 $i1 $s1)))))
          ($t (g:singleton-forms-table $w (g:singletons $space))))
     (g:cat ("#define NH_SINGLETON_WORD(code) " $w "_pack((code), NW_TAG_SINGLETON)\n"
             "#define NH_SINGLETON_FORMS \\\n" (g:macro-lines (str:split "\n" $t))))))
(= (g:ctor-macro $cs) (g:macro-lines (str:split "\n" (g:ctor-decls $cs))))
; lines continued as one macro's body
(= (g:macro-lines $ls)
   (if (== (size-atom $ls) 0) ""
       (let* ((($l $rest) (decons-atom $ls)))
         (if (== $l "") (g:macro-lines $rest)
             (g:cat ($l (if (g:any-text $rest) " \\\n" "\n") (g:macro-lines $rest)))))))
(= (g:any-text $ls)
   (if (== (size-atom $ls) 0) false
       (let* ((($l $rest) (decons-atom $ls))) (if (== $l "") (g:any-text $rest) true))))

; HEADER without a ".new" ending the build writes it under
(= (g:tree-path $p) (if (str:ends-with $p ".new") (g:drop-new $p) $p))
(= (g:drop-new $p) (str:join "." (g:but-last (str:split "." $p))))
(= (g:but-last $xs) (let ($x $rest) (decons-atom $xs) (if (== (size-atom $rest) 0) () (cons-atom $x (g:but-last $rest)))))

; the header as lowered code and the runtime include it: its path in the tree
!(let* (($args (g:strings (system:args)))
        (($header $rest) (decons-atom $args))
        (($runtime $rest2) (decons-atom $rest))
        ($source (car-atom $rest2))
        ($space (g:read $source))
        ($h (fs:write $header (g:header $space (g:tree-path $header) $source))))
   (fs:write $runtime (g:runtime $space (g:tree-path $header) $source)))
