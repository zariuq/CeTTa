/* tcalc_x86_core.S: Idiomatic, complete, zero-flat x86-64 engine for the Transform Calculus.
 *
 * Operates directly on the real Transform Calculus store (hash-consed DAG terms with
 * APP, CODE, NAME, VAR, LOCAL, FRESH, STRING, BVAR, LAM; frame bindings and WAM locals;
 * undo trail; pair-memo table; dif/2 variable-watched disequations; head-indexed
 * space-located occurrence buckets; and explicit fuel accounting).
 *
 * System V AMD64 ABI:
 *   Args:    %rdi, %rsi, %rdx, %rcx, %r8, %r9
 *   Return:  %rax
 *   Callee:  %rbx, %rbp, %r12, %r13, %r14, %r15 (preserved)
 *   Scratch: %rax, %rcx, %rdx, %rsi, %rdi, %r8, %r9, %r10, %r11
 *
 * Every offset below is statically checked against C structs in x86/tcalc_x86_abi.h.
 */

        .text

/* ---- Return codes (tcalc_x86_abi.h) ------------------------------------ */
.equ TC_FALSE,        0
.equ TC_TRUE,         1
.equ TC_TRUE_REWATCH, 2
.equ TC_UNDETERMINED, -1
.equ TC_BUDGET,       -2
.equ TC_NEED_WORK,    -3
.equ TC_NEED_TRAIL,   -4
.equ TC_NEED_PAIRS,   -5
.equ TC_NEED_SEENGEN,    -6
.equ TC_NEEDS_HOST,      -7
.equ TC_STEP_GUARD_FAIL, -8

.equ HEAD_DYNAMIC,       2

/* ---- Term kinds & flags (tcalc_solver.h / tcalc_solver_internal.h) ----------- */
.equ KIND_APP,    0
.equ KIND_CODE,   1
.equ KIND_NAME,   2
.equ KIND_VAR,    3
.equ KIND_LOCAL,  4
.equ KIND_FRESH,  5
.equ KIND_STRING, 6
.equ KIND_BVAR,   7
.equ KIND_LAM,    8

.equ FLAG_HAS_VAR,   1
.equ FLAG_HAS_LOCAL, 2
.equ FLAG_OPEN,      3     /* HAS_VAR | HAS_LOCAL */
.equ FLAG_HAS_FRESH, 4
.equ FLAG_HAS_APPLY, 16    /* triggers host Miller higher-order pattern unification */

.equ TR_NIL,       0xffffffff
.equ TR_LOCAL_BIT, 0x80000000
.equ TR_SPACE_ANY, 0xffffffff

/* ---- Guard kinds (tcalc_solver.h) ----------------------------------------- */
.equ G_EQUAL,     0
.equ G_NONE,      1
.equ G_COUNT,     2
.equ G_ANY,       5
.equ G_DIFFERENT, 6
.equ G_LESS,      7
.equ G_LE,        8

/* ---- Struct offsets (all verified by _Static_assert in tcalc_x86_abi.h) - */
.equ VM_NODES,      0
.equ VM_ARGV,       8
.equ VM_BIND,       16
.equ VM_ENV,        24
.equ VM_TRAIL,      32
.equ VM_SEEN,       40
.equ VM_WORK,       48
.equ VM_TOLD,       56
.equ VM_DS,         64
.equ VM_WS,         72
.equ VM_WATCHED,    80
.equ VM_SL,         88
.equ VM_BK,         96
.equ VM_PAIRS,      104
.equ VM_NTRAIL,     112
.equ VM_CAPTRAIL,   120
.equ VM_WORK_CAP,   128
.equ VM_NTOLD,      136
.equ VM_FUEL,       144
.equ VM_PAIRS_MASK, 152
.equ VM_CAPBIND,    160
.equ VM_CAPENV,     164
.equ VM_SEENGEN,    168
.equ VM_PAIRGEN,    172
.equ VM_HAS_FUEL,   176
.equ VM_PLUS_SYM,   180
.equ VM_FIRST_OCC,  184
.equ VM_APPLY_SYM,  188
.equ VM_HEADS_KEY,  192
.equ VM_HEADS_VAL,  200
.equ VM_HEADS_CAP,  208
.equ VM_NNODES,     216
.equ VM_SEP_MARK,   220
.equ VM_WATCHED_ENV, 224

.equ STEP_PAT,      0
.equ STEP_LAB,      8
.equ STEP_TELLS,    16
.equ STEP_GUARDS,   24
.equ STEP_NUSE,     32
.equ STEP_NTELLS,   40
.equ STEP_NGUARDS,  48
.equ STEP_ASK_CUT,  56

.equ NODE_KIND,     0
.equ NODE_FLAGS,    1
.equ NODE_NARGS,    4
.equ NODE_ARGS,     8
.equ NODE_MAXVAR,   12
.equ NODE_MAXNAME,  16
.equ NODE_MAXLOCAL, 20
.equ NODE_VAL,      24

.equ PAIR_KEY,   0
.equ PAIR_GEN,   8

.equ SLOT_LABEL,  8
.equ SLOT_SCHEMA, 12
.equ SLOT_SPACE,  16
.equ SLOT_NEXT,   24
.equ SLOT_HNEXT,  32
.equ SLOT_BUCKET, 36

.equ BK_FIRST,    0

.equ DISEQ_LEFT,  0
.equ DISEQ_RIGHT, 4
.equ DISEQ_LIVE,  8

.equ WATCH_DISEQ, 0
.equ WATCH_NEXT,  4

.equ EQ_LEFT,     0
.equ EQ_RIGHT,    4

.equ GRD_KIND,       0
.equ GRD_SPACE,      4
.equ GRD_A,          8
.equ GRD_B,          12
.equ GRD_NUMBER,     16
.equ GRD_BUCKET_IDX, 24
.equ GRD_HEAD_OPEN,  28
.equ GRD_SIZE,       32

/* ========================================================================= *
 * 1. tcalc_x86_deref(const tr_x86_vm *vm [%rdi], uint32_t term [%esi])      *
 *    Follows frame bind[] and WAM local env[] chains to the representative. *
 *    Returns dereferenced tr_term in %eax.                                  *
 * ========================================================================= */
        .globl  tcalc_x86_deref
        .type   tcalc_x86_deref, @function
tcalc_x86_deref:
.Lfn_deref:
        movl    %esi, %eax                  /* t = term */
        movq    VM_NODES(%rdi), %r8         /* r8 = nodes */
.Lderef_loop:
        movl    %eax, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx                    /* rdx = t * 40 */
        addq    %r8, %rdx                   /* rdx = &nodes[t] */
        movzbl  NODE_KIND(%rdx), %ecx
        cmpl    $KIND_VAR, %ecx
        je      .Lderef_var
        cmpl    $KIND_LOCAL, %ecx
        je      .Lderef_local
        ret
.Lderef_var:
        movq    NODE_VAL(%rdx), %rcx        /* var index */
        movl    VM_CAPBIND(%rdi), %r9d
        cmpq    %r9, %rcx
        jae     .Lderef_done
        movq    VM_BIND(%rdi), %r9
        movl    (%r9, %rcx, 4), %ecx        /* b = bind[idx] */
        testl   %ecx, %ecx
        jz      .Lderef_done                /* TR_NONE == 0 */
        movl    %ecx, %eax
        jmp     .Lderef_loop
.Lderef_local:
        movq    NODE_VAL(%rdx), %rcx        /* local index */
        movl    VM_CAPENV(%rdi), %r9d
        cmpq    %r9, %rcx
        jae     .Lderef_done
        movq    VM_ENV(%rdi), %r9
        movl    (%r9, %rcx, 4), %ecx        /* b = env[idx] */
        testl   %ecx, %ecx
        jz      .Lderef_done
        movl    %ecx, %eax
        jmp     .Lderef_loop
.Lderef_done:
        ret
        .size   tcalc_x86_deref, .-tcalc_x86_deref

/* ========================================================================= *
 * 2. tcalc_x86_undo(tr_x86_vm *vm [%rdi], uint64_t mark [%rsi])             *
 *    Rolls back 8-byte value-trail entries trail[mark .. ntrail), restoring *
 *    previous bind[]/env[] values (0 for fresh binds, old link for path     *
 *    compression) and clamping vm->sep_mark <= mark.                        *
 * ========================================================================= */
        .globl  tcalc_x86_undo
        .type   tcalc_x86_undo, @function
tcalc_x86_undo:
.Lfn_undo:
        movq    VM_NTRAIL(%rdi), %rax       /* n = vm->ntrail */
        movq    VM_TRAIL(%rdi), %rdx
        movq    VM_BIND(%rdi), %r8
        movq    VM_ENV(%rdi), %r9
.Lundo_loop:
        cmpq    %rsi, %rax
        jbe     .Lundo_done
        decq    %rax
        movl    (%rdx, %rax, 8), %ecx       /* slot = trail[--n].slot */
        movl    4(%rdx, %rax, 8), %r10d     /* old  = trail[n].old_val */
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Lundo_local
        movl    %r10d, (%r8, %rcx, 4)       /* bind[slot] = old */
        jmp     .Lundo_loop
.Lundo_local:
        andl    $~TR_LOCAL_BIT, %ecx
        movl    %r10d, (%r9, %rcx, 4)       /* env[idx] = old */
        jmp     .Lundo_loop
.Lundo_done:
        movq    %rax, VM_NTRAIL(%rdi)
        movl    VM_SEP_MARK(%rdi), %ecx
        cmpq    %rcx, %rax
        jae     .Lundo_ret
        movl    %eax, VM_SEP_MARK(%rdi)
.Lundo_ret:
        ret
        .size   tcalc_x86_undo, .-tcalc_x86_undo

/* ========================================================================= *
 * Internal helper: pair_add(vm [%rdi], x [%esi], y [%edx])                  *
 * Inserts unordered pair (min(x,y), max(x,y)) into vm->pairs[].             *
 * Returns: 1 = newly added, 0 = already visited, TC_NEED_PAIRS = grow/wrap. *
 * ========================================================================= */
        .type   .Lpairs_add, @function
.Lpairs_add:
        movq    VM_PAIRS_MASK(%rdi), %r8
        testq   %r8, %r8
        jz      .Lpa_need
        /* Canonicalize (x, y) so x <= y */
        cmpl    %edx, %esi
        jbe     .Lpa_ordered
        xchgl   %esi, %edx
.Lpa_ordered:
        movl    %esi, %eax
        shlq    $32, %rax
        movl    %edx, %edx
        orq     %rdx, %rax                  /* r10 = key = ((u64)x << 32) | y */
        movq    %rax, %r10
        /* Mix hash: ((key ^ (key >> 30)) * 0xbf58476d1ce4e5b9) & mask */
        movq    %rax, %rcx
        shrq    $30, %rcx
        xorq    %rcx, %rax
        movabsq $0xbf58476d1ce4e5b9, %rcx
        imulq   %rcx, %rax
        andq    %r8, %rax                   /* slot index i */
        movq    VM_PAIRS(%rdi), %r9
        movl    VM_PAIRGEN(%rdi), %r11d
        xorl    %ecx, %ecx                  /* probe count (cap at 32 -> grow) */
.Lpa_probe:
        cmpl    $32, %ecx
        jae     .Lpa_need
        movq    %rax, %rdx
        shlq    $4, %rdx                    /* &pairs[i] */
        addq    %r9, %rdx
        cmpl    PAIR_GEN(%rdx), %r11d
        jne     .Lpa_insert
        cmpq    PAIR_KEY(%rdx), %r10
        je      .Lpa_dup
        incq    %rax
        andq    %r8, %rax
        incl    %ecx
        jmp     .Lpa_probe
.Lpa_insert:
        movq    %r10, PAIR_KEY(%rdx)
        movl    %r11d, PAIR_GEN(%rdx)
        movl    $TC_TRUE, %eax
        ret
.Lpa_dup:
        xorl    %eax, %eax
        ret
.Lpa_need:
        movq    $TC_NEED_PAIRS, %rax
        ret

/* ========================================================================= *
 * Internal helper: .Lderef_compress(vm [%rdi], term [%esi]) -> int64_t      *
 * Follows bind[]/env[] to root; if chain length >= 2, compresses every link *
 * along the path to root while recording (slot, old_val) on the value trail.*
 * Returns zero-extended root (>= 0), or TC_NEED_TRAIL (-4) if trail full.   *
 * ========================================================================= */
        .type   .Lderef_compress, @function
.Lderef_compress:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx                  /* rbx = vm */
        movl    %esi, %r12d                 /* r12d = orig term */
        call    .Lfn_deref                  /* eax = root */
        movl    %eax, %r13d                 /* r13d = root */
        cmpl    %r12d, %r13d
        je      .Ldc_ok                     /* length 0 fast path */

        /* Walk cur = r12d -> ... -> r13d, compressing every link with nxt != root */
        movq    VM_NODES(%rbx), %r8
        movl    %r12d, %esi                 /* esi = cur */
.Ldc_loop:
        cmpl    %r13d, %esi
        je      .Ldc_ok
        movl    %esi, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx
        addq    %r8, %rdx
        movzbl  NODE_KIND(%rdx), %ecx
        cmpl    $KIND_VAR, %ecx
        je      .Ldc_step_var
        cmpl    $KIND_LOCAL, %ecx
        jne     .Ldc_ok
        movq    NODE_VAL(%rdx), %rcx        /* local index */
        movq    VM_ENV(%rbx), %r9
        movl    (%r9, %rcx, 4), %r10d       /* nxt */
        testl   %r10d, %r10d
        jz      .Ldc_ok
        cmpl    %r13d, %r10d
        je      .Ldc_ok
        movq    VM_NTRAIL(%rbx), %rax
        cmpq    VM_CAPTRAIL(%rbx), %rax
        jae     .Ldc_need_trail
        movq    VM_TRAIL(%rbx), %r11
        movl    %ecx, %edx
        orl     $TR_LOCAL_BIT, %edx
        movl    %edx, (%r11, %rax, 8)       /* trail[n].slot = idx | LOCAL_BIT */
        movl    %r10d, 4(%r11, %rax, 8)     /* trail[n].old_val = nxt */
        incq    %rax
        movq    %rax, VM_NTRAIL(%rbx)
        movl    %r13d, (%r9, %rcx, 4)       /* env[idx] = root */
        movl    %r10d, %esi
        jmp     .Ldc_loop
.Ldc_step_var:
        movq    NODE_VAL(%rdx), %rcx        /* frame var index */
        movq    VM_BIND(%rbx), %r9
        movl    (%r9, %rcx, 4), %r10d       /* nxt */
        testl   %r10d, %r10d
        jz      .Ldc_ok
        cmpl    %r13d, %r10d
        je      .Ldc_ok
        movq    VM_NTRAIL(%rbx), %rax
        cmpq    VM_CAPTRAIL(%rbx), %rax
        jae     .Ldc_need_trail
        movq    VM_TRAIL(%rbx), %r11
        movl    %ecx, (%r11, %rax, 8)       /* trail[n].slot = idx */
        movl    %r10d, 4(%r11, %rax, 8)     /* trail[n].old_val = nxt */
        incq    %rax
        movq    %rax, VM_NTRAIL(%rbx)
        movl    %r13d, (%r9, %rcx, 4)       /* bind[idx] = root */
        movl    %r10d, %esi
        jmp     .Ldc_loop
.Ldc_need_trail:
        movq    $TC_NEED_TRAIL, %rax
        jmp     .Ldc_ret
.Ldc_ok:
        movl    %r13d, %eax                 /* zero-extended root >= 0 */
.Ldc_ret:
        popq    %r13
        popq    %r12
        popq    %rbx
        ret

/* ========================================================================= *
 * 3. tcalc_x86_acyclic(vm [%rdi], entry_mark [%rsi]) -> int64_t             *
 *    Huet (1976) single end-of-unification 3-color DFS acyclicity check     *
 *    over freshly bound variables trail[entry_mark .. ntrail).              *
 *    Uses seen[] with gray = seengen+1, black = seengen+2, and work[] with  *
 *    TR_LOCAL_BIT as the post-order EXIT marker.                            *
 *    Returns: 1 (acyclic), 0 (cycle detected), or <0 (budget/grow).         *
 * ========================================================================= */
        .globl  tcalc_x86_acyclic
        .type   tcalc_x86_acyclic, @function
tcalc_x86_acyclic:
.Lfn_acyclic:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp                    /* 16-byte stack alignment */

        movq    %rdi, %rbx                  /* rbx = vm */
        movq    %rsi, %r12                  /* r12 = trail index i = entry_mark */
        movq    VM_NTRAIL(%rbx), %r13       /* r13 = ntrail */
        cmpq    %r13, %r12
        jae     .Lacy_ok

        /* Advance seengen by 2: gray = seengen + 1, black = seengen + 2 */
        movl    VM_SEENGEN(%rbx), %eax
        cmpl    $0xfffffffd, %eax
        jae     .Lacy_need_gen
        leal    1(%rax), %ebp               /* ebp = gray */
        addl    $2, %eax                    /* eax = black */
        movl    %eax, VM_SEENGEN(%rbx)
        movq    VM_NODES(%rbx), %r15

.Lacy_trail_loop:
        cmpq    %r13, %r12
        jae     .Lacy_ok
        movq    VM_TRAIL(%rbx), %rax
        cmpl    $0, 4(%rax, %r12, 8)        /* skip path-compression entries */
        jne     .Lacy_next_trail
        movl    (%rax, %r12, 8), %ecx       /* slot */
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Lacy_load_loc
        movq    VM_BIND(%rbx), %rax
        movl    (%rax, %rcx, 4), %esi
        jmp     .Lacy_have_target
.Lacy_load_loc:
        andl    $~TR_LOCAL_BIT, %ecx
        movq    VM_ENV(%rbx), %rax
        movl    (%rax, %rcx, 4), %esi
.Lacy_have_target:
        testl   %esi, %esi
        jz      .Lacy_next_trail
        movq    %rbx, %rdi
        call    .Lfn_deref                  /* eax = root */
        movl    %eax, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        testb   $FLAG_OPEN, NODE_FLAGS(%rdx)
        jz      .Lacy_next_trail
        movl    VM_SEENGEN(%rbx), %r8d      /* r8d = black */
        movq    VM_SEEN(%rbx), %r9
        cmpl    %r8d, (%r9, %rcx, 4)
        je      .Lacy_next_trail
        movzbl  NODE_KIND(%rdx), %r8d
        cmpl    $KIND_APP, %r8d
        je      .Lacy_start_dfs
        cmpl    $KIND_LAM, %r8d
        jne     .Lacy_next_trail

.Lacy_start_dfs:
        cmpq    $1, VM_WORK_CAP(%rbx)
        jb      .Lacy_need_work
        movq    VM_WORK(%rbx), %rax
        movl    %ecx, 0(%rax)
        movq    $1, %r14                    /* r14 = sp */

.Lacy_dfs_loop:
        testq   %r14, %r14
        jz      .Lacy_next_trail
        cmpl    $0, VM_HAS_FUEL(%rbx)
        je      .Lacy_no_fuel
        movq    VM_FUEL(%rbx), %rax
        testq   %rax, %rax
        jz      .Lacy_budget
        decq    %rax
        movq    %rax, VM_FUEL(%rbx)
.Lacy_no_fuel:
        decq    %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %esi       /* raw = work[--sp] */
        testl   $TR_LOCAL_BIT, %esi
        jz      .Lacy_enter
        /* Post-order EXIT marker: seen[raw & ~TR_LOCAL_BIT] = black */
        andl    $~TR_LOCAL_BIT, %esi
        movl    VM_SEENGEN(%rbx), %eax      /* black */
        movq    VM_SEEN(%rbx), %r8
        movl    %eax, (%r8, %rsi, 4)
        jmp     .Lacy_dfs_loop

.Lacy_enter:
        movq    %rbx, %rdi
        call    .Lfn_deref                  /* eax = u */
        movl    %eax, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        testb   $FLAG_OPEN, NODE_FLAGS(%rdx)
        jz      .Lacy_dfs_loop
        movq    VM_SEEN(%rbx), %r8
        movl    (%r8, %rcx, 4), %r9d        /* color = seen[u] */
        cmpl    VM_SEENGEN(%rbx), %r9d      /* == black? */
        je      .Lacy_dfs_loop
        cmpl    %ebp, %r9d                  /* == gray? */
        je      .Lacy_cycle
        movzbl  NODE_KIND(%rdx), %r9d
        cmpl    $KIND_APP, %r9d
        je      .Lacy_expand
        cmpl    $KIND_LAM, %r9d
        je      .Lacy_expand
        /* Unbound leaf variable/local: mark black and continue */
        movl    VM_SEENGEN(%rbx), %eax
        movl    %eax, (%r8, %rcx, 4)
        jmp     .Lacy_dfs_loop

.Lacy_expand:
        movl    NODE_NARGS(%rdx), %r9d
        leaq    1(%r14, %r9), %rax          /* need sp + 1 + nargs */
        cmpq    VM_WORK_CAP(%rbx), %rax
        ja      .Lacy_need_work
        movl    %ebp, (%r8, %rcx, 4)        /* seen[u] = gray */
        movq    VM_WORK(%rbx), %r11
        orl     $TR_LOCAL_BIT, %ecx         /* push EXIT marker u | TR_LOCAL_BIT */
        movl    %ecx, (%r11, %r14, 4)
        incq    %r14
        testl   %r9d, %r9d
        jz      .Lacy_dfs_loop
        movl    %r9d, %r8d
        movl    NODE_ARGS(%rdx), %r9d
        movq    VM_ARGV(%rbx), %r10
        xorl    %ecx, %ecx
.Lacy_push_args:
        leal    (%r9, %rcx), %eax
        movl    (%r10, %rax, 4), %eax
        movl    %eax, (%r11, %r14, 4)
        incq    %r14
        incl    %ecx
        cmpl    %r8d, %ecx
        jb      .Lacy_push_args
        jmp     .Lacy_dfs_loop

.Lacy_next_trail:
        incq    %r12
        jmp     .Lacy_trail_loop

.Lacy_ok:
        movl    $TC_TRUE, %eax
        jmp     .Lacy_ret
.Lacy_cycle:
        xorl    %eax, %eax
        jmp     .Lacy_ret
.Lacy_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lacy_ret
.Lacy_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lacy_ret
.Lacy_need_gen:
        movq    $TC_NEED_SEENGEN, %rax
.Lacy_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_acyclic, .-tcalc_x86_acyclic

/* ========================================================================= *
 * 4. tcalc_x86_same(vm [%rdi], a [%esi], b [%edx])                          *
 *    Universal equality (Frames.Entails for a = b at every solution):       *
 *    checks whether a and b are structurally identical under the current    *
 *    MGU bindings across full DAGs (APP, LAM, CODE, STRING, NAME, BVAR,     *
 *    VAR, LOCAL, FRESH).                                                    *
 * ========================================================================= */
        .globl  tcalc_x86_same
        .type   tcalc_x86_same, @function
tcalc_x86_same:
.Lfn_same:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp                    /* 16-byte ABI stack alignment */
        movq    %rdi, %rbx                  /* rbx = vm */
        movq    VM_NODES(%rbx), %r15        /* r15 = nodes */

        /* Advance pairgen (wrap -> TC_NEED_PAIRS) */
        movl    VM_PAIRGEN(%rbx), %eax
        incl    %eax
        jz      .Lsame_need_pairs
        movl    %eax, VM_PAIRGEN(%rbx)

        /* Push initial pair (a, b) */
        cmpq    $2, VM_WORK_CAP(%rbx)
        jb      .Lsame_need_work
        movq    VM_WORK(%rbx), %rax
        movl    %esi, 0(%rax)
        movl    %edx, 4(%rax)
        movq    $2, %r14                    /* r14 = sp */

.Lsame_loop:
        testq   %r14, %r14
        jz      .Lsame_true
        /* Fuel check */
        cmpl    $0, VM_HAS_FUEL(%rbx)
        je      .Lsame_no_fuel
        movq    VM_FUEL(%rbx), %rax
        testq   %rax, %rax
        jz      .Lsame_budget
        decq    %rax
        movq    %rax, VM_FUEL(%rbx)
.Lsame_no_fuel:
        subq    $2, %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %r12d      /* x */
        movl    4(%rax, %r14, 4), %r13d     /* y */

        movq    %rbx, %rdi
        movl    %r12d, %esi
        call    .Lfn_deref
        movl    %eax, %r12d

        movq    %rbx, %rdi
        movl    %r13d, %esi
        call    .Lfn_deref
        movl    %eax, %r13d

        cmpl    %r13d, %r12d
        je      .Lsame_loop                 /* O(1) hash-consed identity */

        /* &nodes[x] -> rbp, &nodes[y] -> rdx */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rbp
        shlq    $3, %rbp
        addq    %r15, %rbp

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx

        /* Must have OPEN flag on at least one side (distinct closed terms differ) */
        movzbl  NODE_FLAGS(%rbp), %eax
        orb     NODE_FLAGS(%rdx), %al
        testb   $FLAG_OPEN, %al
        jz      .Lsame_false

        /* Both must be compound (APP or LAM) of same kind, val, nargs */
        movzbl  NODE_KIND(%rbp), %eax
        movzbl  NODE_KIND(%rdx), %ecx
        cmpl    %ecx, %eax
        jne     .Lsame_false
        cmpl    $KIND_APP, %eax
        je      .Lsame_compound
        cmpl    $KIND_LAM, %eax
        jne     .Lsame_false
.Lsame_compound:
        movq    NODE_VAL(%rbp), %rax
        cmpq    NODE_VAL(%rdx), %rax
        jne     .Lsame_false
        movl    NODE_NARGS(%rbp), %eax
        cmpl    NODE_NARGS(%rdx), %eax
        jne     .Lsame_false

        /* Pair memo avoids exponential blowup on shared DAGs */
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Lpairs_add
        testq   %rax, %rax
        js      .Lsame_ret                  /* TC_NEED_PAIRS */
        jz      .Lsame_loop                 /* already compared */

        /* Reload &nodes[y] in rdx */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx

        movl    NODE_NARGS(%rbp), %r8d
        testl   %r8d, %r8d
        jz      .Lsame_loop
        leaq    (%r14, %r8, 2), %rax
        cmpq    VM_WORK_CAP(%rbx), %rax
        ja      .Lsame_need_work

        movl    NODE_ARGS(%rbp), %r9d
        movl    NODE_ARGS(%rdx), %r10d
        movq    VM_ARGV(%rbx), %rcx
        movq    VM_WORK(%rbx), %r11
        xorl    %esi, %esi
.Lsame_push:
        leal    (%r9, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, (%r11, %r14, 4)
        leal    (%r10, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, 4(%r11, %r14, 4)
        addq    $2, %r14
        incl    %esi
        cmpl    %r8d, %esi
        jb      .Lsame_push
        jmp     .Lsame_loop

.Lsame_true:
        movl    $TC_TRUE, %eax
        jmp     .Lsame_ret
.Lsame_false:
        xorl    %eax, %eax
        jmp     .Lsame_ret
.Lsame_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lsame_ret
.Lsame_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lsame_ret
.Lsame_need_pairs:
        movq    $TC_NEED_PAIRS, %rax
.Lsame_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_same, .-tcalc_x86_same

/* ========================================================================= *
 * 5. tcalc_x86_unify(vm [%rdi], a [%esi], b [%edx])                         *
 *    Full DAG first-order & alpha-canonical binder MGU unification with     *
 *    occurs check, pair-memo, trail recording, and fuel accounting.         *
 *    Rolls back vm->ntrail on any TC_NEED_* / TC_BUDGET / TC_NEEDS_HOST.    *
 * ========================================================================= */
        .globl  tcalc_x86_unify
        .type   tcalc_x86_unify, @function
tcalc_x86_unify:
.Lfn_unify:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0] = entry_mark, [rsp+8] = nx, [rsp+16] = ny */

        movq    %rdi, %rbx                  /* rbx = vm */
        movq    VM_NTRAIL(%rbx), %rax
        movq    %rax, 0(%rsp)               /* save entry_mark for clean retry rollback */
        movq    VM_NODES(%rbx), %r15

        /* Advance pairgen */
        movl    VM_PAIRGEN(%rbx), %eax
        incl    %eax
        jz      .Lu_need_pairs
        movl    %eax, VM_PAIRGEN(%rbx)

        /* Push (a, b) */
        cmpq    $2, VM_WORK_CAP(%rbx)
        jb      .Lu_need_work
        movq    VM_WORK(%rbx), %rax
        movl    %esi, 0(%rax)
        movl    %edx, 4(%rax)
        movq    $2, %r14

.Lu_loop:
        testq   %r14, %r14
        jz      .Lu_solved
        /* Fuel check */
        cmpl    $0, VM_HAS_FUEL(%rbx)
        je      .Lu_no_fuel
        movq    VM_FUEL(%rbx), %rax
        testq   %rax, %rax
        jz      .Lu_budget
        decq    %rax
        movq    %rax, VM_FUEL(%rbx)
.Lu_no_fuel:
        subq    $2, %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %r12d      /* x */
        movl    4(%rax, %r14, 4), %r13d     /* y */

        movq    %rbx, %rdi
        movl    %r12d, %esi
        call    .Lderef_compress
        testq   %rax, %rax
        js      .Lu_rollback_err            /* TC_NEED_TRAIL */
        movl    %eax, %r12d

        movq    %rbx, %rdi
        movl    %r13d, %esi
        call    .Lderef_compress
        testq   %rax, %rax
        js      .Lu_rollback_err            /* TC_NEED_TRAIL */
        movl    %eax, %r13d

        cmpl    %r13d, %r12d
        je      .Lu_loop

        /* &nodes[x] -> rbp, &nodes[y] -> rdx */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rbp
        shlq    $3, %rbp
        addq    %r15, %rbp
        movq    %rbp, 8(%rsp)

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        movq    %rdx, 16(%rsp)

        /* If either side involves @apply under a binder, hand off to Miller solver */
        movzbl  NODE_FLAGS(%rbp), %eax
        orb     NODE_FLAGS(%rdx), %al
        testb   $FLAG_HAS_APPLY, %al
        jnz     .Lu_needs_host

        /* Distinct closed terms never unify */
        testb   $FLAG_OPEN, %al
        jz      .Lu_refuted

        /* Check is_var(x) and is_var(y) */
        movzbl  NODE_KIND(%rbp), %eax       /* kx */
        movzbl  NODE_KIND(%rdx), %ecx       /* ky */
        xorl    %r8d, %r8d
        cmpl    $KIND_VAR, %eax
        je      .Lu_x_is_var
        cmpl    $KIND_LOCAL, %eax
        jne     .Lu_check_y_var
.Lu_x_is_var:
        movl    $1, %r8d
.Lu_check_y_var:
        xorl    %r9d, %r9d
        cmpl    $KIND_VAR, %ecx
        je      .Lu_y_is_var
        cmpl    $KIND_LOCAL, %ecx
        jne     .Lu_var_dispatch
.Lu_y_is_var:
        movl    $1, %r9d

.Lu_var_dispatch:
        testl   %r8d, %r8d
        jz      .Lu_only_y_or_struct
        testl   %r9d, %r9d
        jz      .Lu_bind_x_to_y

        /* Both x and y are unbound vars/locals: bind_first(nx, ny) */
        cmpl    %ecx, %eax
        jne     .Lu_bf_diff_kind
        movq    NODE_VAL(%rbp), %r10
        cmpq    NODE_VAL(%rdx), %r10
        ja      .Lu_do_bind_xy
        jmp     .Lu_do_bind_yx
.Lu_bf_diff_kind:
        cmpl    $KIND_LOCAL, %eax
        je      .Lu_do_bind_xy
        jmp     .Lu_do_bind_yx

.Lu_bind_x_to_y:
.Lu_do_bind_xy:
        movq    8(%rsp), %rbp               /* nx */
        movl    %r13d, %edx                 /* target = y */
        jmp     .Lu_record_bind

.Lu_only_y_or_struct:
        testl   %r9d, %r9d
        jz      .Lu_struct
.Lu_do_bind_yx:
        movq    16(%rsp), %rbp              /* ny */
        movl    %r12d, %edx                 /* target = x */

/* Bind variable node %rbp to term %edx and push 8-byte {slot, 0} onto value trail */
.Lu_record_bind:
        movq    VM_NTRAIL(%rbx), %rax
        cmpq    VM_CAPTRAIL(%rbx), %rax
        jae     .Lu_need_trail
        movq    VM_TRAIL(%rbx), %r8
        movq    NODE_VAL(%rbp), %rcx        /* var/local index */
        movzbl  NODE_KIND(%rbp), %esi
        cmpl    $KIND_VAR, %esi
        je      .Lu_bind_frame_var
        /* TR_LOCAL -> env[rcx] = edx; trail[ntrail++] = {ecx | LOCAL_BIT, 0} */
        movq    VM_ENV(%rbx), %r9
        movl    %edx, (%r9, %rcx, 4)
        orl     $TR_LOCAL_BIT, %ecx
        movl    %ecx, (%r8, %rax, 8)
        movl    $0, 4(%r8, %rax, 8)
        incq    %rax
        movq    %rax, VM_NTRAIL(%rbx)
        jmp     .Lu_loop
.Lu_bind_frame_var:
        movq    VM_BIND(%rbx), %r9
        movl    %edx, (%r9, %rcx, 4)
        movl    %ecx, (%r8, %rax, 8)
        movl    $0, 4(%r8, %rax, 8)
        incq    %rax
        movq    %rax, VM_NTRAIL(%rbx)
        jmp     .Lu_loop

.Lu_struct:
        /* Both non-var: compound APP or LAM with equal kind, val, nargs */
        movq    8(%rsp), %rbp
        movq    16(%rsp), %rdx
        movzbl  NODE_KIND(%rbp), %eax
        movzbl  NODE_KIND(%rdx), %ecx
        cmpl    %ecx, %eax
        jne     .Lu_refuted
        cmpl    $KIND_APP, %eax
        je      .Lu_struct_ok
        cmpl    $KIND_LAM, %eax
        jne     .Lu_refuted
.Lu_struct_ok:
        movq    NODE_VAL(%rbp), %rax
        cmpq    NODE_VAL(%rdx), %rax
        jne     .Lu_refuted
        movl    NODE_NARGS(%rbp), %eax
        cmpl    NODE_NARGS(%rdx), %eax
        jne     .Lu_refuted

        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Lpairs_add
        testq   %rax, %rax
        js      .Lu_rollback_err
        jz      .Lu_loop

        movq    8(%rsp), %rbp
        movq    16(%rsp), %rdx
        movl    NODE_NARGS(%rbp), %r8d
        testl   %r8d, %r8d
        jz      .Lu_loop
        leaq    (%r14, %r8, 2), %rax
        cmpq    VM_WORK_CAP(%rbx), %rax
        ja      .Lu_need_work

        movl    NODE_ARGS(%rbp), %r9d
        movl    NODE_ARGS(%rdx), %r10d
        movq    VM_ARGV(%rbx), %rcx
        movq    VM_WORK(%rbx), %r11
        xorl    %esi, %esi
.Lu_push:
        leal    (%r9, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, (%r11, %r14, 4)
        leal    (%r10, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, 4(%r11, %r14, 4)
        addq    $2, %r14
        incl    %esi
        cmpl    %r8d, %esi
        jb      .Lu_push
        jmp     .Lu_loop

.Lu_solved:
        /* Huet single end-of-unification 3-color DFS acyclicity check */
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi               /* entry_mark */
        call    .Lfn_acyclic
        cmpq    $TC_TRUE, %rax
        je      .Lu_done
        jmp     .Lu_rollback_err            /* cycle (0) or budget/grow (<0): transactional rollback! */
.Lu_refuted:
        xorl    %eax, %eax
        jmp     .Lu_rollback_err            /* never leave partial/cyclic bindings on failure */
.Lu_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lu_rollback_err
.Lu_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lu_rollback_err
.Lu_need_trail:
        movq    $TC_NEED_TRAIL, %rax
        jmp     .Lu_rollback_err
.Lu_need_pairs:
        movq    $TC_NEED_PAIRS, %rax
        jmp     .Lu_rollback_err
.Lu_needs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lu_rollback_err:
        movq    %rax, %r12                  /* preserve error code */
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi               /* entry_mark */
        call    .Lfn_undo
        movq    %r12, %rax
.Lu_done:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_unify, .-tcalc_x86_unify

/* ========================================================================= *
 * 6. tcalc_x86_separated(vm [%rdi])                                         *
 *    Incremental trail-mark Disequality.Separates: walks ONLY               *
 *    trail[vm->sep_mark .. vm->ntrail) over both frame watched[] and        *
 *    local watched_env[].                                                   *
 *    Returns:                                                               *
 *      TC_FALSE (0)        => live watched disequation violated             *
 *      TC_TRUE (1)         => consistent, 0 woken watches (sep_mark=ntrail) *
 *      TC_TRUE_REWATCH (2) => consistent, >=1 woken watch (caller rewatches)*
 *      < 0                 => budget/grow error from tcalc_x86_same         *
 * ========================================================================= */
        .globl  tcalc_x86_separated
        .type   tcalc_x86_separated, @function
tcalc_x86_separated:
.Lfn_separated:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp                    /* 16-byte ABI stack alignment */
        movq    %rdi, %rbx                  /* rbx = vm */
        movl    VM_SEP_MARK(%rbx), %r12d    /* r12 = sep_mark (zero-extended) */
        movq    VM_NTRAIL(%rbx), %r13       /* r13 = ntrail */
        xorl    %r15d, %r15d                /* r15d = woke_any (0 or 1) */

.Lsep_trail_loop:
        cmpq    %r13, %r12
        jae     .Lsep_ok
        movq    VM_TRAIL(%rbx), %rax
        cmpl    $0, 4(%rax, %r12, 8)        /* skip path-compression entries (old_val != 0) */
        jne     .Lsep_next_trail
        movl    (%rax, %r12, 8), %ecx       /* slot = trail[r12].slot */
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Lsep_local_watch
        movq    VM_WATCHED(%rbx), %rax
        movl    (%rax, %rcx, 4), %r14d      /* w = watched[var] */
        jmp     .Lsep_watch_loop
.Lsep_local_watch:
        andl    $~TR_LOCAL_BIT, %ecx
        movq    VM_WATCHED_ENV(%rbx), %rax
        movl    (%rax, %rcx, 4), %r14d      /* w = watched_env[loc] */
.Lsep_watch_loop:
        cmpl    $TR_NIL, %r14d
        je      .Lsep_next_trail
        movq    VM_WS(%rbx), %rax
        movl    WATCH_DISEQ(%rax, %r14, 8), %ecx
        movl    WATCH_NEXT(%rax, %r14, 8), %r14d
        movq    VM_DS(%rbx), %rdx
        shlq    $4, %rcx
        addq    %rdx, %rcx                  /* &ds[diseq] */
        cmpl    $0, DISEQ_LIVE(%rcx)
        je      .Lsep_watch_loop
        movl    DISEQ_LEFT(%rcx), %r10d     /* r10d = orig left */
        movl    DISEQ_RIGHT(%rcx), %r11d    /* r11d = orig right */
        /* Fast path when fuel disabled: distinct closed derefs are permanently separated */
        cmpl    $0, VM_HAS_FUEL(%rbx)
        jne     .Lsep_call_same
        movq    %rbx, %rdi
        movl    %r10d, %esi
        call    .Lfn_deref                  /* eax = dl (preserves r10, r11) */
        movl    %eax, %ebp                  /* ebp = dl */
        movq    %rbx, %rdi
        movl    %r11d, %esi
        call    .Lfn_deref                  /* eax = dr (preserves r10, r11, rbp) */
        cmpl    %eax, %ebp
        je      .Lsep_fail                  /* dl == dr => violated! */
        movq    VM_NODES(%rbx), %r8
        leaq    (%rbp, %rbp, 4), %r9
        shlq    $3, %r9
        movzbl  NODE_FLAGS(%r8, %r9), %ecx
        movl    %eax, %edx
        leaq    (%rdx, %rdx, 4), %r9
        shlq    $3, %r9
        orb     NODE_FLAGS(%r8, %r9), %cl
        testb   $FLAG_OPEN, %cl
        jz      .Lsep_watch_loop            /* both closed & distinct: permanently satisfied! */
.Lsep_call_same:
        movq    %rbx, %rdi
        movl    %r10d, %esi
        movl    %r11d, %edx
        call    .Lfn_same
        testq   %rax, %rax
        js      .Lsep_ret
        jnz     .Lsep_fail
        movl    $1, %r15d                   /* open diseq woke & survived => needs rewatch */
        jmp     .Lsep_watch_loop
.Lsep_next_trail:
        incq    %r12
        jmp     .Lsep_trail_loop

.Lsep_ok:
        testl   %r15d, %r15d
        jnz     .Lsep_rewatch
        movl    %r13d, VM_SEP_MARK(%rbx)    /* 0 woken watches => advance sep_mark */
        movl    $TC_TRUE, %eax
        jmp     .Lsep_ret
.Lsep_rewatch:
        movl    $TC_TRUE_REWATCH, %eax
        jmp     .Lsep_ret
.Lsep_fail:
        xorl    %eax, %eax
.Lsep_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_separated, .-tcalc_x86_separated

/* ========================================================================= *
 * 7. tcalc_x86_possible(vm [%rdi], a [%esi], b [%edx])                      *
 *    Speculatively checks Solvable(I_f ++ [a = b]) separating all           *
 *    disequations, then unconditionally rolls back trail to mark.           *
 *    Normalizes TC_TRUE_REWATCH (2) -> TC_TRUE (1) since undo immediately   *
 *    discards the speculative bindings.                                     *
 * ========================================================================= */
        .globl  tcalc_x86_possible
        .type   tcalc_x86_possible, @function
tcalc_x86_possible:
.Lfn_possible:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        movq    VM_NTRAIL(%rbx), %r12       /* save mark */

        call    .Lfn_unify
        testq   %rax, %rax
        jle     .Lpos_undo                  /* 0 (refuted) or <0 (budget/grow/host) */

        movq    %rbx, %rdi
        call    .Lfn_separated
        testq   %rax, %rax
        jle     .Lpos_undo
        movl    $TC_TRUE, %eax              /* normalize 1 or 2 -> 1 */
.Lpos_undo:
        movq    %rax, %r13                  /* save result */
        movq    %rbx, %rdi
        movq    %r12, %rsi
        call    .Lfn_undo
        movq    %r13, %rax
        popq    %r13
        popq    %r12
        popq    %rbx
        ret
        .size   tcalc_x86_possible, .-tcalc_x86_possible

/* ========================================================================= *
 * 8. tcalc_x86_eval_arith(vm [%rdi], term [%esi], int64_t *out [%rdx])      *
 *    Evaluates an exact integer operand: TR_CODE, or rule-level (+ A B)     *
 *    where A and B dereference to TR_CODE (never nested sums).              *
 *    Returns 1 on exact integer, 0 otherwise.                               *
 * ========================================================================= */
        .globl  tcalc_x86_eval_arith
        .type   tcalc_x86_eval_arith, @function
tcalc_x86_eval_arith:
.Lfn_eval_arith:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        movq    %rdx, %r12                  /* out_val ptr */

        /* Check raw term for rule-level (+ A B) BEFORE deref (only rule-written sums) */
        movq    VM_NODES(%rbx), %r8
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r8, %rcx
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Lar_atom
        cmpl    $2, NODE_NARGS(%rcx)
        jne     .Lar_atom
        movl    VM_PLUS_SYM(%rbx), %eax
        cmpl    $TR_NIL, %eax
        je      .Lar_atom
        cmpq    NODE_VAL(%rcx), %rax
        jne     .Lar_atom

        /* Rule-written (+ A B): evaluate A and B as integer atoms */
        movl    NODE_ARGS(%rcx), %r9d
        movq    VM_ARGV(%rbx), %r10
        movl    (%r10, %r9, 4), %esi        /* A */
        movl    4(%r10, %r9, 4), %r13d      /* B */

        movq    %rbx, %rdi
        call    .Lfn_deref
        movq    VM_NODES(%rbx), %r8
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r8, %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lar_fail
        movq    NODE_VAL(%rcx), %r9         /* val(A) */
        pushq   %r9                         /* save val(A), keep stack aligned? */
        subq    $8, %rsp                    /* 16-byte stack align before call */

        movq    %rbx, %rdi
        movl    %r13d, %esi
        call    .Lfn_deref
        addq    $8, %rsp
        popq    %r9
        movq    VM_NODES(%rbx), %r8
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r8, %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lar_fail
        addq    NODE_VAL(%rcx), %r9
        jo      .Lar_ovf
        movq    %r9, (%r12)
        jmp     .Lar_ok

.Lar_atom:
        movq    %rbx, %rdi
        call    .Lfn_deref
        movq    VM_NODES(%rbx), %r8
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r8, %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lar_fail
        movq    NODE_VAL(%rcx), %rax
        movq    %rax, (%r12)
.Lar_ok:
        movl    $TC_TRUE, %eax
        jmp     .Lar_ret

.Lar_fail:
        xorl    %eax, %eax
        jmp     .Lar_ret

.Lar_ovf:
        xorl    %eax, %eax
        decq    %rax                        /* TC_UNDETERMINED (-1) */
.Lar_ret:
        popq    %r13
        popq    %r12
        popq    %rbx
        ret
        .size   tcalc_x86_eval_arith, .-tcalc_x86_eval_arith

/* ========================================================================= *
 * 9. tcalc_x86_guard_count(vm [%rdi], bucket_idx [%esi], head_open [%edx],  *
 *                          space [%ecx], pattern [%r8d], expected [%r9],    *
 *                          is_any [8(%rsp) -> stack arg 7])                 *
 *    Universal-over-all-solutions NONE (expected=0, is_any=0),              *
 *    COUNT (expected=n, is_any=0), and ANY (is_any=1) over head-indexed     *
 *    and open occurrence buckets in named space `space`.                    *
 * ========================================================================= */
        .globl  tcalc_x86_guard_count
        .type   tcalc_x86_guard_count, @function
tcalc_x86_guard_count:
.Lfn_guard_count:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        /* 6 pushes = 48 bytes; arg 7 (`is_any`) is at 56(%rsp) before sub */
        movl    56(%rsp), %eax
        subq    $40, %rsp
        /* Locals on stack:
           0(%rsp)  = head_open (u32)
           4(%rsp)  = space (u32)
           8(%rsp)  = pattern (u32)
           12(%rsp) = is_any (u32)
           16(%rsp) = expected (u64)
           24(%rsp) = definite_count (u64)
           32(%rsp) = phase (u32: 0=primary bucket, 1=open bucket 0) */
        movq    %rdi, %rbx                  /* rbx = vm */
        movl    %edx, 0(%rsp)
        movl    %ecx, 4(%rsp)
        movl    %r8d, 8(%rsp)
        movl    %eax, 12(%rsp)
        movq    %r9, 16(%rsp)
        movq    $0, 24(%rsp)
        movl    $0, 32(%rsp)

        /* Initialize cursor r12d */
        testl   %edx, %edx
        jnz     .Lgc_open_start
        /* Bucketed scan: start at bk[bucket_idx].first if bucket_idx != TR_NIL */
        cmpl    $TR_NIL, %esi
        je      .Lgc_switch_open
        movq    VM_BK(%rbx), %rax
        movl    %esi, %r13d                 /* remember primary bucket */
        shlq    $4, %rsi
        movl    BK_FIRST(%rax, %rsi), %r12d
        cmpl    $TR_NIL, %r12d
        jne     .Lgc_loop
        cmpl    $0, %r13d
        je      .Lgc_finish
.Lgc_switch_open:
        movl    $1, 32(%rsp)
        movq    VM_BK(%rbx), %rax
        movl    BK_FIRST(%rax), %r12d       /* bk[0].first */
        jmp     .Lgc_loop

.Lgc_open_start:
        movl    VM_FIRST_OCC(%rbx), %r12d

.Lgc_loop:
        cmpl    $TR_NIL, %r12d
        je      .Lgc_check_phase

        /* Fuel tick */
        cmpl    $0, VM_HAS_FUEL(%rbx)
        je      .Lgc_no_fuel
        movq    VM_FUEL(%rbx), %rax
        testq   %rax, %rax
        jz      .Lgc_budget
        decq    %rax
        movq    %rax, VM_FUEL(%rbx)
.Lgc_no_fuel:
        /* &sl[r12d] -> r14 */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_SL(%rbx), %r14

        /* Space filter */
        movl    4(%rsp), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lgc_space_ok
        cmpl    SLOT_SPACE(%r14), %ecx
        jne     .Lgc_advance
.Lgc_space_ok:
        /* Stored schema slot -> delegate to host schema opener */
        cmpl    $0, SLOT_SCHEMA(%r14)
        jne     .Lgc_needs_host

        movl    SLOT_LABEL(%r14), %r15d     /* slot label */
        movq    %rbx, %rdi
        movl    8(%rsp), %esi               /* pattern */
        movl    %r15d, %edx
        call    .Lfn_same
        testq   %rax, %rax
        js      .Lgc_ret                    /* propagate error/budget/grow */
        jnz     .Lgc_definite

        /* Not definite: for ANY we continue; for NONE/COUNT check possible() */
        cmpl    $0, 12(%rsp)
        jne     .Lgc_advance
        movq    %rbx, %rdi
        movl    8(%rsp), %esi
        movl    %r15d, %edx
        call    .Lfn_possible
        testq   %rax, %rax
        js      .Lgc_ret
        jnz     .Lgc_false                  /* POSSIBLE => fails at some solution! */
        jmp     .Lgc_advance

.Lgc_definite:
        cmpl    $0, 12(%rsp)
        jne     .Lgc_true                   /* ANY holds at every solution! */
        incq    24(%rsp)                    /* definite_count++ */

.Lgc_advance:
        /* Reload &sl[r12d] and step to next slot */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_SL(%rbx), %r14
        cmpl    $0, 0(%rsp)                 /* head_open? */
        jne     .Lgc_step_all
        movl    SLOT_HNEXT(%r14), %r12d
        jmp     .Lgc_loop
.Lgc_step_all:
        movl    SLOT_NEXT(%r14), %r12d
        jmp     .Lgc_loop

.Lgc_check_phase:
        /* If bucketed scan just finished primary bucket != 0, now scan open bucket 0 */
        cmpl    $0, 0(%rsp)
        jne     .Lgc_finish
        cmpl    $0, 32(%rsp)
        jne     .Lgc_finish
        cmpl    $0, %r13d
        je      .Lgc_finish
        movl    $1, 32(%rsp)
        movq    VM_BK(%rbx), %rax
        movl    BK_FIRST(%rax), %r12d
        jmp     .Lgc_loop

.Lgc_finish:
        cmpl    $0, 12(%rsp)
        jne     .Lgc_false                  /* ANY found no definite match */
        movq    24(%rsp), %rax
        cmpq    16(%rsp), %rax
        sete    %al
        movzbl  %al, %eax
        jmp     .Lgc_ret

.Lgc_true:
        movl    $TC_TRUE, %eax
        jmp     .Lgc_ret
.Lgc_false:
        xorl    %eax, %eax
        jmp     .Lgc_ret
.Lgc_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lgc_ret
.Lgc_needs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lgc_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_guard_count, .-tcalc_x86_guard_count

/* ========================================================================= *
 * 10. tcalc_x86_decide_guards(vm [%rdi], guards [%rsi], nguards [%rdx],     *
 *                             out_failed_idx [%rcx])                        *
 *     Evaluates EQUAL, NONE, COUNT, ANY, DIFFERENT, LESS, LE directly in    *
 *     x86-64; returns TC_NEEDS_HOST (with *out_failed_idx = i) if guard i   *
 *     is a rich callback/aggregate/schema guard for host dispatch.          *
 * ========================================================================= */
        .globl  tcalc_x86_decide_guards
        .type   tcalc_x86_decide_guards, @function
tcalc_x86_decide_guards:
.Lfn_decide_guards:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=va, [rsp+8]=vb */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %r12                  /* guards */
        movq    %rdx, %r13                  /* nguards */
        movq    %rcx, %r14                  /* out_failed_idx */
        xorq    %r15, %r15                  /* i = 0 */

.Ldg_loop:
        cmpq    %r13, %r15
        jae     .Ldg_all_ok

        movq    %r15, %rbp
        shlq    $5, %rbp                    /* i * 32 */
        addq    %r12, %rbp                  /* rbp = &guards[i] */
        movl    GRD_KIND(%rbp), %eax

        cmpl    $G_EQUAL, %eax
        je      .Ldg_equal
        cmpl    $G_NONE, %eax
        je      .Ldg_none
        cmpl    $G_COUNT, %eax
        je      .Ldg_count
        cmpl    $G_ANY, %eax
        je      .Ldg_any
        cmpl    $G_DIFFERENT, %eax
        je      .Ldg_diff
        cmpl    $G_LESS, %eax
        je      .Ldg_less
        cmpl    $G_LE, %eax
        je      .Ldg_le
        /* QUERY / HOST / COLLECT / AGGREGATE / BEST -> host dispatch */
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Ldg_fail_with_code

.Ldg_equal:
        movq    %rbx, %rdi
        movl    GRD_A(%rbp), %esi
        movl    GRD_B(%rbp), %edx
        call    .Lfn_same
        jmp     .Ldg_check_res

.Ldg_diff:
        movq    %rbx, %rdi
        movl    GRD_A(%rbp), %esi
        movl    GRD_B(%rbp), %edx
        call    .Lfn_possible
        testq   %rax, %rax
        js      .Ldg_fail_with_code
        xorq    $1, %rax                    /* different <=> !possible */
        jmp     .Ldg_check_res

.Ldg_none:
        xorl    %r9d, %r9d                  /* expected = 0 */
        xorl    %eax, %eax                  /* is_any = 0 */
        jmp     .Ldg_call_count
.Ldg_count:
        movq    GRD_NUMBER(%rbp), %r9
        xorl    %eax, %eax                  /* is_any = 0 */
        jmp     .Ldg_call_count
.Ldg_any:
        xorl    %r9d, %r9d
        movl    $1, %eax                    /* is_any = 1 */
.Ldg_call_count:
        cmpl    $HEAD_DYNAMIC, GRD_HEAD_OPEN(%rbp)
        je      .Ldg_dyn_bucket
        movl    GRD_BUCKET_IDX(%rbp), %esi
        movl    GRD_HEAD_OPEN(%rbp), %edx
        jmp     .Ldg_do_count
.Ldg_dyn_bucket:
        movl    %eax, 20(%rsp)              /* save is_any across helper call */
        movq    %rbx, %rdi
        movl    GRD_A(%rbp), %esi
        leaq    16(%rsp), %rdx              /* &head_open */
        call    .Lfn_head_bucket
        movl    %eax, %esi                  /* bucket_idx */
        movl    16(%rsp), %edx              /* head_open */
        movl    20(%rsp), %eax              /* restore is_any */
        xorl    %r9d, %r9d
        cmpl    $G_COUNT, GRD_KIND(%rbp)
        jne     .Ldg_do_count
        movq    GRD_NUMBER(%rbp), %r9
.Ldg_do_count:
        subq    $16, %rsp                   /* stack arg 7 + 16-byte align */
        movl    %eax, 0(%rsp)
        movq    %rbx, %rdi
        movl    GRD_SPACE(%rbp), %ecx
        movl    GRD_A(%rbp), %r8d
        call    .Lfn_guard_count
        addq    $16, %rsp
        jmp     .Ldg_check_res

.Ldg_less:
.Ldg_le:
        movq    %rbx, %rdi
        movl    GRD_A(%rbp), %esi
        leaq    0(%rsp), %rdx
        call    .Lfn_eval_arith
        testq   %rax, %rax
        jle     .Ldg_check_res
        movq    %rbx, %rdi
        movl    GRD_B(%rbp), %esi
        leaq    8(%rsp), %rdx
        call    .Lfn_eval_arith
        testq   %rax, %rax
        jle     .Ldg_check_res
        movq    0(%rsp), %rax
        movq    8(%rsp), %rcx
        cmpl    $G_LESS, GRD_KIND(%rbp)
        je      .Ldg_cmp_lt
        cmpq    %rcx, %rax
        setle   %al
        movzbl  %al, %eax
        jmp     .Ldg_check_res
.Ldg_cmp_lt:
        cmpq    %rcx, %rax
        setl    %al
        movzbl  %al, %eax
        jmp     .Ldg_check_res

.Ldg_check_res:
        testq   %rax, %rax
        jle     .Ldg_fail_with_code
        incq    %r15
        jmp     .Ldg_loop

.Ldg_all_ok:
        movl    $TC_TRUE, %eax
        jmp     .Ldg_ret

.Ldg_fail_with_code:
        testq   %r14, %r14
        jz      .Ldg_ret
        movq    %r15, (%r14)
.Ldg_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_decide_guards, .-tcalc_x86_decide_guards

/* ========================================================================= *
 * 11. tcalc_x86_u64map_find(keys [%rdi], vals [%rsi], cap [%rdx],           *
 *                           key [%rcx]) -> uint32_t                         *
 *     Exact open-addressed lookup matching C u64map_find (mix(1, key)).     *
 *     Returns vals[j] if present, or TR_NIL (UINT32_MAX) if absent.         *
 * ========================================================================= */
        .globl  tcalc_x86_u64map_find
        .type   tcalc_x86_u64map_find, @function
tcalc_x86_u64map_find:
.Lfn_u64map_find:
        testq   %rdx, %rdx
        jz      .Lmf_notfound
        movabsq $0x9e3779b97f4a7c55, %rax   /* 0x9e3779b97f4a7c15 + (1<<6) + (1>>2) */
        addq    %rcx, %rax
        xorq    $1, %rax
        movabsq $0xff51afd7ed558ccd, %r8
        imulq   %r8, %rax
        decq    %rdx                        /* mask = cap - 1 */
        andq    %rdx, %rax                  /* j = mix(1, key) & mask */
.Lmf_loop:
        movq    (%rdi,%rax,8), %r9
        cmpq    %rcx, %r9
        je      .Lmf_found
        testq   %r9, %r9
        jz      .Lmf_notfound
        incq    %rax
        andq    %rdx, %rax
        jmp     .Lmf_loop
.Lmf_found:
        movl    (%rsi,%rax,4), %eax
        ret
.Lmf_notfound:
        movl    $TR_NIL, %eax
        ret
        .size   tcalc_x86_u64map_find, .-tcalc_x86_u64map_find

/* ========================================================================= *
 * 12. tcalc_x86_open_check(vm [%rdi], term [%esi], max_vars [%edx],         *
 *                          max_names [%ecx], max_locals [%r8d],             *
 *                          max_fresh [%r9d]) -> int64_t                     *
 *     Fast O(1) term-opening header check on real 40-byte tr_node entries.  *
 *     Returns: 0 = invalid shape, 1 = valid & unchanged, 2 = needs FRESH.   *
 * ========================================================================= */
        .globl  tcalc_x86_open_check
        .type   tcalc_x86_open_check, @function
tcalc_x86_open_check:
.Lfn_open_check:
        testl   %esi, %esi
        jz      .Loc_bad
        cmpl    VM_NNODES(%rdi), %esi
        jae     .Loc_bad
        movl    %esi, %eax
        leaq    (%rax,%rax,4), %rax
        shlq    $3, %rax                    /* term * 40 */
        addq    VM_NODES(%rdi), %rax
        cmpl    %edx, NODE_MAXVAR(%rax)
        ja      .Loc_bad
        cmpl    %ecx, NODE_MAXNAME(%rax)
        ja      .Loc_bad
        cmpl    %r8d, NODE_MAXLOCAL(%rax)
        ja      .Loc_bad
        testb   $FLAG_HAS_FRESH, NODE_FLAGS(%rax)
        jz      .Loc_unchanged
        testl   %r9d, %r9d
        jz      .Loc_bad
        movl    $2, %eax
        ret
.Loc_unchanged:
        movl    $1, %eax
        ret
.Loc_bad:
        xorl    %eax, %eax
        ret
        .size   tcalc_x86_open_check, .-tcalc_x86_open_check

/* ========================================================================= *
 * 13. tcalc_x86_resolve_fast(vm [%rdi], root [%esi], resolve_env [%edx])    *
 *     Fast path for rebuild_term(RESOLVE) without touching stamp/memo.      *
 *     Returns resolved term id (>= 0), or -1 if DAG rebuild is required.    *
 * ========================================================================= */
        .globl  tcalc_x86_resolve_fast
        .type   tcalc_x86_resolve_fast, @function
tcalc_x86_resolve_fast:
.Lfn_resolve_fast:
        pushq   %rbx
        pushq   %rbp
        subq    $8, %rsp                    /* 16-byte stack align before call */

        movq    %rdi, %rbx                  /* vm */
        movl    %edx, %ebp                  /* resolve_env */
        /* mask = HAS_APPLY | (resolve_env ? OPEN : HAS_VAR) */
        movl    $(FLAG_HAS_APPLY | FLAG_HAS_VAR), %r8d
        testl   %ebp, %ebp
        jz      .Lrf_check_root
        movl    $(FLAG_HAS_APPLY | FLAG_OPEN), %r8d

.Lrf_check_root:
        movl    %esi, %eax
        leaq    (%rax,%rax,4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_FLAGS(%rcx), %r9d
        testl   %r8d, %r9d
        jz      .Lrf_ret_term               /* already closed & apply-free */

        movzbl  NODE_KIND(%rcx), %r9d
        testl   %ebp, %ebp
        jz      .Lrf_var_only

        /* resolve_env == 1: follow bind+env via tcalc_x86_deref if VAR or LOCAL */
        cmpl    $KIND_VAR, %r9d
        je      .Lrf_deref_both
        cmpl    $KIND_LOCAL, %r9d
        jne     .Lrf_slow
.Lrf_deref_both:
        movq    %rbx, %rdi
        /* %esi already holds root */
        call    .Lfn_deref
        movl    %eax, %esi
        movl    %eax, %edx
        leaq    (%rdx,%rdx,4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_FLAGS(%rcx), %r9d
        testl   $(FLAG_HAS_APPLY | FLAG_OPEN), %r9d
        jz      .Lrf_ret_term
        jmp     .Lrf_slow

.Lrf_var_only:
        /* resolve_env == 0: follow ONLY frame bind[] chain (never env[]) */
        cmpl    $KIND_VAR, %r9d
        jne     .Lrf_slow
        movq    VM_BIND(%rbx), %r10
        movl    VM_CAPBIND(%rbx), %r11d
.Lrf_vloop:
        movq    NODE_VAL(%rcx), %rax
        cmpq    %r11, %rax
        jae     .Lrf_vdone
        movl    (%r10,%rax,4), %edx
        testl   %edx, %edx
        jz      .Lrf_vdone
        movl    %edx, %esi
        movl    %edx, %eax
        leaq    (%rax,%rax,4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_VAR, NODE_KIND(%rcx)
        je      .Lrf_vloop
.Lrf_vdone:
        movzbl  NODE_FLAGS(%rcx), %r9d
        testl   $(FLAG_HAS_APPLY | FLAG_HAS_VAR), %r9d
        jnz     .Lrf_slow

.Lrf_ret_term:
        movl    %esi, %eax                  /* zero-extended tr_term */
        jmp     .Lrf_exit
.Lrf_slow:
        movq    $-1, %rax
.Lrf_exit:
        addq    $8, %rsp
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_resolve_fast, .-tcalc_x86_resolve_fast

/* ========================================================================= *
 * 14. tcalc_x86_head_bucket(vm [%rdi], term [%esi],                         *
 *                           out_head_open [%rdx]) -> uint32_t               *
 *     Computes head_key(deref(vm, term)) and looks up vm->heads_* bucket.   *
 *     Sets *out_head_open = 1 (and returns 0) if the head is open.          *
 * ========================================================================= */
        .globl  tcalc_x86_head_bucket
        .type   tcalc_x86_head_bucket, @function
tcalc_x86_head_bucket:
.Lfn_head_bucket:
        pushq   %rbx
        pushq   %rbp
        subq    $8, %rsp                    /* 16-byte stack align before call */

        movq    %rdi, %rbx
        movq    %rdx, %rbp
        call    .Lfn_deref             /* %eax = deref(vm, term) */
        movl    %eax, %edx
        leaq    (%rdx,%rdx,4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_KIND(%rcx), %edx
        movq    NODE_VAL(%rcx), %r8

        cmpl    $KIND_APP, %edx
        je      .Lhb_app
        cmpl    $KIND_CODE, %edx
        je      .Lhb_code
        cmpl    $KIND_NAME, %edx
        je      .Lhb_name
        cmpl    $KIND_STRING, %edx
        je      .Lhb_string
        cmpl    $KIND_BVAR, %edx
        je      .Lhb_bvar
        cmpl    $KIND_LAM, %edx
        je      .Lhb_lam

        /* VAR / LOCAL / FRESH -> open head */
        testq   %rbp, %rbp
        jz      .Lhb_open_ret
        movl    $1, (%rbp)
.Lhb_open_ret:
        xorl    %eax, %eax
        jmp     .Lhb_exit

.Lhb_app:
        movl    $11, %eax
        jmp     .Lhb_hash
.Lhb_code:
        movl    $13, %eax
        jmp     .Lhb_hash
.Lhb_name:
        movl    $17, %eax
        jmp     .Lhb_hash
.Lhb_string:
        movl    $19, %eax
        jmp     .Lhb_hash
.Lhb_bvar:
        movl    $23, %eax
        jmp     .Lhb_hash
.Lhb_lam:
        movl    $29, %eax
        xorl    %r8d, %r8d

.Lhb_hash:
        /* hk = mix(tag [%rax], val [%r8]) | 1 */
        movq    %rax, %r9
        shlq    $6, %r9
        movq    %rax, %r10
        shrq    $2, %r10
        addq    %r10, %r9
        movabsq $0x9e3779b97f4a7c15, %r10
        addq    %r10, %r9
        addq    %r8, %r9
        xorq    %r9, %rax
        movabsq $0xff51afd7ed558ccd, %r10
        imulq   %r10, %rax
        orq     $1, %rax                    /* key = hk */

        testq   %rbp, %rbp
        jz      .Lhb_lookup
        movl    $0, (%rbp)
.Lhb_lookup:
        movq    VM_HEADS_KEY(%rbx), %rdi
        movq    VM_HEADS_VAL(%rbx), %rsi
        movq    VM_HEADS_CAP(%rbx), %rdx
        movq    %rax, %rcx
        call    .Lfn_u64map_find
.Lhb_exit:
        addq    $8, %rsp
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_head_bucket, .-tcalc_x86_head_bucket

/* ========================================================================= *
 * 15. tcalc_x86_decide_step(vm [%rdi], step [%rsi],                         *
 *                           out_failed_guard [%rdx]) -> int64_t             *
 *     Executes the ENTIRE Phase-5 firing decision in ONE x86-64 call:       *
 *       takes/reads unification + tells + dif/2 separation + native guards  *
 *       under both AskAfterTells (0) and AskBeforeTells (1).                *
 *     Rolls back ntrail, fuel, and ntold cleanly on NEED_* / NEEDS_HOST so  *
 *     host buffer growth and Miller/callback fallback are 100% idempotent.  *
 * ========================================================================= */
        .globl  tcalc_x86_decide_step
        .type   tcalc_x86_decide_step, @function
tcalc_x86_decide_step:
.Lfn_decide_step:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp                   /* [rsp+0]=i, [rsp+8]=n, [rsp+16]=saved_rc */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* step */
        movq    %rdx, %r12                  /* out_failed_guard */
        movq    VM_NTRAIL(%rbx), %r13       /* entry_mark */
        movq    VM_FUEL(%rbx), %r14         /* entry_fuel */
        movq    VM_NTOLD(%rbx), %r15        /* entry_ntold */

        /* ---- Phase A: unify all nuse (pat[i], lab[i]) pairs ---- */
        movq    $0, 0(%rsp)
        movq    STEP_NUSE(%rbp), %rax
        movq    %rax, 8(%rsp)
.Lds_use_loop:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Lds_after_uses
        movq    STEP_PAT(%rbp), %rax
        movl    (%rax,%rcx,4), %esi
        movq    STEP_LAB(%rbp), %rax
        movl    (%rax,%rcx,4), %edx
        movq    %rbx, %rdi
        call    .Lfn_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_rc
        incq    0(%rsp)
        jmp     .Lds_use_loop

.Lds_after_uses:
        cmpl    $0, STEP_ASK_CUT(%rbp)
        jne     .Lds_before_tells

        /* ---- Phase B1: AskAfterTells (tells -> separated -> guards) ---- */
        movq    $0, 0(%rsp)
        movq    STEP_NTELLS(%rbp), %rax
        movq    %rax, 8(%rsp)
.Lds_after_tells_loop:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Lds_after_sep
        movq    STEP_TELLS(%rbp), %rax
        movl    (%rax,%rcx,8), %esi         /* tells[2*i] */
        movl    4(%rax,%rcx,8), %edx        /* tells[2*i + 1] */
        movq    %rbx, %rdi
        call    .Lfn_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_rc
        incq    0(%rsp)
        jmp     .Lds_after_tells_loop

.Lds_after_sep:
        movq    %rbx, %rdi
        call    .Lfn_separated
        testq   %rax, %rax
        jle     .Lds_check_rc
        movq    STEP_NGUARDS(%rbp), %rdx
        testq   %rdx, %rdx
        jz      .Lds_admitted
        cmpq    $TC_TRUE, %rax
        jne     .Lds_needs_host             /* woken diseq needs host residual rewatch before guards */
        movq    %rbx, %rdi
        movq    STEP_GUARDS(%rbp), %rsi
        movq    %r12, %rcx
        call    .Lfn_decide_guards
        cmpq    $TC_TRUE, %rax
        je      .Lds_admitted
        testq   %rax, %rax
        jz      .Lds_guard_fail
        cmpq    $TC_BUDGET, %rax
        je      .Lds_budget
        jmp     .Lds_rollback_retry

        /* ---- Phase B2: AskBeforeTells (sep0 -> guards -> tells -> sep) ---- */
.Lds_before_tells:
        movq    $0, VM_NTOLD(%rbx)
        movq    %rbx, %rdi
        call    .Lfn_separated
        testq   %rax, %rax
        jle     .Lds_check_rc
        cmpq    $TC_TRUE, %rax
        jne     .Lds_needs_host             /* woken diseq needs host residual rewatch before guards/tells */

        movq    STEP_NGUARDS(%rbp), %rdx
        testq   %rdx, %rdx
        jz      .Lds_before_tells_run
        movq    %rbx, %rdi
        movq    STEP_GUARDS(%rbp), %rsi
        movq    %r12, %rcx
        call    .Lfn_decide_guards
        cmpq    $TC_TRUE, %rax
        je      .Lds_before_tells_run
        testq   %rax, %rax
        jz      .Lds_guard_fail
        cmpq    $TC_BUDGET, %rax
        je      .Lds_budget
        jmp     .Lds_rollback_retry

.Lds_before_tells_run:
        movq    %r15, VM_NTOLD(%rbx)        /* restore apart for tell phase */
        movq    $0, 0(%rsp)
        movq    STEP_NTELLS(%rbp), %rax
        movq    %rax, 8(%rsp)
.Lds_bt_tells_loop:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Lds_bt_sep
        movq    STEP_TELLS(%rbp), %rax
        movl    (%rax,%rcx,8), %esi
        movl    4(%rax,%rcx,8), %edx
        movq    %rbx, %rdi
        call    .Lfn_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_rc
        incq    0(%rsp)
        jmp     .Lds_bt_tells_loop

.Lds_bt_sep:
        movq    %rbx, %rdi
        call    .Lfn_separated
        testq   %rax, %rax
        jg      .Lds_admitted

.Lds_check_rc:
        testq   %rax, %rax
        jz      .Lds_unsolvable
        cmpq    $TC_BUDGET, %rax
        je      .Lds_budget
        jmp     .Lds_rollback_retry

.Lds_needs_host:
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lds_rollback_retry

.Lds_admitted:
        movq    %r15, VM_NTOLD(%rbx)
        movl    $TC_TRUE, %eax
        jmp     .Lds_ret

.Lds_unsolvable:
        movq    %r15, VM_NTOLD(%rbx)
        xorl    %eax, %eax
        jmp     .Lds_ret

.Lds_guard_fail:
        movq    %r15, VM_NTOLD(%rbx)
        movq    $TC_STEP_GUARD_FAIL, %rax
        jmp     .Lds_ret

.Lds_budget:
        movq    %r15, VM_NTOLD(%rbx)
        movq    $TC_BUDGET, %rax
        jmp     .Lds_ret

.Lds_rollback_retry:
        movq    %rax, 16(%rsp)
        movq    %r15, VM_NTOLD(%rbx)
        movq    %r14, VM_FUEL(%rbx)
        movq    %rbx, %rdi
        movq    %r13, %rsi
        call    .Lfn_undo
        movq    16(%rsp), %rax

.Lds_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_decide_step, .-tcalc_x86_decide_step

        .section .note.GNU-stack,"",@progbits
