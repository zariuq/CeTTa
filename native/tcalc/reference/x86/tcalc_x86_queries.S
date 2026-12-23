/* tcalc_x86_queries.S: zero-relocation companion verified x86-64 module for
 * declarative pure region queries, aggregates, and live maximality (M3).
 *
 * Implements System V AMD64 entry points matching x86/tcalc_x86_queries_abi.h:
 *   - tcalc_x86_query_eval
 *   - tcalc_x86_agg_eval
 *   - tcalc_x86_best_eval
 *   - tcalc_x86_decide_query_guard
 *
 * Architectural invariants:
 *   - 0 ELF relocations, 0 .data/.bss, 0 indirect call (0xff /2) instructions.
 *   - Dispatches into frozen core or HO helpers solely through the 3-byte
 *     .Lq_trampoline (push %r11; ret) at text offset 0.
 *   - Exact signed 64-bit arithmetic overflow detection (jo) declines with
 *     TC_UNDETERMINED (-1) without wraparound.
 */

        .text
        .align 16

/* Return status codes (matching tcalc_solver_internal.h & tcalc_x86_queries_abi.h) */
.equ TC_FALSE,         0
.equ TC_TRUE,          1
.equ TC_UNDETERMINED, -1
.equ TC_BUDGET,       -2
.equ TC_NEEDS_HOST,   -7
.equ TC_NEED_QBUF,   -17

/* Classify codes */
.equ CLS_IMPOSSIBLE,   0
.equ CLS_DEFINITE,     1
.equ CLS_POSSIBLE,     2
.equ CLS_UNDETERMINED, 3

/* Constants */
.equ TR_NIL,        0xffffffff
.equ TR_SPACE_ANY,  0xffffffff
.equ KIND_APP,      0
.equ KIND_LAM,      8

/* Guard & aggregate kinds */
.equ G_QUERY,       3
.equ G_AGGREGATE,   10
.equ G_BEST,        11

.equ AGG_SIZE,      0
.equ AGG_SUM,       1
.equ AGG_MIN,       2
.equ AGG_MAX,       3
.equ AGG_BAG,       4

/* tr_x86_vm offsets */
.equ VM_NODES,      0
.equ VM_ARGV,       8
.equ VM_SL,         88
.equ VM_FUEL,       144
.equ VM_HAS_FUEL,   176
.equ VM_FIRST_OCC,  184

/* tr_node offsets (40 bytes) */
.equ NODE_KIND,     0
.equ NODE_NARGS,    4
.equ NODE_ARGS,     8
.equ NODE_VAL,      24

/* tr_slot offsets (40 bytes) */
.equ SLOT_ID,       0
.equ SLOT_LABEL,    8
.equ SLOT_SCHEMA,   12
.equ SLOT_SPACE,    16
.equ SLOT_NEXT,     24

/* tr_x86_query_vm offsets (96 bytes) */
.equ QVM_FN_DEREF,      0
.equ QVM_FN_SAME,       8
.equ QVM_FN_POSSIBLE,   16
.equ QVM_FN_EVAL_ARITH, 24
.equ QVM_CB_CTX,        32
.equ QVM_SLOT_OPENED,   40
.equ QVM_NSL,           48
.equ QVM_BAG_USED,      56
.equ QVM_CAP_BAG_USED,  64

/* tr_x86_query_guard offsets (96 bytes) */
.equ QG_KIND,           0
.equ QG_SPACE,          4
.equ QG_PATTERN,        8
.equ QG_AGG_KIND,       12
.equ QG_AGG_EXPECTED,   16
.equ QG_SEEN,           24
.equ QG_NSEEN,          32
.equ QG_AGG_BAG,        40
.equ QG_AGG_NBAG,       48
.equ QG_CAND_OCC,       56
.equ QG_SCORE_ARG,      64
.equ QG_STRICT_UNIQUE,  68
.equ QG_PATTERN_WILD,   72
.equ QG_WILD_SYM,       76

/* ========================================================================= *
 * Slice 0: .Lq_trampoline (3 bytes: push %r11; ret)                         *
 * ========================================================================= */
.Lq_trampoline:
        pushq   %r11
        ret

/* ========================================================================= *
 * Internal helper: .Lq_fuel_tick(vm [%rdi]) -> %eax (1=ok, 0=exhausted)     *
 * ========================================================================= */
.Lq_fuel_tick:
        cmpl    $0, VM_HAS_FUEL(%rdi)
        je      .Lq_ft_ok
        movq    VM_FUEL(%rdi), %rax
        testq   %rax, %rax
        jz      .Lq_ft_out
        decq    %rax
        movq    %rax, VM_FUEL(%rdi)
.Lq_ft_ok:
        movl    $1, %eax
        ret
.Lq_ft_out:
        xorl    %eax, %eax
        ret

/* ========================================================================= *
 * Internal helper: .Lq_pat_match(vm [%rdi], qvm [%rsi], pat [%edx],         *
 *                                lbl [%ecx], wild_sym [%r8d], depth [%r9d]) *
 *   Universal one-way existential pattern match (only wild_sym is wildcard).*
 *   Returns: 1=DEFINITE match, 0=not definite, <0=error/budget/grow.        *
 * ========================================================================= */
.Lq_pat_match:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=wild_sym [rsp+4]=depth [rsp+8]=args_p [rsp+12]=args_l [rsp+16]=nargs */
        testl   %r9d, %r9d
        jz      .Lq_pm_host
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movl    %edx, %r12d                 /* pat */
        movl    %ecx, %r13d                 /* lbl */
        movl    %r8d, 0(%rsp)               /* wild_sym */
        movl    %r9d, 4(%rsp)               /* depth */

        /* dp = fn_deref(cb_ctx, pat) */
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r12d, %esi
        movq    QVM_FN_DEREF(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lq_pm_ret
        movl    %eax, %r12d                 /* dp */

        /* Check wildcard: KIND_APP && nargs == 0 && (uint32_t)val == wild_sym */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14        /* &nodes[dp] */
        cmpb    $KIND_APP, NODE_KIND(%r14)
        jne     .Lq_pm_deref_l
        cmpl    $0, NODE_NARGS(%r14)
        jne     .Lq_pm_deref_l
        movl    0(%rsp), %ecx
        cmpl    NODE_VAL(%r14), %ecx
        je      .Lq_pm_true

.Lq_pm_deref_l:
        /* dl = fn_deref(cb_ctx, lbl) */
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r13d, %esi
        movq    QVM_FN_DEREF(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lq_pm_ret
        movl    %eax, %r13d                 /* dl */
        cmpl    %r12d, %r13d
        je      .Lq_pm_true

        /* Recompute node pointers (fn_deref may have left nodes unchanged) */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14        /* &nodes[dp] */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_NODES(%rbx), %r15        /* &nodes[dl] */

        movzbl  NODE_KIND(%r14), %eax
        cmpb    NODE_KIND(%r15), %al
        jne     .Lq_pm_same
        cmpb    $KIND_LAM, %al
        je      .Lq_pm_lam
        cmpb    $KIND_APP, %al
        jne     .Lq_pm_same

        /* Both KIND_APP: check val and nargs */
        movq    NODE_VAL(%r14), %rcx
        cmpq    NODE_VAL(%r15), %rcx
        jne     .Lq_pm_same
        movl    NODE_NARGS(%r14), %ecx
        cmpl    NODE_NARGS(%r15), %ecx
        jne     .Lq_pm_same
        testl   %ecx, %ecx
        jz      .Lq_pm_true

        movl    NODE_ARGS(%r14), %eax
        movl    %eax, 8(%rsp)               /* args_p */
        movl    NODE_ARGS(%r15), %eax
        movl    %eax, 12(%rsp)              /* args_l */
        movl    %ecx, 16(%rsp)              /* nargs */
        xorl    %r14d, %r14d                /* i = 0 */
.Lq_pm_loop:
        cmpl    16(%rsp), %r14d
        jae     .Lq_pm_true
        movq    VM_ARGV(%rbx), %rax
        movl    8(%rsp), %edx
        addl    %r14d, %edx
        movl    (%rax, %rdx, 4), %edx       /* arg_p[i] */
        movl    12(%rsp), %ecx
        addl    %r14d, %ecx
        movl    (%rax, %rcx, 4), %ecx       /* arg_l[i] */
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    0(%rsp), %r8d
        movl    4(%rsp), %r9d
        decl    %r9d
        call    .Lq_pat_match
        cmpq    $1, %rax
        jne     .Lq_pm_ret
        incl    %r14d
        jmp     .Lq_pm_loop

.Lq_pm_lam:
        movq    VM_ARGV(%rbx), %rax
        movl    NODE_ARGS(%r14), %edx
        movl    (%rax, %rdx, 4), %edx
        movl    NODE_ARGS(%r15), %ecx
        movl    (%rax, %rcx, 4), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    0(%rsp), %r8d
        movl    4(%rsp), %r9d
        decl    %r9d
        call    .Lq_pat_match
        jmp     .Lq_pm_ret

.Lq_pm_same:
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        movq    QVM_FN_SAME(%rbp), %r11
        call    .Lq_trampoline
        jmp     .Lq_pm_ret

.Lq_pm_true:
        movq    $TC_TRUE, %rax
        jmp     .Lq_pm_ret
.Lq_pm_host:
        movq    $TC_NEEDS_HOST, %rax
.Lq_pm_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * Internal helper: .Lq_classify(vm [%rdi], qvm [%rsi], g [%rdx],            *
 *                               slot_idx [%ecx]) -> %rax                    *
 *   0=IMPOSSIBLE, 1=DEFINITE, 2=POSSIBLE, 3=UNDETERMINED, <0=error/budget   *
 * ========================================================================= */
.Lq_classify:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movq    %rdx, %r12                  /* g */
        movl    %ecx, %r13d                 /* slot_idx */

        /* slot_ptr = vm->sl + 40 * slot_idx */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_SL(%rbx), %rax
        movl    SLOT_LABEL(%rax), %r14d     /* label */
        cmpl    $0, SLOT_SCHEMA(%rax)
        jne     .Lq_cls_schema

        /* Concrete slot: definite match via .Lq_pat_match (if wildcards) else fn_same */
        movl    QG_WILD_SYM(%r12), %r8d
        cmpl    $TR_NIL, %r8d
        je      .Lq_cls_exact_same
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    QG_PATTERN(%r12), %edx
        movl    %r14d, %ecx
        movl    $64, %r9d
        call    .Lq_pat_match
        jmp     .Lq_cls_after_def
.Lq_cls_exact_same:
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    QG_PATTERN(%r12), %esi
        movl    %r14d, %edx
        movq    QVM_FN_SAME(%rbp), %r11
        call    .Lq_trampoline
.Lq_cls_after_def:
        testq   %rax, %rax
        js      .Lq_cls_ret
        jnz     .Lq_cls_def

        /* Not definitely matched: call fn_possible(cb_ctx, pattern_wild, label) */
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    QG_PATTERN_WILD(%r12), %esi
        movl    %r14d, %edx
        movq    QVM_FN_POSSIBLE(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lq_cls_ret
        jnz     .Lq_cls_poss
        movq    $CLS_IMPOSSIBLE, %rax
        jmp     .Lq_cls_ret

.Lq_cls_def:
        movq    $CLS_DEFINITE, %rax
        jmp     .Lq_cls_ret
.Lq_cls_poss:
        movq    $CLS_POSSIBLE, %rax
        jmp     .Lq_cls_ret

.Lq_cls_schema:
        movq    QVM_SLOT_OPENED(%rbp), %rcx
        testq   %rcx, %rcx
        jz      .Lq_cls_host
        movl    %r13d, %eax
        cmpq    QVM_NSL(%rbp), %rax
        jae     .Lq_cls_host
        movl    (%rcx, %rax, 4), %edx       /* opened */
        testl   %edx, %edx
        jz      .Lq_cls_host
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    QG_PATTERN_WILD(%r12), %esi
        movq    QVM_FN_POSSIBLE(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lq_cls_ret
        jnz     .Lq_cls_undet
        movq    $CLS_IMPOSSIBLE, %rax
        jmp     .Lq_cls_ret
.Lq_cls_undet:
        movq    $CLS_UNDETERMINED, %rax
        jmp     .Lq_cls_ret
.Lq_cls_host:
        movq    $TC_NEEDS_HOST, %rax
.Lq_cls_ret:
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * Internal helper: .Lq_score(vm [%rdi], qvm [%rsi], label [%edx],           *
 *                            score_arg [%ecx], out_val [%r8]) -> %rax       *
 *   1=OK (*out_val written), 0=NotInt, -1=Overflow, <-1=error/budget        *
 * ========================================================================= */
.Lq_score:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movl    %edx, %r12d                 /* label */
        movl    %ecx, %r13d                 /* score_arg (signed int32) */
        movq    %r8, %r14                   /* out_val */

        testl   %r13d, %r13d
        js      .Lq_sc_eval_term

        /* score_arg >= 0: deref label and extract arg[score_arg] */
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r12d, %esi
        movq    QVM_FN_DEREF(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lq_sc_ret                  /* propagate HO grow/budget/host */
        movl    %eax, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Lq_sc_not_int
        cmpl    NODE_NARGS(%rcx), %r13d
        jae     .Lq_sc_not_int
        movl    NODE_ARGS(%rcx), %eax
        addl    %r13d, %eax
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rax, 4), %r12d

.Lq_sc_eval_term:
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r12d, %esi
        movq    %r14, %rdx
        movq    QVM_FN_EVAL_ARITH(%rbp), %r11
        call    .Lq_trampoline
        jmp     .Lq_sc_ret

.Lq_sc_not_int:
        xorl    %eax, %eax
.Lq_sc_ret:
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * Internal helper: .Lq_bsearch_u64(arr [%rdi], n [%rsi], key [%rdx]) -> eax *
 *   Binary search in strictly increasing uint64_t array: 1=found, 0=absent  *
 * ========================================================================= */
.Lq_bsearch_u64:
        xorl    %ecx, %ecx                  /* lo = 0 */
        movq    %rsi, %r8                   /* hi = n */
.Lq_bs_loop:
        cmpq    %r8, %rcx
        jae     .Lq_bs_miss
        movq    %r8, %rax
        subq    %rcx, %rax
        shrq    $1, %rax
        addq    %rcx, %rax                  /* mid */
        movq    (%rdi, %rax, 8), %r9
        cmpq    %rdx, %r9
        je      .Lq_bs_hit
        jb      .Lq_bs_right
        movq    %rax, %r8
        jmp     .Lq_bs_loop
.Lq_bs_right:
        leaq    1(%rax), %rcx
        jmp     .Lq_bs_loop
.Lq_bs_hit:
        movl    $1, %eax
        ret
.Lq_bs_miss:
        xorl    %eax, %eax
        ret

/* ========================================================================= *
 * 1. tcalc_x86_query_eval(vm [%rdi], qvm [%rsi], g [%rdx]) -> %rax          *
 *    Declarative pattern-region TR_G_QUERY against sorted seen[].           *
 * ========================================================================= */
        .globl  tcalc_x86_query_eval
        .type   tcalc_x86_query_eval, @function
tcalc_x86_query_eval:
.Lq_query_eval:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp                    /* [rsp+0]=undet (uint32) */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movq    %rdx, %r12                  /* g */
        movl    $0, 0(%rsp)                 /* undet = 0 */
        xorl    %r14d, %r14d                /* matched = 0 */

        /* Invalid seen list (nseen > 0 && seen == NULL) => immediate refusal */
        cmpq    $0, QG_NSEEN(%r12)
        je      .Lqe_scan_init
        cmpq    $0, QG_SEEN(%r12)
        je      .Lqe_false

.Lqe_scan_init:
        movl    VM_FIRST_OCC(%rbx), %r13d   /* cur slot */
.Lqe_loop:
        cmpl    $TR_NIL, %r13d
        je      .Lqe_done
        movq    %rbx, %rdi
        call    .Lq_fuel_tick
        testl   %eax, %eax
        jz      .Lqe_budget

        /* slot pointer & space check */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    QG_SPACE(%r12), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lqe_cls
        cmpl    SLOT_SPACE(%r15), %ecx
        jne     .Lqe_next

.Lqe_cls:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movl    %r13d, %ecx
        call    .Lq_classify
        testq   %rax, %rax
        js      .Lqe_ret
        cmpl    $CLS_IMPOSSIBLE, %eax
        je      .Lqe_next
        cmpl    $CLS_POSSIBLE, %eax
        je      .Lqe_false
        cmpl    $CLS_UNDETERMINED, %eax
        je      .Lqe_mark_undet

        /* CLS_DEFINITE: verify slot->id is in sorted g->seen */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movq    QG_SEEN(%r12), %rdi
        movq    QG_NSEEN(%r12), %rsi
        movq    SLOT_ID(%r15), %rdx
        call    .Lq_bsearch_u64
        testl   %eax, %eax
        jz      .Lqe_false
        incq    %r14
        jmp     .Lqe_next

.Lqe_mark_undet:
        movl    $1, 0(%rsp)
.Lqe_next:
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    SLOT_NEXT(%r15), %r13d
        jmp     .Lqe_loop

.Lqe_done:
        cmpl    $0, 0(%rsp)
        jne     .Lqe_undet
        cmpq    QG_NSEEN(%r12), %r14
        jne     .Lqe_false
        movq    $TC_TRUE, %rax
        jmp     .Lqe_ret
.Lqe_false:
        movq    $TC_FALSE, %rax
        jmp     .Lqe_ret
.Lqe_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lqe_ret
.Lqe_budget:
        movq    $TC_BUDGET, %rax
.Lqe_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_query_eval, .-tcalc_x86_query_eval

/* ========================================================================= *
 * 2. tcalc_x86_agg_eval(vm [%rdi], qvm [%rsi], g [%rdx]) -> %rax            *
 *    Declarative pattern-region TR_G_AGGREGATE (SIZE, SUM, MIN, MAX, BAG).  *
 * ========================================================================= */
        .globl  tcalc_x86_agg_eval
        .type   tcalc_x86_agg_eval, @function
tcalc_x86_agg_eval:
.Lq_agg_eval:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]  = score_val (int64)
         * [rsp+8]  = accum (int64: sum or min/max)
         * [rsp+16] = count (uint64)
         * [rsp+24] = has_val (uint32)
         * [rsp+28] = undet_or_ovf (uint32)
         * [rsp+32] = agg_kind (uint32) */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movq    %rdx, %r12                  /* g */
        movq    $0, 8(%rsp)                 /* accum = 0 */
        movq    $0, 16(%rsp)                /* count = 0 */
        movl    $0, 24(%rsp)                /* has_val = 0 */
        movl    $0, 28(%rsp)                /* undet_or_ovf = 0 */
        movl    QG_AGG_KIND(%r12), %eax
        movl    %eax, 32(%rsp)

        /* For AGG_BAG, ensure and clear bag_used[0..agg_nbag) */
        cmpl    $AGG_BAG, %eax
        jne     .Lae_scan_init
        movq    QG_AGG_NBAG(%r12), %rcx
        testq   %rcx, %rcx
        jz      .Lae_scan_init
        movq    QVM_BAG_USED(%rbp), %rdi
        testq   %rdi, %rdi
        jz      .Lae_need_qbuf
        cmpq    QVM_CAP_BAG_USED(%rbp), %rcx
        ja      .Lae_need_qbuf
        xorl    %eax, %eax
.Lae_zbag:
        movb    $0, (%rdi, %rax, 1)
        incq    %rax
        cmpq    %rcx, %rax
        jb      .Lae_zbag

.Lae_scan_init:
        movl    VM_FIRST_OCC(%rbx), %r13d   /* cur slot */
.Lae_loop:
        cmpl    $TR_NIL, %r13d
        je      .Lae_done
        movq    %rbx, %rdi
        call    .Lq_fuel_tick
        testl   %eax, %eax
        jz      .Lae_budget

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    QG_SPACE(%r12), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lae_cls
        cmpl    SLOT_SPACE(%r15), %ecx
        jne     .Lae_next

.Lae_cls:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movl    %r13d, %ecx
        call    .Lq_classify
        testq   %rax, %rax
        js      .Lae_ret
        cmpl    $CLS_IMPOSSIBLE, %eax
        je      .Lae_next
        cmpl    $CLS_POSSIBLE, %eax
        je      .Lae_false
        cmpl    $CLS_UNDETERMINED, %eax
        je      .Lae_mark_undet

        /* CLS_DEFINITE */
        incq    16(%rsp)                    /* count++ */
        movl    32(%rsp), %eax
        cmpl    $AGG_SIZE, %eax
        je      .Lae_next
        cmpl    $AGG_BAG, %eax
        je      .Lae_bag_member

        /* Numeric aggregate (SUM / MIN / MAX): evaluate score */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    SLOT_LABEL(%r15), %edx
        movl    QG_SCORE_ARG(%r12), %ecx
        leaq    0(%rsp), %r8
        call    .Lq_score
        cmpq    $-1, %rax
        jl      .Lae_ret                    /* grow / budget / host */
        je      .Lae_mark_undet             /* overflow -> undetermined */
        testq   %rax, %rax
        jz      .Lae_false                  /* NotInt -> definite refusal */

        movq    0(%rsp), %rcx               /* val */
        movl    32(%rsp), %eax
        cmpl    $AGG_SUM, %eax
        je      .Lae_do_sum
        cmpl    $AGG_MIN, %eax
        je      .Lae_do_min
        cmpl    $AGG_MAX, %eax
        je      .Lae_do_max
        jmp     .Lae_host

.Lae_do_sum:
        movq    8(%rsp), %rdx
        addq    %rcx, %rdx
        jo      .Lae_mark_undet             /* exact signed 64-bit overflow */
        movq    %rdx, 8(%rsp)
        jmp     .Lae_next

.Lae_do_min:
        cmpl    $0, 24(%rsp)
        je      .Lae_set_best
        cmpq    8(%rsp), %rcx
        jge     .Lae_next
.Lae_set_best:
        movq    %rcx, 8(%rsp)
        movl    $1, 24(%rsp)
        jmp     .Lae_next

.Lae_do_max:
        cmpl    $0, 24(%rsp)
        je      .Lae_set_best
        cmpq    8(%rsp), %rcx
        jle     .Lae_next
        jmp     .Lae_set_best

.Lae_bag_member:
        /* Match slot->label against first unused entry in g->agg_bag */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    SLOT_LABEL(%r15), %r15d     /* slot label */
        xorl    %r14d, %r14d                /* j = 0 */
.Lae_bag_loop:
        cmpq    QG_AGG_NBAG(%r12), %r14
        jae     .Lae_false                  /* unmatched definite member */
        movq    QVM_BAG_USED(%rbp), %rax
        cmpb    $0, (%rax, %r14, 1)
        jne     .Lae_bag_next
        movq    QG_AGG_BAG(%r12), %rcx
        movl    (%rcx, %r14, 4), %edx
        movq    QVM_CB_CTX(%rbp), %rdi
        movl    %r15d, %esi
        movq    QVM_FN_SAME(%rbp), %r11
        call    .Lq_trampoline
        testq   %rax, %rax
        js      .Lae_ret
        jnz     .Lae_bag_hit
.Lae_bag_next:
        incq    %r14
        jmp     .Lae_bag_loop
.Lae_bag_hit:
        movq    QVM_BAG_USED(%rbp), %rax
        movb    $1, (%rax, %r14, 1)
        jmp     .Lae_next

.Lae_mark_undet:
        movl    $1, 28(%rsp)
.Lae_next:
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    SLOT_NEXT(%r15), %r13d
        jmp     .Lae_loop

.Lae_done:
        cmpl    $0, 28(%rsp)
        jne     .Lae_undet
        movl    32(%rsp), %eax
        cmpl    $AGG_SIZE, %eax
        je      .Lae_fin_size
        cmpl    $AGG_SUM, %eax
        je      .Lae_fin_sum
        cmpl    $AGG_MIN, %eax
        je      .Lae_fin_minmax
        cmpl    $AGG_MAX, %eax
        je      .Lae_fin_minmax
        cmpl    $AGG_BAG, %eax
        je      .Lae_fin_bag
        jmp     .Lae_host

.Lae_fin_size:
        movq    QG_AGG_EXPECTED(%r12), %rcx
        testq   %rcx, %rcx
        js      .Lae_false
        cmpq    16(%rsp), %rcx
        jne     .Lae_false
        jmp     .Lae_true

.Lae_fin_sum:
        movq    QG_AGG_EXPECTED(%r12), %rcx
        cmpq    8(%rsp), %rcx
        jne     .Lae_false
        jmp     .Lae_true

.Lae_fin_minmax:
        cmpl    $0, 24(%rsp)
        je      .Lae_false
        movq    QG_AGG_EXPECTED(%r12), %rcx
        cmpq    8(%rsp), %rcx
        jne     .Lae_false
        jmp     .Lae_true

.Lae_fin_bag:
        movq    QG_AGG_NBAG(%r12), %rcx
        cmpq    16(%rsp), %rcx
        jne     .Lae_false
        jmp     .Lae_true

.Lae_true:
        movq    $TC_TRUE, %rax
        jmp     .Lae_ret
.Lae_false:
        movq    $TC_FALSE, %rax
        jmp     .Lae_ret
.Lae_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lae_ret
.Lae_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lae_ret
.Lae_need_qbuf:
        movq    $TC_NEED_QBUF, %rax
        jmp     .Lae_ret
.Lae_host:
        movq    $TC_NEEDS_HOST, %rax
.Lae_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_agg_eval, .-tcalc_x86_agg_eval

/* ========================================================================= *
 * 3. tcalc_x86_best_eval(vm [%rdi], qvm [%rsi], g [%rdx]) -> %rax           *
 *    Declarative pattern-region TR_G_BEST (argmax + strict_unique).         *
 * ========================================================================= */
        .globl  tcalc_x86_best_eval
        .type   tcalc_x86_best_eval, @function
tcalc_x86_best_eval:
.Lq_best_eval:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]  = score_val (int64)
         * [rsp+8]  = cand_score (int64)
         * [rsp+16] = best_other (int64)
         * [rsp+24] = found_cand (uint32)
         * [rsp+28] = has_other (uint32)
         * [rsp+32] = undet_or_ovf (uint32) */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* qvm */
        movq    %rdx, %r12                  /* g */
        movq    $0, 8(%rsp)
        movq    $0, 16(%rsp)
        movl    $0, 24(%rsp)
        movl    $0, 28(%rsp)
        movl    $0, 32(%rsp)

        movl    VM_FIRST_OCC(%rbx), %r13d
.Lbe_loop:
        cmpl    $TR_NIL, %r13d
        je      .Lbe_done
        movq    %rbx, %rdi
        call    .Lq_fuel_tick
        testl   %eax, %eax
        jz      .Lbe_budget

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    QG_SPACE(%r12), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lbe_cls
        cmpl    SLOT_SPACE(%r15), %ecx
        jne     .Lbe_next

.Lbe_cls:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movl    %r13d, %ecx
        call    .Lq_classify
        testq   %rax, %rax
        js      .Lbe_ret
        cmpl    $CLS_IMPOSSIBLE, %eax
        je      .Lbe_next
        cmpl    $CLS_POSSIBLE, %eax
        je      .Lbe_false
        cmpl    $CLS_UNDETERMINED, %eax
        je      .Lbe_mark_undet

        /* CLS_DEFINITE: score occurrence */
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movq    SLOT_ID(%r15), %r14         /* occ_id */
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    SLOT_LABEL(%r15), %edx
        movl    QG_SCORE_ARG(%r12), %ecx
        leaq    0(%rsp), %r8
        call    .Lq_score
        cmpq    $-1, %rax
        jl      .Lbe_ret
        je      .Lbe_mark_undet
        testq   %rax, %rax
        jz      .Lbe_false

        movq    0(%rsp), %rcx               /* val */
        cmpq    QG_CAND_OCC(%r12), %r14
        jne     .Lbe_other
        movq    %rcx, 8(%rsp)               /* cand_score */
        movl    $1, 24(%rsp)                /* found_cand = 1 */
        jmp     .Lbe_next

.Lbe_other:
        cmpl    $0, 28(%rsp)
        je      .Lbe_set_other
        cmpq    16(%rsp), %rcx
        jle     .Lbe_next
.Lbe_set_other:
        movq    %rcx, 16(%rsp)
        movl    $1, 28(%rsp)
        jmp     .Lbe_next

.Lbe_mark_undet:
        movl    $1, 32(%rsp)
.Lbe_next:
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    SLOT_NEXT(%r15), %r13d
        jmp     .Lbe_loop

.Lbe_done:
        /* Definite loss against another definite member beats undetermined. */
        cmpl    $0, 24(%rsp)
        je      .Lbe_check_undet_nocand
        cmpl    $0, 28(%rsp)
        je      .Lbe_check_undet_ok
        movq    8(%rsp), %rax               /* cand_score */
        movq    16(%rsp), %rcx              /* best_other */
        cmpl    $0, QG_STRICT_UNIQUE(%r12)
        jne     .Lbe_cmp_strict
        cmpq    %rcx, %rax
        jl      .Lbe_false
        jmp     .Lbe_check_undet_ok
.Lbe_cmp_strict:
        cmpq    %rcx, %rax
        jle     .Lbe_false
.Lbe_check_undet_ok:
        cmpl    $0, 32(%rsp)
        jne     .Lbe_undet
        movq    $TC_TRUE, %rax
        jmp     .Lbe_ret
.Lbe_check_undet_nocand:
        cmpl    $0, 32(%rsp)
        jne     .Lbe_undet
.Lbe_false:
        movq    $TC_FALSE, %rax
        jmp     .Lbe_ret
.Lbe_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lbe_ret
.Lbe_budget:
        movq    $TC_BUDGET, %rax
.Lbe_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_best_eval, .-tcalc_x86_best_eval

/* ========================================================================= *
 * 4. tcalc_x86_decide_query_guard(vm [%rdi], qvm [%rsi], g [%rdx]) -> %rax  *
 *    Dispatcher for TR_G_QUERY, TR_G_AGGREGATE, TR_G_BEST.                  *
 * ========================================================================= */
        .globl  tcalc_x86_decide_query_guard
        .type   tcalc_x86_decide_query_guard, @function
tcalc_x86_decide_query_guard:
        movl    QG_KIND(%rdx), %eax
        cmpl    $G_QUERY, %eax
        je      .Lq_query_eval
        cmpl    $G_AGGREGATE, %eax
        je      .Lq_agg_eval
        cmpl    $G_BEST, %eax
        je      .Lq_best_eval
        movq    $TC_NEEDS_HOST, %rax
        ret
        .size   tcalc_x86_decide_query_guard, .-tcalc_x86_decide_query_guard

        .section .note.GNU-stack,"",@progbits
