/* tcalc_x86_ext.S: Zero-relocation companion verified x86-64 extension module
 * completing 100% first-order RuleSyntax.step decision coverage without
 * modifying the frozen 4,793-byte x86/tcalc_x86_core.S object:
 *
 *   1. tcalc_x86_find_residual   - 1-or-2-watch Chaff/SICStus dif/2 residual finder
 *   2. tcalc_x86_watch_push      - reversible watch-list push with wtrail recording
 *   3. tcalc_x86_separated_ext   - in-core incremental rewatch on TC_TRUE_REWATCH
 *   4. tcalc_x86_guard_scan_ext  - NONE, COUNT, ANY, COLLECT + pre-opened schemas
 *   5. tcalc_x86_decide_guards_ext - multi-guard decision preserving refusal > undet
 *   6. tcalc_x86_decide_step_ext - full Phase-5 step incl. AskBeforeTells + apart
 *
 * All core helper calls go through explicit function pointers in tr_x86_ext_vm,
 * yielding zero ELF relocations, zero .data/.bss, and direct compositional HOL
 * verification against the core theorems.
 */

        .text

/* ---- Return codes ------------------------------------------------------ */
.equ TC_FALSE,           0
.equ TC_TRUE,            1
.equ TC_TRUE_REWATCH,    2
.equ TC_UNDETERMINED,   -1
.equ TC_BUDGET,         -2
.equ TC_NEED_WORK,      -3
.equ TC_NEED_TRAIL,     -4
.equ TC_NEED_PAIRS,     -5
.equ TC_NEED_SEENGEN,   -6
.equ TC_NEEDS_HOST,     -7
.equ TC_STEP_GUARD_FAIL,-8
.equ TC_NEED_DS,        -9
.equ TC_NEED_WS,        -10
.equ TC_NEED_WTRAIL,    -11

.equ HEAD_DYNAMIC,       2
.equ TR_NIL,             0xffffffff
.equ TR_LOCAL_BIT,       0x80000000
.equ TR_SPACE_ANY,       0xffffffff

/* ---- Term kinds & flags ------------------------------------------------ */
.equ KIND_APP,           0
.equ KIND_VAR,           3
.equ KIND_LOCAL,         4
.equ KIND_LAM,           8

.equ FLAG_OPEN,          3
.equ FLAG_HAS_APPLY,     16

/* ---- Guard kinds ------------------------------------------------------- */
.equ G_EQUAL,            0
.equ G_NONE,             1
.equ G_COUNT,            2
.equ G_ANY,              5
.equ G_DIFFERENT,        6
.equ G_LESS,             7
.equ G_LE,               8
.equ G_COLLECT,          9

/* ---- tr_x86_vm offsets ------------------------------------------------- */
.equ VM_NODES,           0
.equ VM_ARGV,            8
.equ VM_TRAIL,           32
.equ VM_WORK,            48
.equ VM_DS,              64
.equ VM_WS,              72
.equ VM_WATCHED,         80
.equ VM_SL,              88
.equ VM_BK,              96
.equ VM_PAIRS,           104
.equ VM_NTRAIL,          112
.equ VM_WORK_CAP,        128
.equ VM_NTOLD,           136
.equ VM_FUEL,            144
.equ VM_PAIRS_MASK,      152
.equ VM_PAIRGEN,         172
.equ VM_HAS_FUEL,        176
.equ VM_FIRST_OCC,       184
.equ VM_SEP_MARK,        220
.equ VM_WATCHED_ENV,     224

/* ---- tr_x86_ext_vm offsets --------------------------------------------- */
.equ EXT_FN_DEREF,       0
.equ EXT_FN_SAME,        8
.equ EXT_FN_UNIFY,       16
.equ EXT_FN_SEPARATED,   24
.equ EXT_FN_POSSIBLE,    32
.equ EXT_FN_HEAD_BUCKET, 40
.equ EXT_FN_EVAL_ARITH,  48
.equ EXT_FN_UNDO,        56
.equ EXT_DS,             64
.equ EXT_WS,             72
.equ EXT_WATCHED,        80
.equ EXT_WATCHED_ENV,    88
.equ EXT_WTRAIL,         96
.equ EXT_NDS,            104
.equ EXT_CAPDS,          112
.equ EXT_LIVE_DS,        120
.equ EXT_NWS,            128
.equ EXT_CAPWS,          136
.equ EXT_NWTRAIL,        144
.equ EXT_CAPWTRAIL,      152
.equ EXT_SLOT_OPENED,    160
.equ EXT_NSL,            168

/* ---- Struct offsets ---------------------------------------------------- */
.equ NODE_KIND,          0
.equ NODE_FLAGS,         1
.equ NODE_NARGS,         4
.equ NODE_ARGS,          8
.equ NODE_VAL,           24

.equ PAIR_KEY,           0
.equ PAIR_GEN,           8

.equ SLOT_ID,            0
.equ SLOT_LABEL,         8
.equ SLOT_SCHEMA,        12
.equ SLOT_SPACE,         16
.equ SLOT_NEXT,          24
.equ SLOT_HNEXT,         32

.equ BK_FIRST,           0

.equ DISEQ_LEFT,         0
.equ DISEQ_RIGHT,        4
.equ DISEQ_LIVE,         8

.equ WATCH_DISEQ,        0
.equ WATCH_NEXT,         4

.equ EG_KIND,            0
.equ EG_SPACE,           4
.equ EG_A,               8
.equ EG_B,               12
.equ EG_NUMBER,          16
.equ EG_BUCKET_IDX,      24
.equ EG_HEAD_OPEN,       28
.equ EG_SEEN,            32

.equ ES_PAT,             0
.equ ES_LAB,             8
.equ ES_TELLS,           16
.equ ES_GUARDS,          24
.equ ES_APART,           32
.equ ES_NUSE,            40
.equ ES_NTELLS,          48
.equ ES_NGUARDS,         56
.equ ES_NAPART,          64
.equ ES_ASK_CUT,         72

/* ========================================================================= *
 * Internal helper: .Lext_trampoline (target address in %r11)                *
 * Invoked via relative `call .Lext_trampoline` so all core indirect calls   *
 * decompose purely into rel32 CALL + PUSH + RET with zero ELF relocations   *
 * and exact x86-64 / s2n-bignum semantics.                                  *
 * ========================================================================= */
        .type   .Lext_trampoline, @function
.Lext_trampoline:
        pushq   %r11
        ret

/* ========================================================================= *
 * Internal helper: .Lext_pairs_add(vm [%rdi], x [%esi], y [%edx])           *
 * Identical open-addressed unordered-pair memo table as core .Lpairs_add.   *
 * ========================================================================= */
        .type   .Lext_pairs_add, @function
.Lext_pairs_add:
        movq    VM_PAIRS_MASK(%rdi), %r8
        testq   %r8, %r8
        jz      .Lepa_need
        cmpl    %edx, %esi
        jbe     .Lepa_ordered
        xchgl   %esi, %edx
.Lepa_ordered:
        movl    %esi, %eax
        shlq    $32, %rax
        movl    %edx, %edx
        orq     %rdx, %rax
        movq    %rax, %r10
        movq    %rax, %rcx
        shrq    $30, %rcx
        xorq    %rcx, %rax
        movabsq $0xbf58476d1ce4e5b9, %rcx
        imulq   %rcx, %rax
        andq    %r8, %rax
        movq    VM_PAIRS(%rdi), %r9
        movl    VM_PAIRGEN(%rdi), %r11d
        xorl    %ecx, %ecx
.Lepa_probe:
        cmpl    $32, %ecx
        jae     .Lepa_need
        movq    %rax, %rdx
        shlq    $4, %rdx
        addq    %r9, %rdx
        cmpl    PAIR_GEN(%rdx), %r11d
        jne     .Lepa_insert
        cmpq    PAIR_KEY(%rdx), %r10
        je      .Lepa_dup
        incq    %rax
        andq    %r8, %rax
        incl    %ecx
        jmp     .Lepa_probe
.Lepa_insert:
        movq    %r10, PAIR_KEY(%rdx)
        movl    %r11d, PAIR_GEN(%rdx)
        movl    $TC_TRUE, %eax
        ret
.Lepa_dup:
        xorl    %eax, %eax
        ret
.Lepa_need:
        movq    $TC_NEED_PAIRS, %rax
        ret

/* ========================================================================= *
 * 1. tcalc_x86_find_residual(vm [%rdi], ext [%rsi], a [%edx], b [%ecx],     *
 *                            v1_out [%r8], v2_out [%r9]) -> int64_t         *
 *    Returns:                                                               *
 *      0  => identical under current bindings (disequation violated)        *
 *      1  => structurally separated (distinct rigid constructors)           *
 *      2  => open residual: *v1_out (!= TR_NIL) and optional *v2_out        *
 *     <0  => TC_NEED_WORK / TC_NEED_PAIRS / TC_NEEDS_HOST (@apply present)  *
 * ========================================================================= */
        .globl  tcalc_x86_find_residual
        .type   tcalc_x86_find_residual, @function
tcalc_x86_find_residual:
.Lext_find_residual:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp                   /* [rsp+0]=v1_out, [rsp+8]=v2_out,
                                               [rsp+16]=has_apply, [rsp+24]=nx, [rsp+32]=ny */
        movq    %rdi, %rbx                  /* rbx = vm */
        movq    %rsi, %rbp                  /* rbp = ext */
        movq    %r8, 0(%rsp)
        movq    %r9, 8(%rsp)
        movl    $TR_NIL, (%r8)
        movl    $TR_NIL, (%r9)
        movl    $0, 16(%rsp)                /* has_apply = 0 */

        movl    VM_PAIRGEN(%rbx), %eax
        incl    %eax
        jz      .Lfr_need_pairs
        movl    %eax, VM_PAIRGEN(%rbx)

        cmpq    $2, VM_WORK_CAP(%rbx)
        jb      .Lfr_need_work
        movq    VM_WORK(%rbx), %rax
        movl    %edx, 0(%rax)
        movl    %ecx, 4(%rax)
        movq    $2, %r14                    /* sp = 2 */
        movq    VM_NODES(%rbx), %r15

.Lfr_loop:
        testq   %r14, %r14
        jz      .Lfr_done_scan
        subq    $2, %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %r12d      /* raw x */
        movl    4(%rax, %r14, 4), %r13d     /* raw y */

        movq    %rbx, %rdi
        movl    %r12d, %esi
        movq    EXT_FN_DEREF(%rbp), %r11
        call    .Lext_trampoline
        movl    %eax, %r12d

        movq    %rbx, %rdi
        movl    %r13d, %esi
        movq    EXT_FN_DEREF(%rbp), %r11
        call    .Lext_trampoline
        movl    %eax, %r13d

        cmpl    %r13d, %r12d
        je      .Lfr_loop

        /* &nodes[x] -> rcx, &nodes[y] -> rdx */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r15, %rcx
        movq    %rcx, 24(%rsp)

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        movq    %rdx, 32(%rsp)

        movzbl  NODE_FLAGS(%rcx), %eax
        orb     NODE_FLAGS(%rdx), %al
        testb   $FLAG_HAS_APPLY, %al
        jnz     .Lfr_mark_apply
        testb   $FLAG_OPEN, %al
        jz      .Lfr_conflict               /* distinct closed terms => separated! */

        /* Check if either x or y is an unbound var/local */
        movzbl  NODE_KIND(%rcx), %r8d       /* kx */
        movzbl  NODE_KIND(%rdx), %r9d       /* ky */
        movl    $TR_NIL, %r10d              /* var_key(x) */
        cmpl    $KIND_VAR, %r8d
        je      .Lfr_x_var
        cmpl    $KIND_LOCAL, %r8d
        jne     .Lfr_chk_y
        movl    NODE_VAL(%rcx), %r10d
        orl     $TR_LOCAL_BIT, %r10d
        jmp     .Lfr_chk_y
.Lfr_x_var:
        movl    NODE_VAL(%rcx), %r10d
.Lfr_chk_y:
        movl    $TR_NIL, %r11d              /* var_key(y) */
        cmpl    $KIND_VAR, %r9d
        je      .Lfr_y_var
        cmpl    $KIND_LOCAL, %r9d
        jne     .Lfr_chk_either
        movl    NODE_VAL(%rdx), %r11d
        orl     $TR_LOCAL_BIT, %r11d
        jmp     .Lfr_chk_either
.Lfr_y_var:
        movl    NODE_VAL(%rdx), %r11d
.Lfr_chk_either:
        cmpl    $TR_NIL, %r10d
        jne     .Lfr_record_watch
        cmpl    $TR_NIL, %r11d
        jne     .Lfr_record_watch

        /* Neither is var/local: both must be compound APP or LAM with equal kind/val/nargs */
        cmpl    %r9d, %r8d
        jne     .Lfr_conflict
        cmpl    $KIND_APP, %r8d
        je      .Lfr_struct_ok
        cmpl    $KIND_LAM, %r8d
        jne     .Lfr_conflict
.Lfr_struct_ok:
        movq    NODE_VAL(%rcx), %rax
        cmpq    NODE_VAL(%rdx), %rax
        jne     .Lfr_conflict
        movl    NODE_NARGS(%rcx), %eax
        cmpl    NODE_NARGS(%rdx), %eax
        jne     .Lfr_conflict

        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Lext_pairs_add
        testq   %rax, %rax
        js      .Lfr_ret                    /* TC_NEED_PAIRS */
        jz      .Lfr_loop

        movq    24(%rsp), %rcx
        movq    32(%rsp), %rdx
        movl    NODE_NARGS(%rcx), %r8d
        testl   %r8d, %r8d
        jz      .Lfr_loop
        leaq    (%r14, %r8, 2), %rax
        cmpq    VM_WORK_CAP(%rbx), %rax
        ja      .Lfr_need_work

        movl    NODE_ARGS(%rcx), %r9d
        movl    NODE_ARGS(%rdx), %r10d
        movq    VM_ARGV(%rbx), %rcx
        movq    VM_WORK(%rbx), %r11
        xorl    %esi, %esi
.Lfr_push:
        leal    (%r9, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, (%r11, %r14, 4)
        leal    (%r10, %rsi), %eax
        movl    (%rcx, %rax, 4), %eax
        movl    %eax, 4(%r11, %r14, 4)
        addq    $2, %r14
        incl    %esi
        cmpl    %r8d, %esi
        jb      .Lfr_push
        jmp     .Lfr_loop

.Lfr_mark_apply:
        movl    $1, 16(%rsp)
        jmp     .Lfr_loop

.Lfr_record_watch:
        movq    0(%rsp), %rax               /* v1_out */
        cmpl    $TR_NIL, (%rax)
        jne     .Lfr_loop                   /* already recorded first open pair */
        cmpl    $TR_NIL, %r10d
        je      .Lfr_only_y
        movl    %r10d, (%rax)
        movq    8(%rsp), %rdx               /* v2_out */
        movl    %r11d, (%rdx)               /* TR_NIL if y non-var, else ky */
        jmp     .Lfr_loop
.Lfr_only_y:
        movl    %r11d, (%rax)
        movq    8(%rsp), %rdx
        movl    $TR_NIL, (%rdx)
        jmp     .Lfr_loop

.Lfr_done_scan:
        cmpl    $0, 16(%rsp)
        jne     .Lfr_needs_host
        movq    0(%rsp), %rax
        cmpl    $TR_NIL, (%rax)
        jne     .Lfr_open
        xorl    %eax, %eax                  /* 0: identical (violated) */
        jmp     .Lfr_ret
.Lfr_open:
        movl    $2, %eax                    /* 2: open residual with watch key(s) */
        jmp     .Lfr_ret
.Lfr_conflict:
        movl    $1, %eax                    /* 1: structurally separated */
        jmp     .Lfr_ret
.Lfr_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lfr_ret
.Lfr_need_pairs:
        movq    $TC_NEED_PAIRS, %rax
        jmp     .Lfr_ret
.Lfr_needs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lfr_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_find_residual, .-tcalc_x86_find_residual

/* ========================================================================= *
 * 2. tcalc_x86_watch_push(ext [%rdi], key [%esi], diseq [%edx]) -> int64_t  *
 *    Reversibly prepends (diseq, old_head) to watched[key] / watched_env[]  *
 *    and records (key, old_head) on ext->wtrail[].                          *
 *    Returns 1 on success, TC_NEED_WTRAIL (-11) or TC_NEED_WS (-10).        *
 * ========================================================================= */
        .globl  tcalc_x86_watch_push
        .type   tcalc_x86_watch_push, @function
tcalc_x86_watch_push:
.Lext_watch_push:
        movl    %esi, %ecx
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Lwp_local
        movq    EXT_WATCHED(%rdi), %r8
        jmp     .Lwp_got_arr
.Lwp_local:
        andl    $~TR_LOCAL_BIT, %ecx
        movq    EXT_WATCHED_ENV(%rdi), %r8
.Lwp_got_arr:
        leaq    (%r8, %rcx, 4), %r8         /* r8 = head_ptr */
        movl    (%r8), %r9d                 /* r9d = old_head */
        cmpl    $TR_NIL, %r9d
        je      .Lwp_insert
        movq    EXT_WS(%rdi), %rax
        cmpl    WATCH_DISEQ(%rax, %r9, 8), %edx
        je      .Lwp_ok                     /* already at head: no-op dedup */
.Lwp_insert:
        movq    EXT_NWTRAIL(%rdi), %r10
        cmpq    EXT_CAPWTRAIL(%rdi), %r10
        jae     .Lwp_need_wtrail
        movq    EXT_NWS(%rdi), %r11
        cmpq    EXT_CAPWS(%rdi), %r11
        jae     .Lwp_need_ws

        movq    EXT_WTRAIL(%rdi), %rax
        movl    %esi, (%rax, %r10, 8)       /* wtrail[nwtrail].key = key */
        movl    %r9d, 4(%rax, %r10, 8)      /* wtrail[nwtrail].old_head = old_head */
        incq    %r10
        movq    %r10, EXT_NWTRAIL(%rdi)

        movq    EXT_WS(%rdi), %rax
        movl    %edx, WATCH_DISEQ(%rax, %r11, 8)
        movl    %r9d, WATCH_NEXT(%rax, %r11, 8)
        movl    %r11d, (%r8)                /* *head_ptr = nws */
        incq    %r11
        movq    %r11, EXT_NWS(%rdi)
.Lwp_ok:
        movl    $TC_TRUE, %eax
        ret
.Lwp_need_wtrail:
        movq    $TC_NEED_WTRAIL, %rax
        ret
.Lwp_need_ws:
        movq    $TC_NEED_WS, %rax
        ret
        .size   tcalc_x86_watch_push, .-tcalc_x86_watch_push

/* ========================================================================= *
 * 3. tcalc_x86_separated_ext(vm [%rdi], ext [%rsi]) -> int64_t              *
 *    Runs core separated(); on TC_TRUE_REWATCH (2), re-anchors every woken  *
 *    live disequation in-core via find_residual + watch_push and advances   *
 *    vm->sep_mark = vm->ntrail, returning TC_TRUE (1).                      *
 * ========================================================================= */
        .globl  tcalc_x86_separated_ext
        .type   tcalc_x86_separated_ext, @function
tcalc_x86_separated_ext:
.Lext_separated_ext:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=v1, [rsp+4]=v2, [rsp+8]=d */
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* ext */

        movq    EXT_FN_SEPARATED(%rbp), %r11
        call    .Lext_trampoline
        cmpq    $TC_TRUE_REWATCH, %rax
        jne     .Lse_ret                    /* 0, 1, or < 0 */

        /* Re-anchor every woken disequation in trail[sep_mark .. ntrail) */
        movl    VM_SEP_MARK(%rbx), %r12d
        movq    VM_NTRAIL(%rbx), %r13

.Lse_trail_loop:
        cmpq    %r13, %r12
        jae     .Lse_done
        movq    VM_TRAIL(%rbx), %rax
        cmpl    $0, 4(%rax, %r12, 8)        /* skip path-compression entries */
        jne     .Lse_next_trail
        movl    (%rax, %r12, 8), %ecx
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Lse_local_head
        movq    EXT_WATCHED(%rbp), %rax
        movl    (%rax, %rcx, 4), %r14d
        jmp     .Lse_watch_loop
.Lse_local_head:
        andl    $~TR_LOCAL_BIT, %ecx
        movq    EXT_WATCHED_ENV(%rbp), %rax
        movl    (%rax, %rcx, 4), %r14d

.Lse_watch_loop:
        cmpl    $TR_NIL, %r14d
        je      .Lse_next_trail
        movq    EXT_WS(%rbp), %rax
        movl    WATCH_DISEQ(%rax, %r14, 8), %r15d
        movl    WATCH_NEXT(%rax, %r14, 8), %r14d
        movq    EXT_DS(%rbp), %rdx
        movl    %r15d, %ecx
        shlq    $4, %rcx
        addq    %rdx, %rcx
        cmpl    $0, DISEQ_LIVE(%rcx)
        je      .Lse_watch_loop

        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    DISEQ_LEFT(%rcx), %edx
        movl    DISEQ_RIGHT(%rcx), %ecx
        leaq    0(%rsp), %r8
        leaq    4(%rsp), %r9
        call    .Lext_find_residual
        testq   %rax, %rax
        js      .Lse_ret                    /* TC_NEED_WORK / PAIRS / NEEDS_HOST */
        jz      .Lse_ret                    /* 0: violated */
        cmpl    $2, %eax
        jne     .Lse_watch_loop             /* 1: structurally separated */

        movl    0(%rsp), %esi
        cmpl    $TR_NIL, %esi
        je      .Lse_chk_v2
        movq    %rbp, %rdi
        movl    %r15d, %edx
        call    .Lext_watch_push
        testq   %rax, %rax
        js      .Lse_ret
.Lse_chk_v2:
        movl    4(%rsp), %esi
        cmpl    $TR_NIL, %esi
        je      .Lse_watch_loop
        movq    %rbp, %rdi
        movl    %r15d, %edx
        call    .Lext_watch_push
        testq   %rax, %rax
        js      .Lse_ret
        jmp     .Lse_watch_loop

.Lse_next_trail:
        incq    %r12
        jmp     .Lse_trail_loop

.Lse_done:
        movl    %r13d, VM_SEP_MARK(%rbx)
        movl    $TC_TRUE, %eax
.Lse_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_separated_ext, .-tcalc_x86_separated_ext

/* ========================================================================= *
 * Internal helper: .Lext_activate_apart(vm [%rdi], ext [%rsi],              *
 *                                       apart [%rdx], napart [%rcx])        *
 * Activates told disequations after guards in AskBeforeTells mode.          *
 * ========================================================================= */
        .type   .Lext_activate_apart, @function
.Lext_activate_apart:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=v1, [rsp+4]=v2 */
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* ext */
        movq    %rdx, %r12                  /* apart */
        movq    %rcx, %r13                  /* napart */
        xorq    %r14, %r14                  /* i = 0 */

.Laa_loop:
        cmpq    %r13, %r14
        jae     .Laa_ok
        movl    (%r12, %r14, 8), %edx       /* left */
        movl    4(%r12, %r14, 8), %ecx      /* right */
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    0(%rsp), %r8
        leaq    4(%rsp), %r9
        call    .Lext_find_residual
        testq   %rax, %rax
        js      .Laa_ret
        jz      .Laa_ret                    /* 0: violated */
        cmpl    $1, %eax
        je      .Laa_next                   /* 1: structurally separated */

        /* 2: allocate live ds[d] and attach watches */
        movq    EXT_NDS(%rbp), %r15
        cmpq    EXT_CAPDS(%rbp), %r15
        jae     .Laa_need_ds
        movq    EXT_DS(%rbp), %rax
        movq    %r15, %rcx
        shlq    $4, %rcx
        addq    %rax, %rcx
        movl    (%r12, %r14, 8), %edx
        movl    4(%r12, %r14, 8), %r8d
        movl    %edx, DISEQ_LEFT(%rcx)
        movl    %r8d, DISEQ_RIGHT(%rcx)
        movl    $1, DISEQ_LIVE(%rcx)
        movl    $0, 12(%rcx)
        leaq    1(%r15), %rax
        movq    %rax, EXT_NDS(%rbp)
        incq    EXT_LIVE_DS(%rbp)

        movl    0(%rsp), %esi
        cmpl    $TR_NIL, %esi
        je      .Laa_v2
        movq    %rbp, %rdi
        movl    %r15d, %edx
        call    .Lext_watch_push
        testq   %rax, %rax
        js      .Laa_ret
.Laa_v2:
        movl    4(%rsp), %esi
        cmpl    $TR_NIL, %esi
        je      .Laa_next
        movq    %rbp, %rdi
        movl    %r15d, %edx
        call    .Lext_watch_push
        testq   %rax, %rax
        js      .Laa_ret
.Laa_next:
        incq    %r14
        jmp     .Laa_loop
.Laa_ok:
        movl    $TC_TRUE, %eax
        jmp     .Laa_ret
.Laa_need_ds:
        movq    $TC_NEED_DS, %rax
.Laa_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 4. tcalc_x86_guard_scan_ext(vm [%rdi], ext [%rsi], g [%rdx]) -> int64_t   *
 *    Evaluates G_NONE, G_COUNT, G_ANY, and G_COLLECT natively, including    *
 *    pre-opened stored schemas (ext->slot_opened[slot_idx]).                *
 *    Returns 1 (entailed), 0 (refuted), -1 (TC_UNDETERMINED / NO_VERDICT),  *
 *    or < -1 (TC_BUDGET / TC_NEED_* / TC_NEEDS_HOST).                       *
 * ========================================================================= */
        .globl  tcalc_x86_guard_scan_ext
        .type   tcalc_x86_guard_scan_ext, @function
tcalc_x86_guard_scan_ext:
.Lext_guard_scan:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp                   /* [rsp+0]=head_open, [rsp+4]=bucket_idx,
                                               [rsp+8]=phase, [rsp+12]=undet,
                                               [rsp+16]=def_cnt, [rsp+24]=expected,
                                               [rsp+32]=g_kind */
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* ext */
        movq    %rdx, %r13                  /* g */

        movl    EG_KIND(%r13), %eax
        movl    %eax, 32(%rsp)
        movl    $0, 8(%rsp)                 /* phase = 0 */
        movl    $0, 12(%rsp)                /* undet = 0 */
        movq    $0, 16(%rsp)                /* def_cnt = 0 */

        /* Expected count: 0 for NONE/ANY, g->number for COUNT/COLLECT */
        xorq    %rcx, %rcx
        cmpl    $G_COUNT, %eax
        je      .Lgs_load_num
        cmpl    $G_COLLECT, %eax
        jne     .Lgs_store_exp
        /* COLLECT with nseen > 0 and seen == NULL encodes invalid seen_arr (0/TOMB) */
        movq    EG_NUMBER(%r13), %rcx
        testq   %rcx, %rcx
        jz      .Lgs_store_exp
        cmpq    $0, EG_SEEN(%r13)
        je      .Lgs_false
        jmp     .Lgs_store_exp
.Lgs_load_num:
        movq    EG_NUMBER(%r13), %rcx
.Lgs_store_exp:
        movq    %rcx, 24(%rsp)

        /* Resolve bucket_idx / head_open (supports HEAD_DYNAMIC) */
        cmpl    $HEAD_DYNAMIC, EG_HEAD_OPEN(%r13)
        je      .Lgs_dyn_bucket
        movl    EG_BUCKET_IDX(%r13), %eax
        movl    %eax, 4(%rsp)
        movl    EG_HEAD_OPEN(%r13), %eax
        movl    %eax, 0(%rsp)
        jmp     .Lgs_init_cursor
.Lgs_dyn_bucket:
        movq    %rbx, %rdi
        movl    EG_A(%r13), %esi
        leaq    0(%rsp), %rdx
        movq    EXT_FN_HEAD_BUCKET(%rbp), %r11
        call    .Lext_trampoline
        movl    %eax, 4(%rsp)

.Lgs_init_cursor:
        cmpl    $0, 0(%rsp)                 /* head_open? */
        jne     .Lgs_open_start
        movl    4(%rsp), %ecx               /* bucket_idx */
        cmpl    $TR_NIL, %ecx
        je      .Lgs_empty_primary
        movq    VM_BK(%rbx), %rax
        shlq    $4, %rcx
        movl    BK_FIRST(%rax, %rcx), %r12d
        jmp     .Lgs_loop
.Lgs_empty_primary:
        movl    $1, 8(%rsp)
        movq    VM_BK(%rbx), %rax
        movl    BK_FIRST(%rax), %r12d       /* open bucket 0 */
        jmp     .Lgs_loop
.Lgs_open_start:
        movl    VM_FIRST_OCC(%rbx), %r12d

.Lgs_loop:
        cmpl    $TR_NIL, %r12d
        je      .Lgs_check_phase

        /* Fuel tick */
        cmpl    $0, VM_HAS_FUEL(%rbx)
        je      .Lgs_no_fuel
        movq    VM_FUEL(%rbx), %rax
        testq   %rax, %rax
        jz      .Lgs_budget
        decq    %rax
        movq    %rax, VM_FUEL(%rbx)
.Lgs_no_fuel:
        /* &sl[r12d] -> r14 */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_SL(%rbx), %r14

        /* Space filter */
        movl    EG_SPACE(%r13), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lgs_space_ok
        cmpl    SLOT_SPACE(%r14), %ecx
        jne     .Lgs_advance
.Lgs_space_ok:
        /* Check stored schema */
        cmpl    $0, SLOT_SCHEMA(%r14)
        jne     .Lgs_schema_slot

        /* Non-schema slot: check @apply before core same(pat, label) */
        movl    SLOT_LABEL(%r14), %r15d
        movq    VM_NODES(%rbx), %rax
        movl    EG_A(%r13), %ecx
        leaq    (%rcx, %rcx, 4), %rcx
        shlq    $3, %rcx
        movzbl  NODE_FLAGS(%rax, %rcx), %ecx
        movl    %r15d, %edx
        leaq    (%rdx, %rdx, 4), %rdx
        shlq    $3, %rdx
        orb     NODE_FLAGS(%rax, %rdx), %cl
        testb   $FLAG_HAS_APPLY, %cl
        jnz     .Lgs_needs_host

        movq    %rbx, %rdi
        movl    EG_A(%r13), %esi
        movl    %r15d, %edx
        movq    EXT_FN_SAME(%rbp), %r11
        call    .Lext_trampoline
        testq   %rax, %rax
        js      .Lgs_ret
        jnz     .Lgs_definite

        /* Not definite: ANY continues; NONE/COUNT/COLLECT check possible() */
        cmpl    $G_ANY, 32(%rsp)
        je      .Lgs_advance
        movq    %rbx, %rdi
        movl    EG_A(%r13), %esi
        movl    %r15d, %edx
        movq    EXT_FN_POSSIBLE(%rbp), %r11
        call    .Lext_trampoline
        testq   %rax, %rax
        js      .Lgs_ret
        jnz     .Lgs_false                  /* POSSIBLE => refuted! */
        jmp     .Lgs_advance

.Lgs_schema_slot:
        /* ANY ignores schemas (never definite) */
        cmpl    $G_ANY, 32(%rsp)
        je      .Lgs_advance
        /* Use pre-opened schema label from ext->slot_opened[r12d] */
        movq    EXT_SLOT_OPENED(%rbp), %rax
        testq   %rax, %rax
        jz      .Lgs_needs_host
        movl    %r12d, %ecx
        cmpq    EXT_NSL(%rbp), %rcx
        jae     .Lgs_needs_host
        movl    (%rax, %rcx, 4), %edx       /* opened schema term */
        testl   %edx, %edx
        jz      .Lgs_needs_host
        movq    %rbx, %rdi
        movl    EG_A(%r13), %esi
        movq    EXT_FN_POSSIBLE(%rbp), %r11
        call    .Lext_trampoline
        testq   %rax, %rax
        js      .Lgs_ret
        jz      .Lgs_advance                /* IMPOSSIBLE */
        movl    $1, 12(%rsp)                /* UNDETERMINED; keep scanning for definite refusal */
        jmp     .Lgs_advance

.Lgs_definite:
        cmpl    $G_ANY, 32(%rsp)
        je      .Lgs_true
        cmpl    $G_COLLECT, 32(%rsp)
        jne     .Lgs_inc_def

        /* G_COLLECT: binary search sl[r12d].id in strictly-increasing g->seen[0..nseen) */
        movq    SLOT_ID(%r14), %r8          /* target occ id */
        movq    EG_SEEN(%r13), %r9
        xorq    %r10, %r10                  /* lo = 0 */
        movq    24(%rsp), %r11              /* hi = nseen */
.Lgs_bsearch:
        cmpq    %r11, %r10
        jae     .Lgs_false                  /* definite match not in seen => refuted! */
        leaq    (%r10, %r11), %rax
        shrq    $1, %rax                    /* mid = (lo + hi) >> 1 */
        movq    (%r9, %rax, 8), %rcx
        cmpq    %r8, %rcx
        je      .Lgs_inc_def
        jb      .Lgs_bs_right
        movq    %rax, %r11
        jmp     .Lgs_bsearch
.Lgs_bs_right:
        leaq    1(%rax), %r10
        jmp     .Lgs_bsearch

.Lgs_inc_def:
        incq    16(%rsp)

.Lgs_advance:
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_SL(%rbx), %r14
        cmpl    $0, 0(%rsp)
        jne     .Lgs_step_all
        movl    SLOT_HNEXT(%r14), %r12d
        jmp     .Lgs_loop
.Lgs_step_all:
        movl    SLOT_NEXT(%r14), %r12d
        jmp     .Lgs_loop

.Lgs_check_phase:
        cmpl    $0, 0(%rsp)
        jne     .Lgs_finish
        cmpl    $0, 8(%rsp)
        jne     .Lgs_finish
        cmpl    $0, 4(%rsp)
        je      .Lgs_finish
        movl    $1, 8(%rsp)
        movq    VM_BK(%rbx), %rax
        movl    BK_FIRST(%rax), %r12d
        jmp     .Lgs_loop

.Lgs_finish:
        cmpl    $G_ANY, 32(%rsp)
        je      .Lgs_false
        cmpl    $0, 12(%rsp)
        jne     .Lgs_undet
        movq    16(%rsp), %rax
        cmpq    24(%rsp), %rax
        sete    %al
        movzbl  %al, %eax
        jmp     .Lgs_ret

.Lgs_true:
        movl    $TC_TRUE, %eax
        jmp     .Lgs_ret
.Lgs_false:
        xorl    %eax, %eax
        jmp     .Lgs_ret
.Lgs_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lgs_ret
.Lgs_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lgs_ret
.Lgs_needs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lgs_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_guard_scan_ext, .-tcalc_x86_guard_scan_ext

/* ========================================================================= *
 * 5. tcalc_x86_decide_guards_ext(vm [%rdi], ext [%rsi], guards [%rdx],      *
 *                                nguards [%rcx], out_failed_idx [%r8])      *
 *    Evaluates EQUAL, DIFFERENT, LESS, LE, NONE, COUNT, ANY, and COLLECT    *
 *    natively; preserves definite refusal over earlier TC_UNDETERMINED.     *
 * ========================================================================= */
        .globl  tcalc_x86_decide_guards_ext
        .type   tcalc_x86_decide_guards_ext, @function
tcalc_x86_decide_guards_ext:
.Lext_decide_guards:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp                   /* [rsp+0]=va, [rsp+8]=vb, [rsp+16]=ext,
                                               [rsp+24]=any_undet */
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, 16(%rsp)              /* ext */
        movq    %rdx, %r12                  /* guards */
        movq    %rcx, %r13                  /* nguards */
        movq    %r8, %r14                   /* out_failed_idx */
        xorq    %r15, %r15                  /* i = 0 */
        movl    $0, 24(%rsp)                /* any_undet = 0 */

.Ldgx_loop:
        cmpq    %r13, %r15
        jae     .Ldgx_all_done
        /* &guards[i] = r12 + i * 40 -> rbp */
        leaq    (%r15, %r15, 4), %rbp
        shlq    $3, %rbp
        addq    %r12, %rbp
        movl    EG_KIND(%rbp), %eax
        movq    16(%rsp), %rsi              /* ext */

        cmpl    $G_EQUAL, %eax
        je      .Ldgx_equal
        cmpl    $G_DIFFERENT, %eax
        je      .Ldgx_diff
        cmpl    $G_LESS, %eax
        je      .Ldgx_arith
        cmpl    $G_LE, %eax
        je      .Ldgx_arith
        cmpl    $G_NONE, %eax
        je      .Ldgx_scan
        cmpl    $G_COUNT, %eax
        je      .Ldgx_scan
        cmpl    $G_ANY, %eax
        je      .Ldgx_scan
        cmpl    $G_COLLECT, %eax
        je      .Ldgx_scan
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Ldgx_fail

.Ldgx_equal:
        movq    VM_NODES(%rbx), %rax
        movl    EG_A(%rbp), %ecx
        leaq    (%rcx, %rcx, 4), %r8
        shlq    $3, %r8
        movzbl  NODE_FLAGS(%rax, %r8), %r8d
        movl    EG_B(%rbp), %edx
        leaq    (%rdx, %rdx, 4), %r9
        shlq    $3, %r9
        orb     NODE_FLAGS(%rax, %r9), %r8b
        testb   $FLAG_HAS_APPLY, %r8b
        jz      .Ldgx_equal_call
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Ldgx_fail
.Ldgx_equal_call:
        movq    %rbx, %rdi
        movq    EXT_FN_SAME(%rsi), %r11
        movl    %ecx, %esi
        call    .Lext_trampoline
        jmp     .Ldgx_check

.Ldgx_diff:
        movq    %rbx, %rdi
        movl    EG_A(%rbp), %ecx
        movl    EG_B(%rbp), %edx
        movq    EXT_FN_POSSIBLE(%rsi), %r11
        movl    %ecx, %esi
        call    .Lext_trampoline
        testq   %rax, %rax
        js      .Ldgx_check
        xorq    $1, %rax
        jmp     .Ldgx_check

.Ldgx_scan:
        movq    %rbx, %rdi
        movq    %rbp, %rdx
        call    .Lext_guard_scan
        jmp     .Ldgx_check

.Ldgx_arith:
        movq    EXT_FN_EVAL_ARITH(%rsi), %r11
        movq    %rbx, %rdi
        movl    EG_A(%rbp), %esi
        leaq    0(%rsp), %rdx
        call    .Lext_trampoline
        testq   %rax, %rax
        jle     .Ldgx_check
        movq    16(%rsp), %rax
        movq    EXT_FN_EVAL_ARITH(%rax), %r11
        movq    %rbx, %rdi
        movl    EG_B(%rbp), %esi
        leaq    8(%rsp), %rdx
        call    .Lext_trampoline
        testq   %rax, %rax
        jle     .Ldgx_check
        movq    0(%rsp), %rax
        movq    8(%rsp), %rcx
        cmpl    $G_LESS, EG_KIND(%rbp)
        je      .Ldgx_lt
        cmpq    %rcx, %rax
        setle   %al
        movzbl  %al, %eax
        jmp     .Ldgx_check
.Ldgx_lt:
        cmpq    %rcx, %rax
        setl    %al
        movzbl  %al, %eax

.Ldgx_check:
        cmpq    $TC_TRUE, %rax
        je      .Ldgx_next
        cmpq    $TC_UNDETERMINED, %rax
        je      .Ldgx_record_undet
        jmp     .Ldgx_fail                  /* 0 (refused) or < -1 (error/budget/host) */
.Ldgx_record_undet:
        movl    $1, 24(%rsp)
.Ldgx_next:
        incq    %r15
        jmp     .Ldgx_loop

.Ldgx_all_done:
        cmpl    $0, 24(%rsp)
        jne     .Ldgx_ret_undet
        movl    $TC_TRUE, %eax
        jmp     .Ldgx_ret
.Ldgx_ret_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Ldgx_ret
.Ldgx_fail:
        testq   %r14, %r14
        jz      .Ldgx_ret
        movq    %r15, (%r14)
.Ldgx_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_decide_guards_ext, .-tcalc_x86_decide_guards_ext

/* ========================================================================= *
 * 6. tcalc_x86_decide_step_ext(vm [%rdi], ext [%rsi], step [%rdx],          *
 *                              out_failed_guard [%rcx]) -> int64_t          *
 *    Complete Phase-5 first-order step with in-core rewatch, COLLECT,       *
 *    pre-opened schemas, and AskBeforeTells with told apart disequations.   *
 * ========================================================================= */
        .globl  tcalc_x86_decide_step_ext
        .type   tcalc_x86_decide_step_ext, @function
tcalc_x86_decide_step_ext:
.Lext_decide_step:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $56, %rsp                   /* [rsp+0]=i, [rsp+8]=n, [rsp+16]=ext,
                                               [rsp+24]=entry_mark, [rsp+32]=entry_fuel,
                                               [rsp+40]=entry_ntold */
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, 16(%rsp)              /* ext */
        movq    %rdx, %rbp                  /* step */
        movq    %rcx, %r12                  /* out_failed_guard */
        movq    VM_NTRAIL(%rbx), %rax
        movq    %rax, 24(%rsp)
        movq    VM_FUEL(%rbx), %rax
        movq    %rax, 32(%rsp)
        movq    VM_NTOLD(%rbx), %rax
        movq    %rax, 40(%rsp)

        /* ---- Pre-phase: in AskAfterTells, activate apart[] watches before uses ---- */
        cmpl    $0, ES_ASK_CUT(%rbp)
        jne     .Ldse_phase_a
        movq    ES_NAPART(%rbp), %rcx
        testq   %rcx, %rcx
        jz      .Ldse_phase_a
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        movq    ES_APART(%rbp), %rdx
        call    .Lext_activate_apart
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc

        /* ---- Phase A: unify all nuse (pat[i], lab[i]) pairs ---- */
.Ldse_phase_a:
        movq    $0, 0(%rsp)
        movq    ES_NUSE(%rbp), %rax
        movq    %rax, 8(%rsp)
.Ldse_use_loop:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Ldse_after_uses
        movq    ES_PAT(%rbp), %rax
        movl    (%rax, %rcx, 4), %esi
        movq    ES_LAB(%rbp), %rax
        movl    (%rax, %rcx, 4), %edx
        movq    %rbx, %rdi
        movq    16(%rsp), %rax
        movq    EXT_FN_UNIFY(%rax), %r11
        call    .Lext_trampoline
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc
        incq    0(%rsp)
        jmp     .Ldse_use_loop

.Ldse_after_uses:
        cmpl    $0, ES_ASK_CUT(%rbp)
        jne     .Ldse_before_tells

        /* ---- Phase B1: AskAfterTells (tells -> separated_ext -> guards_ext) ---- */
        movq    $0, 0(%rsp)
        movq    ES_NTELLS(%rbp), %rax
        movq    %rax, 8(%rsp)
.Ldse_at_tells:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Ldse_at_sep
        movq    ES_TELLS(%rbp), %rax
        movl    (%rax, %rcx, 8), %esi
        movl    4(%rax, %rcx, 8), %edx
        movq    %rbx, %rdi
        movq    16(%rsp), %rax
        movq    EXT_FN_UNIFY(%rax), %r11
        call    .Lext_trampoline
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc
        incq    0(%rsp)
        jmp     .Ldse_at_tells

.Ldse_at_sep:
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        call    .Lext_separated_ext
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc

        movq    ES_NGUARDS(%rbp), %rcx
        testq   %rcx, %rcx
        jz      .Ldse_admitted
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        movq    ES_GUARDS(%rbp), %rdx
        movq    %r12, %r8
        call    .Lext_decide_guards
        cmpq    $TC_TRUE, %rax
        je      .Ldse_admitted
        testq   %rax, %rax
        jz      .Ldse_guard_fail
        cmpq    $TC_UNDETERMINED, %rax
        je      .Ldse_undet
        cmpq    $TC_BUDGET, %rax
        je      .Ldse_budget
        jmp     .Ldse_rollback_retry

        /* ---- Phase B2: AskBeforeTells (sep0 -> guards -> activate_apart -> tells -> sep) ---- */
.Ldse_before_tells:
        movq    $0, VM_NTOLD(%rbx)
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        call    .Lext_separated_ext
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc

        movq    ES_NGUARDS(%rbp), %rcx
        testq   %rcx, %rcx
        jz      .Ldse_bt_apart
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        movq    ES_GUARDS(%rbp), %rdx
        movq    %r12, %r8
        call    .Lext_decide_guards
        cmpq    $TC_TRUE, %rax
        je      .Ldse_bt_apart
        testq   %rax, %rax
        jz      .Ldse_guard_fail
        cmpq    $TC_UNDETERMINED, %rax
        je      .Ldse_undet
        cmpq    $TC_BUDGET, %rax
        je      .Ldse_budget
        jmp     .Ldse_rollback_retry

.Ldse_bt_apart:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    ES_NAPART(%rbp), %rcx
        testq   %rcx, %rcx
        jz      .Ldse_bt_tells_init
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        movq    ES_APART(%rbp), %rdx
        call    .Lext_activate_apart
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc

.Ldse_bt_tells_init:
        movq    $0, 0(%rsp)
        movq    ES_NTELLS(%rbp), %rax
        movq    %rax, 8(%rsp)
.Ldse_bt_tells:
        movq    0(%rsp), %rcx
        cmpq    8(%rsp), %rcx
        jae     .Ldse_bt_sep
        movq    ES_TELLS(%rbp), %rax
        movl    (%rax, %rcx, 8), %esi
        movl    4(%rax, %rcx, 8), %edx
        movq    %rbx, %rdi
        movq    16(%rsp), %rax
        movq    EXT_FN_UNIFY(%rax), %r11
        call    .Lext_trampoline
        cmpq    $TC_TRUE, %rax
        jne     .Ldse_check_rc
        incq    0(%rsp)
        jmp     .Ldse_bt_tells

.Ldse_bt_sep:
        movq    %rbx, %rdi
        movq    16(%rsp), %rsi
        call    .Lext_separated_ext
        cmpq    $TC_TRUE, %rax
        je      .Ldse_admitted

.Ldse_check_rc:
        testq   %rax, %rax
        jz      .Ldse_unsolvable
        cmpq    $TC_BUDGET, %rax
        je      .Ldse_budget
        jmp     .Ldse_rollback_retry

.Ldse_admitted:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movl    $TC_TRUE, %eax
        jmp     .Ldse_ret

.Ldse_unsolvable:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        xorl    %eax, %eax
        jmp     .Ldse_ret

.Ldse_guard_fail:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    $TC_STEP_GUARD_FAIL, %rax
        jmp     .Ldse_ret

.Ldse_undet:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    $TC_UNDETERMINED, %rax
        jmp     .Ldse_ret

.Ldse_budget:
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    $TC_BUDGET, %rax
        jmp     .Ldse_ret

.Ldse_rollback_retry:
        movq    %rax, %r14                  /* save rc */
        movq    %rbx, %rdi
        movq    24(%rsp), %rsi              /* entry_mark */
        movq    16(%rsp), %rax
        movq    EXT_FN_UNDO(%rax), %r11
        call    .Lext_trampoline
        movq    32(%rsp), %rax
        movq    %rax, VM_FUEL(%rbx)
        movq    40(%rsp), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    %r14, %rax
.Ldse_ret:
        addq    $56, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_decide_step_ext, .-tcalc_x86_decide_step_ext

        .section .note.GNU-stack,"",@progbits
