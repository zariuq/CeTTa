/* x86/tcalc_x86_ho.S: Self-contained zero-relocation x86-64 companion module
 * for higher-order Miller pattern unification, scope levels (eigenvariables),
 * function beta-eta, pair beta-eta, and full Phase-5 decision execution.
 *
 * Properties:
 *   - 0 ELF relocations (pure PC-relative calls, 0 indirect calls)
 *   - 0 .data / .bss sections (all state lives in tr_x86_ho_vm and stack frames)
 *   - Exact bit-for-bit hash-consing parity with C11 intern()
 *   - System V AMD64 ABI compliant (16-byte stack alignment at every call site)
 *   - Bounded recursion depth (ho->ho_depth_lim) and growable host buffers
 */

        .text

/* ---- Constants matching tcalc_solver_internal.h, tcalc_x86_abi.h, tcalc_x86_ho_abi.h ---- */

.equ KIND_APP,           0
.equ KIND_CODE,          1
.equ KIND_NAME,          2
.equ KIND_VAR,           3
.equ KIND_LOCAL,         4
.equ KIND_FRESH,         5
.equ KIND_STRING,        6
.equ KIND_BVAR,          7
.equ KIND_LAM,           8

.equ FLAG_HAS_VAR,       1
.equ FLAG_HAS_LOCAL,     2
.equ FLAG_HAS_FRESH,     4
.equ FLAG_HAS_LAM,       8
.equ FLAG_HAS_APPLY,     16
.equ FLAG_OPEN,          3

.equ TR_NIL,             0xffffffff
.equ TR_LOCAL_BIT,       0x80000000
.equ TR_SPACE_ANY,       0xffffffff
.equ HO_MAX_ARITY,       32

.equ TC_FALSE,           0
.equ TC_TRUE,            1
.equ TC_UNDETERMINED,    -1
.equ TC_BUDGET,          -2
.equ TC_NEED_TRAIL,      -4
.equ TC_NEEDS_HOST,      -7
.equ TC_STEP_GUARD_FAIL, -8
.equ TC_NEED_NODES,      -12
.equ TC_NEED_ARGV,       -13
.equ TC_NEED_SLOTS,      -14
.equ TC_NEED_ENV,        -15
.equ TC_NEED_SCRATCH,    -16

/* Guard kinds */
.equ G_EQUAL,            0
.equ G_NONE,             1
.equ G_COUNT,            2
.equ G_ANY,              5
.equ G_DIFFERENT,        6
.equ G_LESS,             7
.equ G_LE,               8
.equ G_COLLECT,          9

/* tr_node (40B) */
.equ NODE_KIND,          0
.equ NODE_FLAGS,         1
.equ NODE_LOOSE_BVAR,    2
.equ NODE_NARGS,         4
.equ NODE_ARGS,          8
.equ NODE_MAXVAR,        12
.equ NODE_MAXNAME,       16
.equ NODE_MAXLOCAL,      20
.equ NODE_VAL,           24
.equ NODE_HASH,          32

/* tr_slot (40B) */
.equ SLOT_ID,            0
.equ SLOT_LABEL,         8
.equ SLOT_SCHEMA,        12
.equ SLOT_SPACE,         16
.equ SLOT_NEXT,          24

/* tr_diseq (16B) */
.equ DS_LEFT,            0
.equ DS_RIGHT,           4
.equ DS_LIVE,            8

/* tr_x86_vm prefix (+0..231) */
.equ VM_NODES,           0
.equ VM_ARGV,            8
.equ VM_BIND,            16
.equ VM_ENV,             24
.equ VM_TRAIL,           32
.equ VM_TOLD,            56
.equ VM_DS,              64
.equ VM_SL,              88
.equ VM_NTRAIL,          112
.equ VM_CAPTRAIL,        120
.equ VM_NTOLD,           136
.equ VM_FUEL,            144
.equ VM_CAPBIND,         160
.equ VM_CAPENV,          164
.equ VM_HAS_FUEL,        176
.equ VM_PLUS_SYM,        180
.equ VM_FIRST_OCC,       184
.equ VM_NNODES,          216
.equ VM_SEP_MARK,        220

/* tr_x86_ho_vm extension (+232..455) */
.equ HO_MUT_NODES,       232
.equ HO_MUT_ARGV,        240
.equ HO_SLOTS,           248
.equ HO_NNODES,          256
.equ HO_CAPNODES,        264
.equ HO_NARGV,           272
.equ HO_CAPARGV,         280
.equ HO_NSLOTS,          288
.equ HO_VAR_LEVEL,       296
.equ HO_LOCAL_LEVEL,     304
.equ HO_NAME_LEVEL,      312
.equ HO_APPLY_SYMS,      320
.equ HO_IS_APPLY_SYM,    328
.equ HO_NSYMS,           336
.equ HO_CAPNAMES,        344
.equ HO_HO_TOP,          348
.equ HO_ETA_EN,          352
.equ HO_PAIR_ETA_EN,     356
.equ HO_PAIR_SYM,        360
.equ HO_FST_SYM,         364
.equ HO_SND_SYM,         368
.equ HO_HAS_LEVELS,      372
.equ HO_SCRATCH,         392
.equ HO_SP,              400
.equ HO_CAP_SCRATCH,     408
.equ HO_NDS,             416
.equ HO_SLOT_OPENED,     424
.equ HO_NSL,             432
.equ HO_DEPTH_LIM,       440

/* tr_x86_ext_guard (40B) */
.equ EG_KIND,            0
.equ EG_SPACE,           4
.equ EG_A,               8
.equ EG_B,               12
.equ EG_NUMBER,          16
.equ EG_SEEN,            32

/* tr_x86_ext_step (80B) */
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
 * Internal leaf helpers: undo, fuel tick, level queries, bind, fresh_local  *
 * ========================================================================= */

/* .Lho_undo(ho [%rdi], mark [%rsi], saved_ho_top [%edx]) */
.Lho_undo:
        movq    VM_NTRAIL(%rdi), %rcx
        movq    VM_TRAIL(%rdi), %r8
        movq    VM_BIND(%rdi), %r9
        movq    VM_ENV(%rdi), %r10
.Lho_undo_loop:
        cmpq    %rsi, %rcx
        jbe     .Lho_undo_done
        decq    %rcx
        movl    (%r8, %rcx, 8), %eax        /* slot */
        movl    4(%r8, %rcx, 8), %r11d      /* old_val */
        testl   $TR_LOCAL_BIT, %eax
        jnz     .Lho_undo_local
        movl    %r11d, (%r9, %rax, 4)
        jmp     .Lho_undo_loop
.Lho_undo_local:
        andl    $0x7fffffff, %eax
        movl    %r11d, (%r10, %rax, 4)
        jmp     .Lho_undo_loop
.Lho_undo_done:
        movq    %rsi, VM_NTRAIL(%rdi)
        movl    VM_SEP_MARK(%rdi), %eax
        cmpq    %rsi, %rax
        jbe     .Lho_undo_top
        movl    %esi, VM_SEP_MARK(%rdi)
.Lho_undo_top:
        movl    %edx, HO_HO_TOP(%rdi)
        ret

/* .Lho_fuel_tick(ho [%rdi]) -> %rax (1 ok, TC_BUDGET on empty) */
.Lho_fuel_tick:
        cmpl    $0, VM_HAS_FUEL(%rdi)
        je      .Lho_ft_ok
        movq    VM_FUEL(%rdi), %rax
        testq   %rax, %rax
        jz      .Lho_ft_out
        decq    %rax
        movq    %rax, VM_FUEL(%rdi)
.Lho_ft_ok:
        movq    $TC_TRUE, %rax
        ret
.Lho_ft_out:
        movq    $TC_BUDGET, %rax
        ret

/* .Lho_var_level(ho [%rdi], var_term [%esi]) -> %eax */
.Lho_var_level:
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rdi), %rax
        movzbl  NODE_KIND(%rax), %ecx
        movq    NODE_VAL(%rax), %rdx
        cmpl    $KIND_VAR, %ecx
        je      .Lho_vl_var
        cmpl    $KIND_LOCAL, %ecx
        je      .Lho_vl_loc
        xorl    %eax, %eax
        ret
.Lho_vl_var:
        movq    HO_VAR_LEVEL(%rdi), %r8
        testq   %r8, %r8
        jz      .Lho_vl_zero
        movl    VM_CAPBIND(%rdi), %r9d
        cmpq    %r9, %rdx
        jae     .Lho_vl_zero
        movl    (%r8, %rdx, 4), %eax
        ret
.Lho_vl_loc:
        movq    HO_LOCAL_LEVEL(%rdi), %r8
        testq   %r8, %r8
        jz      .Lho_vl_zero
        movl    VM_CAPENV(%rdi), %r9d
        cmpq    %r9, %rdx
        jae     .Lho_vl_zero
        movl    (%r8, %rdx, 4), %eax
        ret
.Lho_vl_zero:
        xorl    %eax, %eax
        ret

/* .Lho_name_level(ho [%rdi], name_idx [%rsi]) -> %eax */
.Lho_name_level:
        movq    HO_NAME_LEVEL(%rdi), %r8
        testq   %r8, %r8
        jz      .Lho_nl_zero
        movl    HO_CAPNAMES(%rdi), %ecx
        cmpq    %rcx, %rsi
        jae     .Lho_nl_zero
        movl    (%r8, %rsi, 4), %eax
        ret
.Lho_nl_zero:
        xorl    %eax, %eax
        ret

/* .Lho_is_apply(ho [%rdi], sym [%rsi]) -> %eax (1 or 0) */
.Lho_is_apply:
        cmpq    HO_NSYMS(%rdi), %rsi
        jae     .Lho_ia_no
        movq    HO_IS_APPLY_SYM(%rdi), %rax
        testq   %rax, %rax
        jz      .Lho_ia_no
        movzbl  (%rax, %rsi, 1), %eax
        ret
.Lho_ia_no:
        xorl    %eax, %eax
        ret

/* .Lho_bind_node(ho [%rdi], var_term [%esi], val_term [%edx]) -> %rax (1 or TC_NEED_TRAIL) */
.Lho_bind_node:
        movq    VM_NTRAIL(%rdi), %rcx
        cmpq    VM_CAPTRAIL(%rdi), %rcx
        jae     .Lho_bn_grow
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rdi), %rax
        movzbl  NODE_KIND(%rax), %r8d
        movl    NODE_VAL(%rax), %r9d
        movq    VM_TRAIL(%rdi), %r10
        cmpl    $KIND_VAR, %r8d
        je      .Lho_bn_var
        /* KIND_LOCAL */
        movq    VM_ENV(%rdi), %r11
        movl    (%r11, %r9, 4), %eax        /* old_val (expected 0) */
        movl    %edx, (%r11, %r9, 4)
        orl     $TR_LOCAL_BIT, %r9d
        movl    %r9d, (%r10, %rcx, 8)
        movl    %eax, 4(%r10, %rcx, 8)
        incq    %rcx
        movq    %rcx, VM_NTRAIL(%rdi)
        movq    $TC_TRUE, %rax
        ret
.Lho_bn_var:
        movq    VM_BIND(%rdi), %r11
        movl    (%r11, %r9, 4), %eax
        movl    %edx, (%r11, %r9, 4)
        movl    %r9d, (%r10, %rcx, 8)
        movl    %eax, 4(%r10, %rcx, 8)
        incq    %rcx
        movq    %rcx, VM_NTRAIL(%rdi)
        movq    $TC_TRUE, %rax
        ret
.Lho_bn_grow:
        movq    $TC_NEED_TRAIL, %rax
        ret

/* .Lho_bind_first(ho [%rdi], x [%esi], y [%edx]) -> %eax (1 => bind x, 0 => bind y) */
.Lho_bind_first:
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rdi), %rax
        movl    %edx, %ecx
        leaq    (%rcx, %rcx, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rdi), %rcx
        movzbl  NODE_KIND(%rax), %r8d
        movzbl  NODE_KIND(%rcx), %r9d
        cmpl    %r9d, %r8d
        je      .Lho_bf_same
        xorl    %eax, %eax
        cmpl    $KIND_LOCAL, %r8d
        sete    %al
        ret
.Lho_bf_same:
        movq    NODE_VAL(%rax), %r8
        cmpq    NODE_VAL(%rcx), %r8
        seta    %al
        movzbl  %al, %eax
        ret

/* .Lho_fresh_local(ho [%rdi], level [%esi]) -> %rax (term >= 1 or < 0) */
.Lho_fresh_local:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movl    %esi, %ebp
        movl    HO_HO_TOP(%rbx), %r12d
        cmpl    $TR_LOCAL_BIT, %r12d
        jae     .Lho_fl_host
        cmpl    VM_CAPENV(%rbx), %r12d
        jae     .Lho_fl_env
        /* intern (KIND_LOCAL, idx, 0, NULL) first so failure leaves ho_top untouched */
        movq    %rbx, %rdi
        movl    $KIND_LOCAL, %esi
        movl    %r12d, %edx                 /* zero-extended to rdx */
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lho_fl_ret
        movq    VM_ENV(%rbx), %rcx
        movl    $0, (%rcx, %r12, 4)
        movq    HO_LOCAL_LEVEL(%rbx), %rcx
        testq   %rcx, %rcx
        jz      .Lho_fl_inc
        movl    %ebp, (%rcx, %r12, 4)
.Lho_fl_inc:
        incl    %r12d
        movl    %r12d, HO_HO_TOP(%rbx)
        jmp     .Lho_fl_ret
.Lho_fl_env:
        movq    $TC_NEED_ENV, %rax
        jmp     .Lho_fl_ret
.Lho_fl_host:
        movq    $TC_NEEDS_HOST, %rax
.Lho_fl_ret:
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 1. tcalc_x86_ho_intern(ho [%rdi], kind [%esi], val [%rdx],                *
 *                        nargs [%ecx], args [%r8]) -> %rax (term >= 1 | <0) *
 * ========================================================================= */
        .globl  tcalc_x86_ho_intern
        .type   tcalc_x86_ho_intern, @function
tcalc_x86_ho_intern:
.Lho_intern:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=kind, [rsp+8]=val, [rsp+16]=nargs */
        movq    %rdi, %rbx                  /* ho */
        movl    %esi, 0(%rsp)               /* kind */
        movq    %rdx, 8(%rsp)               /* val */
        movl    %ecx, 16(%rsp)              /* nargs */
        movq    %r8, %r15                   /* args */

        /* Compute hash h = mix(mix(kind, val), nargs); for i: h = mix(h, args[i])
         * mix(h, x): h ^= x + 0x9e3779b97f4a7c15 + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccd */
        movabsq $0x9e3779b97f4a7c15, %r12
        movabsq $0xff51afd7ed558ccd, %r13

        movl    %esi, %eax                  /* h = kind (u64) */
        /* mix(h, val) */
        movq    %rax, %r9
        shlq    $6, %r9
        movq    %rax, %r10
        shrq    $2, %r10
        leaq    (%rdx, %r12), %r11
        addq    %r9, %r11
        addq    %r10, %r11
        xorq    %r11, %rax
        imulq   %r13, %rax

        /* mix(h, nargs) */
        movl    %ecx, %edx
        movq    %rax, %r9
        shlq    $6, %r9
        movq    %rax, %r10
        shrq    $2, %r10
        leaq    (%rdx, %r12), %r11
        addq    %r9, %r11
        addq    %r10, %r11
        xorq    %r11, %rax
        imulq   %r13, %rax

        /* for i = 0..nargs-1: mix(h, args[i]) */
        xorl    %ebp, %ebp
.Lhi_hloop:
        cmpl    16(%rsp), %ebp
        jae     .Lhi_hdone
        movl    (%r15, %rbp, 4), %edx
        movq    %rax, %r9
        shlq    $6, %r9
        movq    %rax, %r10
        shrq    $2, %r10
        leaq    (%rdx, %r12), %r11
        addq    %r9, %r11
        addq    %r10, %r11
        xorq    %r11, %rax
        imulq   %r13, %rax
        incl    %ebp
        jmp     .Lhi_hloop
.Lhi_hdone:
        movq    %rax, %r14                  /* r14 = h */

        /* Load factor check: 2 * (nnodes + 1) >= nslots => TC_NEED_SLOTS */
        movq    HO_NNODES(%rbx), %rax
        incq    %rax
        shlq    $1, %rax
        movq    HO_NSLOTS(%rbx), %r12
        cmpq    %r12, %rax
        jae     .Lhi_need_slots
        decq    %r12                        /* r12 = mask = nslots - 1 */

        /* Probe slots[i] */
        movq    HO_SLOTS(%rbx), %r13
        movq    %r14, %rbp
        andq    %r12, %rbp                  /* i = h & mask */
        movq    HO_MUT_NODES(%rbx), %r8
        movq    HO_MUT_ARGV(%rbx), %r9
.Lhi_probe:
        movl    (%r13, %rbp, 4), %eax       /* t = slots[i] */
        testl   %eax, %eax
        jz      .Lhi_insert
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    %r8, %rcx                   /* &nodes[t] */
        cmpq    %r14, NODE_HASH(%rcx)
        jne     .Lhi_next
        movzbl  NODE_KIND(%rcx), %edx
        cmpl    0(%rsp), %edx
        jne     .Lhi_next
        movq    8(%rsp), %rdx
        cmpq    %rdx, NODE_VAL(%rcx)
        jne     .Lhi_next
        movl    16(%rsp), %edx
        cmpl    %edx, NODE_NARGS(%rcx)
        jne     .Lhi_next
        testl   %edx, %edx
        jz      .Lhi_ret                    /* found match! %rax = t */
        movl    NODE_ARGS(%rcx), %r10d
        xorl    %r11d, %r11d
.Lhi_cmp:
        leal    (%r10, %r11), %ecx
        movl    (%r9, %rcx, 4), %ecx
        cmpl    (%r15, %r11, 4), %ecx
        jne     .Lhi_next
        incl    %r11d
        cmpl    %edx, %r11d
        jb      .Lhi_cmp
        jmp     .Lhi_ret                    /* exact hit: %rax = t */
.Lhi_next:
        incq    %rbp
        andq    %r12, %rbp
        jmp     .Lhi_probe

.Lhi_insert:
        /* Check node & argv capacities */
        movq    HO_NNODES(%rbx), %r10
        cmpq    HO_CAPNODES(%rbx), %r10
        jae     .Lhi_need_nodes
        movl    16(%rsp), %edx              /* nargs (u64) */
        movq    HO_NARGV(%rbx), %r11
        leaq    (%r11, %rdx), %rax
        cmpq    HO_CAPARGV(%rbx), %rax
        ja      .Lhi_need_argv

        /* Compute flags (%ecx), maxvar (%esi), maxname (%edi), maxlocal (%r12d) */
        xorl    %ecx, %ecx                  /* flags */
        xorl    %esi, %esi                  /* maxvar */
        xorl    %edi, %edi                  /* maxname */
        xorl    %r12d, %r12d                /* maxlocal */
        movl    0(%rsp), %eax               /* kind */
        movq    8(%rsp), %rdx               /* val */
        cmpl    $KIND_VAR, %eax
        jne     .Lhi_k_loc
        movl    $FLAG_HAS_VAR, %ecx
        leal    1(%rdx), %esi
        jmp     .Lhi_k_done
.Lhi_k_loc:
        cmpl    $KIND_LOCAL, %eax
        jne     .Lhi_k_fresh
        movl    $FLAG_HAS_LOCAL, %ecx
        leal    1(%rdx), %r12d
        jmp     .Lhi_k_done
.Lhi_k_fresh:
        cmpl    $KIND_FRESH, %eax
        jne     .Lhi_k_name
        movl    $FLAG_HAS_FRESH, %ecx
        jmp     .Lhi_k_done
.Lhi_k_name:
        cmpl    $KIND_NAME, %eax
        jne     .Lhi_k_lam
        leal    1(%rdx), %edi
        jmp     .Lhi_k_done
.Lhi_k_lam:
        cmpl    $KIND_LAM, %eax
        jne     .Lhi_k_app
        movl    $FLAG_HAS_LAM, %ecx
        jmp     .Lhi_k_done
.Lhi_k_app:
        cmpl    $KIND_APP, %eax
        jne     .Lhi_k_done
        cmpq    HO_NSYMS(%rbx), %rdx
        jae     .Lhi_k_done
        movq    HO_IS_APPLY_SYM(%rbx), %rax
        testq   %rax, %rax
        jz      .Lhi_k_done
        cmpb    $0, (%rax, %rdx, 1)
        je      .Lhi_k_done
        orl     $FLAG_HAS_APPLY, %ecx
.Lhi_k_done:
        /* Copy args to mut_argv and propagate flags, max*, and loose_bvar */
        subq    $32, %rsp
        movl    %ecx, 0(%rsp)               /* flags */
        movl    %esi, 4(%rsp)               /* maxvar */
        movl    %edi, 8(%rsp)               /* maxname */
        movl    %r12d, 12(%rsp)             /* maxlocal */
        movl    $0, 16(%rsp)                /* loose_bvar */
        /* Note: original [rsp+0..16] are now at [rsp+32..48] */
        cmpl    $KIND_BVAR, 32(%rsp)
        jne     .Lhi_lbv_init_done
        movq    40(%rsp), %rax              /* val */
        cmpq    $65534, %rax
        jae     .Lhi_lbv_sat
        incl    %eax
        movl    %eax, 16(%rsp)
        jmp     .Lhi_lbv_init_done
.Lhi_lbv_sat:
        movl    $65535, 16(%rsp)
.Lhi_lbv_init_done:
        xorl    %edx, %edx
        movl    48(%rsp), %ecx              /* nargs */
.Lhi_copy_loop:
        cmpl    %ecx, %edx
        jae     .Lhi_copy_done
        movl    (%r15, %rdx, 4), %eax       /* child */
        leaq    (%r11, %rdx), %rsi
        movl    %eax, (%r9, %rsi, 4)        /* mut_argv[nargv + k] = child */
        leaq    (%rax, %rax, 4), %rsi
        shlq    $3, %rsi
        addq    %r8, %rsi                   /* &nodes[child] */
        movzbl  NODE_FLAGS(%rsi), %edi
        orl     %edi, 0(%rsp)
        movl    NODE_MAXVAR(%rsi), %edi
        cmpl    4(%rsp), %edi
        jbe     .Lhi_mv_ok
        movl    %edi, 4(%rsp)
.Lhi_mv_ok:
        movl    NODE_MAXNAME(%rsi), %edi
        cmpl    8(%rsp), %edi
        jbe     .Lhi_mn_ok
        movl    %edi, 8(%rsp)
.Lhi_mn_ok:
        movl    NODE_MAXLOCAL(%rsi), %edi
        cmpl    12(%rsp), %edi
        jbe     .Lhi_ml_ok
        movl    %edi, 12(%rsp)
.Lhi_ml_ok:
        movzwl  NODE_LOOSE_BVAR(%rsi), %edi
        cmpl    16(%rsp), %edi
        jbe     .Lhi_lbv_ok
        movl    %edi, 16(%rsp)
.Lhi_lbv_ok:
        incl    %edx
        jmp     .Lhi_copy_loop
.Lhi_copy_done:
        /* Adjust loose_bvar for LAM: max(0, child_lbv - 1) if < 65535 */
        cmpl    $KIND_LAM, 32(%rsp)
        jne     .Lhi_lbv_final
        movl    16(%rsp), %eax
        testl   %eax, %eax
        jz      .Lhi_lbv_final
        cmpl    $65535, %eax
        je      .Lhi_lbv_final
        decl    %eax
        movl    %eax, 16(%rsp)
.Lhi_lbv_final:
        /* Update ho->nargv += nargs */
        leaq    (%r11, %rcx), %rax
        movq    %rax, HO_NARGV(%rbx)

        /* Populate mut_nodes[t] where t = r10 */
        leaq    (%r10, %r10, 4), %rsi
        shlq    $3, %rsi
        addq    %r8, %rsi                   /* &mut_nodes[t] */
        movl    32(%rsp), %eax              /* kind */
        movb    %al, NODE_KIND(%rsi)
        movl    0(%rsp), %eax               /* flags */
        movb    %al, NODE_FLAGS(%rsi)
        movl    16(%rsp), %eax              /* loose_bvar */
        movw    %ax, NODE_LOOSE_BVAR(%rsi)
        movl    %ecx, NODE_NARGS(%rsi)
        movl    %r11d, NODE_ARGS(%rsi)
        movl    4(%rsp), %eax
        movl    %eax, NODE_MAXVAR(%rsi)
        movl    8(%rsp), %eax
        movl    %eax, NODE_MAXNAME(%rsi)
        movl    12(%rsp), %eax
        movl    %eax, NODE_MAXLOCAL(%rsi)
        movq    40(%rsp), %rax              /* val */
        movq    %rax, NODE_VAL(%rsi)
        movq    %r14, NODE_HASH(%rsi)
        addq    $32, %rsp

        /* Store slot and bump nnodes */
        movl    %r10d, (%r13, %rbp, 4)      /* slots[i] = t */
        movq    %r10, %rax                  /* return t */
        incq    %r10
        movq    %r10, HO_NNODES(%rbx)
        movl    %r10d, VM_NNODES(%rbx)
        jmp     .Lhi_ret

.Lhi_need_slots:
        movq    $TC_NEED_SLOTS, %rax
        jmp     .Lhi_ret
.Lhi_need_nodes:
        movq    $TC_NEED_NODES, %rax
        jmp     .Lhi_ret
.Lhi_need_argv:
        movq    $TC_NEED_ARGV, %rax
.Lhi_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 2. tcalc_x86_ho_shift_bvar(ho [%rdi], term [%esi], delta [%edx],          *
 *                            cutoff [%ecx]) -> %rax                         *
 * ========================================================================= */
        .globl  tcalc_x86_ho_shift_bvar
        .type   tcalc_x86_ho_shift_bvar, @function
tcalc_x86_ho_shift_bvar:
        xorl    %r8d, %r8d
.Lho_shift_bvar_rec:
        /* (ho=%rdi, term=%esi, delta=%edx, cutoff=%ecx, depth=%r8d) */
        testl   %edx, %edx
        jnz     .Lhsb_go
        movl    %esi, %eax
        ret
.Lhsb_go:
        cmpl    HO_DEPTH_LIM(%rdi), %r8d
        ja      .Lhsb_depth
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]=delta, [rsp+4]=cutoff, [rsp+8]=depth, [rsp+12]=changed,
         * [rsp+16]=nargs, [rsp+20]=args_off, [rsp+24]=sym, [rsp+32]=saved_sp */
        movq    %rdi, %rbx                  /* ho */
        movl    %esi, %r12d                 /* term */
        movl    %edx, 0(%rsp)               /* delta */
        movl    %ecx, 4(%rsp)               /* cutoff */
        movl    %r8d, 8(%rsp)               /* depth */

        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movzbl  NODE_KIND(%rax), %r9d
        cmpl    $KIND_BVAR, %r9d
        je      .Lhsb_bvar
        cmpl    $KIND_LAM, %r9d
        je      .Lhsb_lam
        cmpl    $KIND_APP, %r9d
        jne     .Lhsb_same
        movl    NODE_NARGS(%rax), %r13d
        testl   %r13d, %r13d
        jz      .Lhsb_same

        /* APP with nargs > 0: allocate nargs on ho_scratch */
        movl    %r13d, 16(%rsp)
        movl    NODE_ARGS(%rax), %r10d
        movl    %r10d, 20(%rsp)
        movq    NODE_VAL(%rax), %r10
        movq    %r10, 24(%rsp)
        movq    HO_SP(%rbx), %r14
        movq    %r14, 32(%rsp)
        leaq    (%r14, %r13), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhsb_need_scratch
        movq    %rax, HO_SP(%rbx)
        movl    $0, 12(%rsp)                /* changed = 0 */
        xorl    %ebp, %ebp                  /* i = 0 */
.Lhsb_aloop:
        cmpl    %r13d, %ebp
        jae     .Lhsb_adone
        movl    20(%rsp), %eax
        addl    %ebp, %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %r15d      /* child */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    0(%rsp), %edx
        movl    4(%rsp), %ecx
        movl    8(%rsp), %r8d
        incl    %r8d
        call    .Lho_shift_bvar_rec
        testq   %rax, %rax
        js      .Lhsb_pop_err
        movq    HO_SCRATCH(%rbx), %rcx
        leaq    (%r14, %rbp), %rdx
        movl    %eax, (%rcx, %rdx, 4)
        cmpl    %r15d, %eax
        je      .Lhsb_anext
        movl    $1, 12(%rsp)
.Lhsb_anext:
        incl    %ebp
        jmp     .Lhsb_aloop
.Lhsb_adone:
        cmpl    $0, 12(%rsp)
        je      .Lhsb_app_unchanged
        movq    HO_SCRATCH(%rbx), %r8
        leaq    (%r8, %r14, 4), %r8
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movq    24(%rsp), %rdx
        movl    %r13d, %ecx
        call    .Lho_intern
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsb_ret
.Lhsb_app_unchanged:
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsb_same
.Lhsb_pop_err:
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsb_ret
.Lhsb_need_scratch:
        movq    $TC_NEED_SCRATCH, %rax
        jmp     .Lhsb_ret

.Lhsb_bvar:
#ifdef TCALC_HO_WIDE_INDICES
        movq    NODE_VAL(%rax), %rdi
        movl    4(%rsp), %ecx
        cmpq    %rcx, %rdi
        jb      .Lhsb_same
        movl    0(%rsp), %esi
        leaq    16(%rsp), %rdx
        call    .Lho_shift_index
        testl   %eax, %eax
        jz      .Lhsb_host
        movq    16(%rsp), %rdx
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
#else
        movl    NODE_VAL(%rax), %edx
        cmpl    4(%rsp), %edx               /* idx < cutoff ? */
        jb      .Lhsb_same
        addl    0(%rsp), %edx               /* idx + delta */
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        movl    %edx, %edx                  /* zero-ext 32->64 */
#endif
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        jmp     .Lhsb_ret

#ifdef TCALC_HO_WIDE_INDICES
.Lhsb_host:
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhsb_ret
#endif

.Lhsb_lam:
#ifdef TCALC_HO_WIDE_INDICES
        cmpl    $-1, 4(%rsp)                 /* next cutoff needs the wide host walker */
        je      .Lhsb_host
#endif
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rcx, 4), %r15d      /* body */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    0(%rsp), %edx
        movl    4(%rsp), %ecx
        incl    %ecx
        movl    8(%rsp), %r8d
        incl    %r8d
        call    .Lho_shift_bvar_rec
        testq   %rax, %rax
        js      .Lhsb_ret
        cmpl    %r15d, %eax
        je      .Lhsb_same
        movl    %eax, 12(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_LAM, %esi
        xorl    %edx, %edx
        movl    $1, %ecx
        leaq    12(%rsp), %r8
        call    .Lho_intern
        jmp     .Lhsb_ret

.Lhsb_same:
        movl    %r12d, %eax
.Lhsb_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhsb_depth:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * 3. tcalc_x86_ho_subst_bvar(ho [%rdi], term [%esi], idx [%edx],            *
 *                            repl [%ecx]) -> %rax                           *
 * ========================================================================= */
        .globl  tcalc_x86_ho_subst_bvar
        .type   tcalc_x86_ho_subst_bvar, @function
tcalc_x86_ho_subst_bvar:
        xorl    %r8d, %r8d
.Lho_subst_bvar_rec:
        cmpl    HO_DEPTH_LIM(%rdi), %r8d
        ja      .Lhsu_depth
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]=idx, [rsp+4]=repl, [rsp+8]=depth, [rsp+12]=changed,
         * [rsp+16]=nargs, [rsp+20]=args_off, [rsp+24]=sym, [rsp+32]=saved_sp */
        movq    %rdi, %rbx
        movl    %esi, %r12d
        movl    %edx, 0(%rsp)
        movl    %ecx, 4(%rsp)
        movl    %r8d, 8(%rsp)

        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movzbl  NODE_KIND(%rax), %r9d
        cmpl    $KIND_BVAR, %r9d
        je      .Lhsu_bvar
        cmpl    $KIND_LAM, %r9d
        je      .Lhsu_lam
        cmpl    $KIND_APP, %r9d
        jne     .Lhsu_same
        movl    NODE_NARGS(%rax), %r13d
        testl   %r13d, %r13d
        jz      .Lhsu_same

        movl    %r13d, 16(%rsp)
        movl    NODE_ARGS(%rax), %r10d
        movl    %r10d, 20(%rsp)
        movq    NODE_VAL(%rax), %r10
        movq    %r10, 24(%rsp)
        movq    HO_SP(%rbx), %r14
        movq    %r14, 32(%rsp)
        leaq    (%r14, %r13), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhsu_need_scratch
        movq    %rax, HO_SP(%rbx)
        movl    $0, 12(%rsp)
        xorl    %ebp, %ebp
.Lhsu_aloop:
        cmpl    %r13d, %ebp
        jae     .Lhsu_adone
        movl    20(%rsp), %eax
        addl    %ebp, %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %r15d
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    0(%rsp), %edx
        movl    4(%rsp), %ecx
        movl    8(%rsp), %r8d
        incl    %r8d
        call    .Lho_subst_bvar_rec
        testq   %rax, %rax
        js      .Lhsu_pop_err
        movq    HO_SCRATCH(%rbx), %rcx
        leaq    (%r14, %rbp), %rdx
        movl    %eax, (%rcx, %rdx, 4)
        cmpl    %r15d, %eax
        je      .Lhsu_anext
        movl    $1, 12(%rsp)
.Lhsu_anext:
        incl    %ebp
        jmp     .Lhsu_aloop
.Lhsu_adone:
        cmpl    $0, 12(%rsp)
        je      .Lhsu_app_unchanged
        movq    HO_SCRATCH(%rbx), %r8
        leaq    (%r8, %r14, 4), %r8
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movq    24(%rsp), %rdx
        movl    %r13d, %ecx
        call    .Lho_intern
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsu_ret
.Lhsu_app_unchanged:
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsu_same
.Lhsu_pop_err:
        movq    32(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhsu_ret
.Lhsu_need_scratch:
        movq    $TC_NEED_SCRATCH, %rax
        jmp     .Lhsu_ret

.Lhsu_bvar:
#ifdef TCALC_HO_WIDE_INDICES
        movq    NODE_VAL(%rax), %rdx
        movl    0(%rsp), %ecx
        cmpq    %rcx, %rdx
        je      .Lhsu_hit
        jb      .Lhsu_same
        decq    %rdx
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
#else
        movl    NODE_VAL(%rax), %edx
        cmpl    0(%rsp), %edx
        je      .Lhsu_hit
        jb      .Lhsu_same
        decl    %edx
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        movl    %edx, %edx
#endif
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        jmp     .Lhsu_ret
.Lhsu_hit:
        movl    4(%rsp), %eax
        jmp     .Lhsu_ret

.Lhsu_lam:
#ifdef TCALC_HO_WIDE_INDICES
        cmpl    $-1, 0(%rsp)
        jne     .Lhsu_lam_index_ok
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhsu_ret
.Lhsu_lam_index_ok:
#endif
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rcx, 4), %r15d      /* body */
        /* shift repl by +1 at cutoff 0 */
        movq    %rbx, %rdi
        movl    4(%rsp), %esi
        movl    $1, %edx
        xorl    %ecx, %ecx
        movl    8(%rsp), %r8d
        incl    %r8d
        call    .Lho_shift_bvar_rec
        testq   %rax, %rax
        js      .Lhsu_ret
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    0(%rsp), %edx
        incl    %edx
        movl    %eax, %ecx
        movl    8(%rsp), %r8d
        incl    %r8d
        call    .Lho_subst_bvar_rec
        testq   %rax, %rax
        js      .Lhsu_ret
        cmpl    %r15d, %eax
        je      .Lhsu_same
        movl    %eax, 12(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_LAM, %esi
        xorl    %edx, %edx
        movl    $1, %ecx
        leaq    12(%rsp), %r8
        call    .Lho_intern
        jmp     .Lhsu_ret

.Lhsu_same:
        movl    %r12d, %eax
.Lhsu_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhsu_depth:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * 4. tcalc_x86_ho_beta_reduce(ho [%rdi], fn [%esi], args [%rdx],            *
 *                             nargs [%ecx]) -> %rax                         *
 *    Beta-reduces LAM heads and flattens nested (@apply ...) applications.  *
 * ========================================================================= */
        .globl  tcalc_x86_ho_beta_reduce
        .type   tcalc_x86_ho_beta_reduce, @function
tcalc_x86_ho_beta_reduce:
.Lho_beta_reduce:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=saved_sp */
        movq    %rdi, %rbx                  /* ho */
        movl    %esi, %r12d                 /* cur */
        movq    %rdx, %r13                  /* args */
        movl    %ecx, %r14d                 /* nargs */
        xorl    %ebp, %ebp                  /* pos = 0 */

.Lhbr_loop:
        cmpl    %r14d, %ebp
        jae     .Lhbr_done_all
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        cmpb    $KIND_LAM, NODE_KIND(%rax)
        jne     .Lhbr_rem
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rcx, 4), %esi       /* body */
        movl    (%r13, %rbp, 4), %ecx       /* args[pos] */
        movq    %rbx, %rdi
        xorl    %edx, %edx                  /* idx = 0 */
        xorl    %r8d, %r8d
        call    .Lho_subst_bvar_rec
        testq   %rax, %rax
        js      .Lhbr_ret
        movl    %eax, %r12d
        incl    %ebp
        jmp     .Lhbr_loop

.Lhbr_done_all:
        movl    %r12d, %eax
        jmp     .Lhbr_ret

.Lhbr_rem:
        /* Remaining rem = nargs - pos > 0. Check if cur is (@apply ...). */
        movl    %r14d, %r15d
        subl    %ebp, %r15d                 /* rem */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        cmpb    $KIND_APP, NODE_KIND(%r8)
        jne     .Lhbr_plain
        movq    NODE_VAL(%r8), %rsi
        movq    %rbx, %rdi
        call    .Lho_is_apply
        testl   %eax, %eax
        jz      .Lhbr_plain
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        movl    NODE_NARGS(%r8), %ecx       /* prev */
        testl   %ecx, %ecx
        jz      .Lhbr_plain

        /* Flatten: total = prev + rem */
        leal    (%rcx, %r15), %edx          /* total */
        cmpl    $(HO_MAX_ARITY + 1), %edx
        ja      .Lhbr_host
        movq    HO_APPLY_SYMS(%rbx), %rax
        testq   %rax, %rax
        jz      .Lhbr_host
        movl    (%rax, %rdx, 4), %r9d       /* sym */
        cmpl    $TR_NIL, %r9d
        je      .Lhbr_host

        movq    HO_SP(%rbx), %r10
        movq    %r10, 0(%rsp)
        leaq    (%r10, %rdx), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhbr_scratch
        movq    %rax, HO_SP(%rbx)
        movq    HO_SCRATCH(%rbx), %r11
        leaq    (%r11, %r10, 4), %r11       /* dst */
        movl    NODE_ARGS(%r8), %eax
        movq    VM_ARGV(%rbx), %rsi
        xorl    %edi, %edi
.Lhbr_cp1:
        leal    (%rax, %rdi), %r10d
        movl    (%rsi, %r10, 4), %r10d
        movl    %r10d, (%r11, %rdi, 4)
        incl    %edi
        cmpl    %ecx, %edi
        jb      .Lhbr_cp1
        xorl    %edi, %edi
.Lhbr_cp2:
        leal    (%rbp, %rdi), %eax
        movl    (%r13, %rax, 4), %eax
        leal    (%rcx, %rdi), %r10d
        movl    %eax, (%r11, %r10, 4)
        incl    %edi
        cmpl    %r15d, %edi
        jb      .Lhbr_cp2

        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    %edx, %ecx                  /* total */
        movl    %r9d, %edx                  /* sym (zero-ext to rdx) */
        movq    %r11, %r8
        call    .Lho_intern
        movq    0(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhbr_ret

.Lhbr_plain:
        /* total = 1 + rem */
        leal    1(%r15), %edx               /* total */
        cmpl    $(HO_MAX_ARITY + 1), %edx
        ja      .Lhbr_host
        movq    HO_APPLY_SYMS(%rbx), %rax
        testq   %rax, %rax
        jz      .Lhbr_host
        movl    (%rax, %rdx, 4), %r9d       /* sym */
        cmpl    $TR_NIL, %r9d
        je      .Lhbr_host

        movq    HO_SP(%rbx), %r10
        movq    %r10, 0(%rsp)
        leaq    (%r10, %rdx), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhbr_scratch
        movq    %rax, HO_SP(%rbx)
        movq    HO_SCRATCH(%rbx), %r11
        leaq    (%r11, %r10, 4), %r11
        movl    %r12d, 0(%r11)
        xorl    %edi, %edi
.Lhbr_cp3:
        leal    (%rbp, %rdi), %eax
        movl    (%r13, %rax, 4), %eax
        movl    %eax, 4(%r11, %rdi, 4)
        incl    %edi
        cmpl    %r15d, %edi
        jb      .Lhbr_cp3

        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    %edx, %ecx                  /* total */
        movl    %r9d, %edx                  /* sym */
        movq    %r11, %r8
        call    .Lho_intern
        movq    0(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhbr_ret

.Lhbr_scratch:
        movq    $TC_NEED_SCRATCH, %rax
        jmp     .Lhbr_ret
.Lhbr_host:
        movq    $TC_NEEDS_HOST, %rax
.Lhbr_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 5. tcalc_x86_ho_deref(ho [%rdi], term [%esi]) -> %rax                     *
 *    Weak-head normalizes bindings, @apply beta/flatten, and pair beta.     *
 * ========================================================================= */
        .globl  tcalc_x86_ho_deref
        .type   tcalc_x86_ho_deref, @function
tcalc_x86_ho_deref:
        xorl    %edx, %edx
.Lho_deref_rec:
        cmpl    HO_DEPTH_LIM(%rdi), %edx
        ja      .Lhd_host
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=depth, [rsp+8]=saved_sp */
        movq    %rdi, %rbx                  /* ho */
        movl    %esi, %r12d                 /* t */
        movl    %edx, 0(%rsp)               /* depth */
#ifdef TCALC_HO_WIDE_INDICES
        movq    $0, 16(%rsp)                /* [rsp+16]=steps of redexes in this deref */
#endif

.Lhd_loop:
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r13
        shlq    $3, %r13
        addq    VM_NODES(%rbx), %r13        /* &nodes[t] */
        movzbl  NODE_KIND(%r13), %ecx
        cmpl    $KIND_VAR, %ecx
        je      .Lhd_var
        cmpl    $KIND_LOCAL, %ecx
        je      .Lhd_local
        cmpl    $KIND_APP, %ecx
        jne     .Lhd_done

        /* Check (@apply fn args...) including 1-arg 0-ary Miller hole (@apply fn) */
        movl    NODE_NARGS(%r13), %r14d
        cmpl    $1, %r14d
        jb      .Lhd_chk_pair
        movq    NODE_VAL(%r13), %rsi
        movq    %rbx, %rdi
        call    .Lho_is_apply
        testl   %eax, %eax
        jz      .Lhd_chk_pair

        movl    NODE_ARGS(%r13), %ebp
        movq    VM_ARGV(%rbx), %rax
        movl    (%rax, %rbp, 4), %r15d      /* arg0 */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    0(%rsp), %edx
        incl    %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhd_ret
        movl    %eax, %edx                  /* fn' */
        /* Re-fetch &nodes[fn'] */
        leaq    (%rdx, %rdx, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpl    $1, %r14d
        jne     .Lhd_apply_ge2
        /* 1-arg (@apply fn'): collapses to fn' once fn' is non-var */
        cmpb    $KIND_VAR, NODE_KIND(%rcx)
        je      .Lhd_chk_fn_chg
        cmpb    $KIND_LOCAL, NODE_KIND(%rcx)
        je      .Lhd_chk_fn_chg
        movl    %edx, %r12d
        jmp     .Lhd_loop
.Lhd_apply_ge2:
        cmpb    $KIND_LAM, NODE_KIND(%rcx)
        je      .Lhd_do_beta
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Lhd_chk_fn_chg
        cmpl    $0, NODE_NARGS(%rcx)
        je      .Lhd_chk_fn_chg
        movq    NODE_VAL(%rcx), %rsi
        movq    %rbx, %rdi
        pushq   %rdx
        subq    $8, %rsp
        call    .Lho_is_apply
        addq    $8, %rsp
        popq    %rdx
        testl   %eax, %eax
        jnz     .Lhd_do_beta
.Lhd_chk_fn_chg:
        cmpl    %r15d, %edx
        je      .Lhd_done
        /* Rebuild (@apply fn' args[1..nargs-1]) via scratch */
        movq    HO_SP(%rbx), %r8
        movq    %r8, 8(%rsp)
        leaq    (%r8, %r14), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhd_scratch
        movq    %rax, HO_SP(%rbx)
        movq    HO_SCRATCH(%rbx), %r9
        leaq    (%r9, %r8, 4), %r9
        movl    %edx, 0(%r9)
        movq    VM_ARGV(%rbx), %r10
        movl    $1, %ecx
.Lhd_rb_cp:
        cmpl    %r14d, %ecx
        jae     .Lhd_rb_done
        leal    (%rbp, %rcx), %eax
        movl    (%r10, %rax, 4), %eax
        movl    %eax, (%r9, %rcx, 4)
        incl    %ecx
        jmp     .Lhd_rb_cp
.Lhd_rb_done:
        /* Recompute &nodes[t] to read val */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movq    NODE_VAL(%rax), %rdx
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    %r14d, %ecx
        movq    %r9, %r8
        call    .Lho_intern
        movq    8(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhd_ret

.Lhd_do_beta:
        /* Copy args[1..nargs-1] to scratch, call beta_reduce(ho, fn', buf, nargs-1) */
        movl    %r14d, %ecx
        decl    %ecx                        /* na = nargs - 1 */
        movq    HO_SP(%rbx), %r8
        movq    %r8, 8(%rsp)
        leaq    (%r8, %rcx), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhd_scratch
        movq    %rax, HO_SP(%rbx)
        movq    HO_SCRATCH(%rbx), %r9
        leaq    (%r9, %r8, 4), %r9
        movq    VM_ARGV(%rbx), %r10
        xorl    %esi, %esi
.Lhd_bt_cp:
        leal    1(%rbp, %rsi), %eax
        movl    (%r10, %rax, 4), %eax
        movl    %eax, (%r9, %rsi, 4)
        incl    %esi
        cmpl    %ecx, %esi
        jb      .Lhd_bt_cp
        movq    %rbx, %rdi
        movl    %edx, %esi                  /* fn' */
        movq    %r9, %rdx                   /* buf */
        /* %ecx = na */
        call    .Lho_beta_reduce
        movq    8(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        testq   %rax, %rax
        js      .Lhd_ret
        cmpl    %r12d, %eax
#ifdef TCALC_HO_WIDE_INDICES
        /* a redex that steps to itself never ends: its steps are exhausted, it is no value
         * (w11 R6-1, 2026-12-05) */
        je      .Lhd_steps_out
#else
        je      .Lhd_done
#endif
        movl    %eax, %r12d
#ifdef TCALC_HO_WIDE_INDICES
        /* each step of a redex counts against the budget, and the steps are bounded, as in the
         * host's deref (TR_DEREF_STEPS; w11 R5-7, 2026-12-05) */
        incq    16(%rsp)
        cmpq    $10000000, 16(%rsp)
        ja      .Lhd_steps_out
        movq    %rbx, %rdi
        call    .Lho_fuel_tick
        testq   %rax, %rax
        js      .Lhd_ret
#endif
        jmp     .Lhd_loop

.Lhd_chk_pair:
        cmpl    $0, HO_PAIR_ETA_EN(%rbx)
        je      .Lhd_done
        cmpl    $1, %r14d
        jne     .Lhd_done
        movq    NODE_VAL(%r13), %r15
        movl    HO_FST_SYM(%rbx), %eax
        cmpl    %eax, %r15d
        je      .Lhd_pair_proj
        movl    HO_SND_SYM(%rbx), %eax
        cmpl    %eax, %r15d
        jne     .Lhd_done
.Lhd_pair_proj:
        cmpl    $TR_NIL, HO_PAIR_SYM(%rbx)
        je      .Lhd_done
        movl    NODE_ARGS(%r13), %ecx
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rcx, 4), %esi
        movq    %rbx, %rdi
        movl    0(%rsp), %edx
        incl    %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhd_ret
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Lhd_done
        cmpl    $2, NODE_NARGS(%rcx)
        jne     .Lhd_done
        movl    HO_PAIR_SYM(%rbx), %edx
        cmpq    %rdx, NODE_VAL(%rcx)
        jne     .Lhd_done
        movl    NODE_ARGS(%rcx), %eax
        cmpl    HO_SND_SYM(%rbx), %r15d
        jne     .Lhd_take0
        incl    %eax
.Lhd_take0:
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rax, 4), %r12d
        jmp     .Lhd_loop

.Lhd_var:
        movq    NODE_VAL(%r13), %rdx
        movl    VM_CAPBIND(%rbx), %ecx
        cmpq    %rcx, %rdx
        jae     .Lhd_done
        movq    VM_BIND(%rbx), %rcx
        movl    (%rcx, %rdx, 4), %eax
        testl   %eax, %eax
        jz      .Lhd_done
        movl    %eax, %r12d
        jmp     .Lhd_loop

.Lhd_local:
        movq    NODE_VAL(%r13), %rdx
        movl    VM_CAPENV(%rbx), %ecx
        cmpq    %rcx, %rdx
        jae     .Lhd_done
        movq    VM_ENV(%rbx), %rcx
        movl    (%rcx, %rdx, 4), %eax
        testl   %eax, %eax
        jz      .Lhd_done
        movl    %eax, %r12d
        jmp     .Lhd_loop

.Lhd_done:
        movl    %r12d, %eax
        jmp     .Lhd_ret
#ifdef TCALC_HO_WIDE_INDICES
.Lhd_steps_out:
        movq    $TC_BUDGET, %rax
        jmp     .Lhd_ret
#endif
.Lhd_scratch:
        movq    $TC_NEED_SCRATCH, %rax
.Lhd_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhd_host:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * 6. tcalc_x86_ho_same(ho [%rdi], a [%esi], b [%edx]) -> %rax               *
 *    Alpha-beta-eta + pair-beta-eta equivalence check under current state.  *
 * ========================================================================= */
        .globl  tcalc_x86_ho_same
        .type   tcalc_x86_ho_same, @function
tcalc_x86_ho_same:
        xorl    %ecx, %ecx
.Lho_same_rec:
        /* (ho=%rdi, a=%esi, b=%edx, depth=%ecx) */
        cmpl    HO_DEPTH_LIM(%rdi), %ecx
        ja      .Lhsm_host
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=depth, [rsp+4]=tmp1, [rsp+8]=tmp2 */
        movq    %rdi, %rbx
        movl    %esi, %r12d
        movl    %edx, %r13d
        movl    %ecx, 0(%rsp)

        movq    %rbx, %rdi
        call    .Lho_fuel_tick
        testq   %rax, %rax
        js      .Lhsm_ret

        movq    %rbx, %rdi
        movl    %r12d, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %r12d

        movq    %rbx, %rdi
        movl    %r13d, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %r13d

        cmpl    %r13d, %r12d
        je      .Lhsm_true

        /* Fetch &nodes[x] -> r14, &nodes[y] -> r15 */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_NODES(%rbx), %r15

        movzbl  NODE_KIND(%r14), %eax
        movzbl  NODE_KIND(%r15), %edx

        /* LAM vs LAM */
        cmpl    $KIND_LAM, %eax
        jne     .Lhsm_chk_eta_r
        cmpl    $KIND_LAM, %edx
        jne     .Lhsm_chk_eta_l
        movl    NODE_ARGS(%r14), %ecx
        movl    NODE_ARGS(%r15), %edx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi
        movl    (%r8, %rdx, 4), %edx
        movq    %rbx, %rdi
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_same_rec
        jmp     .Lhsm_ret

.Lhsm_chk_eta_l:
        /* x is LAM, y is not LAM: if eta_enabled, compare body(x) vs (@apply shift(y,1,0) ^0) */
        cmpl    $0, HO_ETA_EN(%rbx)
        je      .Lhsm_false
        /* shift y by +1 at cutoff 0 */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    $1, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_shift_bvar_rec
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %ebp                  /* y_sh */
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        xorl    %edx, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, 4(%rsp)               /* bv0 */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        leaq    4(%rsp), %rdx
        movl    $1, %ecx
        call    .Lho_beta_reduce
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %edx                  /* expanded y */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi        /* body(x) */
        movq    %rbx, %rdi
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_same_rec
        jmp     .Lhsm_ret

.Lhsm_chk_eta_r:
        cmpl    $KIND_LAM, %edx
        jne     .Lhsm_chk_pair
        cmpl    $0, HO_ETA_EN(%rbx)
        je      .Lhsm_false
        /* Symmetric: swap (x, y) */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        movl    0(%rsp), %ecx
        call    .Lho_same_rec
        jmp     .Lhsm_ret

.Lhsm_chk_pair:
        cmpl    $0, HO_PAIR_ETA_EN(%rbx)
        je      .Lhsm_app
        movl    HO_PAIR_SYM(%rbx), %ecx
        cmpl    $TR_NIL, %ecx
        je      .Lhsm_app
        cmpl    $TR_NIL, HO_FST_SYM(%rbx)
        je      .Lhsm_app
        cmpl    $TR_NIL, HO_SND_SYM(%rbx)
        je      .Lhsm_app
        /* Is x a pair? */
        cmpl    $KIND_APP, %eax
        jne     .Lhsm_chk_pair_r
        cmpl    $2, NODE_NARGS(%r14)
        jne     .Lhsm_chk_pair_r
        cmpq    %rcx, NODE_VAL(%r14)
        jne     .Lhsm_chk_pair_r
        /* Is y also a pair? If so, fall through to normal APP comparison */
        cmpl    $KIND_APP, %edx
        jne     .Lhsm_pair_l
        cmpl    $2, NODE_NARGS(%r15)
        jne     .Lhsm_pair_l
        cmpq    %rcx, NODE_VAL(%r15)
        je      .Lhsm_app
.Lhsm_pair_l:
        /* Compare x0 vs fst(y) and x1 vs snd(y) */
        movl    %r13d, 4(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    HO_FST_SYM(%rbx), %edx
        movl    $1, %ecx
        leaq    4(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %ebp                  /* fst(y) */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi        /* x0 */
        movq    %rbx, %rdi
        movl    %ebp, %edx
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_same_rec
        cmpq    $TC_TRUE, %rax
        jne     .Lhsm_ret
        /* Now x1 vs snd(y) */
        movl    %r13d, 4(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    HO_SND_SYM(%rbx), %edx
        movl    $1, %ecx
        leaq    4(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhsm_ret
        movl    %eax, %ebp                  /* snd(y) */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    4(%r8, %rcx, 4), %esi       /* x1 */
        movq    %rbx, %rdi
        movl    %ebp, %edx
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_same_rec
        jmp     .Lhsm_ret

.Lhsm_chk_pair_r:
        cmpl    $KIND_APP, %edx
        jne     .Lhsm_app
        cmpl    $2, NODE_NARGS(%r15)
        jne     .Lhsm_app
        cmpq    %rcx, NODE_VAL(%r15)
        jne     .Lhsm_app
        /* Symmetric: swap (x, y) */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        movl    0(%rsp), %ecx
        call    .Lho_same_rec
        jmp     .Lhsm_ret

.Lhsm_app:
        cmpl    $KIND_APP, %eax
        jne     .Lhsm_false
        cmpl    $KIND_APP, %edx
        jne     .Lhsm_false
        movq    NODE_VAL(%r14), %rcx
        cmpq    NODE_VAL(%r15), %rcx
        jne     .Lhsm_false
        movl    NODE_NARGS(%r14), %ebp      /* nargs */
        cmpl    NODE_NARGS(%r15), %ebp
        jne     .Lhsm_false
        movl    NODE_ARGS(%r14), %eax
        movl    %eax, 4(%rsp)               /* args_x */
        movl    NODE_ARGS(%r15), %eax
        movl    %eax, 8(%rsp)               /* args_y */
        xorl    %r14d, %r14d                /* i = 0 */
.Lhsm_aloop:
        cmpl    %ebp, %r14d
        jae     .Lhsm_true
        movq    VM_ARGV(%rbx), %r8
        movl    4(%rsp), %eax
        addl    %r14d, %eax
        movl    (%r8, %rax, 4), %esi
        movl    8(%rsp), %eax
        addl    %r14d, %eax
        movl    (%r8, %rax, 4), %edx
        movq    %rbx, %rdi
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_same_rec
        cmpq    $TC_TRUE, %rax
        jne     .Lhsm_ret
        incl    %r14d
        jmp     .Lhsm_aloop

.Lhsm_true:
        movq    $TC_TRUE, %rax
        jmp     .Lhsm_ret
.Lhsm_false:
        movq    $TC_FALSE, %rax
.Lhsm_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhsm_host:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * Internal Miller helpers:                                                  *
 *   .Lho_as_miller_flex(ho, depth, term, ys_buf[32]) -> (%rax=fn, %rdx=ar)  *
 *   .Lho_occurs_pair_mode(ho, var_term, term, depth) -> 0 none,1 guard,2 br *
 *   .Lho_wrap_lams(ho, count, body) -> %rax                                 *
 *   .Lho_build_proj(ho, head, arity, bvars_arr, nb) -> %rax                 *
 *   .Lho_prune_rename(ho, ctx_ptr, extra, term) -> %rax                     *
 * ========================================================================= */

/* .Lho_as_miller_flex(ho [%rdi], depth [%esi], term [%edx], ys_buf [%rcx])
 *   Returns %rax = fn_var_term (0 if not Miller flex, <0 on error), %rdx = arity (0..32). */
.Lho_as_miller_flex:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=depth, [rsp+8]=ys_buf, [rsp+16]=args_off */
        movq    %rdi, %rbx
        movl    %esi, 0(%rsp)
        movl    %edx, %r12d                 /* term (assumed deref'd) */
        movq    %rcx, 8(%rsp)

        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r13
        shlq    $3, %r13
        addq    VM_NODES(%rbx), %r13
        movzbl  NODE_KIND(%r13), %eax
        cmpl    $KIND_VAR, %eax
        je      .Lhmf_bare
        cmpl    $KIND_LOCAL, %eax
        je      .Lhmf_bare

        cmpl    $KIND_APP, %eax
        jne     .Lhmf_no
        movl    NODE_NARGS(%r13), %r14d
        cmpl    $1, %r14d
        jb      .Lhmf_no
        decl    %r14d                       /* arity = nargs - 1 (0 for 1-arg Miller hole) */
        cmpl    $HO_MAX_ARITY, %r14d
        ja      .Lhmf_no
        movq    NODE_VAL(%r13), %rsi
        movq    %rbx, %rdi
        call    .Lho_is_apply
        testl   %eax, %eax
        jz      .Lhmf_no

        /* deref arg0 (head) */
        movl    NODE_ARGS(%r13), %eax
        movl    %eax, 16(%rsp)
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhmf_ret_err
        movl    %eax, %r15d                 /* fn */
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_KIND(%rcx), %eax
        cmpl    $KIND_VAR, %eax
        je      .Lhmf_chk_args
        cmpl    $KIND_LOCAL, %eax
        jne     .Lhmf_no

.Lhmf_chk_args:
        xorl    %ebp, %ebp                  /* i = 0 */
.Lhmf_aloop:
        cmpl    %r14d, %ebp
        jae     .Lhmf_ok
        movl    16(%rsp), %eax
        leal    1(%rax, %rbp), %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhmf_ret_err
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
#ifdef TCALC_HO_WIDE_INDICES
        cmpb    $KIND_NAME, NODE_KIND(%rcx)  /* a name argument: the host solves the pattern (closing) */
        je      .Lhmf_host
#endif
        cmpb    $KIND_BVAR, NODE_KIND(%rcx)
        jne     .Lhmf_no
        movq    NODE_VAL(%rcx), %rax
        movl    0(%rsp), %edx               /* depth */
        cmpq    %rdx, %rax
        jae     .Lhmf_no
        /* distinct check against ys[0..i-1] */
        movq    8(%rsp), %rcx
        xorl    %edx, %edx
.Lhmf_dup:
        cmpl    %ebp, %edx
        jae     .Lhmf_store
        cmpl    (%rcx, %rdx, 4), %eax
        je      .Lhmf_no
        incl    %edx
        jmp     .Lhmf_dup
.Lhmf_store:
        movl    %eax, (%rcx, %rbp, 4)
        incl    %ebp
        jmp     .Lhmf_aloop

.Lhmf_ok:
        movl    %r15d, %eax
        movl    %r14d, %edx
        movl    $1, %ecx                    /* is_miller = 1 */
        jmp     .Lhmf_ret
.Lhmf_bare:
        movl    %r12d, %eax
        xorl    %edx, %edx
        xorl    %ecx, %ecx                  /* is_miller = 0 (body variable) */
        jmp     .Lhmf_ret
.Lhmf_no:
        xorl    %eax, %eax
        xorl    %edx, %edx
        xorl    %ecx, %ecx
        jmp     .Lhmf_ret
#ifdef TCALC_HO_WIDE_INDICES
.Lhmf_host:
        movq    $TC_NEEDS_HOST, %rax
#endif
.Lhmf_ret_err:
        xorl    %edx, %edx
        xorl    %ecx, %ecx
.Lhmf_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* .Lho_occurs_pair_mode(ho [%rdi], var_term [%esi], term [%edx], depth [%ecx]) -> %rax
 *   Returns: 0 = does not occur, 1 = occurs ONLY directly inside fst(var)/snd(var),
 *            2 = occurs bare (outside fst/snd), < 0 = error. */
.Lho_occurs_pair_mode:
        cmpl    HO_DEPTH_LIM(%rdi), %ecx
        ja      .Lhopm_host
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=depth, [rsp+4]=nargs, [rsp+8]=args_off */
        movq    %rdi, %rbx
        movl    %esi, %r12d                 /* var_term */
        movl    %ecx, 0(%rsp)

        movq    %rbx, %rdi
        movl    %edx, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhopm_ret
        movl    %eax, %r13d                 /* t */
        cmpl    %r12d, %r13d
        je      .Lhopm_bare

        leaq    (%r13, %r13, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14
        movzbl  NODE_KIND(%r14), %eax
        cmpl    $KIND_LAM, %eax
        je      .Lhopm_lam
        cmpl    $KIND_APP, %eax
        jne     .Lhopm_none

        /* Check fst(t0) / snd(t0) where deref(t0) == var_term */
        movl    NODE_NARGS(%r14), %ecx
        cmpl    $1, %ecx
        jne     .Lhopm_app_children
        movq    NODE_VAL(%r14), %rdx
        movl    HO_FST_SYM(%rbx), %eax
        cmpl    %eax, %edx
        je      .Lhopm_chk_proj
        movl    HO_SND_SYM(%rbx), %eax
        cmpl    %eax, %edx
        jne     .Lhopm_app_children
.Lhopm_chk_proj:
        movl    NODE_ARGS(%r14), %eax
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rax, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhopm_ret
        cmpl    %r12d, %eax
        je      .Lhopm_guarded
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %eax, %edx
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_occurs_pair_mode
        jmp     .Lhopm_ret

.Lhopm_app_children:
        movl    %ecx, 4(%rsp)               /* nargs */
        movl    NODE_ARGS(%r14), %eax
        movl    %eax, 8(%rsp)               /* args_off */
        xorl    %r15d, %r15d                /* best = 0 */
        xorl    %ebp, %ebp                  /* i = 0 */
.Lhopm_loop:
        cmpl    4(%rsp), %ebp
        jae     .Lhopm_done_best
        movl    8(%rsp), %eax
        addl    %ebp, %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %edx
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_occurs_pair_mode
        testq   %rax, %rax
        js      .Lhopm_ret
        cmpl    $2, %eax
        je      .Lhopm_ret                  /* bare occurrence dominates */
        cmpl    %r15d, %eax
        jbe     .Lhopm_next
        movl    %eax, %r15d
.Lhopm_next:
        incl    %ebp
        jmp     .Lhopm_loop
.Lhopm_done_best:
        movl    %r15d, %eax
        jmp     .Lhopm_ret

.Lhopm_lam:
        movl    NODE_ARGS(%r14), %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %edx
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    0(%rsp), %ecx
        incl    %ecx
        call    .Lho_occurs_pair_mode
        jmp     .Lhopm_ret

.Lhopm_none:
        xorl    %eax, %eax
        jmp     .Lhopm_ret
.Lhopm_guarded:
        movq    $1, %rax
        jmp     .Lhopm_ret
.Lhopm_bare:
        movq    $2, %rax
.Lhopm_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhopm_host:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* .Lho_wrap_lams(ho [%rdi], count [%esi], body [%edx]) -> %rax */
.Lho_wrap_lams:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        subq    $16, %rsp
        movq    %rdi, %rbx
        movl    %esi, %r12d
        movl    %edx, %r13d
.Lhwl_loop:
        testl   %r12d, %r12d
        jz      .Lhwl_done
        movl    %r13d, 0(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_LAM, %esi
        xorl    %edx, %edx
        movl    $1, %ecx
        leaq    0(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhwl_ret
        movl    %eax, %r13d
        decl    %r12d
        jmp     .Lhwl_loop
.Lhwl_done:
        movl    %r13d, %eax
.Lhwl_ret:
        addq    $16, %rsp
        popq    %r13
        popq    %r12
        popq    %rbx
        ret

/* .Lho_build_proj(ho [%rdi], head [%esi], wrap_arity [%edx], bvar_indices [%rcx], nb [%r8d]) -> %rax
 *   Builds lam^{wrap_arity} (if nb == 0 then head else (@apply head ^bvar_indices[0] ... ^bvar_indices[nb-1])). */
.Lho_build_proj:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=saved_sp */
        movq    %rdi, %rbx
        movl    %esi, %r12d                 /* head */
        movl    %edx, %r13d                 /* wrap_arity */
        movq    %rcx, %r14                  /* bvar_indices */
        movl    %r8d, %r15d                 /* nb */

        testl   %r15d, %r15d
        jz      .Lhbp_wrap
        cmpl    $HO_MAX_ARITY, %r15d
        ja      .Lhbp_host

        /* Allocate (1 + nb) u32s on ho_scratch */
        leal    1(%r15), %edx
        movq    HO_SP(%rbx), %rax
        movq    %rax, 0(%rsp)
        leaq    (%rax, %rdx), %rcx
        cmpq    HO_CAP_SCRATCH(%rbx), %rcx
        ja      .Lhbp_scratch
        movq    %rcx, HO_SP(%rbx)
        movq    HO_SCRATCH(%rbx), %rcx
        leaq    (%rcx, %rax, 4), %rcx
        movl    %r12d, 0(%rcx)
        xorl    %ebp, %ebp
.Lhbp_bloop:
        cmpl    %r15d, %ebp
        jae     .Lhbp_app
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        movl    (%r14, %rbp, 4), %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhbp_pop_err
        movq    0(%rsp), %rcx
        movq    HO_SCRATCH(%rbx), %rdx
        leaq    (%rdx, %rcx, 4), %rdx
        movl    %eax, 4(%rdx, %rbp, 4)
        incl    %ebp
        jmp     .Lhbp_bloop
.Lhbp_app:
        leal    1(%r15), %ecx               /* total = 1 + nb */
        movq    HO_APPLY_SYMS(%rbx), %rax
        testq   %rax, %rax
        jz      .Lhbp_pop_host
        movl    (%rax, %rcx, 4), %edx       /* sym */
        cmpl    $TR_NIL, %edx
        je      .Lhbp_pop_host
        movq    0(%rsp), %rax
        movq    HO_SCRATCH(%rbx), %r8
        leaq    (%r8, %rax, 4), %r8
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        call    .Lho_intern
        movq    0(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        testq   %rax, %rax
        js      .Lhbp_ret
        movl    %eax, %r12d
.Lhbp_wrap:
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        call    .Lho_wrap_lams
        jmp     .Lhbp_ret
.Lhbp_pop_host:
        movq    0(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
.Lhbp_host:
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhbp_ret
.Lhbp_pop_err:
        movq    0(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhbp_ret
.Lhbp_scratch:
        movq    $TC_NEED_SCRATCH, %rax
.Lhbp_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* .Lho_prune_rename(ho [%rdi], pctx [%rsi], extra [%edx], term [%ecx], rdepth [%r8d]) -> %rax
 *   pctx layout (24B on caller stack):
 *     +0  (u32) depth
 *     +4  (u32) arity
 *     +8  (u32) fn_var
 *     +12 (u32) fn_level
 *     +16 (u64) ys_ptr
 *   Returns renamed term >= 1, 0 on refusal (occurs/escape/level), <0 on grow/budget/host. */
.Lho_prune_rename:
        cmpl    HO_DEPTH_LIM(%rdi), %r8d
        ja      .Lhpr_host
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $312, %rsp
        /* Stack slots:
         *  [rsp+0..127]   u_buf[32]      (Miller subterm spine BVars)
         *  [rsp+128..255] kept_g[32]     (BVar indices for g's projection)
         *  [rsp+256]      extra (u32)
         *  [rsp+260]      rdepth (u32)
         *  [rsp+264]      saved_sp (u64)
         *  [rsp+272]      nargs / b (u32)
         *  [rsp+276]      args_off (u32)
         *  [rsp+280]      sym (u64)
         *  [rsp+288]      g_var (u32)
         *  [rsp+292]      nkept (u32)
         *  [rsp+296]      tmp (u32)
         */
        movq    %rdi, %rbx                  /* ho */
        movq    %rsi, %r12                  /* pctx */
        movl    %edx, 256(%rsp)             /* extra */
        movl    %r8d, 260(%rsp)             /* rdepth */

        movq    %rbx, %rdi
        movl    %ecx, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhpr_ret
        movl    %eax, %r13d                 /* t */

        /* Occurs check: t == fn_var ? */
        cmpl    8(%r12), %r13d
        je      .Lhpr_fail

        leaq    (%r13, %r13, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14        /* &nodes[t] */
        movzbl  NODE_KIND(%r14), %eax

        /* O(1) identity fast path on closed/ground subterms with no levels/vars/apply */
        cmpl    $0, HO_HAS_LEVELS(%rbx)
        jne     .Lhpr_no_fast
        testb   $(FLAG_OPEN | FLAG_HAS_APPLY), NODE_FLAGS(%r14)
        jnz     .Lhpr_no_fast
        movl    0(%r12), %ecx               /* pc->depth */
        orl     4(%r12), %ecx               /* pc->arity */
        jz      .Lhpr_ret_t
        movzwl  NODE_LOOSE_BVAR(%r14), %ecx
        cmpl    $65535, %ecx
        je      .Lhpr_no_fast
        cmpl    256(%rsp), %ecx             /* loose_bvar <= extra ? */
        jbe     .Lhpr_ret_t
.Lhpr_no_fast:

        cmpl    $KIND_NAME, %eax
        je      .Lhpr_name
        cmpl    $KIND_BVAR, %eax
        je      .Lhpr_bvar
        cmpl    $KIND_VAR, %eax
        je      .Lhpr_var
        cmpl    $KIND_LOCAL, %eax
        je      .Lhpr_var
        cmpl    $KIND_LAM, %eax
        je      .Lhpr_lam
        cmpl    $KIND_APP, %eax
        je      .Lhpr_app
        /* CODE, STRING, FRESH */
        movl    %r13d, %eax
        jmp     .Lhpr_ret

.Lhpr_name:
        movq    NODE_VAL(%r14), %rsi
        movq    %rbx, %rdi
        call    .Lho_name_level
        cmpl    12(%r12), %eax              /* name_level > fn_level ? */
        ja      .Lhpr_fail
        movl    %r13d, %eax
        jmp     .Lhpr_ret

.Lhpr_bvar:
#ifdef TCALC_HO_WIDE_INDICES
        cmpl    $0, NODE_VAL+4(%r14)         /* wide free variable renaming goes to C */
        jne     .Lhpr_host_frame
#endif
        movl    NODE_VAL(%r14), %eax        /* k */
        movl    256(%rsp), %ecx             /* extra */
        cmpl    %ecx, %eax
        jb      .Lhpr_ret_t                 /* k < extra: keep */
        subl    %ecx, %eax                  /* i = k - extra */
        movl    0(%r12), %edx               /* depth */
        cmpl    %edx, %eax
        jae     .Lhpr_bvar_outer
        /* Search ys[0..arity-1] for i */
        movl    4(%r12), %r8d               /* arity */
        movq    16(%r12), %r9               /* ys */
        xorl    %esi, %esi
.Lhpr_find_y:
        cmpl    %r8d, %esi
        jae     .Lhpr_fail                  /* bound var escape! */
        cmpl    (%r9, %rsi, 4), %eax
        je      .Lhpr_found_y
        incl    %esi
        jmp     .Lhpr_find_y
.Lhpr_found_y:
        /* mapped = extra + (arity - 1 - pos) */
        movl    %r8d, %edx
        decl    %edx
        subl    %esi, %edx
        addl    %ecx, %edx
#ifdef TCALC_HO_WIDE_INDICES
        jc      .Lhpr_host_frame
#endif
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        movl    %edx, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        jmp     .Lhpr_ret
.Lhpr_bvar_outer:
        /* mapped = k - depth + arity = (i - depth) + extra + arity */
        subl    %edx, %eax
        addl    %ecx, %eax
#ifdef TCALC_HO_WIDE_INDICES
        jc      .Lhpr_host_frame
#endif
        addl    4(%r12), %eax
#ifdef TCALC_HO_WIDE_INDICES
        jc      .Lhpr_host_frame
#endif
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        movl    %eax, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        jmp     .Lhpr_ret

.Lhpr_var:
        /* Unbound var/local != fn_var: lower if level(t) > fn_level */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        call    .Lho_var_level
        cmpl    12(%r12), %eax
        jbe     .Lhpr_ret_t
        /* Allocate fresh aux local at fn_level and bind t := z */
        movq    %rbx, %rdi
        movl    12(%r12), %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhpr_ret
        movl    %eax, %ebp                  /* z */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %ebp, %edx
        call    .Lho_bind_node
        testq   %rax, %rax
        js      .Lhpr_ret
        movl    %ebp, %eax
        jmp     .Lhpr_ret

.Lhpr_lam:
        movl    NODE_ARGS(%r14), %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %ecx
        movq    %rbx, %rdi
        movq    %r12, %rsi
        movl    256(%rsp), %edx
        incl    %edx
        movl    260(%rsp), %r8d
        incl    %r8d
        call    .Lho_prune_rename
        testq   %rax, %rax
        jle     .Lhpr_ret
        movl    %eax, 296(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_LAM, %esi
        xorl    %edx, %edx
        movl    $1, %ecx
        leaq    296(%rsp), %r8
        call    .Lho_intern
        jmp     .Lhpr_ret

.Lhpr_app:
        movl    NODE_NARGS(%r14), %eax
        movl    %eax, 272(%rsp)
        movl    NODE_ARGS(%r14), %ecx
        movl    %ecx, 276(%rsp)
        movq    NODE_VAL(%r14), %rdx
        movq    %rdx, 280(%rsp)
        testl   %eax, %eax
        jz      .Lhpr_ret_t

        /* Check Miller pruning opportunity: (@apply g u_0 .. u_{b-1}) */
        cmpl    $2, %eax
        jb      .Lhpr_app_normal
        leal    -1(%rax), %r15d             /* b = nargs - 1 */
        cmpl    $HO_MAX_ARITY, %r15d
        ja      .Lhpr_app_normal
        movq    %rbx, %rdi
        movq    %rdx, %rsi
        call    .Lho_is_apply
        testl   %eax, %eax
        jz      .Lhpr_app_normal

        /* Check if arg0 derefs to unbound var/local */
        movl    276(%rsp), %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhpr_ret
        cmpl    8(%r12), %eax               /* g == fn_var => occurs! */
        je      .Lhpr_fail
        movl    %eax, 288(%rsp)             /* g */
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_KIND(%rcx), %eax
        cmpl    $KIND_VAR, %eax
        je      .Lhpr_chk_pr_args
        cmpl    $KIND_LOCAL, %eax
        jne     .Lhpr_app_normal

.Lhpr_chk_pr_args:
        /* Check args[1..b] are distinct BVars < extra + depth */
        xorl    %ebp, %ebp                  /* j = 0 */
        movl    256(%rsp), %r14d
        addl    0(%r12), %r14d              /* limit = extra + depth */
#ifdef TCALC_HO_WIDE_INDICES
        jc      .Lhpr_host_frame
#endif
.Lhpr_pa_loop:
        cmpl    %r15d, %ebp
        jae     .Lhpr_pa_ok
        movl    276(%rsp), %eax
        leal    1(%rax, %rbp), %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhpr_ret
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
#ifdef TCALC_HO_WIDE_INDICES
        cmpb    $KIND_NAME, NODE_KIND(%rcx)  /* a name argument of an inner pattern: the host prunes it */
        je      .Lhpr_host_frame
#endif
        cmpb    $KIND_BVAR, NODE_KIND(%rcx)
        jne     .Lhpr_app_normal
        movq    NODE_VAL(%rcx), %rax
        cmpq    %r14, %rax
        jae     .Lhpr_app_normal
        xorl    %edx, %edx
.Lhpr_pa_dup:
        cmpl    %ebp, %edx
        jae     .Lhpr_pa_st
        cmpl    (%rsp, %rdx, 4), %eax
        je      .Lhpr_app_normal
        incl    %edx
        jmp     .Lhpr_pa_dup
.Lhpr_pa_st:
        movl    %eax, (%rsp, %rbp, 4)       /* u_buf[j] = u_j */
        incl    %ebp
        jmp     .Lhpr_pa_loop

.Lhpr_pa_ok:
        /* Check which u_j are kept (u_j < extra || (u_j - extra) in ys) */
        xorl    %ebp, %ebp                  /* j = 0 */
        xorl    %r14d, %r14d                /* nkept = 0 */
        movl    $0, 296(%rsp)               /* any_dropped = 0 */
.Lhpr_kp_loop:
        cmpl    %r15d, %ebp
        jae     .Lhpr_kp_done
        movl    (%rsp, %rbp, 4), %eax       /* u_j */
        movl    256(%rsp), %ecx             /* extra */
        cmpl    %ecx, %eax
        jb      .Lhpr_kp_keep
        subl    %ecx, %eax                  /* i = u_j - extra (< depth) */
        movl    4(%r12), %r8d               /* arity */
        movq    16(%r12), %r9               /* ys */
        xorl    %edx, %edx
.Lhpr_kp_find:
        cmpl    %r8d, %edx
        jae     .Lhpr_kp_drop
        cmpl    (%r9, %rdx, 4), %eax
        je      .Lhpr_kp_keep
        incl    %edx
        jmp     .Lhpr_kp_find
.Lhpr_kp_drop:
        movl    $1, 296(%rsp)
        jmp     .Lhpr_kp_next
.Lhpr_kp_keep:
        /* kept_g[nkept] = b - 1 - j */
        movl    %r15d, %eax
        decl    %eax
        subl    %ebp, %eax
        movl    %eax, 128(%rsp, %r14, 4)
        incl    %r14d
.Lhpr_kp_next:
        incl    %ebp
        jmp     .Lhpr_kp_loop

.Lhpr_kp_done:
        /* Check if pruning or level-lowering needed for g */
        movq    %rbx, %rdi
        movl    288(%rsp), %esi
        call    .Lho_var_level
        movl    %eax, %ebp                  /* lvl_g */
        cmpl    $0, 296(%rsp)               /* any_dropped? */
        jne     .Lhpr_do_prune
        cmpl    12(%r12), %ebp              /* lvl_g > fn_level? */
        jbe     .Lhpr_app_normal            /* no pruning needed */

.Lhpr_do_prune:
        /* min_lvl = min(lvl_g, fn_level) */
        cmpl    12(%r12), %ebp
        jbe     .Lhpr_ml_ok
        movl    12(%r12), %ebp
.Lhpr_ml_ok:
        movl    %r14d, 292(%rsp)            /* nkept */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhpr_ret
        movl    %eax, %ebp                  /* H */
        /* Build g_sol = lam^b (H @ kept_g[0..nkept-1]) */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        movl    %r15d, %edx                 /* b */
        leaq    128(%rsp), %rcx
        movl    292(%rsp), %r8d
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhpr_ret
        /* Bind g := g_sol */
        movq    %rbx, %rdi
        movl    288(%rsp), %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        testq   %rax, %rax
        js      .Lhpr_ret
        /* Now build mapped result = H @ mapped_kept[0..nkept-1] (0 extra lams) */
        /* Recompute mapped BVar index for each kept position */
        xorl    %edx, %edx                  /* j = 0 */
        xorl    %r14d, %r14d                /* out_k = 0 */
.Lhpr_mk_loop:
        cmpl    %r15d, %edx
        jae     .Lhpr_mk_done
        movl    (%rsp, %rdx, 4), %eax       /* u_j */
        movl    256(%rsp), %ecx             /* extra */
        cmpl    %ecx, %eax
        jb      .Lhpr_mk_put                /* mapped = u_j */
        subl    %ecx, %eax                  /* i = u_j - extra */
        movl    4(%r12), %r8d
        movq    16(%r12), %r9
        xorl    %esi, %esi
.Lhpr_mk_find:
        cmpl    %r8d, %esi
        jae     .Lhpr_mk_next
        cmpl    (%r9, %rsi, 4), %eax
        je      .Lhpr_mk_map
        incl    %esi
        jmp     .Lhpr_mk_find
.Lhpr_mk_map:
        movl    %r8d, %eax
        decl    %eax
        subl    %esi, %eax
        addl    %ecx, %eax
.Lhpr_mk_put:
        movl    %eax, 128(%rsp, %r14, 4)
        incl    %r14d
.Lhpr_mk_next:
        incl    %edx
        jmp     .Lhpr_mk_loop
.Lhpr_mk_done:
        movq    %rbx, %rdi
        movl    %ebp, %esi                  /* H */
        xorl    %edx, %edx                  /* wrap_arity = 0 */
        leaq    128(%rsp), %rcx
        movl    %r14d, %r8d
        call    .Lho_build_proj
        jmp     .Lhpr_ret

.Lhpr_app_normal:
        /* Recurse on all nargs children using ho_scratch */
        movl    272(%rsp), %r15d            /* nargs */
        movq    HO_SP(%rbx), %r14
        movq    %r14, 264(%rsp)
        leaq    (%r14, %r15), %rax
        cmpq    HO_CAP_SCRATCH(%rbx), %rax
        ja      .Lhpr_scratch
        movq    %rax, HO_SP(%rbx)
        xorl    %ebp, %ebp
.Lhpr_nloop:
        cmpl    %r15d, %ebp
        jae     .Lhpr_ndone
        movl    276(%rsp), %eax
        addl    %ebp, %eax
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %rax, 4), %ecx
        movq    %rbx, %rdi
        movq    %r12, %rsi
        movl    256(%rsp), %edx
        movl    260(%rsp), %r8d
        incl    %r8d
        call    .Lho_prune_rename
        testq   %rax, %rax
        jle     .Lhpr_pop_ret
        movq    HO_SCRATCH(%rbx), %rcx
        leaq    (%r14, %rbp), %rdx
        movl    %eax, (%rcx, %rdx, 4)
        incl    %ebp
        jmp     .Lhpr_nloop
.Lhpr_ndone:
        /* If @apply: 1-arg collapses on non-var; >=2-arg beta-reduces on LAM/@apply */
        movq    %rbx, %rdi
        movq    280(%rsp), %rsi
        call    .Lho_is_apply
        testl   %eax, %eax
        jz      .Lhpr_intern_app
        movq    HO_SCRATCH(%rbx), %r8
        leaq    (%r8, %r14, 4), %r8
        movl    0(%r8), %esi                /* child0 */
        leaq    (%rsi, %rsi, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpl    $1, %r15d
        jne     .Lhpr_apply_ge2
        cmpb    $KIND_VAR, NODE_KIND(%rcx)
        je      .Lhpr_intern_app
        cmpb    $KIND_LOCAL, NODE_KIND(%rcx)
        je      .Lhpr_intern_app
        movl    %esi, %eax
        movq    264(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhpr_ret
.Lhpr_apply_ge2:
        cmpl    $2, %r15d
        jb      .Lhpr_intern_app
        cmpb    $KIND_LAM, NODE_KIND(%rcx)
        je      .Lhpr_do_br
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Lhpr_intern_app
        pushq   %rsi
        pushq   %r8
        movq    %rbx, %rdi
        movq    NODE_VAL(%rcx), %rsi
        call    .Lho_is_apply
        popq    %r8
        popq    %rsi
        testl   %eax, %eax
        jz      .Lhpr_intern_app
.Lhpr_do_br:
        movq    %rbx, %rdi
        leaq    4(%r8), %rdx
        leal    -1(%r15), %ecx
        call    .Lho_beta_reduce
        movq    264(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhpr_ret
.Lhpr_intern_app:
        movq    HO_SCRATCH(%rbx), %r8
        leaq    (%r8, %r14, 4), %r8
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movq    280(%rsp), %rdx
        movl    %r15d, %ecx
        call    .Lho_intern
        movq    264(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhpr_ret

.Lhpr_pop_ret:
        movq    264(%rsp), %rcx
        movq    %rcx, HO_SP(%rbx)
        jmp     .Lhpr_ret
.Lhpr_scratch:
        movq    $TC_NEED_SCRATCH, %rax
        jmp     .Lhpr_ret
#ifdef TCALC_HO_WIDE_INDICES
.Lhpr_host_frame:                           /* inside the frame: unwind it before answering (w11 R5-1) */
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhpr_ret
#endif
.Lhpr_ret_t:
        movl    %r13d, %eax
        jmp     .Lhpr_ret
.Lhpr_fail:
        xorl    %eax, %eax
.Lhpr_ret:
        addq    $312, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhpr_host:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * 7. tcalc_x86_ho_unify(ho [%rdi], a [%esi], b [%edx]) -> %rax              *
 *    Full Miller pattern unification + scope levels + beta-eta + pair-eta.  *
 *    Transactionally rolls back trail/ho_top/ho_sp on failure or grow.      *
 * ========================================================================= */
        .globl  tcalc_x86_ho_unify
        .type   tcalc_x86_ho_unify, @function
tcalc_x86_ho_unify:
.Lho_unify:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        pushq   %r14
        subq    $8, %rsp                    /* 4 pushes + 8 = 40 -> rsp 16B aligned */
        movq    %rdi, %rbx
        movq    VM_NTRAIL(%rbx), %r12       /* entry_mark */
        movl    HO_HO_TOP(%rbx), %r13d      /* entry_ho_top */
        movq    HO_SP(%rbx), %r14           /* entry_sp */
        xorl    %ecx, %ecx                  /* depth = 0 */
        xorl    %r8d, %r8d                  /* rdepth = 0 */
        call    .Lho_unify_rec
        cmpq    $TC_TRUE, %rax
        je      .Lhu_ok
        movq    %r14, HO_SP(%rbx)
        pushq   %rax
        subq    $8, %rsp
        movq    %rbx, %rdi
        movq    %r12, %rsi
        movl    %r13d, %edx
        call    .Lho_undo
        addq    $8, %rsp
        popq    %rax
.Lhu_ok:
        addq    $8, %rsp
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbx
        ret

/* .Lho_unify_rec(ho [%rdi], a [%esi], b [%edx], depth [%ecx], rdepth [%r8d]) -> %rax */
.Lho_unify_rec:
        cmpl    HO_DEPTH_LIM(%rdi), %r8d
        ja      .Lhur_host
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $584, %rsp
        /* Stack layout (584 bytes; 6 pushes + 584 = 632 -> 8+632 = 640 = 16*40):
         *  [rsp+0..127]   ys[32]
         *  [rsp+128..255] zs[32]
         *  [rsp+256..383] p1[32]   (bvar proj indices for fn1)
         *  [rsp+384..511] p2[32]   (bvar proj indices for fn2)
         *  [rsp+512..535] pctx (24B): depth, arity, fn_var, fn_level, ys_ptr
         *  [rsp+536]      depth (u32)
         *  [rsp+540]      rdepth (u32)
         *  [rsp+544]      fn1 (u32)
         *  [rsp+548]      ar1 (u32)
         *  [rsp+552]      fn2 (u32)
         *  [rsp+556]      ar2 (u32)
         *  [rsp+560]      tmp0 (u32)
         *  [rsp+564]      tmp1 (u32)
         *  [rsp+568]      m1 (u32, 1=Miller, 0=body var)
         *  [rsp+572]      m2 (u32, 1=Miller, 0=body var)
         */
        movq    %rdi, %rbx
        movl    %esi, %r12d                 /* a */
        movl    %edx, %r13d                 /* b */
        movl    %ecx, 536(%rsp)             /* depth */
        movl    %r8d, 540(%rsp)             /* rdepth */

        movq    %rbx, %rdi
        call    .Lho_fuel_tick
        testq   %rax, %rax
        js      .Lhur_ret

        movq    %rbx, %rdi
        movl    %r12d, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %r12d                 /* x */

        movq    %rbx, %rdi
        movl    %r13d, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %r13d                 /* y */

        cmpl    %r13d, %r12d
        je      .Lhur_true

        /* Under eta or pair_eta, check alpha-beta-eta equivalence first (avoids false occurs) */
        movl    HO_ETA_EN(%rbx), %eax
        orl     HO_PAIR_ETA_EN(%rbx), %eax
        jz      .Lhur_classify
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        xorl    %ecx, %ecx
        call    .Lho_same_rec
        testq   %rax, %rax
        js      .Lhur_ret
        cmpq    $TC_TRUE, %rax
        je      .Lhur_true

.Lhur_classify:
        /* Check Miller flex on both sides */
        movq    %rbx, %rdi
        movl    536(%rsp), %esi
        movl    %r12d, %edx
        leaq    0(%rsp), %rcx
        call    .Lho_as_miller_flex
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, 544(%rsp)             /* fn1 */
        movl    %edx, 548(%rsp)             /* ar1 */
        movl    %ecx, 568(%rsp)             /* m1 */

        movq    %rbx, %rdi
        movl    536(%rsp), %esi
        movl    %r13d, %edx
        leaq    128(%rsp), %rcx
        call    .Lho_as_miller_flex
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, 552(%rsp)             /* fn2 */
        movl    %edx, 556(%rsp)             /* ar2 */
        movl    %ecx, 572(%rsp)             /* m2 */

        movl    544(%rsp), %r14d            /* fn1 */
        movl    552(%rsp), %r15d            /* fn2 */
        testl   %r14d, %r14d
        jz      .Lhur_chk_rflex
        testl   %r15d, %r15d
        jz      .Lhur_lflex_rigid
        /* Only flex-flex intersect when m1 == m2; otherwise bind bare body var to Miller spine */
        movl    568(%rsp), %eax
        cmpl    572(%rsp), %eax
        je      .Lhur_both_flex
        testl   %eax, %eax
        jz      .Lhur_lflex_rigid
        jmp     .Lhur_swap_lr
.Lhur_both_flex:

        /* ---- FLEX-FLEX ---- */
        cmpl    %r15d, %r14d
        je      .Lhur_ff_same

        /* ---- FLEX-FLEX DISTINCT HEAD (Wide-Miller) ---- */
        /* Check zs subset ys -> r8d (1/0) and ys subset zs -> r9d (1/0) */
        movl    548(%rsp), %ecx             /* ar1 */
        movl    556(%rsp), %edx             /* ar2 */
        /* zs subset ys? */
        movl    $1, %r8d
        xorl    %esi, %esi                  /* j = 0 */
.Lhur_zs_in_ys:
        cmpl    %edx, %esi
        jae     .Lhur_zs_done
        movl    128(%rsp, %rsi, 4), %eax    /* zs[j] */
        xorl    %edi, %edi
.Lhur_z_scan:
        cmpl    %ecx, %edi
        jae     .Lhur_z_miss
        cmpl    0(%rsp, %rdi, 4), %eax
        je      .Lhur_z_hit
        incl    %edi
        jmp     .Lhur_z_scan
.Lhur_z_hit:
        /* p1[j] = ar1 - 1 - pos_y */
        movl    %ecx, %eax
        decl    %eax
        subl    %edi, %eax
        movl    %eax, 256(%rsp, %rsi, 4)
        incl    %esi
        jmp     .Lhur_zs_in_ys
.Lhur_z_miss:
        xorl    %r8d, %r8d
.Lhur_zs_done:
        /* ys subset zs? */
        movl    $1, %r9d
        xorl    %esi, %esi                  /* i = 0 */
.Lhur_ys_in_zs:
        cmpl    %ecx, %esi
        jae     .Lhur_ys_done
        movl    0(%rsp, %rsi, 4), %eax      /* ys[i] */
        xorl    %edi, %edi
.Lhur_y_scan:
        cmpl    %edx, %edi
        jae     .Lhur_y_miss
        cmpl    128(%rsp, %rdi, 4), %eax
        je      .Lhur_y_hit
        incl    %edi
        jmp     .Lhur_y_scan
.Lhur_y_hit:
        /* p2[i] = ar2 - 1 - pos_z */
        movl    %edx, %eax
        decl    %eax
        subl    %edi, %eax
        movl    %eax, 384(%rsp, %rsi, 4)
        incl    %esi
        jmp     .Lhur_ys_in_zs
.Lhur_y_miss:
        xorl    %r9d, %r9d
.Lhur_ys_done:
        /* Query L1 = level(fn1), L2 = level(fn2) */
        movl    %r8d, 560(%rsp)             /* zs_sub_ys */
        movl    %r9d, 564(%rsp)             /* ys_sub_zs */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        call    .Lho_var_level
        movl    %eax, %ebp                  /* L1 */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        call    .Lho_var_level              /* L2 in %eax */
        movl    560(%rsp), %r8d
        movl    564(%rsp), %r9d

        /* Can we bind fn1 directly? (zs_sub_ys && L2 <= L1) */
        /* Can we bind fn2 directly? (ys_sub_zs && L1 <= L2) */
        xorl    %ecx, %ecx                  /* can1 */
        testl   %r8d, %r8d
        jz      .Lhur_chk_c2
        cmpl    %ebp, %eax                  /* L2 <= L1? */
        ja      .Lhur_chk_c2
        movl    $1, %ecx
.Lhur_chk_c2:
        xorl    %edx, %edx                  /* can2 */
        testl   %r9d, %r9d
        jz      .Lhur_decide_ff
        cmpl    %eax, %ebp                  /* L1 <= L2? */
        ja      .Lhur_decide_ff
        movl    $1, %edx
.Lhur_decide_ff:
        testl   %ecx, %ecx
        jz      .Lhur_ff_try2
        testl   %edx, %edx
        jz      .Lhur_ff_bind1
        /* Both possible (L1 == L2 and ys, zs are permutations): use bind_first(fn1, fn2) */
        pushq   %rax
        subq    $8, %rsp
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %r15d, %edx
        call    .Lho_bind_first
        addq    $8, %rsp
        popq    %rdx                        /* L2 */
        testl   %eax, %eax
        jnz     .Lhur_ff_bind1
        jmp     .Lhur_ff_bind2
.Lhur_ff_try2:
        testl   %edx, %edx
        jnz     .Lhur_ff_bind2
#ifdef TCALC_HO_WIDE_INDICES
        /* V2: two applied unknowns whose spines are not one within the other, an intersection, are
         * solved by the host (the V1 image's intersection answered where the host does not) */
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhur_ret
#endif

        /* General intersection W = [y in ys | y in zs], fresh H at min(L1, L2) */
        cmpl    %ebp, %eax
        jae     .Lhur_min_l1
        movl    %eax, %ebp                  /* min_lvl = L2 */
.Lhur_min_l1:
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %ebp                  /* H */

        movl    548(%rsp), %ecx             /* ar1 */
        movl    556(%rsp), %edx             /* ar2 */
        xorl    %esi, %esi                  /* i = 0 */
        xorl    %r10d, %r10d                /* nw = 0 */
.Lhur_inter:
        cmpl    %ecx, %esi
        jae     .Lhur_inter_done
        movl    0(%rsp, %rsi, 4), %eax      /* ys[i] */
        xorl    %edi, %edi
.Lhur_inter_z:
        cmpl    %edx, %edi
        jae     .Lhur_inter_next
        cmpl    128(%rsp, %rdi, 4), %eax
        je      .Lhur_inter_hit
        incl    %edi
        jmp     .Lhur_inter_z
.Lhur_inter_hit:
        movl    %ecx, %r8d
        decl    %r8d
        subl    %esi, %r8d
        movl    %r8d, 256(%rsp, %r10, 4)    /* p1[nw] = ar1 - 1 - i */
        movl    %edx, %r8d
        decl    %r8d
        subl    %edi, %r8d
        movl    %r8d, 384(%rsp, %r10, 4)    /* p2[nw] = ar2 - 1 - j */
        incl    %r10d
.Lhur_inter_next:
        incl    %esi
        jmp     .Lhur_inter
.Lhur_inter_done:
        movl    %r10d, 560(%rsp)            /* nw */
        /* fn1 := lam^{ar1}(H @ p1[0..nw-1]) */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        movl    548(%rsp), %edx
        leaq    256(%rsp), %rcx
        movl    %r10d, %r8d
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        testq   %rax, %rax
        js      .Lhur_ret
        /* fn2 := lam^{ar2}(H @ p2[0..nw-1]) */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        movl    556(%rsp), %edx
        leaq    384(%rsp), %rcx
        movl    560(%rsp), %r8d
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        jmp     .Lhur_ret

.Lhur_ff_bind1:
        /* fn1 := lam^{ar1}(fn2 @ p1[0..ar2-1]) */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    548(%rsp), %edx
        leaq    256(%rsp), %rcx
        movl    556(%rsp), %r8d
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        jmp     .Lhur_ret

.Lhur_ff_bind2:
        /* fn2 := lam^{ar2}(fn1 @ p2[0..ar1-1]) */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    556(%rsp), %edx
        leaq    384(%rsp), %rcx
        movl    548(%rsp), %r8d
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r15d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        jmp     .Lhur_ret

.Lhur_ff_same:
        /* Flex-flex same head: require ar1 == ar2 */
        movl    548(%rsp), %ecx             /* ar1 */
        cmpl    556(%rsp), %ecx
        jne     .Lhur_false
        xorl    %esi, %esi
        xorl    %r10d, %r10d                /* nk = 0 */
.Lhur_ffs_loop:
        cmpl    %ecx, %esi
        jae     .Lhur_ffs_done
        movl    0(%rsp, %rsi, 4), %eax
        cmpl    128(%rsp, %rsi, 4), %eax
        jne     .Lhur_ffs_next
        movl    %ecx, %edx
        decl    %edx
        subl    %esi, %edx
        movl    %edx, 256(%rsp, %r10, 4)    /* p1[nk] = ar1 - 1 - i */
        incl    %r10d
.Lhur_ffs_next:
        incl    %esi
        jmp     .Lhur_ffs_loop
.Lhur_ffs_done:
        cmpl    %ecx, %r10d                 /* all positions agreed? */
        je      .Lhur_true
        movl    %r10d, 560(%rsp)            /* nk */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        call    .Lho_var_level
        movq    %rbx, %rdi
        movl    %eax, %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %eax, %esi                  /* H */
        movl    548(%rsp), %edx             /* ar1 */
        leaq    256(%rsp), %rcx
        movl    560(%rsp), %r8d             /* nk */
        call    .Lho_build_proj
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        jmp     .Lhur_ret

.Lhur_chk_rflex:
        testl   %r15d, %r15d
        jz      .Lhur_rigid_rigid
.Lhur_swap_lr:
        /* Swap (x, y) and recurse so LHS is flex */
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_lflex_rigid:
        /* LHS is flex (fn1=%r14d, ar1=548(%rsp), ys=[rsp+0]), RHS is non-flex (%r13d) */
        /* Special pair-eta splitting: if pair_eta && ar1 == 0 && rhs is pair(r0, r1) */
        cmpl    $0, HO_PAIR_ETA_EN(%rbx)
        je      .Lhur_fr_prune
        cmpl    $0, 548(%rsp)
        jne     .Lhur_fr_prune
        movl    HO_PAIR_SYM(%rbx), %ecx
        cmpl    $TR_NIL, %ecx
        je      .Lhur_fr_prune
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        cmpb    $KIND_APP, NODE_KIND(%rax)
        jne     .Lhur_fr_prune
        cmpl    $2, NODE_NARGS(%rax)
        jne     .Lhur_fr_prune
        cmpq    %rcx, NODE_VAL(%rax)
        jne     .Lhur_fr_prune
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %r13d, %edx
        xorl    %ecx, %ecx
        call    .Lho_occurs_pair_mode
        testq   %rax, %rax
        js      .Lhur_ret
        cmpl    $2, %eax
        je      .Lhur_false                 /* bare occurs -> reject cycle */
        cmpl    $1, %eax
        jne     .Lhur_fr_prune              /* 0 -> normal prune_rename */
        /* Guarded occurs only inside fst(fn1)/snd(fn1): split fn1 := pair(Z0, Z1) */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        call    .Lho_var_level
        movl    %eax, %ebp                  /* L_fn */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, 560(%rsp)             /* Z0 */
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Lho_fresh_local
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, 564(%rsp)             /* Z1 */
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    HO_PAIR_SYM(%rbx), %edx
        movl    $2, %ecx
        leaq    560(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %ebp                  /* pair(Z0, Z1) */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %ebp, %edx
        call    .Lho_bind_node
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %ebp, %esi
        movl    %r13d, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_fr_prune:
        /* Populate pctx at [rsp+512..535] */
        movq    %rbx, %rdi
        movl    %r14d, %esi
        call    .Lho_var_level
        movl    536(%rsp), %ecx
        cmpl    $0, 568(%rsp)               /* m1: 1=Miller, 0=body var (depth=0) */
        jne     .Lhur_fr_d_ok
        xorl    %ecx, %ecx
.Lhur_fr_d_ok:
        movl    %ecx, 512(%rsp)             /* depth */
        movl    548(%rsp), %ecx
        movl    %ecx, 516(%rsp)             /* arity */
        movl    %r14d, 520(%rsp)            /* fn_var */
        movl    %eax, 524(%rsp)             /* fn_level */
        leaq    0(%rsp), %rcx
        movq    %rcx, 528(%rsp)             /* ys_ptr */

        movq    %rbx, %rdi
        leaq    512(%rsp), %rsi
        xorl    %edx, %edx                  /* extra = 0 */
        movl    %r13d, %ecx                 /* rhs */
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_prune_rename
        testq   %rax, %rax
        jle     .Lhur_ret
        /* Wrap in ar1 LAMs */
        movq    %rbx, %rdi
        movl    548(%rsp), %esi
        movl    %eax, %edx
        call    .Lho_wrap_lams
        testq   %rax, %rax
        js      .Lhur_ret
        movq    %rbx, %rdi
        movl    %r14d, %esi
        movl    %eax, %edx
        call    .Lho_bind_node
        jmp     .Lhur_ret

.Lhur_rigid_rigid:
        /* Fetch &nodes[x] -> r14, &nodes[y] -> r15 */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_NODES(%rbx), %r14
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_NODES(%rbx), %r15

        movzbl  NODE_KIND(%r14), %eax
        movzbl  NODE_KIND(%r15), %edx

        /* LAM vs LAM */
        cmpl    $KIND_LAM, %eax
        jne     .Lhur_chk_eta_r
        cmpl    $KIND_LAM, %edx
        jne     .Lhur_chk_eta_l
        movl    NODE_ARGS(%r14), %ecx
        movl    NODE_ARGS(%r15), %edx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi
        movl    (%r8, %rdx, 4), %edx
        movq    %rbx, %rdi
        movl    536(%rsp), %ecx
        incl    %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_chk_eta_l:
        /* x is LAM, y is rigid non-LAM: eta-expand y when eta_enabled */
        cmpl    $0, HO_ETA_EN(%rbx)
        je      .Lhur_false
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    $1, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_shift_bvar_rec
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %ebp
        movq    %rbx, %rdi
        movl    $KIND_BVAR, %esi
        xorl    %edx, %edx
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, 560(%rsp)
        movq    %rbx, %rdi
        movl    %ebp, %esi
        leaq    560(%rsp), %rdx
        movl    $1, %ecx
        call    .Lho_beta_reduce
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %edx
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi
        movq    %rbx, %rdi
        movl    536(%rsp), %ecx
        incl    %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_chk_eta_r:
        cmpl    $KIND_LAM, %edx
        jne     .Lhur_chk_pair
        cmpl    $0, HO_ETA_EN(%rbx)
        je      .Lhur_false
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_chk_pair:
        cmpl    $0, HO_PAIR_ETA_EN(%rbx)
        je      .Lhur_app
        movl    HO_PAIR_SYM(%rbx), %ecx
        cmpl    $TR_NIL, %ecx
        je      .Lhur_app
        cmpl    $TR_NIL, HO_FST_SYM(%rbx)
        je      .Lhur_app
        cmpl    $TR_NIL, HO_SND_SYM(%rbx)
        je      .Lhur_app
        cmpl    $KIND_APP, %eax
        jne     .Lhur_chk_pair_r
        cmpl    $2, NODE_NARGS(%r14)
        jne     .Lhur_chk_pair_r
        cmpq    %rcx, NODE_VAL(%r14)
        jne     .Lhur_chk_pair_r
        cmpl    $KIND_APP, %edx
        jne     .Lhur_pair_l
        cmpl    $2, NODE_NARGS(%r15)
        jne     .Lhur_pair_l
        cmpq    %rcx, NODE_VAL(%r15)
        je      .Lhur_app
.Lhur_pair_l:
        /* pair(x0, x1) vs non-pair y: unify x0 = fst(y) and x1 = snd(y) */
        movl    %r13d, 560(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    HO_FST_SYM(%rbx), %edx
        movl    $1, %ecx
        leaq    560(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %ebp
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    (%r8, %rcx, 4), %esi
        movq    %rbx, %rdi
        movl    %ebp, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        cmpq    $TC_TRUE, %rax
        jne     .Lhur_ret
        movl    %r13d, 560(%rsp)
        movq    %rbx, %rdi
        movl    $KIND_APP, %esi
        movl    HO_SND_SYM(%rbx), %edx
        movl    $1, %ecx
        leaq    560(%rsp), %r8
        call    .Lho_intern
        testq   %rax, %rax
        js      .Lhur_ret
        movl    %eax, %ebp
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        movl    NODE_ARGS(%rax), %ecx
        movq    VM_ARGV(%rbx), %r8
        movl    4(%r8, %rcx, 4), %esi
        movq    %rbx, %rdi
        movl    %ebp, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_chk_pair_r:
        cmpl    $KIND_APP, %edx
        jne     .Lhur_app
        cmpl    $2, NODE_NARGS(%r15)
        jne     .Lhur_app
        cmpq    %rcx, NODE_VAL(%r15)
        jne     .Lhur_app
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        jmp     .Lhur_ret

.Lhur_app:
        cmpl    $KIND_APP, %eax
        jne     .Lhur_false
        cmpl    $KIND_APP, %edx
        jne     .Lhur_false
        movq    NODE_VAL(%r14), %rcx
        cmpq    NODE_VAL(%r15), %rcx
        jne     .Lhur_false
        movl    NODE_NARGS(%r14), %ebp
        cmpl    NODE_NARGS(%r15), %ebp
        jne     .Lhur_false
        movl    NODE_ARGS(%r14), %eax
        movl    %eax, 560(%rsp)
        movl    NODE_ARGS(%r15), %eax
        movl    %eax, 564(%rsp)
        xorl    %r14d, %r14d
.Lhur_aloop:
        cmpl    %ebp, %r14d
        jae     .Lhur_true
        movq    VM_ARGV(%rbx), %r8
        movl    560(%rsp), %eax
        addl    %r14d, %eax
        movl    (%r8, %rax, 4), %esi
        movl    564(%rsp), %eax
        addl    %r14d, %eax
        movl    (%r8, %rax, 4), %edx
        movq    %rbx, %rdi
        movl    536(%rsp), %ecx
        movl    540(%rsp), %r8d
        incl    %r8d
        call    .Lho_unify_rec
        cmpq    $TC_TRUE, %rax
        jne     .Lhur_ret
        incl    %r14d
        jmp     .Lhur_aloop

.Lhur_true:
        movq    $TC_TRUE, %rax
        jmp     .Lhur_ret
.Lhur_false:
        movq    $TC_FALSE, %rax
.Lhur_ret:
        addq    $584, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lhur_host:
        movq    $TC_NEEDS_HOST, %rax
        ret

/* ========================================================================= *
 * 8. tcalc_x86_ho_separated(ho [%rdi]) -> %rax                              *
 *    Checks all live state disequations ds[0..nds) and told[0..ntold).      *
 * ========================================================================= */
        .globl  tcalc_x86_ho_separated
        .type   tcalc_x86_ho_separated, @function
tcalc_x86_ho_separated:
.Lho_separated:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        xorl    %r12d, %r12d
        movq    HO_NDS(%rbx), %r13
.Lhsep_ds:
        cmpq    %r13, %r12
        jae     .Lhsep_told_init
        movq    VM_DS(%rbx), %rax
        movq    %r12, %rcx
        shlq    $4, %rcx
        cmpl    $0, DS_LIVE(%rax, %rcx)
        je      .Lhsep_ds_next
        movl    DS_LEFT(%rax, %rcx), %esi
        movl    DS_RIGHT(%rax, %rcx), %edx
        movq    %rbx, %rdi
        xorl    %ecx, %ecx
        call    .Lho_same_rec
        testq   %rax, %rax
        js      .Lhsep_ret
        cmpq    $TC_TRUE, %rax
        je      .Lhsep_false
.Lhsep_ds_next:
        incq    %r12
        jmp     .Lhsep_ds

.Lhsep_told_init:
        xorl    %r12d, %r12d
        movq    VM_NTOLD(%rbx), %r13
.Lhsep_told:
        cmpq    %r13, %r12
        jae     .Lhsep_true
        movq    VM_TOLD(%rbx), %rax
        movl    0(%rax, %r12, 8), %esi
        movl    4(%rax, %r12, 8), %edx
        movq    %rbx, %rdi
        xorl    %ecx, %ecx
        call    .Lho_same_rec
        testq   %rax, %rax
        js      .Lhsep_ret
        cmpq    $TC_TRUE, %rax
        je      .Lhsep_false
        incq    %r12
        jmp     .Lhsep_told

.Lhsep_true:
        movq    $TC_TRUE, %rax
        jmp     .Lhsep_ret
.Lhsep_false:
        movq    $TC_FALSE, %rax
.Lhsep_ret:
        popq    %r13
        popq    %r12
        popq    %rbx
        ret

/* ========================================================================= *
 * 9. tcalc_x86_ho_possible(ho [%rdi], a [%esi], b [%edx]) -> %rax           *
 * ========================================================================= */
        .globl  tcalc_x86_ho_possible
        .type   tcalc_x86_ho_possible, @function
tcalc_x86_ho_possible:
.Lho_possible:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        movq    %rdi, %rbx
        movq    VM_NTRAIL(%rbx), %r12
        movl    HO_HO_TOP(%rbx), %r13d
        movq    HO_SP(%rbx), %r14
        call    .Lho_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lhp_done
        movq    %rbx, %rdi
        call    .Lho_separated
.Lhp_done:
        movq    %rax, %r15
        movq    %r14, HO_SP(%rbx)
        movq    %rbx, %rdi
        movq    %r12, %rsi
        movl    %r13d, %edx
        call    .Lho_undo
        movq    %r15, %rax
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbx
        ret

/* ========================================================================= *
 * Internal: .Lho_eval_arith(ho [%rdi], term [%esi], out [%rdx]) -> %rax     *
 *   Returns 1 on exact i64 value, 0 if non-code, -1 on signed i64 overflow, *
 *   or < -1 on grow/host error.                                             *
 * ========================================================================= */
.Lho_eval_arith:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movl    %esi, %r12d
        movq    %rdx, %rbp

        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rbx), %rax
        cmpb    $KIND_APP, NODE_KIND(%rax)
        jne     .Lhea_atom
        cmpl    $2, NODE_NARGS(%rax)
        jne     .Lhea_atom
        movl    VM_PLUS_SYM(%rbx), %ecx
        cmpl    $TR_NIL, %ecx
        je      .Lhea_atom
        cmpq    %rcx, NODE_VAL(%rax)
        jne     .Lhea_atom

        /* (+ a b) */
        movl    NODE_ARGS(%rax), %r13d
        movq    VM_ARGV(%rbx), %rcx
        movl    (%rcx, %r13, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhea_ret
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lhea_zero
        movq    NODE_VAL(%rcx), %r12        /* va */

        movq    VM_ARGV(%rbx), %rcx
        movl    4(%rcx, %r13, 4), %esi
        movq    %rbx, %rdi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhea_ret
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lhea_zero
        movq    NODE_VAL(%rcx), %rax        /* vb */
        addq    %r12, %rax
        jo      .Lhea_ovf
        movq    %rax, (%rbp)
        movq    $TC_TRUE, %rax
        jmp     .Lhea_ret

.Lhea_atom:
        movq    %rbx, %rdi
        movl    %r12d, %esi
        xorl    %edx, %edx
        call    .Lho_deref_rec
        testq   %rax, %rax
        js      .Lhea_ret
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Lhea_zero
        movq    NODE_VAL(%rcx), %rax
        movq    %rax, (%rbp)
        movq    $TC_TRUE, %rax
        jmp     .Lhea_ret

.Lhea_ovf:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lhea_ret
.Lhea_zero:
        xorl    %eax, %eax
.Lhea_ret:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* Internal: .Lho_bsearch_u64(arr [%rdi], n [%rsi], target [%rdx]) -> %eax (1 found, 0 no) */
.Lho_bsearch_u64:
        xorl    %ecx, %ecx                  /* lo = 0 */
.Lhbs_loop:
        cmpq    %rsi, %rcx
        jae     .Lhbs_no
        leaq    (%rcx, %rsi), %rax
        shrq    $1, %rax                    /* mid */
        movq    (%rdi, %rax, 8), %r8
        cmpq    %rdx, %r8
        je      .Lhbs_yes
        jb      .Lhbs_hi
        movq    %rax, %rsi
        jmp     .Lhbs_loop
.Lhbs_hi:
        leaq    1(%rax), %rcx
        jmp     .Lhbs_loop
.Lhbs_yes:
        movl    $1, %eax
        ret
.Lhbs_no:
        xorl    %eax, %eax
        ret

/* Internal: .Lho_guard_scan(ho [%rdi], g [%rsi]) -> %rax (1/0/-1/err)
 *   Handles G_NONE, G_COUNT, G_ANY, G_COLLECT via complete creation-order scan
 *   (required for soundness under beta-eta / pair-eta / @apply). */
.Lho_guard_scan:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=undet, [rsp+4]=kind, [rsp+8]=def_cnt, [rsp+16]=g_a */
        movq    %rdi, %rbx
        movq    %rsi, %r12                  /* g */
        movl    EG_KIND(%r12), %eax
        movl    %eax, 4(%rsp)
        movl    EG_A(%r12), %eax
        movl    %eax, 16(%rsp)
        movl    $0, 0(%rsp)                 /* undet = 0 */
        movq    $0, 8(%rsp)                 /* def_cnt = 0 */

        /* G_COLLECT invalid sentinel: number > 0 && seen == NULL => immediate 0 */
        cmpl    $G_COLLECT, 4(%rsp)
        jne     .Lhgs_start
        cmpq    $0, EG_NUMBER(%r12)
        je      .Lhgs_start
        cmpq    $0, EG_SEEN(%r12)
        je      .Lhgs_false

.Lhgs_start:
        movl    VM_FIRST_OCC(%rbx), %r13d   /* cur */
.Lhgs_loop:
        cmpl    $TR_NIL, %r13d
        je      .Lhgs_done
        movq    %rbx, %rdi
        call    .Lho_fuel_tick
        testq   %rax, %rax
        js      .Lhgs_ret

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r14
        shlq    $3, %r14
        addq    VM_SL(%rbx), %r14           /* &sl[cur] */
        movl    SLOT_NEXT(%r14), %r15d      /* next_cur */

        movl    EG_SPACE(%r12), %eax
        cmpl    $TR_SPACE_ANY, %eax
        je      .Lhgs_sp_ok
        cmpl    SLOT_SPACE(%r14), %eax
        jne     .Lhgs_next

.Lhgs_sp_ok:
        cmpl    $0, SLOT_SCHEMA(%r14)
        jne     .Lhgs_schema

        /* Normal slot */
        movl    SLOT_LABEL(%r14), %ebp
        movq    %rbx, %rdi
        movl    16(%rsp), %esi
        movl    %ebp, %edx
        xorl    %ecx, %ecx
        call    .Lho_same_rec
        testq   %rax, %rax
        js      .Lhgs_ret
        cmpq    $TC_TRUE, %rax
        jne     .Lhgs_not_same

        /* Definite match! */
        cmpl    $G_ANY, 4(%rsp)
        je      .Lhgs_true
        cmpl    $G_NONE, 4(%rsp)
        je      .Lhgs_false
        cmpl    $G_COLLECT, 4(%rsp)
        jne     .Lhgs_inc
        /* Check slot.id in sorted g->seen[0..number-1] */
        movq    EG_SEEN(%r12), %rdi
        movq    EG_NUMBER(%r12), %rsi
        movq    SLOT_ID(%r14), %rdx
        call    .Lho_bsearch_u64
        testl   %eax, %eax
        jz      .Lhgs_false
.Lhgs_inc:
        incq    8(%rsp)
        jmp     .Lhgs_next

.Lhgs_not_same:
        cmpl    $G_ANY, 4(%rsp)
        je      .Lhgs_next
        movq    %rbx, %rdi
        movl    16(%rsp), %esi
        movl    %ebp, %edx
        call    .Lho_possible
        testq   %rax, %rax
        js      .Lhgs_ret
        cmpq    $TC_TRUE, %rax
        je      .Lhgs_false                 /* POSSIBLE => guard fails */
        jmp     .Lhgs_next

.Lhgs_schema:
        cmpl    $G_ANY, 4(%rsp)
        je      .Lhgs_next
        movq    HO_SLOT_OPENED(%rbx), %rax
        testq   %rax, %rax
        jz      .Lhgs_host
        movl    %r13d, %ecx
        cmpq    HO_NSL(%rbx), %rcx
        jae     .Lhgs_host
        movl    (%rax, %rcx, 4), %edx
        testl   %edx, %edx
        jz      .Lhgs_host
        movq    %rbx, %rdi
        movl    16(%rsp), %esi
        call    .Lho_possible
        testq   %rax, %rax
        js      .Lhgs_ret
        cmpq    $TC_TRUE, %rax
        jne     .Lhgs_next
        movl    $1, 0(%rsp)                 /* undet = 1 */

.Lhgs_next:
        movl    %r15d, %r13d
        jmp     .Lhgs_loop

.Lhgs_done:
        cmpl    $G_ANY, 4(%rsp)
        je      .Lhgs_false
        cmpl    $0, 0(%rsp)
        jne     .Lhgs_undet
        cmpl    $G_NONE, 4(%rsp)
        jne     .Lhgs_cmp_num
        cmpq    $0, 8(%rsp)
        je      .Lhgs_true
        jmp     .Lhgs_false
.Lhgs_cmp_num:
        movq    8(%rsp), %rax
        cmpq    EG_NUMBER(%r12), %rax
        je      .Lhgs_true
        jmp     .Lhgs_false

.Lhgs_true:
        movq    $TC_TRUE, %rax
        jmp     .Lhgs_ret
.Lhgs_false:
        movq    $TC_FALSE, %rax
        jmp     .Lhgs_ret
.Lhgs_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Lhgs_ret
.Lhgs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lhgs_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* Internal: .Lho_decide_guards(ho [%rdi], guards [%rsi], nguards [%rdx], out_fail [%rcx]) -> %rax */
.Lho_decide_guards:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp                   /* [rsp+0]=va, [rsp+8]=vb, [rsp+16]=undet, [rsp+24]=out_fail */
        movq    %rdi, %rbx
        movq    %rsi, %r12                  /* guards */
        movq    %rdx, %r13                  /* nguards */
        movq    %rcx, 24(%rsp)
        movl    $0, 16(%rsp)                /* undet = 0 */
        xorl    %r14d, %r14d                /* i = 0 */

.Lhdg_loop:
        cmpq    %r13, %r14
        jae     .Lhdg_done
        movq    %r14, %rax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    %r12, %r15                  /* &guards[i] */
        movl    EG_KIND(%r15), %ebp

        cmpl    $G_EQUAL, %ebp
        je      .Lhdg_eq
        cmpl    $G_DIFFERENT, %ebp
        je      .Lhdg_diff
        cmpl    $G_LESS, %ebp
        je      .Lhdg_arith
        cmpl    $G_LE, %ebp
        je      .Lhdg_arith
        cmpl    $G_NONE, %ebp
        je      .Lhdg_scan
        cmpl    $G_COUNT, %ebp
        je      .Lhdg_scan
        cmpl    $G_ANY, %ebp
        je      .Lhdg_scan
        cmpl    $G_COLLECT, %ebp
        je      .Lhdg_scan
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lhdg_ret

.Lhdg_eq:
        movq    %rbx, %rdi
        movl    EG_A(%r15), %esi
        movl    EG_B(%r15), %edx
        xorl    %ecx, %ecx
        call    .Lho_same_rec
        jmp     .Lhdg_chk_res

.Lhdg_diff:
        movq    %rbx, %rdi
        movl    EG_A(%r15), %esi
        movl    EG_B(%r15), %edx
        call    .Lho_possible
        testq   %rax, %rax
        js      .Lhdg_ret
        xorq    $1, %rax                    /* !possible */
        jmp     .Lhdg_chk_res

.Lhdg_arith:
        movq    %rbx, %rdi
        movl    EG_A(%r15), %esi
        leaq    0(%rsp), %rdx
        call    .Lho_eval_arith
        cmpq    $TC_TRUE, %rax
        jne     .Lhdg_chk_res
        movq    %rbx, %rdi
        movl    EG_B(%r15), %esi
        leaq    8(%rsp), %rdx
        call    .Lho_eval_arith
        cmpq    $TC_TRUE, %rax
        jne     .Lhdg_chk_res
        movq    0(%rsp), %rax
        cmpl    $G_LESS, %ebp
        je      .Lhdg_lt
        cmpq    8(%rsp), %rax
        setle   %al
        movzbl  %al, %eax
        jmp     .Lhdg_chk_res
.Lhdg_lt:
        cmpq    8(%rsp), %rax
        setl    %al
        movzbl  %al, %eax
        jmp     .Lhdg_chk_res

.Lhdg_scan:
        movq    %rbx, %rdi
        movq    %r15, %rsi
        call    .Lho_guard_scan

.Lhdg_chk_res:
        cmpq    $TC_TRUE, %rax
        je      .Lhdg_next
        cmpq    $TC_FALSE, %rax
        je      .Lhdg_fail
        cmpq    $TC_UNDETERMINED, %rax
        jne     .Lhdg_ret                   /* budget / grow / host */
        movl    $1, 16(%rsp)
.Lhdg_next:
        incq    %r14
        jmp     .Lhdg_loop

.Lhdg_fail:
        movq    24(%rsp), %rcx
        testq   %rcx, %rcx
        jz      .Lhdg_fail_ret
        movq    %r14, (%rcx)
.Lhdg_fail_ret:
        movq    $TC_STEP_GUARD_FAIL, %rax
        jmp     .Lhdg_ret

.Lhdg_done:
        cmpl    $0, 16(%rsp)
        jne     .Lhdg_undet
        movq    $TC_TRUE, %rax
        jmp     .Lhdg_ret
.Lhdg_undet:
        movq    $TC_UNDETERMINED, %rax
.Lhdg_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 10. tcalc_x86_ho_decide_step(ho [%rdi], step [%rsi],                      *
 *                              out_failed_guard [%rdx]) -> %rax             *
 * ========================================================================= */
        .globl  tcalc_x86_ho_decide_step
        .type   tcalc_x86_ho_decide_step, @function
tcalc_x86_ho_decide_step:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $56, %rsp                   /* [rsp+0]=out_fail, [rsp+8]=entry_mark,
                                               [rsp+16]=entry_ho_top, [rsp+24]=entry_sp,
                                               [rsp+32]=entry_fuel */
        movq    %rdi, %rbx                  /* ho */
        movq    %rsi, %r12                  /* step */
        movq    %rdx, 0(%rsp)
        movq    VM_NTRAIL(%rbx), %rax
        movq    %rax, 8(%rsp)
        movl    HO_HO_TOP(%rbx), %eax
        movl    %eax, 16(%rsp)
        movq    HO_SP(%rbx), %rax
        movq    %rax, 24(%rsp)
        movq    VM_FUEL(%rbx), %rax
        movq    %rax, 32(%rsp)

        /* Under AskAfterTells: activate step->apart in vm.told BEFORE use/tells/guards */
        cmpl    $0, ES_ASK_CUT(%r12)
        jne     .Lhds_clear_told
        movq    ES_APART(%r12), %rax
        movq    %rax, VM_TOLD(%rbx)
        movq    ES_NAPART(%r12), %rax
        movq    %rax, VM_NTOLD(%rbx)
        jmp     .Lhds_uses
.Lhds_clear_told:
        movq    $0, VM_TOLD(%rbx)
        movq    $0, VM_NTOLD(%rbx)

.Lhds_uses:
        /* Unify use pairs pat[i] = lab[i] */
        xorl    %r13d, %r13d
        movq    ES_NUSE(%r12), %r14
.Lhds_uloop:
        cmpq    %r14, %r13
        jae     .Lhds_after_uses
        movq    ES_PAT(%r12), %rax
        movl    (%rax, %r13, 4), %esi
        movq    ES_LAB(%r12), %rax
        movl    (%rax, %r13, 4), %edx
        movq    %rbx, %rdi
        call    .Lho_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort
        incq    %r13
        jmp     .Lhds_uloop

.Lhds_after_uses:
        cmpl    $0, ES_ASK_CUT(%r12)
        jne     .Lhds_before_tells

        /* ---- AskAfterTells ---- */
        xorl    %r13d, %r13d
        movq    ES_NTELLS(%r12), %r14
.Lhds_at_tloop:
        cmpq    %r14, %r13
        jae     .Lhds_at_sep
        movq    ES_TELLS(%r12), %rax
        movl    0(%rax, %r13, 8), %esi
        movl    4(%rax, %r13, 8), %edx
        movq    %rbx, %rdi
        call    .Lho_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort
        incq    %r13
        jmp     .Lhds_at_tloop

.Lhds_at_sep:
        movq    %rbx, %rdi
        call    .Lho_separated
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort

        movq    %rbx, %rdi
        movq    ES_GUARDS(%r12), %rsi
        movq    ES_NGUARDS(%r12), %rdx
        movq    0(%rsp), %rcx
        call    .Lho_decide_guards
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort
        jmp     .Lhds_ok

.Lhds_before_tells:
        /* ---- AskBeforeTells: separated(st.apart) -> guards -> activate apart -> tells -> separated(all) ---- */
        movq    %rbx, %rdi
        call    .Lho_separated
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort

        movq    %rbx, %rdi
        movq    ES_GUARDS(%r12), %rsi
        movq    ES_NGUARDS(%r12), %rdx
        movq    0(%rsp), %rcx
        call    .Lho_decide_guards
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort

        /* Activate step->apart now */
        movq    ES_APART(%r12), %rax
        movq    %rax, VM_TOLD(%rbx)
        movq    ES_NAPART(%r12), %rax
        movq    %rax, VM_NTOLD(%rbx)

        xorl    %r13d, %r13d
        movq    ES_NTELLS(%r12), %r14
.Lhds_bt_tloop:
        cmpq    %r14, %r13
        jae     .Lhds_bt_sep
        movq    ES_TELLS(%r12), %rax
        movl    0(%rax, %r13, 8), %esi
        movl    4(%rax, %r13, 8), %edx
        movq    %rbx, %rdi
        call    .Lho_unify
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort
        incq    %r13
        jmp     .Lhds_bt_tloop

.Lhds_bt_sep:
        movq    %rbx, %rdi
        call    .Lho_separated
        cmpq    $TC_TRUE, %rax
        jne     .Lhds_abort

.Lhds_ok:
        movq    $0, VM_TOLD(%rbx)
        movq    $0, VM_NTOLD(%rbx)
        movq    $TC_TRUE, %rax
        jmp     .Lhds_ret

.Lhds_abort:
        movq    %rax, %r15
        movq    $0, VM_TOLD(%rbx)
        movq    $0, VM_NTOLD(%rbx)
        movq    24(%rsp), %rax
        movq    %rax, HO_SP(%rbx)
        movq    %rbx, %rdi
        movq    8(%rsp), %rsi
        movl    16(%rsp), %edx
        call    .Lho_undo
        cmpq    $TC_STEP_GUARD_FAIL, %r15
        je      .Lhds_abort_ret
        cmpq    $-3, %r15
        jg      .Lhds_abort_ret
        movq    32(%rsp), %rax
        movq    %rax, VM_FUEL(%rbx)
.Lhds_abort_ret:
        movq    %r15, %rax

.Lhds_ret:
        addq    $56, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

        .section .note.GNU-stack,"",@progbits
