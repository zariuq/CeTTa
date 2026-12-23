/* tcalc_x86_eq.S: self-contained zero-relocation companion verified x86-64
 * module for TR_PROFILE_RATIONAL (coinductive rational-tree unification and
 * bisimilarity without acyclicity refusal) and declarative ground congruence-
 * closure equality bubbles (M4).
 *
 * Implements System V AMD64 entry points matching x86/tcalc_x86_eq_abi.h:
 *   - tcalc_x86_eq_cc_equiv
 *   - tcalc_x86_eq_cc_close
 *   - tcalc_x86_eq_same_rational
 *   - tcalc_x86_eq_unify_rational
 *   - tcalc_x86_eq_separated_rational
 *   - tcalc_x86_eq_possible_rational
 *   - tcalc_x86_eq_decide_step
 *
 * Architectural invariants:
 *   - 0 ELF relocations, 0 .data/.bss, 0 indirect calls (0xff /2), 0 trampolines.
 *   - Keeps TR_PROFILE_FINITE untouched as the default dependent-type profile.
 */

        .text
        .align 16

/* Return status codes (matching tcalc_solver_internal.h & tcalc_x86_eq_abi.h) */
.equ TC_FALSE,           0
.equ TC_TRUE,            1
.equ TC_UNDETERMINED,   -1
.equ TC_BUDGET,         -2
.equ TC_NEED_WORK,      -3
.equ TC_NEED_TRAIL,     -4
.equ TC_NEED_PAIRS,     -5
.equ TC_NEED_SEENGEN,   -6
.equ TC_NEEDS_HOST,     -7
.equ TC_STEP_GUARD_FAIL,-8
.equ TC_NEED_UF,       -18

/* Term kinds & flags */
.equ KIND_APP,          0
.equ KIND_CODE,         1
.equ KIND_VAR,          3
.equ KIND_LOCAL,        4
.equ KIND_LAM,          8

.equ FLAG_OPEN,         3
.equ FLAG_HAS_APPLY,    16

.equ TR_LOCAL_BIT,      0x80000000
.equ TR_NIL,            0xffffffff
.equ TR_SPACE_ANY,      0xffffffff

/* Guard kinds */
.equ G_EQUAL,           0
.equ G_NONE,            1
.equ G_COUNT,           2
.equ G_ANY,             5
.equ G_DIFFERENT,       6
.equ G_LESS,            7
.equ G_LE,              8
.equ G_COLLECT,         9

/* tr_x86_vm offsets (232 bytes) */
.equ VM_NODES,          0
.equ VM_ARGV,           8
.equ VM_BIND,           16
.equ VM_ENV,            24
.equ VM_TRAIL,          32
.equ VM_SEEN,           40
.equ VM_WORK,           48
.equ VM_TOLD,           56
.equ VM_DS,             64
.equ VM_SL,             88
.equ VM_PAIRS,          104
.equ VM_NTRAIL,         112
.equ VM_CAPTRAIL,       120
.equ VM_CAPWORK,        128
.equ VM_NTOLD,          136
.equ VM_FUEL,           144
.equ VM_PAIRS_MASK,     152
.equ VM_CAPBIND,        160
.equ VM_CAPENV,         164
.equ VM_SEENGEN,        168
.equ VM_PAIRGEN,        172
.equ VM_HAS_FUEL,       176
.equ VM_PLUS_SYM,       180
.equ VM_FIRST_OCC,      184
.equ VM_NNODES,         216

/* tr_node offsets (40 bytes) */
.equ NODE_KIND,         0
.equ NODE_FLAGS,        1
.equ NODE_NARGS,        4
.equ NODE_ARGS,         8
.equ NODE_VAL,          24

/* tr_slot offsets (40 bytes) */
.equ SLOT_ID,           0
.equ SLOT_LABEL,        8
.equ SLOT_SCHEMA,       12
.equ SLOT_SPACE,        16
.equ SLOT_NEXT,         24

/* tr_diseq offsets (16 bytes) */
.equ DS_LEFT,           0
.equ DS_RIGHT,          4
.equ DS_LIVE,           8

/* tr_x86_eq_vm offsets (96 bytes) */
.equ EQ_UF_PARENT,      0
.equ EQ_CAP_UF,         8
.equ EQ_PAIRS,          16
.equ EQ_NPAIRS,         24
.equ EQ_NDS,            32
.equ EQ_RATIONAL_EN,    40
.equ EQ_BUBBLE_EN,      44
.equ EQ_ACTIVE_APPS,    48
.equ EQ_SLOT_OPENED,    56
.equ EQ_NSL,            64
.equ EQ_UF_TOUCHED,     72

/* tr_x86_ext_guard offsets (40 bytes) */
.equ EG_KIND,           0
.equ EG_SPACE,          4
.equ EG_A,              8
.equ EG_B,              12
.equ EG_NUMBER,         16
.equ EG_SEEN,           32

/* tr_x86_ext_step offsets (80 bytes) */
.equ ES_PAT,            0
.equ ES_LAB,            8
.equ ES_TELLS,          16
.equ ES_GUARDS,         24
.equ ES_APART,          32
.equ ES_NUSE,           40
.equ ES_NTELLS,         48
.equ ES_NGUARDS,        56
.equ ES_NAPART,         64
.equ ES_ASK_CUT,        72

/* ========================================================================= *
 * Internal helpers                                                          *
 * ========================================================================= */

/* .Leq_fuel_tick(vm [%rdi]) -> %eax (1=ok, 0=budget exhausted) */
.Leq_fuel_tick:
        cmpl    $0, VM_HAS_FUEL(%rdi)
        je      .Leq_ft_ok
        movq    VM_FUEL(%rdi), %rax
        testq   %rax, %rax
        jz      .Leq_ft_out
        decq    %rax
        movq    %rax, VM_FUEL(%rdi)
.Leq_ft_ok:
        movl    $1, %eax
        ret
.Leq_ft_out:
        xorl    %eax, %eax
        ret

/* .Leq_deref(vm [%rdi], term [%esi]) -> %eax (cycle-bounded deref) */
.Leq_deref:
        movq    VM_NODES(%rdi), %r8
        movq    VM_BIND(%rdi), %r9
        movq    VM_ENV(%rdi), %r10
        movl    VM_NNODES(%rdi), %ecx
        movl    %esi, %eax
.Leq_dr_loop:
        testl   %ecx, %ecx
        jz      .Leq_dr_done
        movl    %eax, %edx
        leaq    (%rdx, %rdx, 4), %rdx
        shlq    $3, %rdx
        movzbl  NODE_KIND(%r8, %rdx, 1), %r11d
        cmpl    $KIND_VAR, %r11d
        je      .Leq_dr_var
        cmpl    $KIND_LOCAL, %r11d
        jne     .Leq_dr_done
        movl    NODE_VAL(%r8, %rdx, 1), %edx
        cmpl    VM_CAPENV(%rdi), %edx
        jae     .Leq_dr_done
        testq   %r10, %r10
        jz      .Leq_dr_done
        movl    (%r10, %rdx, 4), %edx
        testl   %edx, %edx
        jz      .Leq_dr_done
        movl    %edx, %eax
        decl    %ecx
        jmp     .Leq_dr_loop
.Leq_dr_var:
        movl    NODE_VAL(%r8, %rdx, 1), %edx
        cmpl    VM_CAPBIND(%rdi), %edx
        jae     .Leq_dr_done
        testq   %r9, %r9
        jz      .Leq_dr_done
        movl    (%r9, %rdx, 4), %edx
        testl   %edx, %edx
        jz      .Leq_dr_done
        movl    %edx, %eax
        decl    %ecx
        jmp     .Leq_dr_loop
.Leq_dr_done:
        ret

/* .Leq_undo(vm [%rdi], mark [%rsi]) */
.Leq_undo:
        movq    VM_NTRAIL(%rdi), %rax
        cmpq    %rsi, %rax
        jbe     .Leq_un_done
        movq    VM_TRAIL(%rdi), %rcx
        movq    VM_BIND(%rdi), %r8
        movq    VM_ENV(%rdi), %r9
.Leq_un_loop:
        decq    %rax
        movl    (%rcx, %rax, 8), %edx       /* slot */
        movl    4(%rcx, %rax, 8), %r10d     /* old_val */
        testl   $TR_LOCAL_BIT, %edx
        jnz     .Leq_un_loc
        movl    %r10d, (%r8, %rdx, 4)
        jmp     .Leq_un_next
.Leq_un_loc:
        andl    $0x7fffffff, %edx
        movl    %r10d, (%r9, %rdx, 4)
.Leq_un_next:
        cmpq    %rsi, %rax
        ja      .Leq_un_loop
        movq    %rsi, VM_NTRAIL(%rdi)
.Leq_un_done:
        ret

/* .Leq_uf_find(uf [%rdi], cap [%rsi], x [%edx]) -> %eax (immutable root chase) */
.Leq_uf_find:
        movl    %edx, %eax
        testq   %rdi, %rdi
        jz      .Leq_uf_done
        cmpq    %rsi, %rax
        jae     .Leq_uf_done
        movq    %rsi, %rcx                  /* fuel bound */
.Leq_uf_loop:
        testq   %rcx, %rcx
        jz      .Leq_uf_done
        movl    (%rdi, %rax, 4), %r8d
        cmpl    %eax, %r8d
        je      .Leq_uf_done
        cmpq    %rsi, %r8
        jae     .Leq_uf_done
        movl    %r8d, %eax
        decq    %rcx
        jmp     .Leq_uf_loop
.Leq_uf_done:
        ret

/* .Leq_uf_union(uf [%rdi], cap [%rsi], x [%edx], y [%ecx], touched [%r8]) -> %eax (1=merged, 0=same) */
.Leq_uf_union:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movl    %ecx, %r12d
        movq    %r8, %r13
        call    .Leq_uf_find
        movl    %eax, %r9d                  /* rx (preserved by .Leq_uf_find) */
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    %r12d, %edx
        call    .Leq_uf_find
        /* %r9d = rx, %eax = ry */
        cmpl    %eax, %r9d
        je      .Leq_uu_same
        jb      .Leq_uu_x_lt_y
        /* ry < rx: uf[rx] = ry */
        movl    %eax, (%rbx, %r9, 4)
        testq   %r13, %r13
        jz      .Leq_uu_merged
        movl    $1, (%r13, %rax, 4)
        movl    $1, (%r13, %r9, 4)
        jmp     .Leq_uu_merged
.Leq_uu_x_lt_y:
        /* rx < ry: uf[ry] = rx */
        movl    %r9d, (%rbx, %rax, 4)
        testq   %r13, %r13
        jz      .Leq_uu_merged
        movl    $1, (%r13, %r9, 4)
        movl    $1, (%r13, %rax, 4)
.Leq_uu_merged:
        movl    $1, %eax
        jmp     .Leq_uu_ret
.Leq_uu_same:
        xorl    %eax, %eax
.Leq_uu_ret:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* .Leq_pairs_begin(vm [%rdi]) */
.Leq_pairs_begin:
        movl    VM_PAIRGEN(%rdi), %eax
        incl    %eax
        jnz     .Leq_pb_store
        /* Wraparound: zero pairgen slots */
        movq    VM_PAIRS(%rdi), %rdx
        movq    VM_PAIRS_MASK(%rdi), %rcx
        testq   %rcx, %rcx
        jz      .Leq_pb_one
        incq    %rcx
        xorl    %r8d, %r8d
.Leq_pb_zero:
        movl    $0, 8(%rdx, %r8, 8)
        addq    $2, %r8
        decq    %rcx
        jnz     .Leq_pb_zero
.Leq_pb_one:
        movl    $1, %eax
.Leq_pb_store:
        movl    %eax, VM_PAIRGEN(%rdi)
        ret

/* .Leq_pairs_add(vm [%rdi], x [%esi], y [%edx]) -> %rax (1=new, 0=seen, -5=need_pairs) */
.Leq_pairs_add:
        movq    VM_PAIRS_MASK(%rdi), %r8
        testq   %r8, %r8
        jz      .Leq_pa_grow
        cmpl    %edx, %esi
        jbe     .Leq_pa_ord
        xchgl   %esi, %edx
.Leq_pa_ord:
        movl    %esi, %eax
        shlq    $32, %rax
        movl    %edx, %edx
        orq     %rdx, %rax
        movq    %rax, %r10                  /* canon key */
        movq    %rax, %rcx
        shrq    $30, %rcx
        xorq    %rcx, %rax
        movabsq $0xbf58476d1ce4e5b9, %rcx
        imulq   %rcx, %rax
        andq    %r8, %rax
        movq    VM_PAIRS(%rdi), %r9
        movl    VM_PAIRGEN(%rdi), %r11d
        xorl    %ecx, %ecx
.Leq_pa_loop:
        cmpl    $32, %ecx
        jae     .Leq_pa_grow
        movq    %rax, %rdx
        shlq    $4, %rdx
        addq    %r9, %rdx
        cmpl    8(%rdx), %r11d
        jne     .Leq_pa_ins
        cmpq    (%rdx), %r10
        je      .Leq_pa_seen
        incq    %rax
        andq    %r8, %rax
        incl    %ecx
        jmp     .Leq_pa_loop
.Leq_pa_ins:
        movq    %r10, (%rdx)
        movl    %r11d, 8(%rdx)
        movl    $1, %eax
        ret
.Leq_pa_seen:
        xorl    %eax, %eax
        ret
.Leq_pa_grow:
        movq    $TC_NEED_PAIRS, %rax
        ret

/* .Leq_bind_first(vm [%rdi], x [%esi], y [%edx]) -> %eax (1 => bind x, 0 => bind y) */
.Leq_bind_first:
        movq    VM_NODES(%rdi), %r8
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        movl    %edx, %ecx
        leaq    (%rcx, %rcx, 4), %rcx
        shlq    $3, %rcx
        movzbl  NODE_KIND(%r8, %rax, 1), %r9d
        movzbl  NODE_KIND(%r8, %rcx, 1), %r10d
        cmpl    %r10d, %r9d
        je      .Leq_bf_same
        cmpl    $KIND_LOCAL, %r9d
        sete    %al
        movzbl  %al, %eax
        ret
.Leq_bf_same:
        movq    NODE_VAL(%r8, %rax, 1), %r9
        cmpq    NODE_VAL(%r8, %rcx, 1), %r9
        seta    %al
        movzbl  %al, %eax
        ret

/* .Leq_bind_node(vm [%rdi], var_term [%esi], val_term [%edx]) -> %rax (1 or TC_NEED_TRAIL) */
.Leq_bind_node:
        movq    VM_NTRAIL(%rdi), %rcx
        cmpq    VM_CAPTRAIL(%rdi), %rcx
        jae     .Leq_bn_grow
        movl    %esi, %eax
        leaq    (%rax, %rax, 4), %rax
        shlq    $3, %rax
        addq    VM_NODES(%rdi), %rax
        movzbl  NODE_KIND(%rax), %r8d
        movl    NODE_VAL(%rax), %r9d
        movq    VM_TRAIL(%rdi), %r10
        cmpl    $KIND_VAR, %r8d
        je      .Leq_bn_var
        movq    VM_ENV(%rdi), %r11
        movl    (%r11, %r9, 4), %eax
        movl    %edx, (%r11, %r9, 4)
        orl     $TR_LOCAL_BIT, %r9d
        movl    %r9d, (%r10, %rcx, 8)
        movl    %eax, 4(%r10, %rcx, 8)
        incq    %rcx
        movq    %rcx, VM_NTRAIL(%rdi)
        movq    $TC_TRUE, %rax
        ret
.Leq_bn_var:
        movq    VM_BIND(%rdi), %r11
        movl    (%r11, %r9, 4), %eax
        movl    %edx, (%r11, %r9, 4)
        movl    %r9d, (%r10, %rcx, 8)
        movl    %eax, 4(%r10, %rcx, 8)
        incq    %rcx
        movq    %rcx, VM_NTRAIL(%rdi)
        movq    $TC_TRUE, %rax
        ret
.Leq_bn_grow:
        movq    $TC_NEED_TRAIL, %rax
        ret

/* .Leq_eval_arith(vm [%rdi], term [%esi], out_val [%rdx]) -> %rax (1=ok, 0=notint, -1=ovf) */
.Leq_eval_arith:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movl    %esi, %ebp
        movq    %rdx, %r12

        movl    %ebp, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_APP, NODE_KIND(%rcx)
        jne     .Leq_ea_atom
        cmpl    $2, NODE_NARGS(%rcx)
        jne     .Leq_ea_atom
        movl    VM_PLUS_SYM(%rbx), %eax
        cmpl    $TR_NIL, %eax
        je      .Leq_ea_atom
        cmpl    NODE_VAL(%rcx), %eax
        jne     .Leq_ea_atom

        /* (+ a b) */
        movl    NODE_ARGS(%rcx), %eax
        movq    VM_ARGV(%rbx), %rdx
        movl    (%rdx, %rax, 4), %esi
        movl    4(%rdx, %rax, 4), %ebp
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Leq_ea_no
        movq    NODE_VAL(%rcx), %r8
        pushq   %r8
        subq    $8, %rsp
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Leq_deref
        addq    $8, %rsp
        popq    %r8
        movl    %eax, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Leq_ea_no
        addq    NODE_VAL(%rcx), %r8
        jo      .Leq_ea_ovf
        movq    %r8, (%r12)
        movq    $TC_TRUE, %rax
        jmp     .Leq_ea_ret

.Leq_ea_atom:
        movq    %rbx, %rdi
        movl    %ebp, %esi
        call    .Leq_deref
        movl    %eax, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        cmpb    $KIND_CODE, NODE_KIND(%rcx)
        jne     .Leq_ea_no
        movq    NODE_VAL(%rcx), %rax
        movq    %rax, (%r12)
        movq    $TC_TRUE, %rax
        jmp     .Leq_ea_ret
.Leq_ea_ovf:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Leq_ea_ret
.Leq_ea_no:
        xorl    %eax, %eax
.Leq_ea_ret:
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* .Leq_bsearch_u64(arr [%rdi], n [%rsi], key [%rdx]) -> %eax */
.Leq_bsearch_u64:
        xorl    %ecx, %ecx
        movq    %rsi, %r8
.Leq_bs_loop:
        cmpq    %r8, %rcx
        jae     .Leq_bs_miss
        movq    %r8, %rax
        subq    %rcx, %rax
        shrq    $1, %rax
        addq    %rcx, %rax
        movq    (%rdi, %rax, 8), %r9
        cmpq    %rdx, %r9
        je      .Leq_bs_hit
        jb      .Leq_bs_right
        movq    %rax, %r8
        jmp     .Leq_bs_loop
.Leq_bs_right:
        leaq    1(%rax), %rcx
        jmp     .Leq_bs_loop
.Leq_bs_hit:
        movl    $1, %eax
        ret
.Leq_bs_miss:
        xorl    %eax, %eax
        ret

/* .Leq_acyclic(vm [%rdi], entry_mark [%rsi]) -> %rax (1=acyclic, 0=cycle, <0=err)
 * Huet (1976) 3-color DFS over trail[entry_mark .. ntrail) for finite+bubble mode. */
.Leq_acyclic:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp

        movq    %rdi, %rbx
        movq    %rsi, %r12
        movq    VM_NTRAIL(%rbx), %r13
        cmpq    %r13, %r12
        jae     .Leqa_ok

        movl    VM_SEENGEN(%rbx), %eax
        cmpl    $0xfffffffd, %eax
        jae     .Leqa_need_gen
        leal    1(%rax), %ebp               /* gray */
        addl    $2, %eax                    /* black */
        movl    %eax, VM_SEENGEN(%rbx)
        movq    VM_NODES(%rbx), %r15

.Leqa_trail_loop:
        cmpq    %r13, %r12
        jae     .Leqa_ok
        movq    VM_TRAIL(%rbx), %rax
        cmpl    $0, 4(%rax, %r12, 8)
        jne     .Leqa_next_trail
        movl    (%rax, %r12, 8), %ecx
        testl   $TR_LOCAL_BIT, %ecx
        jnz     .Leqa_load_loc
        movq    VM_BIND(%rbx), %rax
        movl    (%rax, %rcx, 4), %esi
        jmp     .Leqa_have_target
.Leqa_load_loc:
        andl    $0x7fffffff, %ecx
        movq    VM_ENV(%rbx), %rax
        movl    (%rax, %rcx, 4), %esi
.Leqa_have_target:
        testl   %esi, %esi
        jz      .Leqa_next_trail
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        testb   $FLAG_OPEN, NODE_FLAGS(%rdx)
        jz      .Leqa_next_trail
        movl    VM_SEENGEN(%rbx), %r8d
        movq    VM_SEEN(%rbx), %r9
        cmpl    %r8d, (%r9, %rcx, 4)
        je      .Leqa_next_trail
        movzbl  NODE_KIND(%rdx), %r8d
        cmpl    $KIND_APP, %r8d
        je      .Leqa_start_dfs
        cmpl    $KIND_LAM, %r8d
        jne     .Leqa_next_trail

.Leqa_start_dfs:
        cmpq    $1, VM_CAPWORK(%rbx)
        jb      .Leqa_need_work
        movq    VM_WORK(%rbx), %rax
        movl    %ecx, 0(%rax)
        movq    $1, %r14

.Leqa_dfs_loop:
        testq   %r14, %r14
        jz      .Leqa_next_trail
        movq    %rbx, %rdi
        call    .Leq_fuel_tick
        testl   %eax, %eax
        jz      .Leqa_budget
        decq    %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %esi
        testl   $TR_LOCAL_BIT, %esi
        jz      .Leqa_enter
        andl    $0x7fffffff, %esi
        movl    VM_SEENGEN(%rbx), %eax
        movq    VM_SEEN(%rbx), %r8
        movl    %eax, (%r8, %rsi, 4)
        jmp     .Leqa_dfs_loop

.Leqa_enter:
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %ecx
        leaq    (%rcx, %rcx, 4), %rdx
        shlq    $3, %rdx
        addq    %r15, %rdx
        testb   $FLAG_OPEN, NODE_FLAGS(%rdx)
        jz      .Leqa_dfs_loop
        movq    VM_SEEN(%rbx), %r8
        movl    (%r8, %rcx, 4), %r9d
        cmpl    VM_SEENGEN(%rbx), %r9d
        je      .Leqa_dfs_loop
        cmpl    %ebp, %r9d
        je      .Leqa_cycle
        movzbl  NODE_KIND(%rdx), %r9d
        cmpl    $KIND_APP, %r9d
        je      .Leqa_expand
        cmpl    $KIND_LAM, %r9d
        je      .Leqa_expand
        movl    VM_SEENGEN(%rbx), %eax
        movl    %eax, (%r8, %rcx, 4)
        jmp     .Leqa_dfs_loop

.Leqa_expand:
        movl    NODE_NARGS(%rdx), %r9d
        leaq    1(%r14, %r9), %rax
        cmpq    VM_CAPWORK(%rbx), %rax
        ja      .Leqa_need_work
        movl    %ebp, (%r8, %rcx, 4)
        movq    VM_WORK(%rbx), %r11
        orl     $TR_LOCAL_BIT, %ecx
        movl    %ecx, (%r11, %r14, 4)
        incq    %r14
        testl   %r9d, %r9d
        jz      .Leqa_dfs_loop
        movl    %r9d, %r8d
        movl    NODE_ARGS(%rdx), %r9d
        movq    VM_ARGV(%rbx), %r10
        xorl    %ecx, %ecx
.Leqa_push_args:
        leal    (%r9, %rcx), %eax
        movl    (%r10, %rax, 4), %eax
        movl    %eax, (%r11, %r14, 4)
        incq    %r14
        incl    %ecx
        cmpl    %r8d, %ecx
        jb      .Leqa_push_args
        jmp     .Leqa_dfs_loop

.Leqa_next_trail:
        incq    %r12
        jmp     .Leqa_trail_loop

.Leqa_ok:
        movq    $TC_TRUE, %rax
        jmp     .Leqa_ret
.Leqa_cycle:
        xorl    %eax, %eax
        jmp     .Leqa_ret
.Leqa_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Leqa_ret
.Leqa_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Leqa_ret
.Leqa_need_gen:
        movq    $TC_NEED_SEENGEN, %rax
.Leqa_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 1. tcalc_x86_eq_cc_equiv(eqv [%rdi], a [%esi], b [%edx]) -> %rax          *
 *    1 iff a and b lie in the same congruence-closure equivalence class.    *
 * ========================================================================= */
        .globl  tcalc_x86_eq_cc_equiv
        .type   tcalc_x86_eq_cc_equiv, @function
tcalc_x86_eq_cc_equiv:
.Leq_cc_equiv:
        cmpl    %edx, %esi
        je      .Lce_yes
        cmpl    $0, EQ_BUBBLE_EN(%rdi)
        je      .Lce_no
        cmpq    $0, EQ_UF_PARENT(%rdi)
        jz      .Lce_no
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    EQ_UF_PARENT(%rdi), %rbx
        movq    EQ_CAP_UF(%rdi), %rbp
        movl    %esi, %r12d                 /* a */
        movl    %edx, %r13d                 /* b */
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    %r12d, %edx
        call    .Leq_uf_find
        movl    %eax, %r12d
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    %r13d, %edx
        call    .Leq_uf_find
        cmpl    %r12d, %eax
        sete    %al
        movzbl  %al, %eax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
.Lce_yes:
        movq    $TC_TRUE, %rax
        ret
.Lce_no:
        xorl    %eax, %eax
        ret
        .size   tcalc_x86_eq_cc_equiv, .-tcalc_x86_eq_cc_equiv

/* ========================================================================= *
 * 2. tcalc_x86_eq_cc_close(vm [%rdi], eqv [%rsi]) -> %rax                   *
 *    Computes ground EUF congruence closure into eqv->uf_parent[0..nnodes). *
 * ========================================================================= */
        .globl  tcalc_x86_eq_cc_close
        .type   tcalc_x86_eq_cc_close, @function
tcalc_x86_eq_cc_close:
.Leq_cc_close:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]  = napps (uint64)
         * [rsp+8]  = changed (uint32)
         * [rsp+12] = nnodes (uint32)
         * [rsp+16] = i (uint64)
         * [rsp+24] = j (uint64)
         * [rsp+32] = ru (uint32) */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movl    VM_NNODES(%rbx), %eax
        movl    %eax, 12(%rsp)
        movq    EQ_UF_PARENT(%rbp), %r12
        testq   %r12, %r12
        jz      .Lcc_need_uf
        cmpq    EQ_CAP_UF(%rbp), %rax
        ja      .Lcc_need_uf
        movq    EQ_ACTIVE_APPS(%rbp), %r13
        testq   %r13, %r13
        jz      .Lcc_need_uf
        movq    EQ_UF_TOUCHED(%rbp), %rdx
        testq   %rdx, %rdx
        jz      .Lcc_need_uf

        /* 1. Initialize uf_parent[t] = t, uf_touched[t] = 0 for t = 0..nnodes-1 */
        xorl    %ecx, %ecx
.Lcc_init:
        cmpl    12(%rsp), %ecx
        jae     .Lcc_init_done
        movl    %ecx, (%r12, %rcx, 4)
        movl    $0, (%rdx, %rcx, 4)
        incl    %ecx
        jmp     .Lcc_init
.Lcc_init_done:

        /* 2. Union bound VAR/LOCAL terms with their deref targets */
        movl    $1, %r14d                   /* t = 1 */
.Lcc_scan:
        cmpl    12(%rsp), %r14d
        jae     .Lcc_scan_done
        movl    %r14d, %eax
        leaq    (%rax, %rax, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movzbl  NODE_KIND(%rcx), %edx
        cmpl    $KIND_VAR, %edx
        je      .Lcc_union_var
        cmpl    $KIND_LOCAL, %edx
        jne     .Lcc_scan_next
.Lcc_union_var:
        movq    %rbx, %rdi
        movl    %r14d, %esi
        call    .Leq_deref
        cmpl    %r14d, %eax
        je      .Lcc_scan_next
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r14d, %edx
        movl    %eax, %ecx
        movq    EQ_UF_TOUCHED(%rbp), %r8
        call    .Leq_uf_union
.Lcc_scan_next:
        incl    %r14d
        jmp     .Lcc_scan
.Lcc_scan_done:

        /* 3. Union all asserted bubble equalities eqv->eq_pairs[0..neq_pairs) */
        xorl    %r14d, %r14d
.Lcc_eq_loop:
        cmpq    EQ_NPAIRS(%rbp), %r14
        jae     .Lcc_fp_outer
        movq    EQ_PAIRS(%rbp), %rax
        movl    (%rax, %r14, 8), %esi       /* left */
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %r15d
        movq    EQ_PAIRS(%rbp), %rax
        movl    4(%rax, %r14, 8), %esi      /* right */
        movq    %rbx, %rdi
        call    .Leq_deref
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r15d, %edx
        movl    %eax, %ecx
        movq    EQ_UF_TOUCHED(%rbp), %r8
        call    .Leq_uf_union
        incq    %r14
        jmp     .Lcc_eq_loop

        /* 4. Congruence-closure fixed-point loop (touched-class active APP filter) */
.Lcc_fp_outer:
        movl    $0, 8(%rsp)                 /* changed = 0 */
        movq    $0, 0(%rsp)                 /* napps = 0 */
        movl    $1, %r14d                   /* t = 1 */
.Lcc_act_loop:
        cmpl    12(%rsp), %r14d
        jae     .Lcc_act_done
        movl    %r14d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_NODES(%rbx), %r15
        movzbl  NODE_KIND(%r15), %edx
        cmpl    $KIND_APP, %edx
        jne     .Lcc_act_next
        movl    NODE_NARGS(%r15), %r11d
        testl   %r11d, %r11d
        jz      .Lcc_act_next
        movl    NODE_ARGS(%r15), %r10d
        xorl    %r9d, %r9d
.Lcc_act_arg:
        cmpl    %r11d, %r9d
        jae     .Lcc_act_next
        movq    VM_ARGV(%rbx), %rax
        leal    (%r10, %r9), %edx
        movl    (%rax, %rdx, 4), %edx
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        call    .Leq_uf_find                /* preserves r9, r10, r11, r14, r15 */
        movq    EQ_UF_TOUCHED(%rbp), %rcx
        cmpl    $0, (%rcx, %rax, 4)
        jne     .Lcc_act_push
        incl    %r9d
        jmp     .Lcc_act_arg
.Lcc_act_push:
        movq    0(%rsp), %rax
        movl    %r14d, (%r13, %rax, 4)
        incq    %rax
        movq    %rax, 0(%rsp)
.Lcc_act_next:
        incl    %r14d
        jmp     .Lcc_act_loop
.Lcc_act_done:

        movq    $0, 16(%rsp)                /* i = 0 */
.Lcc_i_loop:
        movq    16(%rsp), %rax
        cmpq    0(%rsp), %rax
        jae     .Lcc_fp_check
        movl    (%r13, %rax, 4), %r14d      /* u = active_apps[i] */
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r14d, %edx
        call    .Leq_uf_find
        movl    %eax, 32(%rsp)              /* ru */

        movq    16(%rsp), %rax
        incq    %rax
        movq    %rax, 24(%rsp)              /* j = i + 1 */
.Lcc_j_loop:
        movq    24(%rsp), %rax
        cmpq    0(%rsp), %rax
        jae     .Lcc_i_next
        movl    (%r13, %rax, 4), %r15d      /* v = active_apps[j] */
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r15d, %edx
        call    .Leq_uf_find
        cmpl    32(%rsp), %eax
        je      .Lcc_j_next                 /* already equivalent */

        /* Compare symbol & arity of u and v */
        movl    %r14d, %ecx
        leaq    (%rcx, %rcx, 4), %rcx
        shlq    $3, %rcx
        addq    VM_NODES(%rbx), %rcx
        movl    %r15d, %edx
        leaq    (%rdx, %rdx, 4), %rdx
        shlq    $3, %rdx
        addq    VM_NODES(%rbx), %rdx
        movq    NODE_VAL(%rcx), %r8
        cmpq    NODE_VAL(%rdx), %r8
        jne     .Lcc_j_next
        movl    NODE_NARGS(%rcx), %r8d
        cmpl    NODE_NARGS(%rdx), %r8d
        jne     .Lcc_j_next

        /* Check pairwise argument equivalence under uf_parent */
        movl    NODE_ARGS(%rcx), %r9d       /* args_u */
        movl    NODE_ARGS(%rdx), %r10d      /* args_v */
        xorl    %r11d, %r11d                /* k = 0 */
.Lcc_arg_loop:
        cmpl    %r8d, %r11d
        jae     .Lcc_cong_match
        movq    VM_ARGV(%rbx), %rax
        leal    (%r9, %r11), %edx
        movl    (%rax, %rdx, 4), %edx
        pushq   %r8
        pushq   %r9
        pushq   %r10
        pushq   %r11
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        call    .Leq_uf_find
        movl    %eax, %ecx
        movq    0(%rsp), %r11
        movq    8(%rsp), %r10
        movq    VM_ARGV(%rbx), %rax
        leal    (%r10, %r11), %edx
        movl    (%rax, %rdx, 4), %edx
        pushq   %rcx
        subq    $8, %rsp
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        call    .Leq_uf_find
        addq    $8, %rsp
        popq    %rcx
        popq    %r11
        popq    %r10
        popq    %r9
        popq    %r8
        cmpl    %ecx, %eax
        jne     .Lcc_j_next
        incl    %r11d
        jmp     .Lcc_arg_loop

.Lcc_cong_match:
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r14d, %edx
        movl    %r15d, %ecx
        movq    EQ_UF_TOUCHED(%rbp), %r8
        call    .Leq_uf_union
        testl   %eax, %eax
        jz      .Lcc_j_next
        movl    $1, 8(%rsp)                 /* changed = 1 */
        movq    %r12, %rdi
        movq    EQ_CAP_UF(%rbp), %rsi
        movl    %r14d, %edx
        call    .Leq_uf_find
        movl    %eax, 32(%rsp)              /* refresh ru */

.Lcc_j_next:
        incq    24(%rsp)
        jmp     .Lcc_j_loop

.Lcc_i_next:
        incq    16(%rsp)
        jmp     .Lcc_i_loop

.Lcc_fp_check:
        cmpl    $0, 8(%rsp)
        jne     .Lcc_fp_outer

        movq    $TC_TRUE, %rax
        jmp     .Lcc_ret
.Lcc_need_uf:
        movq    $TC_NEED_UF, %rax
.Lcc_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_cc_close, .-tcalc_x86_eq_cc_close

/* ========================================================================= *
 * 3. tcalc_x86_eq_same_rational(vm [%rdi], eqv [%rsi], a [%edx], b [%ecx])  *
 *    Coinductive bisimilarity (optionally modulo congruence-closure bubble) *
 * ========================================================================= */
        .globl  tcalc_x86_eq_same_rational
        .type   tcalc_x86_eq_same_rational, @function
tcalc_x86_eq_same_rational:
.Leq_same_rational:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $8, %rsp

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movl    %edx, %r12d                 /* a */
        movl    %ecx, %r13d                 /* b */

        cmpq    $2, VM_CAPWORK(%rbx)
        jb      .Lsr_need_work
        movq    %rbx, %rdi
        call    .Leq_pairs_begin
        movq    VM_WORK(%rbx), %rax
        movl    %r12d, 0(%rax)
        movl    %r13d, 4(%rax)
        movq    $2, %r14                    /* sp = 2 */

.Lsr_loop:
        testq   %r14, %r14
        jz      .Lsr_true
        movq    %rbx, %rdi
        call    .Leq_fuel_tick
        testl   %eax, %eax
        jz      .Lsr_budget

        subq    $2, %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %esi       /* raw_x */
        movl    4(%rax, %r14, 4), %r15d     /* raw_y */
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %r12d                 /* x */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        call    .Leq_deref
        movl    %eax, %r13d                 /* y */

        cmpl    %r13d, %r12d
        je      .Lsr_loop

        /* Optional congruence-closure bubble equivalence check */
        testq   %rbp, %rbp
        jz      .Lsr_no_bub
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lsr_no_bub
        movq    %rbp, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_cc_equiv
        testq   %rax, %rax
        jnz     .Lsr_loop

.Lsr_no_bub:
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r9
        shlq    $3, %r9
        addq    VM_NODES(%rbx), %r9

        /* Reject @apply to keep HO semantics strictly separated */
        movzbl  NODE_FLAGS(%r8), %eax
        orb     NODE_FLAGS(%r9), %al
        testb   $FLAG_HAS_APPLY, %al
        jnz     .Lsr_host

        movzbl  NODE_KIND(%r8), %ecx
        cmpb    NODE_KIND(%r9), %cl
        jne     .Lsr_false
        cmpl    $KIND_APP, %ecx
        je      .Lsr_rigid_ok
        cmpl    $KIND_LAM, %ecx
        jne     .Lsr_false
.Lsr_rigid_ok:
        movq    NODE_VAL(%r8), %rax
        cmpq    NODE_VAL(%r9), %rax
        jne     .Lsr_false
        movl    NODE_NARGS(%r8), %ecx
        cmpl    NODE_NARGS(%r9), %ecx
        jne     .Lsr_false

        /* Coinductive memoization via pairs_add */
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_pairs_add
        testq   %rax, %rax
        js      .Lsr_ret
        jz      .Lsr_loop                   /* coinductive cycle hit -> equal */

        /* Reload nodes and push children */
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r9
        shlq    $3, %r9
        addq    VM_NODES(%rbx), %r9
        movl    NODE_NARGS(%r8), %ecx
        testl   %ecx, %ecx
        jz      .Lsr_loop
        leaq    (%r14, %rcx, 2), %rax
        cmpq    VM_CAPWORK(%rbx), %rax
        ja      .Lsr_need_work
        movl    NODE_ARGS(%r8), %r10d
        movl    NODE_ARGS(%r9), %r11d
        movq    VM_ARGV(%rbx), %rdx
        movq    VM_WORK(%rbx), %rsi
        xorl    %edi, %edi
.Lsr_push:
        leal    (%r10, %rdi), %eax
        movl    (%rdx, %rax, 4), %eax
        movl    %eax, (%rsi, %r14, 4)
        leal    (%r11, %rdi), %eax
        movl    (%rdx, %rax, 4), %eax
        movl    %eax, 4(%rsi, %r14, 4)
        addq    $2, %r14
        incl    %edi
        cmpl    %ecx, %edi
        jb      .Lsr_push
        jmp     .Lsr_loop

.Lsr_true:
        movq    $TC_TRUE, %rax
        jmp     .Lsr_ret
.Lsr_false:
        movq    $TC_FALSE, %rax
        jmp     .Lsr_ret
.Lsr_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lsr_ret
.Lsr_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lsr_ret
.Lsr_host:
        movq    $TC_NEEDS_HOST, %rax
.Lsr_ret:
        addq    $8, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_same_rational, .-tcalc_x86_eq_same_rational

/* ========================================================================= *
 * 4. tcalc_x86_eq_unify_rational(vm [%rdi], eqv [%rsi], a [%edx], b [%ecx]) *
 *    Huet (1976) rational-tree DAG unification (no acyclicity check).       *
 * ========================================================================= */
        .globl  tcalc_x86_eq_unify_rational
        .type   tcalc_x86_eq_unify_rational, @function
tcalc_x86_eq_unify_rational:
.Leq_unify_rational:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=entry_mark, [rsp+8]=rc */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movl    %edx, %r12d                 /* a */
        movl    %ecx, %r13d                 /* b */
        movq    VM_NTRAIL(%rbx), %rax
        movq    %rax, 0(%rsp)               /* entry_mark */

        cmpq    $2, VM_CAPWORK(%rbx)
        jb      .Lur_need_work
        movq    %rbx, %rdi
        call    .Leq_pairs_begin
        movq    VM_WORK(%rbx), %rax
        movl    %r12d, 0(%rax)
        movl    %r13d, 4(%rax)
        movq    $2, %r14                    /* sp = 2 */

.Lur_loop:
        testq   %r14, %r14
        jz      .Lur_true
        movq    %rbx, %rdi
        call    .Leq_fuel_tick
        testl   %eax, %eax
        jz      .Lur_budget

        subq    $2, %r14
        movq    VM_WORK(%rbx), %rax
        movl    (%rax, %r14, 4), %esi
        movl    4(%rax, %r14, 4), %r15d
        movq    %rbx, %rdi
        call    .Leq_deref
        movl    %eax, %r12d                 /* x */
        movq    %rbx, %rdi
        movl    %r15d, %esi
        call    .Leq_deref
        movl    %eax, %r13d                 /* y */

        cmpl    %r13d, %r12d
        je      .Lur_loop

        /* Optional congruence-closure bubble equivalence check */
        testq   %rbp, %rbp
        jz      .Lur_no_bub
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lur_no_bub
        movq    %rbp, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_cc_equiv
        testq   %rax, %rax
        jnz     .Lur_loop

.Lur_no_bub:
        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r9
        shlq    $3, %r9
        addq    VM_NODES(%rbx), %r9

        movzbl  NODE_FLAGS(%r8), %eax
        orb     NODE_FLAGS(%r9), %al
        testb   $FLAG_HAS_APPLY, %al
        jnz     .Lur_host

        movzbl  NODE_KIND(%r8), %ecx
        movzbl  NODE_KIND(%r9), %edx

        /* Check if x or y is VAR / LOCAL */
        xorl    %r10d, %r10d
        cmpl    $KIND_VAR, %ecx
        je      .Lur_xv
        cmpl    $KIND_LOCAL, %ecx
        jne     .Lur_chk_yv
.Lur_xv:
        movl    $1, %r10d
.Lur_chk_yv:
        xorl    %r11d, %r11d
        cmpl    $KIND_VAR, %edx
        je      .Lur_yv
        cmpl    $KIND_LOCAL, %edx
        jne     .Lur_var_disp
.Lur_yv:
        movl    $1, %r11d

.Lur_var_disp:
        testl   %r10d, %r10d
        jz      .Lur_not_xvar
        testl   %r11d, %r11d
        jz      .Lur_bind_x
        /* Both variables: canonical order via bind_first */
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_bind_first
        testl   %eax, %eax
        jnz     .Lur_bind_x
.Lur_bind_y:
        movq    %rbx, %rdi
        movl    %r13d, %esi
        movl    %r12d, %edx
        call    .Leq_bind_node
        testq   %rax, %rax
        js      .Lur_rb_err
        jmp     .Lur_loop
.Lur_bind_x:
        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_bind_node
        testq   %rax, %rax
        js      .Lur_rb_err
        jmp     .Lur_loop

.Lur_not_xvar:
        testl   %r11d, %r11d
        jnz     .Lur_bind_y

        /* Rigid-rigid: APP/LAM with identical symbol and arity */
        cmpl    %edx, %ecx
        jne     .Lur_clash
        cmpl    $KIND_APP, %ecx
        je      .Lur_rigid_ok
        cmpl    $KIND_LAM, %ecx
        jne     .Lur_clash
.Lur_rigid_ok:
        movq    NODE_VAL(%r8), %rax
        cmpq    NODE_VAL(%r9), %rax
        jne     .Lur_clash
        movl    NODE_NARGS(%r8), %ecx
        cmpl    NODE_NARGS(%r9), %ecx
        jne     .Lur_clash

        movq    %rbx, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_pairs_add
        testq   %rax, %rax
        js      .Lur_rb_err
        jz      .Lur_loop

        movl    %r12d, %eax
        leaq    (%rax, %rax, 4), %r8
        shlq    $3, %r8
        addq    VM_NODES(%rbx), %r8
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r9
        shlq    $3, %r9
        addq    VM_NODES(%rbx), %r9
        movl    NODE_NARGS(%r8), %ecx
        testl   %ecx, %ecx
        jz      .Lur_loop
        leaq    (%r14, %rcx, 2), %rax
        cmpq    VM_CAPWORK(%rbx), %rax
        ja      .Lur_need_work_rb
        movl    NODE_ARGS(%r8), %r10d
        movl    NODE_ARGS(%r9), %r11d
        movq    VM_ARGV(%rbx), %rdx
        movq    VM_WORK(%rbx), %rsi
        xorl    %edi, %edi
.Lur_push:
        leal    (%r10, %rdi), %eax
        movl    (%rdx, %rax, 4), %eax
        movl    %eax, (%rsi, %r14, 4)
        leal    (%r11, %rdi), %eax
        movl    (%rdx, %rax, 4), %eax
        movl    %eax, 4(%rsi, %r14, 4)
        addq    $2, %r14
        incl    %edi
        cmpl    %ecx, %edi
        jb      .Lur_push
        jmp     .Lur_loop

.Lur_clash:
        /* Lazy CC refresh on clash if bubble_en (catches newly ground subterms from prior bindings) */
        testq   %rbp, %rbp
        jz      .Lur_rb_false
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lur_rb_false
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lur_rb_err
        movq    %rbp, %rdi
        movl    %r12d, %esi
        movl    %r13d, %edx
        call    .Leq_cc_equiv
        testq   %rax, %rax
        jnz     .Lur_loop
        jmp     .Lur_rb_false

.Lur_true:
        /* Enforce Huet 3-color acyclicity when TR_PROFILE_FINITE (rational_en == 0) */
        testq   %rbp, %rbp
        jz      .Lur_ret_true
        cmpl    $0, EQ_RATIONAL_EN(%rbp)
        jne     .Lur_ret_true
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi
        call    .Leq_acyclic
        cmpq    $TC_TRUE, %rax
        jne     .Lur_rb_err
.Lur_ret_true:
        movq    $TC_TRUE, %rax
        jmp     .Lur_ret
.Lur_need_work:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lur_ret
.Lur_need_work_rb:
        movq    $TC_NEED_WORK, %rax
        jmp     .Lur_rb_err
.Lur_budget:
        movq    $TC_BUDGET, %rax
        jmp     .Lur_rb_err
.Lur_host:
        movq    $TC_NEEDS_HOST, %rax
        jmp     .Lur_rb_err
.Lur_rb_false:
        xorl    %eax, %eax
.Lur_rb_err:
        movq    %rax, 8(%rsp)
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi
        call    .Leq_undo
        testq   %rbp, %rbp
        jz      .Lur_rb_done
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lur_rb_done
        cmpq    $TC_NEED_UF, 8(%rsp)
        je      .Lur_rb_done
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
.Lur_rb_done:
        movq    8(%rsp), %rax
.Lur_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_unify_rational, .-tcalc_x86_eq_unify_rational

/* ========================================================================= *
 * 5. tcalc_x86_eq_separated_rational(vm [%rdi], eqv [%rsi]) -> %rax         *
 * ========================================================================= */
        .globl  tcalc_x86_eq_separated_rational
        .type   tcalc_x86_eq_separated_rational, @function
tcalc_x86_eq_separated_rational:
.Leq_separated_rational:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */

        /* Check active state disequations vm->ds[0..eqv->nds) */
        xorl    %r12d, %r12d
        movq    EQ_NDS(%rbp), %r13
.Lsep_ds_loop:
        cmpq    %r13, %r12
        jae     .Lsep_told_init
        movq    VM_DS(%rbx), %rax
        movq    %r12, %rcx
        shlq    $4, %rcx
        cmpl    $0, DS_LIVE(%rax, %rcx, 1)
        je      .Lsep_ds_next
        movl    DS_LEFT(%rax, %rcx, 1), %edx
        movl    DS_RIGHT(%rax, %rcx, 1), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_same_rational
        testq   %rax, %rax
        js      .Lsep_ret
        jnz     .Lsep_false
.Lsep_ds_next:
        incq    %r12
        jmp     .Lsep_ds_loop

.Lsep_told_init:
        xorl    %r12d, %r12d
        movq    VM_NTOLD(%rbx), %r13
.Lsep_told_loop:
        cmpq    %r13, %r12
        jae     .Lsep_true
        movq    VM_TOLD(%rbx), %rax
        movl    (%rax, %r12, 8), %edx
        movl    4(%rax, %r12, 8), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_same_rational
        testq   %rax, %rax
        js      .Lsep_ret
        jnz     .Lsep_false
        incq    %r12
        jmp     .Lsep_told_loop

.Lsep_true:
        movq    $TC_TRUE, %rax
        jmp     .Lsep_ret
.Lsep_false:
        xorl    %eax, %eax
.Lsep_ret:
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_separated_rational, .-tcalc_x86_eq_separated_rational

/* ========================================================================= *
 * 6. tcalc_x86_eq_possible_rational(vm [%rdi], eqv [%rsi], a [%edx],        *
 *                                   b [%ecx]) -> %rax                       *
 * ========================================================================= */
        .globl  tcalc_x86_eq_possible_rational
        .type   tcalc_x86_eq_possible_rational, @function
tcalc_x86_eq_possible_rational:
.Leq_possible_rational:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movq    VM_NTRAIL(%rbx), %r12       /* saved mark */

        call    .Leq_unify_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lpr_ret

        /* If bubble_en, recompute CC over newly unified bindings before separated */
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lpr_sep
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lpr_undo_ret

.Lpr_sep:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_separated_rational
.Lpr_undo_ret:
        movq    %rax, %r13
        movq    %rbx, %rdi
        movq    %r12, %rsi
        call    .Leq_undo
        /* Restore CC to pre-probe bindings if bubble_en */
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lpr_done
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
.Lpr_done:
        movq    %r13, %rax
.Lpr_ret:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_possible_rational, .-tcalc_x86_eq_possible_rational

/* ========================================================================= *
 * Internal helper: .Leq_guard_scan(vm [%rdi], eqv [%rsi], g [%rdx]) -> %rax *
 *   Handles G_NONE, G_COUNT, G_ANY, G_COLLECT under rational/bubble profile *
 * ========================================================================= */
.Leq_guard_scan:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $24, %rsp                   /* [rsp+0]=def_cnt, [rsp+8]=undet */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movq    %rdx, %r12                  /* g */
        movq    $0, 0(%rsp)
        movl    $0, 8(%rsp)

        /* G_COLLECT invalid seen list check */
        cmpl    $G_COLLECT, EG_KIND(%r12)
        jne     .Lgs_init
        cmpq    $0, EG_NUMBER(%r12)
        je      .Lgs_init
        cmpq    $0, EG_SEEN(%r12)
        je      .Lgs_false

.Lgs_init:
        movl    VM_FIRST_OCC(%rbx), %r13d
.Lgs_loop:
        cmpl    $TR_NIL, %r13d
        je      .Lgs_done
        movq    %rbx, %rdi
        call    .Leq_fuel_tick
        testl   %eax, %eax
        jz      .Lgs_budget

        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    EG_SPACE(%r12), %ecx
        cmpl    $TR_SPACE_ANY, %ecx
        je      .Lgs_chk_schema
        cmpl    SLOT_SPACE(%r15), %ecx
        jne     .Lgs_next

.Lgs_chk_schema:
        cmpl    $0, SLOT_SCHEMA(%r15)
        jne     .Lgs_schema_slot
        movl    SLOT_LABEL(%r15), %r14d

        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    EG_A(%r12), %edx
        movl    %r14d, %ecx
        call    .Leq_same_rational
        testq   %rax, %rax
        js      .Lgs_ret
        jnz     .Lgs_is_def

        cmpl    $G_ANY, EG_KIND(%r12)
        je      .Lgs_next

        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    EG_A(%r12), %edx
        movl    %r14d, %ecx
        call    .Leq_possible_rational
        testq   %rax, %rax
        js      .Lgs_ret
        jnz     .Lgs_false                  /* POSSIBLE fails NONE/COUNT/COLLECT */
        jmp     .Lgs_next

.Lgs_schema_slot:
        cmpl    $G_ANY, EG_KIND(%r12)
        je      .Lgs_next
        movq    EQ_SLOT_OPENED(%rbp), %rax
        testq   %rax, %rax
        jz      .Lgs_host
        movl    %r13d, %ecx
        cmpq    EQ_NSL(%rbp), %rcx
        jae     .Lgs_host
        movl    (%rax, %rcx, 4), %ecx
        testl   %ecx, %ecx
        jz      .Lgs_host
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    EG_A(%r12), %edx
        call    .Leq_possible_rational
        testq   %rax, %rax
        js      .Lgs_ret
        jz      .Lgs_next
        movl    $1, 8(%rsp)                 /* UNDETERMINED; keep scanning for refusal */
        jmp     .Lgs_next

.Lgs_is_def:
        movl    EG_KIND(%r12), %eax
        cmpl    $G_ANY, %eax
        je      .Lgs_true
        cmpl    $G_NONE, %eax
        je      .Lgs_false
        cmpl    $G_COLLECT, %eax
        jne     .Lgs_inc_def
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movq    EG_SEEN(%r12), %rdi
        movq    EG_NUMBER(%r12), %rsi
        movq    SLOT_ID(%r15), %rdx
        call    .Leq_bsearch_u64
        testl   %eax, %eax
        jz      .Lgs_false
.Lgs_inc_def:
        incq    0(%rsp)

.Lgs_next:
        movl    %r13d, %eax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    VM_SL(%rbx), %r15
        movl    SLOT_NEXT(%r15), %r13d
        jmp     .Lgs_loop

.Lgs_done:
        movl    EG_KIND(%r12), %eax
        cmpl    $G_ANY, %eax
        je      .Lgs_false
        cmpl    $0, 8(%rsp)
        jne     .Lgs_undet
        cmpl    $G_NONE, %eax
        je      .Lgs_true
        movq    0(%rsp), %rcx
        cmpq    EG_NUMBER(%r12), %rcx
        jne     .Lgs_false
.Lgs_true:
        movq    $TC_TRUE, %rax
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
.Lgs_host:
        movq    $TC_NEEDS_HOST, %rax
.Lgs_ret:
        addq    $24, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * Internal helper: .Leq_decide_guards(vm [%rdi], eqv [%rsi], guards [%rdx], *
 *                                     nguards [%rcx], out_fail [%r8]) -> rax*
 * ========================================================================= */
.Leq_decide_guards:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $40, %rsp
        /* [rsp+0]  = val_a (int64)
         * [rsp+8]  = val_b (int64)
         * [rsp+16] = out_fail (uint64*)
         * [rsp+24] = any_undet (uint32) */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movq    %rdx, %r12                  /* guards */
        movq    %rcx, %r13                  /* nguards */
        movq    %r8, 16(%rsp)
        movl    $0, 24(%rsp)
        xorl    %r14d, %r14d                /* i = 0 */

.Ldg_loop:
        cmpq    %r13, %r14
        jae     .Ldg_done
        movq    %r14, %rax
        leaq    (%rax, %rax, 4), %r15
        shlq    $3, %r15
        addq    %r12, %r15                  /* g = &guards[i] */
        movl    EG_KIND(%r15), %eax

        cmpl    $G_EQUAL, %eax
        je      .Ldg_eq
        cmpl    $G_DIFFERENT, %eax
        je      .Ldg_diff
        cmpl    $G_LESS, %eax
        je      .Ldg_arith
        cmpl    $G_LE, %eax
        je      .Ldg_arith
        cmpl    $G_NONE, %eax
        je      .Ldg_scan
        cmpl    $G_COUNT, %eax
        je      .Ldg_scan
        cmpl    $G_ANY, %eax
        je      .Ldg_scan
        cmpl    $G_COLLECT, %eax
        je      .Ldg_scan
        jmp     .Ldg_host

.Ldg_eq:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    EG_A(%r15), %edx
        movl    EG_B(%r15), %ecx
        call    .Leq_same_rational
        jmp     .Ldg_check_rc

.Ldg_diff:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movl    EG_A(%r15), %edx
        movl    EG_B(%r15), %ecx
        call    .Leq_possible_rational
        testq   %rax, %rax
        js      .Ldg_ret
        /* DIFF holds iff possible == 0 */
        testq   %rax, %rax
        setz    %al
        movzbl  %al, %eax
        jmp     .Ldg_check_rc

.Ldg_arith:
        movq    %rbx, %rdi
        movl    EG_A(%r15), %esi
        leaq    0(%rsp), %rdx
        call    .Leq_eval_arith
        cmpq    $-1, %rax
        je      .Ldg_undet
        testq   %rax, %rax
        jz      .Ldg_fail

        movq    %rbx, %rdi
        movl    EG_B(%r15), %esi
        leaq    8(%rsp), %rdx
        call    .Leq_eval_arith
        cmpq    $-1, %rax
        je      .Ldg_undet
        testq   %rax, %rax
        jz      .Ldg_fail

        movq    0(%rsp), %rax
        cmpl    $G_LESS, EG_KIND(%r15)
        jne     .Ldg_le
        cmpq    8(%rsp), %rax
        jge     .Ldg_fail
        jmp     .Ldg_next
.Ldg_le:
        cmpq    8(%rsp), %rax
        jg      .Ldg_fail
        jmp     .Ldg_next

.Ldg_scan:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r15, %rdx
        call    .Leq_guard_scan
.Ldg_check_rc:
        cmpq    $-1, %rax
        je      .Ldg_undet
        jl      .Ldg_ret
        testq   %rax, %rax
        jz      .Ldg_fail
        jmp     .Ldg_next

.Ldg_undet:
        movl    $1, 24(%rsp)
.Ldg_next:
        incq    %r14
        jmp     .Ldg_loop

.Ldg_fail:
        movq    16(%rsp), %rcx
        testq   %rcx, %rcx
        jz      .Ldg_fail_rc
        movq    %r14, (%rcx)
.Ldg_fail_rc:
        movq    $TC_STEP_GUARD_FAIL, %rax
        jmp     .Ldg_ret

.Ldg_done:
        cmpl    $0, 24(%rsp)
        jne     .Ldg_ret_undet
        movq    $TC_TRUE, %rax
        jmp     .Ldg_ret
.Ldg_ret_undet:
        movq    $TC_UNDETERMINED, %rax
        jmp     .Ldg_ret
.Ldg_host:
        movq    $TC_NEEDS_HOST, %rax
.Ldg_ret:
        addq    $40, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret

/* ========================================================================= *
 * 7. tcalc_x86_eq_decide_step(vm [%rdi], eqv [%rsi], step [%rdx],           *
 *                             out_failed_guard [%rcx]) -> %rax              *
 *    Whole Phase-5 step decision under TR_PROFILE_RATIONAL / bubbles.       *
 * ========================================================================= */
        .globl  tcalc_x86_eq_decide_step
        .type   tcalc_x86_eq_decide_step, @function
tcalc_x86_eq_decide_step:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        subq    $56, %rsp
        /* [rsp+0]  = entry_mark
         * [rsp+8]  = entry_fuel
         * [rsp+16] = entry_told
         * [rsp+24] = entry_ntold
         * [rsp+32] = out_failed_guard
         * [rsp+40] = saved_rc */

        movq    %rdi, %rbx                  /* vm */
        movq    %rsi, %rbp                  /* eqv */
        movq    %rdx, %r12                  /* step */
        movq    %rcx, 32(%rsp)

        movq    VM_NTRAIL(%rbx), %rax
        movq    %rax, 0(%rsp)
        movq    VM_FUEL(%rbx), %rax
        movq    %rax, 8(%rsp)
        movq    VM_TOLD(%rbx), %rax
        movq    %rax, 16(%rsp)
        movq    VM_NTOLD(%rbx), %rax
        movq    %rax, 24(%rsp)

        /* Initial congruence closure if bubble_en */
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lds_use_init
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lds_rollback_grow

.Lds_use_init:
        /* 1. Unify takes/reads (pat[i] = lab[i]) */
        xorl    %r14d, %r14d
        movq    ES_NUSE(%r12), %r15
.Lds_use_loop:
        cmpq    %r15, %r14
        jae     .Lds_use_done
        movq    ES_PAT(%r12), %rax
        movl    (%rax, %r14, 4), %edx
        movq    ES_LAB(%r12), %rax
        movl    (%rax, %r14, 4), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_unify_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err
        incq    %r14
        jmp     .Lds_use_loop
.Lds_use_done:

        cmpl    $0, ES_ASK_CUT(%r12)
        jne     .Lds_before_tells

        /* ---- AskAfterTells ---- */
        xorl    %r14d, %r14d
        movq    ES_NTELLS(%r12), %r15
.Lds_at_tells:
        cmpq    %r15, %r14
        jae     .Lds_at_cc
        movq    ES_TELLS(%r12), %rax
        movl    (%rax, %r14, 8), %edx
        movl    4(%rax, %r14, 8), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_unify_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err
        incq    %r14
        jmp     .Lds_at_tells

.Lds_at_cc:
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lds_at_sep
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lds_rollback_grow

.Lds_at_sep:
        movq    ES_APART(%r12), %rax
        movq    %rax, VM_TOLD(%rbx)
        movq    ES_NAPART(%r12), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_separated_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err

        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    ES_GUARDS(%r12), %rdx
        movq    ES_NGUARDS(%r12), %rcx
        movq    32(%rsp), %r8
        call    .Leq_decide_guards
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err
        jmp     .Lds_admit

        /* ---- AskBeforeTells ---- */
.Lds_before_tells:
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lds_bt_sep1
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lds_rollback_grow

.Lds_bt_sep1:
        movq    $0, VM_TOLD(%rbx)
        movq    $0, VM_NTOLD(%rbx)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_separated_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err

        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    ES_GUARDS(%r12), %rdx
        movq    ES_NGUARDS(%r12), %rcx
        movq    32(%rsp), %r8
        call    .Leq_decide_guards
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err

        xorl    %r14d, %r14d
        movq    ES_NTELLS(%r12), %r15
.Lds_bt_tells:
        cmpq    %r15, %r14
        jae     .Lds_bt_cc2
        movq    ES_TELLS(%r12), %rax
        movl    (%rax, %r14, 8), %edx
        movl    4(%rax, %r14, 8), %ecx
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_unify_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err
        incq    %r14
        jmp     .Lds_bt_tells

.Lds_bt_cc2:
        cmpl    $0, EQ_BUBBLE_EN(%rbp)
        je      .Lds_bt_sep2
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_cc_close
        testq   %rax, %rax
        js      .Lds_rollback_grow

.Lds_bt_sep2:
        movq    ES_APART(%r12), %rax
        movq    %rax, VM_TOLD(%rbx)
        movq    ES_NAPART(%r12), %rax
        movq    %rax, VM_NTOLD(%rbx)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        call    .Leq_separated_rational
        cmpq    $TC_TRUE, %rax
        jne     .Lds_check_err

.Lds_admit:
        movq    16(%rsp), %rcx
        movq    %rcx, VM_TOLD(%rbx)
        movq    24(%rsp), %rcx
        movq    %rcx, VM_NTOLD(%rbx)
        movq    $TC_TRUE, %rax
        jmp     .Lds_ret

.Lds_check_err:
        /* Grow/needs-host codes (<= -3 and != -8) restore entry fuel too */
        cmpq    $TC_STEP_GUARD_FAIL, %rax
        je      .Lds_rollback_keep_fuel
        cmpq    $TC_NEED_WORK, %rax
        jle     .Lds_rollback_grow
.Lds_rollback_keep_fuel:
        movq    %rax, 40(%rsp)
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi
        call    .Leq_undo
        movq    16(%rsp), %rcx
        movq    %rcx, VM_TOLD(%rbx)
        movq    24(%rsp), %rcx
        movq    %rcx, VM_NTOLD(%rbx)
        movq    40(%rsp), %rax
        jmp     .Lds_ret

.Lds_rollback_grow:
        movq    %rax, 40(%rsp)
        movq    %rbx, %rdi
        movq    0(%rsp), %rsi
        call    .Leq_undo
        movq    8(%rsp), %rcx
        movq    %rcx, VM_FUEL(%rbx)
        movq    16(%rsp), %rcx
        movq    %rcx, VM_TOLD(%rbx)
        movq    24(%rsp), %rcx
        movq    %rcx, VM_NTOLD(%rbx)
        movq    40(%rsp), %rax
.Lds_ret:
        addq    $56, %rsp
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   tcalc_x86_eq_decide_step, .-tcalc_x86_eq_decide_step

        .section .note.GNU-stack,"",@progbits
