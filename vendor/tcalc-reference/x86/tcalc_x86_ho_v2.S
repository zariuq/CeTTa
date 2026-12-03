/* V2 accepts wide BVAR payloads, clamps downward shifts at zero, and
 * declines a cutoff that cannot be passed through the recursive uint32 ABI.
 * The original compilation unit remains the proof-pinned V1 image. */
#define TCALC_HO_WIDE_INDICES 1
#include "tcalc_x86_ho.S"

.text
.globl tcalc_x86_ho_shift_index
.type tcalc_x86_ho_shift_index,@function
/* (uint64 index, int32 delta, uint64 *out) -> 1 on success, 0 on overflow.
 * On overflow the output word remains untouched. */
tcalc_x86_ho_shift_index:
.Lho_shift_index:
        movslq  %esi, %rsi
        testq   %rsi, %rsi
        js      .Lhsi_negative
        addq    %rdi, %rsi
        jc      .Lhsi_range
        jmp     .Lhsi_store
.Lhsi_negative:
        addq    %rdi, %rsi
        jc      .Lhsi_store
        xorl    %esi, %esi
.Lhsi_store:
        movq    %rsi, (%rdx)
        movl    $1, %eax
        ret
.Lhsi_range:
        xorl    %eax, %eax
        ret
.size tcalc_x86_ho_shift_index,.-tcalc_x86_ho_shift_index
