/* Generated table rows. Expand with a caller-supplied row macro. */
#include <stdint.h>

#define CESTA_TABLE_TISA_TYPE_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), UNINIT, NoType) \
    cesta_table_apply_0(UINT64_C(1), U64, TyU64) \
    cesta_table_apply_0(UINT64_C(2), U32Z, TyU32Z) \
    cesta_table_apply_0(UINT64_C(3), I32S, TyI32S) \
    cesta_table_apply_0(UINT64_C(4), BOOL, TyBool) \
    cesta_table_apply_0(UINT64_C(5), PTR, TyPtr)

#define CESTA_TABLE_TISA_BIN_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), ADD, BinAdd, INTEGER, 1) \
    cesta_table_apply_0(UINT64_C(1), SUB, BinSub, INTEGER, 0) \
    cesta_table_apply_0(UINT64_C(2), AND, BinAnd, BITWISE, 1) \
    cesta_table_apply_0(UINT64_C(3), OR, BinOr, BITWISE, 1) \
    cesta_table_apply_0(UINT64_C(4), XOR, BinXor, BITWISE, 1) \
    cesta_table_apply_0(UINT64_C(5), MULLO, BinMulLo, INTEGER, 1) \
    cesta_table_apply_0(UINT64_C(6), SADD_CHK, BinSAddChk, CHECKED, 1) \
    cesta_table_apply_0(UINT64_C(7), SSUB_CHK, BinSSubChk, CHECKED, 0) \
    cesta_table_apply_0(UINT64_C(8), SMUL_CHK, BinSMulChk, CHECKED, 1) \
    cesta_table_apply_0(UINT64_C(9), SDIV, BinSDiv, INTEGER, 0) \
    cesta_table_apply_0(UINT64_C(10), SREM, BinSRem, INTEGER, 0)

#define CESTA_TABLE_TISA_SHIFT_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), SHL, ShiftLeft) \
    cesta_table_apply_0(UINT64_C(1), SHRU, ShiftRightU) \
    cesta_table_apply_0(UINT64_C(2), SHRS, ShiftRightS)

#define CESTA_TABLE_TISA_CMP_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), EQ, CondEq) \
    cesta_table_apply_0(UINT64_C(1), NE, CondNe) \
    cesta_table_apply_0(UINT64_C(2), ULT, CondUlt) \
    cesta_table_apply_0(UINT64_C(3), ULE, CondUle) \
    cesta_table_apply_0(UINT64_C(4), SLT, CondSlt) \
    cesta_table_apply_0(UINT64_C(5), SLE, CondSle)

#define CESTA_TABLE_TISA_OP_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), IMM, TYPED, NONE, NEVER) \
    cesta_table_apply_0(UINT64_C(1), MOV, INHERIT, NONE, NEVER) \
    cesta_table_apply_0(UINT64_C(2), BIN, TYPED, NONE, IF_CHECKED) \
    cesta_table_apply_0(UINT64_C(3), SHIFT, TYPED, NONE, NEVER) \
    cesta_table_apply_0(UINT64_C(4), EXTRACT, TYPED, NONE, NEVER) \
    cesta_table_apply_0(UINT64_C(5), ADDR, POINTER, ADDRESS, INVALID_INPUT) \
    cesta_table_apply_0(UINT64_C(6), LOAD, TYPED, READ, INVALID_INPUT) \
    cesta_table_apply_0(UINT64_C(7), STORE, NONE, WRITE, INVALID_INPUT) \
    cesta_table_apply_0(UINT64_C(8), CMP, BOOLEAN, NONE, NEVER) \
    cesta_table_apply_0(UINT64_C(9), SELECT, TYPED, NONE, NEVER)

#define CESTA_TABLE_TISA_SLOT_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(END, NONE) \
    cesta_table_apply_0(TYPE, NONE) \
    cesta_table_apply_0(DST, NONE) \
    cesta_table_apply_0(SRC1, X) \
    cesta_table_apply_0(SRC2, Y) \
    cesta_table_apply_0(SRC3, Z) \
    cesta_table_apply_0(BIN, NONE) \
    cesta_table_apply_0(SHIFT, NONE) \
    cesta_table_apply_0(CMP, NONE) \
    cesta_table_apply_0(WORD, NONE) \
    cesta_table_apply_0(OPERAND, OPERAND) \
    cesta_table_apply_0(AMOUNT, NONE) \
    cesta_table_apply_0(LSB, NONE) \
    cesta_table_apply_0(BITS, NONE) \
    cesta_table_apply_0(INDEX, INDEX) \
    cesta_table_apply_0(SCALE, NONE) \
    cesta_table_apply_0(REGION, NONE) \
    cesta_table_apply_0(DISP, NONE) \
    cesta_table_apply_0(WIDTH, NONE) \
    cesta_table_apply_0(FRAME, FRAME)

#define CESTA_TABLE_TISA_FORM_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(TImm, IMM, ONLY, TYPE, DST, WORD, END, END, END) \
    cesta_table_apply_0(TMov, MOV, ONLY, TYPE, DST, SRC1, END, END, END) \
    cesta_table_apply_0(TBin, BIN, REGISTER, BIN, TYPE, DST, SRC1, SRC2, END) \
    cesta_table_apply_0(TBinImm, BIN, IMMEDIATE, BIN, TYPE, DST, SRC1, WORD, END) \
    cesta_table_apply_0(TShift, SHIFT, ONLY, SHIFT, TYPE, DST, SRC1, AMOUNT, END) \
    cesta_table_apply_0(TExtract, EXTRACT, ONLY, TYPE, DST, SRC1, LSB, BITS, END) \
    cesta_table_apply_0(TAddr, ADDR, ONLY, REGION, DST, SRC1, INDEX, SCALE, DISP) \
    cesta_table_apply_0(TLoad, LOAD, REGION, TYPE, WIDTH, REGION, DST, SRC1, DISP) \
    cesta_table_apply_0(TLoadFrame, LOAD, FRAME, TYPE, DST, FRAME, END, END, END) \
    cesta_table_apply_0(TStore, STORE, REGISTER, WIDTH, REGION, SRC1, DISP, SRC2, END) \
    cesta_table_apply_0(TStoreImm, STORE, IMMEDIATE, WIDTH, REGION, SRC1, DISP, WORD, END) \
    cesta_table_apply_0(TCmp, CMP, ONLY, CMP, TYPE, DST, SRC1, OPERAND, END) \
    cesta_table_apply_0(TSelect, SELECT, ONLY, TYPE, DST, SRC3, SRC1, SRC2, END)

#define CESTA_TABLE_TISA_PART_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(END, END, none, none, UINT64_C(0)) \
    cesta_table_apply_0(INSTR, INSTR, instr, none, UINT64_C(0)) \
    cesta_table_apply_0(FIRST, CHILD, seq, first, UINT64_C(0)) \
    cesta_table_apply_0(SECOND, CHILD, seq, second, UINT64_C(1)) \
    cesta_table_apply_0(COND, REG, if_cond, cond_reg, UINT64_C(0)) \
    cesta_table_apply_0(YES, CHILD, if_cond, then_branch, UINT64_C(1)) \
    cesta_table_apply_0(NO, CHILD, if_cond, else_branch, UINT64_C(2)) \
    cesta_table_apply_0(IDX, REG, count_loop, idx_reg, UINT64_C(0)) \
    cesta_table_apply_0(BOUND, REG, count_loop, bound_reg, UINT64_C(0)) \
    cesta_table_apply_0(CAP, CAP, count_loop, max_iters, UINT64_C(0)) \
    cesta_table_apply_0(BODY, CHILD, count_loop, body, UINT64_C(0)) \
    cesta_table_apply_0(EIDX, REG, early_exit_loop, idx_reg, UINT64_C(0)) \
    cesta_table_apply_0(EBOUND, REG, early_exit_loop, bound_reg, UINT64_C(0)) \
    cesta_table_apply_0(CONT, REG, early_exit_loop, cont_reg, UINT64_C(0)) \
    cesta_table_apply_0(ECAP, CAP, early_exit_loop, max_iters, UINT64_C(0)) \
    cesta_table_apply_0(EBODY, CHILD, early_exit_loop, body, UINT64_C(0)) \
    cesta_table_apply_0(OUTCOME, OUTCOME, ret, outcome, UINT64_C(0)) \
    cesta_table_apply_0(VALUE, REG, ret, ret_reg, UINT64_C(0)) \
    cesta_table_apply_0(UNITS, PRICE, fund, units, UINT64_C(0)) \
    cesta_table_apply_0(PRICE, PRICE, funded_loop, units, UINT64_C(0)) \
    cesta_table_apply_0(REPEAT, CHILD, funded_loop, body, UINT64_C(0)) \
    cesta_table_apply_0(PAUSE, CHILD, funded_loop, pause, UINT64_C(1))

#define CESTA_TABLE_TISA_CTRL_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(UINT64_C(0), INSTR, TInstr, NONE, INSTR, END, END, END, END) \
    cesta_table_apply_0(UINT64_C(1), SEQ, TSeq, NONE, FIRST, SECOND, END, END, END) \
    cesta_table_apply_0(UINT64_C(2), IF, TIf, NONE, COND, YES, NO, END, END) \
    cesta_table_apply_0(UINT64_C(3), COUNT_LOOP, TCountLoop, NONE, IDX, BOUND, CAP, BODY, END) \
    cesta_table_apply_0(UINT64_C(4), EARLY_EXIT_LOOP, TEarlyLoop, NONE, EIDX, EBOUND, CONT, ECAP, EBODY) \
    cesta_table_apply_0(UINT64_C(5), RETURN, TReturn, NONE, OUTCOME, VALUE, END, END, END) \
    cesta_table_apply_0(UINT64_C(6), FUND, TFund, EXHAUST, UNITS, END, END, END, END) \
    cesta_table_apply_0(UINT64_C(7), FUNDED_LOOP, TFundedLoop, PAUSE, PRICE, REPEAT, PAUSE, END, END) \
    cesta_table_apply_0(UINT64_C(8), LEAVE, TLeave, NONE, END, END, END, END, END)

#define CESTA_TABLE_TISA_X86_BIN_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(ADD, ALU, UINT64_C(1), UINT64_C(0)) \
    cesta_table_apply_0(SUB, ALU, UINT64_C(41), UINT64_C(5)) \
    cesta_table_apply_0(AND, ALU, UINT64_C(33), UINT64_C(4)) \
    cesta_table_apply_0(OR, ALU, UINT64_C(9), UINT64_C(1)) \
    cesta_table_apply_0(XOR, ALU, UINT64_C(49), UINT64_C(6)) \
    cesta_table_apply_0(MULLO, PRODUCT, UINT64_C(175), UINT64_C(0)) \
    cesta_table_apply_0(SADD_CHK, ALU, UINT64_C(1), UINT64_C(0)) \
    cesta_table_apply_0(SSUB_CHK, ALU, UINT64_C(41), UINT64_C(5)) \
    cesta_table_apply_0(SMUL_CHK, PRODUCT, UINT64_C(175), UINT64_C(0)) \
    cesta_table_apply_0(SDIV, DIVISION, UINT64_C(247), UINT64_C(7)) \
    cesta_table_apply_0(SREM, DIVISION, UINT64_C(247), UINT64_C(7))

#define CESTA_TABLE_TISA_X86_LITERAL_ROWS(cesta_table_apply_0) \
    cesta_table_apply_0(I8, UINT64_C(131), UINT64_C(107)) \
    cesta_table_apply_0(I32, UINT64_C(129), UINT64_C(105))
