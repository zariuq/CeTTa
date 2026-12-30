/* Typed projections of Instructions.data. The codecs share ordered fields,
 * admission and liveness share register demands, and the evaluators implement
 * word operations independently. This header requires no runtime library. */
#pragma once
#include "tisa.h"

#define TISA_LEN(xs) (sizeof(xs) / sizeof((xs)[0]))
#define TISA_COUNT_ROW(...) + 1
enum {
    TISA_NUM_OPS = 0 CESTA_TABLE_TISA_OP_ROWS(TISA_COUNT_ROW),
    TISA_NUM_BINS = 0 CESTA_TABLE_TISA_BIN_ROWS(TISA_COUNT_ROW)
};
_Static_assert(0 CESTA_TABLE_TISA_X86_BIN_ROWS(TISA_COUNT_ROW) == TISA_NUM_BINS,
               "every binary operation requires an x86 realization");
#undef TISA_COUNT_ROW

/* Cesta's Ref and Unique checks link each target recipe to one operation.
 * Designated indices also check the public IDs fit the dense C tables. */
#define TISA_NAME_ROW(id, code, name) [id] = #name,
static const char *const tisa_types[] = { CESTA_TABLE_TISA_TYPE_ROWS(TISA_NAME_ROW) };
static const char *const tisa_shifts[] = { CESTA_TABLE_TISA_SHIFT_ROWS(TISA_NAME_ROW) };
static const char *const tisa_comparisons[] = { CESTA_TABLE_TISA_CMP_ROWS(TISA_NAME_ROW) };
#undef TISA_NAME_ROW

static inline const char *tisa_type_name(TcIsaValType type) {
    return type != TISA_TYPE_UNINIT && (unsigned)type < TISA_LEN(tisa_types) ? tisa_types[type] : NULL;
}

typedef enum { TISA_DOMAIN_INTEGER, TISA_DOMAIN_BITWISE, TISA_DOMAIN_CHECKED } TcIsaBinDomain;
typedef struct { TcIsaBinDomain domain; bool commutes; } TcIsaBinary;
#define TISA_BIN_NAME(id, code, name, domain, swap) [id] = #name,
#define TISA_BIN_SPEC(id, code, name, domain, swap) [id] = {TISA_DOMAIN_##domain, swap},
static const char *const tisa_bin_names[TISA_NUM_BINS] = { CESTA_TABLE_TISA_BIN_ROWS(TISA_BIN_NAME) };
static const TcIsaBinary tisa_binaries[TISA_NUM_BINS] = { CESTA_TABLE_TISA_BIN_ROWS(TISA_BIN_SPEC) };
#undef TISA_BIN_SPEC
#undef TISA_BIN_NAME

static inline bool tisa_bin_checked(uint8_t op) {
    return op < TISA_NUM_BINS && tisa_binaries[op].domain == TISA_DOMAIN_CHECKED;
}

typedef enum {
    TISA_RESULT_TYPED, TISA_RESULT_INHERIT, TISA_RESULT_POINTER, TISA_RESULT_BOOLEAN, TISA_RESULT_NONE
} TcIsaResult;
typedef enum { TISA_ACCESS_NONE, TISA_ACCESS_ADDRESS, TISA_ACCESS_READ, TISA_ACCESS_WRITE } TcIsaAccess;
typedef enum { TISA_FAIL_NEVER, TISA_FAIL_IF_CHECKED, TISA_FAIL_INVALID_INPUT } TcIsaFailure;
typedef struct {
    const char *name;
    TcIsaResult result;
    TcIsaAccess access;
    TcIsaFailure failure;
} TcIsaOperation;
#define TISA_OP_SPEC(id, code, result, access, failure) \
    [id] = {#code, TISA_RESULT_##result, TISA_ACCESS_##access, TISA_FAIL_##failure},
static const TcIsaOperation tisa_ops[TISA_NUM_OPS] = { CESTA_TABLE_TISA_OP_ROWS(TISA_OP_SPEC) };
#undef TISA_OP_SPEC

typedef enum {
    TISA_READ_NONE, TISA_READ_X, TISA_READ_Y, TISA_READ_Z,
    TISA_READ_INDEX, TISA_READ_OPERAND, TISA_READ_FRAME
} TcIsaDemand;
#define TISA_SLOT_TAG(slot, demand) TISA_SLOT_##slot,
#define TISA_SLOT_SPEC(slot, demand) [TISA_SLOT_##slot] = TISA_READ_##demand,
typedef enum { CESTA_TABLE_TISA_SLOT_ROWS(TISA_SLOT_TAG) } TcIsaSlot;
static const TcIsaDemand tisa_demands[] = { CESTA_TABLE_TISA_SLOT_ROWS(TISA_SLOT_SPEC) };
#undef TISA_SLOT_TAG
#undef TISA_SLOT_SPEC

typedef enum {
    TISA_FORM_ONLY, TISA_FORM_REGISTER, TISA_FORM_IMMEDIATE, TISA_FORM_REGION, TISA_FORM_FRAME
} TcIsaVariant;
typedef struct {
    const char *name;
    TcIsaOpcode op;
    TcIsaVariant variant;
    TcIsaSlot slots[7];  /* up to six arguments and END */
} TcIsaForm;
#define TISA_FORM_SPEC(name, op, variant, a, b, c, d, e, f) \
    {#name, TISA_OP_##op, TISA_FORM_##variant, \
     {TISA_SLOT_##a, TISA_SLOT_##b, TISA_SLOT_##c, TISA_SLOT_##d, TISA_SLOT_##e, TISA_SLOT_##f, TISA_SLOT_END}},
static const TcIsaForm tisa_forms[] = { CESTA_TABLE_TISA_FORM_ROWS(TISA_FORM_SPEC) };
#undef TISA_FORM_SPEC

static inline const TcIsaForm *tisa_form(const TcIsaInstr *i) {
    for (size_t n = 0; n < TISA_LEN(tisa_forms); ++n) {
        const TcIsaForm *f = &tisa_forms[n];
        if (f->op != i->op) continue;
        switch (f->variant) {
        case TISA_FORM_ONLY: return f;
        case TISA_FORM_REGISTER: if (!i->bit_width) return f; break;
        case TISA_FORM_IMMEDIATE: if (i->bit_width) return f; break;
        case TISA_FORM_REGION: if (i->region_id != TISA_REGION_FRAME) return f; break;
        case TISA_FORM_FRAME: if (i->region_id == TISA_REGION_FRAME) return f; break;
        }
    }
    return NULL;
}

/* Return UINT16_MAX for an invalid register. In particular a literal has
 * no demand on the unused src2 field, even when it contains a sentinel. */
static inline uint16_t tisa_register_reads(const TcIsaInstr *i) {
    const TcIsaForm *f = tisa_form(i);
    if (!f) return UINT16_MAX;
    uint16_t mask = 0;
    for (size_t n = 0; f->slots[n] != TISA_SLOT_END; ++n) {
        uint8_t reg;
        switch (tisa_demands[f->slots[n]]) {
        case TISA_READ_NONE: continue;
        case TISA_READ_X: reg = i->src1; break;
        case TISA_READ_Y: reg = i->src2; break;
        case TISA_READ_Z: reg = i->src3; break;
        case TISA_READ_INDEX: if (i->src2 == UINT8_MAX) continue; reg = i->src2; break;
        case TISA_READ_OPERAND: if (i->bit_width) continue; reg = i->src2; break;
        case TISA_READ_FRAME: reg = TISA_V0; break;
        default: return UINT16_MAX;
        }
        if (reg >= TISA_NUM_VREGS) return UINT16_MAX;
        mask |= (uint16_t)(1u << reg);
    }
    return mask;
}

typedef enum { TISA_CHARGE_NONE, TISA_CHARGE_EXHAUST, TISA_CHARGE_PAUSE } TcIsaCharge;
typedef enum {
    TISA_FORMAT_END, TISA_FORMAT_INSTR, TISA_FORMAT_REG, TISA_FORMAT_CAP,
    TISA_FORMAT_PRICE, TISA_FORMAT_OUTCOME, TISA_FORMAT_CHILD
} TcIsaFormat;

/* Each statement field designates an actual member of the public union.
 * Check its C type before a codec may use its byte offset. */
#define TISA_FIELD_REG uint8_t
#define TISA_FIELD_CAP uint32_t
#define TISA_FIELD_PRICE uint32_t
#define TISA_FIELD_OUTCOME TcIsaOutcome
#define TISA_FIELD_CHILD const TcIsaStmt *
#define TISA_CHECK_MEMBER(format, arm, field) \
    _Static_assert(_Generic(&((TcIsaStmt *)0)->u.arm.field, TISA_FIELD_##format *: 1, default: 0), \
                   "t-ISA statement member disagrees with its declared format");
#define TISA_CHECK_END(arm, field)
#define TISA_CHECK_INSTR(arm, field)
#define TISA_CHECK_REG(arm, field) TISA_CHECK_MEMBER(REG, arm, field)
#define TISA_CHECK_CAP(arm, field) TISA_CHECK_MEMBER(CAP, arm, field)
#define TISA_CHECK_PRICE(arm, field) TISA_CHECK_MEMBER(PRICE, arm, field)
#define TISA_CHECK_OUTCOME(arm, field) TISA_CHECK_MEMBER(OUTCOME, arm, field)
#define TISA_CHECK_CHILD(arm, field) TISA_CHECK_MEMBER(CHILD, arm, field)
#define TISA_CHECK_PART(part, format, arm, field, path) TISA_CHECK_##format(arm, field)
CESTA_TABLE_TISA_PART_ROWS(TISA_CHECK_PART)
#undef TISA_CHECK_PART
#undef TISA_CHECK_CHILD
#undef TISA_CHECK_OUTCOME
#undef TISA_CHECK_PRICE
#undef TISA_CHECK_CAP
#undef TISA_CHECK_REG
#undef TISA_CHECK_INSTR
#undef TISA_CHECK_END
#undef TISA_CHECK_MEMBER
#undef TISA_FIELD_CHILD
#undef TISA_FIELD_OUTCOME
#undef TISA_FIELD_PRICE
#undef TISA_FIELD_CAP
#undef TISA_FIELD_REG

typedef struct { TcIsaFormat format; size_t offset; unsigned path; } TcIsaPartInfo;
#define TISA_OFFSET_END(arm, field) 0
#define TISA_OFFSET_INSTR(arm, field) offsetof(TcIsaStmt, u.arm)
#define TISA_OFFSET_REG(arm, field) offsetof(TcIsaStmt, u.arm.field)
#define TISA_OFFSET_CAP TISA_OFFSET_REG
#define TISA_OFFSET_PRICE TISA_OFFSET_REG
#define TISA_OFFSET_OUTCOME TISA_OFFSET_REG
#define TISA_OFFSET_CHILD TISA_OFFSET_REG
#define TISA_PART_TAG(part, format, arm, field, path) TISA_PART_##part,
#define TISA_PART_SPEC(part, format, arm, field, path) \
    [TISA_PART_##part] = {TISA_FORMAT_##format, TISA_OFFSET_##format(arm, field), path},
typedef enum { CESTA_TABLE_TISA_PART_ROWS(TISA_PART_TAG) } TcIsaPart;
static const TcIsaPartInfo tisa_parts[] = { CESTA_TABLE_TISA_PART_ROWS(TISA_PART_SPEC) };
#undef TISA_PART_SPEC
#undef TISA_PART_TAG
#undef TISA_OFFSET_CHILD
#undef TISA_OFFSET_OUTCOME
#undef TISA_OFFSET_PRICE
#undef TISA_OFFSET_CAP
#undef TISA_OFFSET_REG
#undef TISA_OFFSET_INSTR
#undef TISA_OFFSET_END

typedef struct {
    const char *name;
    TcIsaCharge charge;
    TcIsaPart parts[6]; /* at most five fields and END */
} TcIsaControl;
#define TISA_CTRL_SPEC(id, code, name, charge, a, b, c, d, e) \
    [id] = {#name, TISA_CHARGE_##charge, \
            {TISA_PART_##a, TISA_PART_##b, TISA_PART_##c, TISA_PART_##d, TISA_PART_##e, TISA_PART_END}},
static const TcIsaControl tisa_controls[] = { CESTA_TABLE_TISA_CTRL_ROWS(TISA_CTRL_SPEC) };
#undef TISA_CTRL_SPEC
