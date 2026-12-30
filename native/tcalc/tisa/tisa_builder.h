/* Stable statement addresses for frontends and for the text reader.
 * A null statement is SKIP. Check arena.failed before publishing a root,
 * since a failed allocation must never turn an operation into a skip. */
#pragma once

#include "tisa.h"

#include <stdlib.h>

typedef struct TisaStmtBlock {
    struct TisaStmtBlock *previous;
    size_t used, capacity;
    TcIsaStmt items[];
} TisaStmtBlock;

typedef struct {
    TisaStmtBlock *blocks;
    size_t block_size;
    bool failed;
} TcIsaArena;

/* Zero initialization selects the default. The hint is in statements. */
static inline void tisa_arena_init(TcIsaArena *a, size_t block_size) {
    *a = (TcIsaArena){.block_size = block_size};
}

static inline void tisa_blocks_free(TisaStmtBlock *block) {
    while (block) {
        TisaStmtBlock *previous = block->previous;
        free(block);
        block = previous;
    }
}

static inline void tisa_arena_free(TcIsaArena *a) {
    tisa_blocks_free(a->blocks);
    *a = (TcIsaArena){0};
}

static inline TcIsaStmt *tisa_stmt_new(TcIsaArena *a, TcIsaCtrlKind kind) {
    if (a->failed) return NULL;
    TisaStmtBlock *block = a->blocks;
    if (!block || block->used == block->capacity) {
        size_t count = a->block_size ? a->block_size : 256;
        TisaStmtBlock *next = count <= (SIZE_MAX - sizeof *next) / sizeof(TcIsaStmt)
            ? malloc(sizeof *next + count * sizeof(TcIsaStmt)) : NULL;
        if (!next) {
            a->failed = true;
            return NULL;
        }
        next->previous = block;
        next->used = 0;
        next->capacity = count;
        a->blocks = block = next;
    }
    TcIsaStmt *s = &block->items[block->used++];
    *s = (TcIsaStmt){.kind = kind};
    return s;
}

static inline const TcIsaStmt *tisa_stmt_instr(TcIsaArena *a, TcIsaInstr i) {
    TcIsaStmt *s = tisa_stmt_new(a, TISA_CTRL_INSTR);
    if (s) s->u.instr = i;
    return s;
}

static inline const TcIsaStmt *tisa_stmt_seq(TcIsaArena *a, const TcIsaStmt *first,
                                             const TcIsaStmt *second) {
    if (!first) return second;
    if (!second) return first;
    TcIsaStmt *s = tisa_stmt_new(a, TISA_CTRL_SEQ);
    if (s) {
        s->u.seq.first = first;
        s->u.seq.second = second;
    }
    return s;
}

static inline const TcIsaStmt *tisa_stmt_if(TcIsaArena *a, uint8_t test,
                                            const TcIsaStmt *yes, const TcIsaStmt *no) {
    TcIsaStmt *s = tisa_stmt_new(a, TISA_CTRL_IF);
    if (s) {
        s->u.if_cond.cond_reg = test;
        s->u.if_cond.then_branch = yes;
        s->u.if_cond.else_branch = no;
    }
    return s;
}

static inline const TcIsaStmt *tisa_stmt_return(TcIsaArena *a, TcIsaOutcome outcome, uint8_t reg) {
    TcIsaStmt *s = tisa_stmt_new(a, TISA_CTRL_RETURN);
    if (s) {
        s->u.ret.outcome = outcome;
        s->u.ret.ret_reg = reg;
    }
    return s;
}
