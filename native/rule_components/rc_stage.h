/* rc_stage.h - A rulec stage hosted in CeTTa, initialized from its signature.
 *
 * Included by a stage's host, after rc_cetta_bridge.h and the header that
 * tools/rulec/stage_signature.metta writes for the stage (RC_STAGE_ENTRY, its
 * entry mode).  It gives
 *   rc_stage_init      initializes the bridge for the current symbol table
 *                      (a new session's table renews it) and resolves the
 *                      stage's entry (rc_stage_entry)
 *   RC_STAGE_YOUNG_CHUNK  young-space chunk size for the stage's heap
 * Each instance is its own translation unit, so these names are its own.
 */
#ifndef RC_STAGE_H
#define RC_STAGE_H

static const SymbolTable *rc_stage_table;
static int rc_stage_entry = -1;

static inline void rc_stage_init(void) {
    if (rc_stage_table == g_symbols && rc_bridge_ready) return;
    if (rc_stage_table && rc_stage_table != g_symbols) {
        /* the constructors' symbols are the table's: found again */
        free(rc_bridge_ctor_sym); rc_bridge_ctor_sym = NULL;
        free(rc_bridge_ctor_sym_known); rc_bridge_ctor_sym_known = NULL;
        free(rc_bridge_ctor_is_expr); rc_bridge_ctor_is_expr = NULL;
        rc_bridge_ready = false;
    }
    rc_bridge_init();
    rc_stage_entry = rc_bridge_judgment_of(RC_STAGE_ENTRY);
    rc_stage_table = g_symbols;
}

/* The stage's heap: a young space of 1 MiB chunks (the regions of its calls keep it small). */
#define RC_STAGE_YOUNG_CHUNK ((size_t)1 << 20)

#endif /* RC_STAGE_H */
