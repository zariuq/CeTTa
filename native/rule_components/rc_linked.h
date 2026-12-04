/* rc_linked.h - A compiled module answering its functions by name, as one program would (the PeTTa
 * lane imports the module's programs into one space): the arguments, CeTTa atoms, read as the
 * module's terms, its function NAME#N called on them (by its judgment of that name, or its block
 * host:NAME#N), its answer written back as an atom; no value is none.  Its askers are CeTTa's own
 * (a compiled pipeline, a compiled stage module, native/compiled_pipeline.c and
 * native/compiled_stage_module.c), which say how an answer is written (cetta_linked_crossing).
 *
 *   RC_LINKED_PROVIDE(FN, YOUNG)  the exported function FN that answers, its runtime made first (its
 *                                 young space's chunks YOUNG bytes), and FN_chain, functions of the
 *                                 module applied one to the next's value (a pipeline's stages), the
 *                                 values between them kept as its terms
 *
 * Included in an instance's translation unit after rc_cetta_bridge.h and rc_metta_effects.h. */
#ifndef RC_LINKED_H
#define RC_LINKED_H

#include "src/atom.h"

/* FN(JUDGMENT, ARGS, N, ARENA, OUT): the function of that name of the module that answers, called
 * on ARGS, its answer in *OUT (made in ARENA); false when it has no such function or no answer */
typedef bool (*RcLinkedFn)(const char *judgment, Atom **args, uint32_t n, Arena *arena, Atom **out);
/* FN_chain(JUDGMENTS, K, INPUT, ARENA, OUT, AT): the module's functions JUDGMENTS[0] .. [K - 1], each
 * applied to the value of the one before (the first to INPUT), each value but the last kept as the
 * module's term; *OUT the last value, or the first (Error WHERE WHY) one gives, *AT its index; false
 * when a function is missing or has no value, *AT its index */
typedef bool (*RcLinkedChainFn)(const char *const *judgments, uint32_t k, Atom *input, Arena *arena,
                                Atom **out, uint32_t *at);

/* whether the call in progress is asked by a reader that reads the answer back (a compiled pipeline
 * handing a value to its next stage), so its answer is written exactly (each value read back as
 * itself: a boolean as CeTTa's boolean), and not as the PeTTa lane writes it for a reader that
 * prints it (a pipeline printing a stage's value) */
extern _Thread_local bool cetta_linked_crossing;

/* the judgment of a module's function NAME#N (its block host:NAME#N when no program defines it) */
static inline int rc_linked_judgment(const char *judgment) {
    int j = rc_bridge_judgment_of(judgment);
    if (j < 0) {
        char host[256];
        snprintf(host, sizeof host, "host:%s", judgment);
        j = rc_bridge_judgment_of(host);
    }
    return j;
}

/* whether a value is an (Error WHERE WHY) */
static inline bool rc_linked_is_error(const T *v) {
    SymbolId head;
    uint32_t arity;
    T *const *args;
    return rc_bridge_is_expr(v, &head, &arity, &args) && arity == 2u && head == g_builtin_syms.error;
}

#define RC_LINKED_PROVIDE(FN, YOUNG)                                                                \
    static void FN##_begin(void) {                                                                  \
        static RC_HEAP_LOCAL bool begun;                                                            \
        if (!begun) {                                                                               \
            begun = true;                                                                           \
            rc_metta_effects_reset();   /* a new run (its diagnosis as the environment asks) */     \
        }                                                                                           \
        rc_bridge_init();                                                                           \
        rc_metta_init();                                                                            \
        rc_runtime_init(YOUNG);                                                                     \
    }                                                                                               \
    bool FN##_chain(const char *const *judgments, uint32_t k, Atom *input, Arena *arena, Atom **out, \
                    uint32_t *at) {                                                                 \
        FN##_begin();                                                                               \
        RcRegion rg = rc_region_begin();                                                            \
        T *v = rc_bridge_from_atom(input);                                                          \
        for (uint32_t i = 0; i < k; i++) {                                                          \
            *at = i;                                                                                \
            int j = rc_linked_judgment(judgments[i]);                                               \
            T *ts[1] = {v};                                                                         \
            v = j < 0 ? NULL : rc_call(j, ts);                                                      \
            if (!v || v == RC_STOPPED) {                                                            \
                (void)rc_region_end(&rg, NULL);                                                     \
                return false;                                                                       \
            }                                                                                       \
            if (rc_linked_is_error(v)) break;                                                       \
        }                                                                                           \
        bool exact = rc_bridge_exact;                                                               \
        /* the last value as the caller writes it, an earlier one (an error) exactly */             \
        rc_bridge_exact = *at + 1u < k ? true : cetta_linked_crossing;                              \
        *out = rc_bridge_to_atom(arena, v);                                                         \
        rc_bridge_exact = exact;                                                                    \
        (void)rc_region_end(&rg, NULL);                                                             \
        return true;                                                                                \
    }                                                                                               \
    bool FN(const char *judgment, Atom **args, uint32_t n, Arena *arena, Atom **out) {              \
        FN##_begin();                                                                               \
        int j = rc_linked_judgment(judgment);                                                       \
        if (j < 0 || n > 16u) return false;                                                         \
        RcRegion rg = rc_region_begin();                                                            \
        T *ts[16];                                                                                  \
        for (uint32_t i = 0; i < n; i++) ts[i] = rc_bridge_from_atom(args[i]);                     \
        T *v = rc_call(j, ts);                                                                      \
        bool exact = rc_bridge_exact;                                                               \
        rc_bridge_exact = cetta_linked_crossing;                                                    \
        *out = (v && v != RC_STOPPED) ? rc_bridge_to_atom(arena, v) : NULL;                         \
        rc_bridge_exact = exact;                                                                    \
        (void)rc_region_end(&rg, NULL);                                                             \
        return *out != NULL;                                                                        \
    }

#endif /* RC_LINKED_H */
