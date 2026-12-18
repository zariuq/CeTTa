#ifndef CETTA_LEAN_MM0_H
#define CETTA_LEAN_MM0_H

#include "lean_arithmetic.h"
#include "../mm0/mm0_writer.h"

/* Only the declaration reader can extend the history. The proof producer
 * receives the hypotheses of one public statement, with no way to add to
 * them or to the base library. */
/* Retain the graph that established each operation's open equations.
 * The graph is local to the export and carries its prefix length. */
typedef struct {
    LeanGraph graph;
    size_t end;
    bool active;
    const MmbLemma *proof;
    uint32_t bound;
} LeanLaw;

typedef struct LeanLemma {
    const MmbLemma *proof;
    uint32_t world_names, bound, levels;
    struct LeanLemma *next;
} LeanLemma;

typedef struct {
    MmbProof first;
    LeanLemma lemma;
} LeanShared;

typedef struct {
    MmbWriter book;
    size_t *ends, blocks, capacity;
    TcTermMemo expanded;
    LeanLaw laws[NAT_OPS];
    LeanLemma *add_zero, *add_succ;
    bool check;
} LeanReceipts;

typedef struct {
    LeanKernel *k;
    LeanReceipts *history;
    MmbGraph graph;
    MmbTerm world, n, empty, zero, base, nil;
    MmbTerm ambient;
    uint64_t ambient_names, reserved;
    MmbTerm *facts;
    MmbTerm *required;
    struct { LeanTerm context, value, type; } subject;
    MmbProof laws[NAT_OPS];
    size_t nfacts, capacity;
    TcTermMemo encoding, original, names, levels, alpha, subst, instances, conversions, typings, witnesses;
    TcTermMemo declarations;
    TcTermMemo repeated;
    LeanShared *shared;
    size_t nshared, shared_capacity;
    bool in_law;
    uint64_t *occurs;
    size_t slots;
} LeanClaim;

typedef MmbTerm Form;
typedef MmbProof Proof;

/* Operator names, arities and theorem parameters come from the checked
 * library. No independent table of axiom numbers is needed. */
#define FORM(c,op,...) mmb_operator(&(c)->graph,op,(Form[]){__VA_ARGS__}, \
    (uint32_t)(sizeof((Form[]){__VA_ARGS__})/sizeof(Form)))
#define CONST(c,op) mmb_operator(&(c)->graph,op,NULL,0)
#define USE(c,law,goal,...) mmb_apply(&(c)->graph,law,goal,(Proof[]){__VA_ARGS__}, \
    (uint32_t)(sizeof((Proof[]){__VA_ARGS__})/sizeof(Proof)))
#define AX(c,law,goal) mmb_apply(&(c)->graph,law,goal,NULL,0)

static inline Form operand(LeanClaim *c, Form x, uint32_t i) {
    return mmb_arg(&c->graph, x, i);
}
static inline const char *symbol_of(LeanClaim *c, Form x) {
    return mmb_symbol(&c->graph, x);
}
static inline bool named(LeanClaim *c, Form x, const char *name) {
    return !strcmp(symbol_of(c, x), name);
}
static inline Form claim_of(LeanClaim *c, Proof p) {
    return mmb_claim(&c->graph, p);
}
static inline Form variable(LeanClaim *c, uint32_t index) {
    return mmb_variable(&c->graph, index);
}
static inline Form equality(LeanClaim *c, Form g, Form x, Form y, Form a) {
    return FORM(c, "eq", c->world, c->n, g, x, y, a);
}
static inline bool receipt_tick(LeanClaim *c) {
    return !c->graph.writer->error.status && lean_tick(c->k);
}
static inline uint32_t outside(LeanClaim *c, const char *reason) {
    mmb_error(c->graph.writer, MM0_UNSUPPORTED, reason);
    return 0;
}
static inline uint32_t resource(LeanClaim *c, const char *reason) {
    mmb_error(c->graph.writer, MM0_LIMIT, reason);
    return 0;
}
static inline uint32_t cached(LeanClaim *c, TcTermMemo *map, uint64_t key, uint32_t x) {
    if (x) lean_put(c->k, map, key, x);
    return x;
}

bool lean_receipts_open(LeanReceipts *, LeanKernel *, bool check);
bool lean_receipt_label(LeanKernel *, LeanTerm, CettaByteBuffer *);
bool lean_receipts_block(LeanReceipts *, LeanKernel *, size_t start);
bool lean_receipts_finish(LeanReceipts *, LeanKernel *, const CettaLeanCliOpts *);
void lean_receipts_close(LeanReceipts *);
LeanTerm receipt_zeta(LeanClaim *, LeanTerm context, LeanTerm x);
Form receipt_name(LeanClaim *, LeanTerm);
Form receipt_num(LeanClaim *, uint32_t);
Form receipt_binary(LeanClaim *, uint64_t);
Form receipt_level(LeanClaim *, LeanTerm, LeanTerm params);
Form receipt_levels(LeanClaim *, LeanTerm, LeanTerm params);
Form receipt_expr(LeanClaim *, LeanTerm, LeanTerm params, Form scope, uint64_t avoid);
LeanTerm receipt_read(LeanClaim *, Form scope, Form term);
LeanTerm receipt_context(LeanClaim *, Form scope);
uint64_t receipt_names(LeanClaim *, Form);
Form receipt_fresh(LeanClaim *, uint64_t);
Proof receipt_world(LeanClaim *, Form);
Proof receipt_levels_eq(LeanClaim *, Form xs, Form ys);
Proof receipt_universes(LeanClaim *, Form lhs, Form rhs);
Proof receipt_instance(LeanClaim *, Form levels, Form value);
Proof receipt_alpha(LeanClaim *, Form, Form);
Proof receipt_subst(LeanClaim *, Form x, Form value, Form body);
Form receipt_apart(LeanClaim *, Form x, uint64_t avoid);
Form receipt_prepare(LeanClaim *, Form body, Form x, uint64_t avoid);
Form receipt_family(LeanClaim *, Form type, Form g, Form lhs, Form rhs);
bool receipt_dependencies(LeanClaim *, LeanTerm ctx, LeanTerm value, LeanTerm type, LeanTerm rhs);
Form receipt_bundle(LeanClaim *, size_t start, size_t count);
Proof receipt_typing(LeanClaim *, Form g, LeanProof p);
Proof receipt_judgment(LeanClaim *, Form goal);
Proof receipt_transport(LeanClaim *, Form scope, LeanProof);
bool receipt_abstract(LeanClaim *, LeanLemma *, LeanTerm lhs, LeanTerm rhs, LeanTerm type,
                      LeanProof source);
Proof receipt_specialize(LeanClaim *, Form scope, const LeanLemma *);
Proof receipt_addition(LeanClaim *, Form scope, bool successor);
Proof receipt_law(LeanClaim *, unsigned);
Form receipt_law_goal(LeanClaim *, unsigned);
Proof receipt_law_proof(LeanClaim *, unsigned);
Proof receipt_successor(LeanClaim *, Form x);
Proof receipt_arithmetic(LeanClaim *, unsigned op, Form goal);
Proof receipt_string(LeanClaim *, Form goal, bool expand);
Proof receipt_fit(LeanClaim *, Proof p, Form target);
Proof receipt_cast(LeanClaim *, Proof p, Form type);
Proof receipt_projection(LeanClaim *, Form g, LeanTerm expr, Proof obj);
Proof receipt_field(LeanClaim *, Form g, LeanTerm expr, Proof obj);
Proof receipt_struct_eta(LeanClaim *, Form g, const LeanStep *);

#endif
