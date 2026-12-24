#ifndef CETTA_HOL_GRAPH_STORE_H
#define CETTA_HOL_GRAPH_STORE_H

#include "hol_kernel.h"

typedef struct HolGraphStore HolGraphStore;

/* Only the diagnostic worker serializes these operations as words. */
typedef enum {
    HG_RETAIN, HG_RELEASE, HG_DAG, HG_FLAT_SET, HG_FLAT, HG_FLAT_CLEAR,
    HG_FRAME_BEGIN, HG_FRAME_CITE, HG_FRAME_RETURN, HG_FRAME_CANCEL, HG_SUPPORT, HG_COLLECT,
    HG_STATS, HG_PORTS, HG_HYPS, HG_DEST_EQ, HG_DEST_LAM, HG_DEST_APP,
    HG_DEFINE, HG_NEW_TYPE, HG_NEW_CONST, HG_TYPE_ARITY, HG_CONST_TYPE, HG_AXIOM,
    HG_TYPEDEF, HG_TYPEOF, HG_ACONV, HG_CONCL, HG_TYVAR, HG_TYPE,
    HG_CONST, HG_VAR, HG_APP, HG_LAM, HG_EQ, HG_PHYSICAL_STATS
} HolGraphOp;

typedef enum {
    HGR_NONE, HGR_REFL, HGR_ASSUME, HGR_BETA, HGR_TRANS, HGR_MK_COMB,
    HGR_EQ_MP, HGR_DEDUCT, HGR_ABS, HGR_INST, HGR_INST_TYPE
} HolGraphRule;

/* STATS returns the theorems issued, the calls of a rule or a declaration
 * that asked for one (refused ones included) and the syntax identities
 * exposed, all since the store was made. COLLECT returns retired addresses, removed
 * premise occurrences, reclaimed theorem payloads, discarded nonempty
 * hypothesis/dependency vectors, their element count, and released port bytes
 * plus any net reduction in native kernel storage. */
typedef struct {
    uint64_t *words;
    size_t count;
    char rule[24];
} HolGraphReply;

HolGraphStore *hol_graph_store_new(HolAxiomPolicy policy);
void hol_graph_store_free(HolGraphStore *g);
HolStatus hol_graph_store_call(HolGraphStore *g, HolGraphOp op, const char *name, HolGraphRule rule,
                               const uint32_t *args, size_t count, HolGraphReply *reply);
HolStatus hol_graph_store_typedef(HolGraphStore *g, const char *type, const char *abs,
                                  const char *rep, uint32_t witness, HolGraphReply *reply);

#endif
