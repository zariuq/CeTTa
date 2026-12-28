#ifndef CETTA_PRODUCER_DEPENDENCIES_H
#define CETTA_PRODUCER_DEPENDENCIES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "storage_census.h"

/* Discovery order for demand-driven producers. The opening rank belongs
 * to this stack until the component is closed or cancelled. A read of
 * another open producer reaches its rank. A returning child contributes
 * the earliest open producer it could reach. Store these links only for
 * open calls, independently of the owner's answer keys and schedule. */
typedef struct {
    size_t entry, lowlink;
} CettaOpenProducer;

typedef struct {
    CettaOpenProducer *items;
    size_t length, capacity;
} CettaProducerStack;

/* Start with a zeroed stack. Refusal returns SIZE_MAX without pushing. */
size_t cetta_producer_stack_push(CettaProducerStack *, size_t entry);
void cetta_producer_stack_free(CettaProducerStack *);

static inline size_t cetta_producer_lowlink(const CettaProducerStack *stack, size_t rank) {
    return rank < stack->length ? stack->items[rank].lowlink : SIZE_MAX;
}

static inline void cetta_producer_reach(CettaProducerStack *stack, size_t from, size_t rank) {
    if (from < stack->length && rank < stack->items[from].lowlink)
        stack->items[from].lowlink = rank;
}

static inline void cetta_producer_return(CettaProducerStack *stack, size_t parent, size_t child) {
    cetta_producer_reach(stack, parent, cetta_producer_lowlink(stack, child));
}

/* A retry may discover a new dependency in any member of a component,
 * after the first depth-first traversal has returned. */
size_t cetta_producer_component_lowlink(const CettaProducerStack *, size_t begin);

typedef struct CettaProducerDependencyNode CettaProducerDependencyNode;
typedef struct CettaProducerDependencyEdge CettaProducerDependencyEdge;

/* Vertices are dense, owner-local slots. Retire a vertex before reusing its
 * slot. Edge handles do not escape; cleared edges return to the free pool. */
typedef struct {
    CettaProducerDependencyNode *nodes;
    CettaProducerDependencyEdge *edges;
    size_t node_capacity, edge_capacity, edge_length, live_edges;
    uint32_t free_edge;
} CettaProducerDependencies;

typedef bool (*CettaProducerReaderFn)(void *context, size_t reader);

void cetta_producer_dependencies_init(CettaProducerDependencies *graph);
void cetta_producer_dependencies_free(CettaProducerDependencies *graph);
/* An observed dependency is one edge. Callers that need distinct readers
 * register each pair once. Failure preserves all prior logical edges. */
bool cetta_producer_dependencies_link(CettaProducerDependencies *graph,
    size_t reader, size_t producer);
void cetta_producer_dependencies_clear_reads(CettaProducerDependencies *graph,
    size_t reader);
void cetta_producer_dependencies_retire(CettaProducerDependencies *graph,
    size_t vertex);
/* Visit incoming edges in unspecified order; false stops traversal. The
 * callback must keep the graph and its owner alive and leave it unchanged. */
bool cetta_producer_dependencies_readers(const CettaProducerDependencies *graph,
    size_t producer, CettaProducerReaderFn visit, void *context);
size_t cetta_producer_dependencies_bytes(const CettaProducerDependencies *graph);
void cetta_producer_dependencies_storage_census(
    const CettaProducerDependencies *graph, CettaStorageCensus *census);

#endif
