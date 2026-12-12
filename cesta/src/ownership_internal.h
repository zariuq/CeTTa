#ifndef CESTA_OWNERSHIP_INTERNAL_H
#define CESTA_OWNERSHIP_INTERNAL_H

#include "ownership.h"
#include "ownership_signature.h"
#include "diagnose.h"
#include "sema.h"
#include "pp.h"
#include "digest.h"

#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>

CeText ce_builtin_CPPGNUGrammar(void);

typedef struct { size_t root; unsigned long long first, count; } Range;
typedef struct Function Function;
typedef struct Callback Callback;
typedef struct { CeType *type; CeMember *data, *length; bool write; unsigned family; unsigned long long stride; } View;
typedef struct {
    size_t id, parent; Range range; bool write, live; unsigned family; size_t scope;
    const CeTree *site;   /* source expression that created a derived borrow */
} Loan;
typedef struct {
    Range range; size_t via; bool exact, null, nullable;
    unsigned family; size_t owner;
    unsigned authority;
    Function *target;
    Callback *callback;
} Reference;
typedef struct {
    bool declared, initialized, moved, parameter, immortal;
    size_t slot, scope;
    Reference reference;
    Reference output; bool output_initialized;
    bool object_written;   /* a parameter under (initializes ...): its object is written */
} Variable;
/* counted: the field is null or starts one complete buffer of plain-data
 * elements, which (count NAME) counts (see COUNTED BUFFERS in the interface). */
typedef struct { CeText name; CeType *type; bool write, is_static, nullable, counted, opaque, pointee; unsigned family;
                 Callback *callback; CeText count; unsigned long long count_scale; } FieldSpec;
typedef struct { CeType *type; FieldSpec *fields; size_t len; } RecordSpec;
typedef struct { CeType *type; unsigned family; } Capability;
typedef struct StoredField {
    CeEntity entity;
    Range storage;
    FieldSpec *spec;
    Variable value;
    bool active;
    int part;   /* the function's interface part this cell is, or -1 */
    struct StoredField *next;
} StoredField;
typedef struct FieldIdentity {
    Range storage;
    CeType *type;
    size_t id;
    struct FieldIdentity *next;
} FieldIdentity;
typedef struct {
    size_t parameter;
    FieldSpec *field;
    unsigned long long offset;
    size_t input;
    bool writing, owning;
    int through;   /* -1: parameter record; otherwise through this pointer field part */
} FieldPart;
typedef struct {
    size_t parameter; FieldSpec *field; int source; size_t part; Reference allowed;
    unsigned long long offset;
    const CeAtom *target_path;
    const CeAtom *source_path;
    const CeAtom *site;
    bool preserve, update;
} FieldPost;
typedef struct { size_t parameter; FieldSpec *field; } FieldTake;
/* The frame rule on a record parameter's own storage: the byte ranges of its
   pointee that a function and its callees reach, each read or written. A
   framed parameter lends only these parts; in the plan each part is an input
   of its own. */
typedef struct { unsigned long long first, count; bool write; } BytePart;
typedef struct { bool framed; BytePart *parts; size_t nparts; size_t *roots; } Footprint;
struct Function {
    CeText name; const CeAtom *spec;
    CeEntity *entity; const CeTree *body;
    CeEntity **parameters; size_t nparameters;
    bool checked, foreign, unchecked, variadic_read;
    int result_from; const CeAtom *result_path;
    bool result_static, result_nullable; unsigned result_family;
    int *modes, *stores; unsigned *families;
    const CeAtom **store_paths;
    bool *nullable;
    bool *buffers;    /* (buffer INDEX): the parameter starts a counted buffer */
    /* (element INDEX): the parameter is one nonnull plain-data element
       selected from a counted buffer (or one exact object).  The checker
       keeps the selected object's byte extent while the plan retains its
       complete lifetime origin as one existing whole-view unit. */
    bool *elements;
    /* (opaque INDEX): a typed native record handle whose private pointer
       representation the checked body may only forward across another typed
       opaque or foreign boundary. */
    bool *opaques;
    /* (shallow INDEX): borrow only the complete record object's bytes, not
       the reference targets named by its declared fields. */
    bool *shallow;
    CeType **contexts;   /* (context INDEX TYPE): exact typed object behind void * */
    /* (grows INDEX FAMILY): the parameter's slot holds a counted buffer of
       FAMILY, seen by the body as a record of one such field */
    FieldSpec **slots;
    /* (reallocates INDEX FAMILY): the parameter is FAMILY's reallocation */
    unsigned *reallocates;
    /* (initializes INDEX) and (initializes INDEX when-true): the object the
       parameter points to is written before every return (1), or before every
       return of a value other than the constant 0 (2), and not read before */
    unsigned char *initializes;
    CeText obligation;
    int allocation_count; unsigned release_family;
    unsigned reallocate_family;   /* the family's reallocation interface: (resize NAME) */
    Reference allowed_result;
    size_t *input_roots, *global_roots;
    bool *global_effects;
    FieldPart *fields; size_t nfields;
    bool *touched;   /* the parts its body reaches itself (the footprint survey) */
    bool *kept;      /* in the survey: the parts known so far to be reached, which calls lend */
    Footprint *footprints;   /* per parameter; NULL: every parameter lends its whole pointee */
    FieldPost *posts; size_t nposts;
    FieldPost *results; size_t nresults;
    bool pointer_results;   /* returns-pointee: fields of an owned record pointer */
    bool *record_posts;
    /* (takes-record INDEX): the callee consumes every owning reference field
       recursively contained in this writable record parameter.  Plans still
       expose the individual owned inputs and handoffs. */
    bool *takes_records;
    bool *updates_records;
    FieldTake *takes; size_t ntakes;
    FieldTake *pointees; size_t npointees;
    FieldTake *update_pointees; size_t nupdate_pointees;
    Reference *originals;
    int result_input;
    Callback **callbacks;
    /* The first place a checked body calls or names the function. */
    const CeTree *use;
    bool interface_callable;
    const CeAtom *portable_signature;
};
struct Callback {
    CeText name; CeType *type; const CeAtom *spec; Function **targets; size_t len;
    CeEntity *anchor;
    Function *prototype;
    Function **implementations;
    size_t nimplementations;
};
/* A whole buffer whose storage was released (free) or moved (a reallocation)
 * and is not yet replaced: nothing may reach it until fresh storage is stored
 * back (the plan's replace).  LINK is the loan of the storage a reallocation
 * returned (SIZE_MAX after free): known null, it never moved the storage. */
typedef struct { size_t root, link; } Suspension;
typedef struct {
    Variable *variables;
    StoredField *fields;
    Loan *loans; size_t nloans, capacity;
    Suspension *suspensions; size_t nsuspensions;
    size_t next, scope;
    bool reachable;
} State;
/* Contracts kept beside a header. NAME.h.ownership applies to every unit that
   reads NAME.h; its items follow the unit's own in the declaration. */
typedef struct { const char *name, *path; CeText text; const CeAtom *root; } Interface;
typedef struct {
    CeArena *arena, *persistent; CeSema *sema; const CePPResult *pp;
    const CeAtom *declaration; const char *identity; CeError *error;
    CeDiagnostic *diag;
    const char *contract_file; CeText contract_source;
    Interface *interfaces; size_t ninterfaces, unit_items;
    bool contract_error;
    Function *functions; size_t nfunctions;
    Callback *callbacks; size_t ncallbacks;
    Function *function; State state;
    CeText *global_owners;
    CeText *families; size_t nfamilies;
    View *views; size_t nviews;
    RecordSpec *records; size_t nrecords;
    Capability *capabilities; size_t ncapabilities;
    CeText expected_abi;
    FieldIdentity *field_ids; size_t next_field;
    FILE *plan; size_t loops, loop_scope;
    State *loop_entry, *loop_exits, *switch_entry; size_t switches, switch_scope;
    const CeTree *loop_step;
    State *loop_latch;
    bool *switch_exit;
    size_t *heap_buffers; size_t nheap_buffers, heap_buffer_cap;   /* this function's dynamic allocations */
    /* The footprint survey (the frame rule): while it runs, a part of the
       function's interface that its body reaches is marked touched, and a
       part a call reaches through one of the callee's parts is an edge. */
    bool surveying, muted;
    struct Reach { Function *caller, *callee; size_t part, through; } *reaches;
    size_t nreaches, reach_cap;
    /* the bytes of framed parameters the surveyed body reaches, and the calls
       it makes (the survey visits callees first once it knows them) */
    struct Touch { size_t parameter; BytePart part; } *touches;
    size_t ntouches, touch_cap;
    struct Edge { Function *caller, *callee; } *edges;
    size_t nedges, edge_cap;
    /* Outputs: while an argument for an (initializes ...) parameter is
       evaluated, &x of uninitialized x is lent as that output; x becomes
       initialized after the call returns (mode 1), or on the edge where the
       call's value is not 0 (mode 2, applied by refine). */
    const CeTree *output_argument, *output_call; unsigned char output_mode;
    struct Output { const CeTree *call; size_t variable; unsigned char mode; } *outputs;
    size_t noutputs, output_cap;
} Ownership;
typedef struct { Range range; size_t via; bool exact; CeEntity *variable; int output; } Place;

static inline bool field_posted(const Function *f, size_t part) {
    for (size_t i = 0; i < f->nposts; ++i)
        if (f->posts[i].part == part) return true;
    return false;
}
static inline bool head(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len &&
        a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,word);
}
static inline bool same(CeText a, CeText b) { return a.len == b.len && !memcmp(a.data,b.data,a.len); }
static inline bool symbol(const CeAtom *a, const char *word) { return a && a->kind == CE_ATOM_SYMBOL && ce_is(a->text,word); }
static inline unsigned kind(Ownership *o, const CeTree *t) { return t ? ce_sema_kind(o->sema,t) : CE_K_NONE; }
static inline const CeExpr *typed(Ownership *o, const CeTree *t) { return ce_sema_expr(o->sema,t); }
static inline CeEntity *entity(Ownership *o, const CeTree *t) {
    const CeUse *use = t ? ce_sema_use(o->sema,t) : NULL;
    return use ? use->entity : NULL;
}
static inline const char *origin_file(const CePPOrigin *origin) {
    return origin->presumed_file && origin->presumed_file[0] ? origin->presumed_file : origin->file;
}
static inline unsigned origin_line(const CePPOrigin *origin) {
    return origin->presumed_file && origin->presumed_file[0] ? origin->presumed_line : origin->line;
}
static inline bool imported(const Ownership *o, size_t item) { return item >= o->unit_items; }
static inline bool pointer(const CeType *type) { return type && type->kind == CE_T_POINTER; }
static inline bool object_read_only(const CeType *type) {
    return type->kind == CE_T_ARRAY ? object_read_only(type->base) : (type->qualifiers & CE_Q_CONST) != 0;
}
static inline bool read_only(const CeType *type) {
    return pointer(type) && (type->base->kind == CE_T_FUNCTION || object_read_only(type->base));
}
static inline CeEntity *named_variable(Ownership *o, const CeTree *t) {
    return kind(o,t) == CE_K_Var ? entity(o,t->children[0]) : NULL;
}
static inline void range_plan(FILE *file, Range r) { fprintf(file,"%zu %llu %llu",r.root,r.first,r.count); }
static inline Function *callback_prototype(const Callback *callback) {
    return callback->prototype ? callback->prototype : callback->len ? callback->targets[0] : NULL;
}
static inline bool buffer_root_in(const Function *f, size_t root) {
    if (!f || !root) return false;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->buffers[i] && f->input_roots[i] == root) return true;
    for (size_t i = 0; i < f->nfields; ++i)
        if (f->fields[i].field->counted && !f->fields[i].owning && f->fields[i].input == root) return true;
    return false;
}
static inline bool element_root_in(const Function *f, size_t root) {
    if (!f || !root) return false;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->elements[i] && f->input_roots[i] == root) return true;
    return false;
}
static inline bool opaque_root_in(const Function *f, size_t root) {
    if (!f || !root) return false;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->opaques[i] && f->input_roots[i] == root) return true;
    return false;
}


/* Shared diagnostics and contract queries (src/ownership.c) */
bool ce_own_fail(Ownership *o, const CeTree *site, const char *format, ...);
bool ce_own_malformed(Ownership *o, const CeAtom *site, const char *message);
unsigned ce_own_text_line(CeText text, size_t offset);
View *ce_own_view(Ownership *o, const CeType *type);
bool ce_own_reference_type(Ownership *o, const CeType *type);
bool ce_own_reference_read_only(Ownership *o, const CeType *type);
bool ce_own_view_origin_compatible(Ownership *o, const CeType *target, const CeType *source);
Capability *ce_own_capability(Ownership *o, const CeType *type);
Capability *ce_own_capability_family(Ownership *o, unsigned brand);
bool ce_own_contains_capability(Ownership *o, const CeType *type, unsigned depth);
RecordSpec *ce_own_record_spec(Ownership *o, const CeType *type);
FieldSpec *ce_own_field_spec(Ownership *o, const CeType *type, CeText name);
bool ce_own_reference_record(const CeType *type, unsigned depth);
unsigned ce_own_family(Ownership *o, CeText name);
Function *ce_own_function_named(Ownership *o, CeText name);
Function *ce_own_reallocation(Ownership *o, unsigned family);
Callback *ce_own_callback_named(Ownership *o, CeText name);
bool ce_own_natural(const CeAtom *a, size_t *out);
bool ce_own_plain_elements(Ownership *o, const CeType *element);
bool ce_own_whole_source(Ownership *o, const Function *f, int source);
bool ce_own_whole_destination(Ownership *o, const Function *f, const FieldPost *post);
CeEntity *ce_own_typedef_named(Ownership *o, CeText name);

/* Abstract execution of a function body (src/ownership_body.c) */
bool ce_own_function_body(Ownership *o, Function *f);

/* Contracts, field-part resolution, signatures and framing (src/ownership_contract.c) */
void ce_own_collect_parameters(Ownership *o, const CeTree *t, Function *f);
bool ce_own_global_effects(Ownership *o);
bool ce_own_reference_field_path(Ownership *o, CeType *type, const CeAtom *path,
                                 FieldSpec **field, unsigned long long *offset);
CeType *ce_own_parameter_record_type(const Function *f, size_t parameter);
bool ce_own_find_field_part(const Function *f, size_t parameter, int through,
                            unsigned long long offset, const FieldSpec *field, size_t *out);
bool ce_own_resolve_field_part(Ownership *o, Function *f, size_t parameter,
                               const CeAtom *path, bool allow_pointer, size_t *part_out);
bool ce_own_resolve_post_origin(Ownership *o, Function *f, FieldPost *post);
bool ce_own_complete_record_result(Ownership *o, Function *f, CeType *type, unsigned long long offset);
bool ce_own_signature(Ownership *o, Function *f, const CeAtom *spec);
bool ce_own_record_parts(Ownership *o, Function *f, size_t parameter, CeType *type,
                         unsigned long long offset, bool header_writing, int through);
bool ce_own_part_below_pointee(const Function *f, size_t part, FieldTake update);
size_t ce_own_plan_index(const Function *f, size_t i);
bool ce_own_write_signature_as(Ownership *o, FILE *destination, Function *f, bool portable);
bool ce_own_write_signature(Ownership *o, FILE *destination, Function *f);
const CeAtom *ce_own_function_signature(Ownership *o, Function *f);
bool ce_own_frame_interfaces(Ownership *o);
bool ce_own_check_function(Ownership *o, Function *f);

/* ABI record, link records, JIT summary and header interfaces (src/ownership_link.c) */
void ce_own_abi_text(FILE *file, CeText text);
bool ce_own_abi_record(Ownership *o);
bool ce_own_link_record(Ownership *o, FILE *file);
bool ce_own_jit_record(Ownership *o, const CeTree *tree, FILE *file);
void ce_own_interface_items(Ownership *o, const char *header, FILE *file);
bool ce_own_read_interfaces(CeArena *arena, const CePPResult *pp, const char *identity,
                            const CeAtom *declaration, Interface **interfaces, size_t *count,
                            const CeAtom **merged, CeError *error);

#endif
