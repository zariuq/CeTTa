#define _POSIX_C_SOURCE 200809L
#include "ownership_internal.h"


static void reference_authority(Ownership *o, Reference *r, const CeType *type) {
    Capability *typed_cap = pointer(type) ? ce_own_capability(o,type->base) : NULL;
    Capability *owned_cap = ce_own_capability_family(o,r->family);
    if (typed_cap) r->authority = typed_cap->family;
    else if (owned_cap) r->authority = owned_cap->family;
}

static StoredField *stored_id(Ownership *o, size_t id) {
    for (StoredField *f = o->state.fields; f; f = f->next) if (f->entity.id == id && f->active) return f;
    return NULL;
}
static Variable *binding_id(Ownership *o, size_t id) {
    if (!id) return NULL;
    if (id <= o->sema->nentities) return &o->state.variables[id-1];
    StoredField *field = stored_id(o,id);
    return field ? &field->value : NULL;
}

static bool reference_contracts(Ownership *o, const CeType *type, unsigned depth) {
    if (!type || depth > 64) return false;
    if (!ce_own_reference_record(type,0)) return true;
    if (type->kind == CE_T_ARRAY)
        return type->length >= 0 && reference_contracts(o,type->base,depth+1);
    return ce_own_record_spec(o,type) != NULL;
}

static bool callback_implementation(Ownership *o, Callback *contract, Function *source) {
    /* Copying a value of this same interface is not new implementation evidence. */
    if (source == contract->prototype) return true;
    if (!source || (!source->checked && !source->foreign) || source->unchecked ||
        !ce_type_compatible(o->sema,contract->type->base,source->entity->type)) return false;
    if (source->global_effects) for (size_t i = 0; i < o->sema->nentities; ++i)
        if (source->global_effects[i]) return false;
    const CeAtom *provided = ce_own_function_signature(o,source);
    const CeAtom *expected = ce_own_function_signature(o,contract->prototype);
    if (!provided || !expected || !ce_ownership_signature_refines(provided,expected)) return false;
    Callback *record = contract;
    for (size_t i = 0; i < record->nimplementations; ++i)
        if (record->implementations[i] == source) return true;
    if (!record->implementations) record->implementations = ce_alloc(o->persistent,o->nfunctions*sizeof(*record->implementations));
    record->implementations[record->nimplementations++] = source;
    return true;
}

static bool callback_accepts(Ownership *o, Callback *contract, Reference source) {
    if (source.null) return true;
    if (contract->prototype) {
        if (source.target) return callback_implementation(o,contract,source.target);
        if (!source.callback) return false;
        if (source.callback->prototype)
            return callback_implementation(o,contract,source.callback->prototype);
        for (size_t i = 0; i < source.callback->len; ++i)
            if (!callback_implementation(o,contract,source.callback->targets[i])) return false;
        return source.callback->len != 0;
    }
    if (source.target) {
        for (size_t i = 0; i < contract->len; ++i) if (contract->targets[i] == source.target) return true;
        return false;
    }
    if (!source.callback) return false;
    if (source.callback->prototype) return false;
    for (size_t i = 0; i < source.callback->len; ++i) {
        bool found = false;
        for (size_t j = 0; j < contract->len; ++j) found |= contract->targets[j] == source.callback->targets[i];
        if (!found) return false;
    }
    return true;
}

static bool apart(Range a, Range b) {
    return a.root != b.root || a.first+a.count <= b.first || b.first+b.count <= a.first;
}
static bool within(Range a, Range b) {
    return a.root == b.root && a.first <= b.first && b.first+b.count <= a.first+a.count;
}
static bool reference_storage(Ownership *o, Range range) {
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *v = &o->state.variables[i];
        CeType *type = o->sema->entities[i]->type;
        if (!v->declared || (!pointer(type) && !ce_own_view(o,type))) continue;
        Loan *storage = loan(o,v->slot);
        if (storage && !apart(storage->range,range)) return true;
    }
    for (StoredField *f = o->state.fields; f; f = f->next)
        if (f->active && !apart(f->storage,range)) return true;
    return false;
}
static bool suspended(Ownership *o, size_t root);
#define SUSPENDED "the buffer's storage was released or moved: store its fresh storage before reaching it"

/* A move gives the same allocation a new holder. Follow loans to that
   holder, stopping at a fresh region product's own allocation boundary. */
static Loan *origin_loan(Ownership *o, size_t via) {
    Loan *root = loan(o,via);
    while (root && root->parent != SIZE_MAX && !root->product) root = loan(o,root->parent);
    return root;
}

static bool same_range(Range a, Range b) { return within(a,b) && within(b,a); }

static Range count_storage(const StoredField *s) {
    const FieldSpec *spec = s->spec;
    return (Range){s->storage.root,s->storage.first-spec->member_offset+spec->count_offset,spec->count_width};
}

/* An ordinary counted input lends one whole buffer. A retained array
   additionally lends the references inside its rows. No projection
   of a row inherits the existence of the array itself. */
static bool whole_input_required(const Function *f, size_t index) {
    const FieldPart *p = &f->fields[index];
    return p->field->counted && !p->field->retained_rows && !p->owning;
}

static bool whole_buffer_result(Ownership *o, const Function *f, const FieldPost *post) {
    return post->field->counted && !projected_field(f,post) && ce_own_whole_source(o,f,post->source);
}

static bool field_result_nullable(Ownership *o, const Function *f, const FieldPost *post) {
    return post->field->nullable && !whole_buffer_result(o,f,post);
}

static bool paired_result(const Function *f, const FieldPost *post) {
    return post->field->retained_rows || projected_field(f,post);
}

/* A count can witness a non-null result only if every producer
   establishes that its null representation has count zero. */
static bool count_established(Ownership *o, const CeTree *site, const StoredField *cell) {
    Reference r = cell->value.reference;
    if (cell->count_separate && (r.null || r.nullable))
        return ce_own_fail(o,site,"nullable counted field %.*s needs a matching count known zero when null",
            (int)cell->spec->name.len,cell->spec->name.data);
    return true;
}

static bool check_field_result(Ownership *o, const CeTree *site, const FieldPost *post,
                               const StoredField *cell) {
    Reference r = cell->value.reference;
    if ((r.null || r.nullable) && whole_buffer_result(o,o->function,post))
        return ce_own_fail(o,site,"whole buffer result must be non-null: %.*s",
            (int)post->field->name.len,post->field->name.data);
    return !paired_result(o->function,post) || count_established(o,site,cell);
}

/* RANGE may be reached through the loan VIA now; the plan records no event. */
typedef enum { ORDINARY_ACCESS, PRESERVE_REGION, INITIALIZE_RECORD } AccessKind;
static bool reach(Ownership *o, const CeTree *site, size_t via, Range range, bool writing, AccessKind mode) {
    Loan *l = loan(o,via);
    if (!l || !within(l->range,range)) {
        if (o->diag && !o->diag->present) {
            o->diag->kind = "missing-loan";
            o->diag->permission = writing ? "exclusive" : "shared";
            o->diag->has_loan = true; o->diag->loan = via;
            o->diag->has_range = true;
            o->diag->range_root = range.root; o->diag->range_first = range.first; o->diag->range_count = range.count;
            o->diag->has_region = true; o->diag->region = o->state.scope;
        }
        return ce_own_fail(o,site,
            "access has no live loan covering allocation range %zu:%llu+%llu through %zu",
            range.root,range.first,range.count,via);
    }
    const Function *f = o->function;
    if (f->related && f->originals)
        for (size_t i = 0; i < f->nparameters; ++i) {
            if (!initializes_record(f,i) || apart(f->originals[i].range,range) ||
                o->state.variables[f->parameters[i]->id-1].object_written) continue;
            if (mode != INITIALIZE_RECORD || !same_range(f->originals[i].range,range))
                return ce_own_fail(o,site,"record output is reached before complete initialization");
        }
    if (writing) for (StoredField *s = o->state.fields; s; s = s->next) {
        if (!s->active || !s->spec->count_width || s->storage.root != range.root ||
            !s->value.initialized || s->value.moved) continue;
        bool count = !apart(count_storage(s),range);
        if (count && s->spec->retained_rows && !s->value.reference.null && !within(range,s->storage))
            return ce_own_fail(o,site,"a retained array's length cannot be changed independently of its owner");
        if (count || !apart(s->storage,range)) s->count_separate = true;
    }
    if (writing && o->related) {
        Loan *origin = origin_loan(o,via);
        if (origin && origin->rows)
            return ce_own_fail(o,site,"a retained record array and its borrowed fields are read-only");
        if (mode != PRESERVE_REGION && f->preserved_regions && f->originals)
            for (size_t i = 0; i < f->nparameters; ++i)
                if (f->preserved_regions[i] && !apart(f->originals[i].range,range))
                    return ce_own_fail(o,site,"a retained allocation requires preserving the arena's earlier allocations");
        if (mode != PRESERVE_REGION) for (size_t i = 0; i < o->state.nloans; ++i) {
            const Loan *product = &o->state.loans[i];
            if (product->live && product->product && !apart(product->region,range))
                return ce_own_fail(o,site,"exclusive access would invalidate a live region allocation or mark");
        }
    }
    if (suspended(o,range.root)) {
        if (o->diag && !o->diag->present) {
            o->diag->kind = "use-after-release";
            o->diag->permission = writing ? "exclusive" : "shared";
            o->diag->has_loan = true; o->diag->loan = via;
            o->diag->has_range = true;
            o->diag->range_root = range.root; o->diag->range_first = range.first; o->diag->range_count = range.count;
            o->diag->has_region = true; o->diag->region = l->scope;
        }
        return ce_own_fail(o,site,SUSPENDED);
    }
    if (writing && !l->write) {
        if (o->diag && !o->diag->present) {
            o->diag->kind = "permission-violation";
            o->diag->permission = "exclusive";
            o->diag->held_permission = "shared";
            o->diag->has_loan = true; o->diag->loan = via;
            o->diag->has_range = true;
            o->diag->range_root = range.root; o->diag->range_first = range.first; o->diag->range_count = range.count;
            o->diag->has_region = true; o->diag->region = l->scope;
        }
        return ce_own_fail(o,site,
            "write through a shared loan %zu over allocation range %zu:%llu+%llu",
            via,range.root,range.first,range.count);
    }
    for (size_t i = 0; i < o->state.nloans; ++i) {
        Loan *other = &o->state.loans[i];
        if (!other->live || other->dormant || other->id == via || apart(range,other->range) || ancestor(o,other->id,l)) continue;
        if (writing || other->write) {
            if (o->diag && !o->diag->present) {
                const CePPOrigin *access_origin = site ? ce_pp_origin(o->pp,site->offset) : NULL;
                const CePPOrigin *conflict_origin = other->site ? ce_pp_origin(o->pp,other->site->offset) : NULL;
                o->diag->kind = "loan-conflict";
                o->diag->permission = writing ? "exclusive" : "shared";
                o->diag->held_permission = l->write ? "exclusive" : "shared";
                o->diag->has_loan = true; o->diag->loan = via;
                o->diag->has_range = true;
                o->diag->range_root = range.root; o->diag->range_first = range.first; o->diag->range_count = range.count;
                if (access_origin) {
                    snprintf(o->diag->file,sizeof o->diag->file,"%s",origin_file(access_origin));
                    o->diag->line = origin_line(access_origin);
                }
                o->diag->has_conflict = true;
                o->diag->conflict_loan = other->id;
                o->diag->conflict_permission = other->write ? "exclusive" : "shared";
                if (conflict_origin) {
                    snprintf(o->diag->conflict_file,sizeof o->diag->conflict_file,"%s",origin_file(conflict_origin));
                    o->diag->conflict_line = origin_line(conflict_origin);
                }
                o->diag->conflict_range_root = other->range.root;
                o->diag->conflict_range_first = other->range.first;
                o->diag->conflict_range_count = other->range.count;
                o->diag->has_region = true; o->diag->region = other->scope;
            }
            return ce_own_fail(o,other->site ? other->site : site,
                "overlapping loan prevents %s access; conflicting loan created here (loan %zu, range %zu:%llu+%llu; conflict %zu, range %zu:%llu+%llu)",
                writing ? "exclusive" : "shared",via,range.root,range.first,range.count,
                other->id,other->range.root,other->range.first,other->range.count);
        }
    }
    return true;
}
static bool reachable(Ownership *o, const CeTree *site, size_t via, Range range, bool writing) {
    return reach(o,site,via,range,writing,ORDINARY_ACCESS);
}

/* The footprint of the framed parameter, of the function being checked, whose
   input root is ROOT. */
static Footprint *framed_root(Ownership *o, size_t root, size_t *parameter) {
    Function *f = o->function;
    if (!f || !f->footprints || !f->input_roots || root == 0) return NULL;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->footprints[i].framed && f->input_roots[i] == root) {
            if (parameter) *parameter = i;
            return &f->footprints[i];
        }
    return NULL;
}
/* In the survey, a reach of a framed parameter's pointee joins its footprint. */
static void touch(Ownership *o, Range range, bool writing) {
    size_t parameter;
    if (!o->surveying || o->muted || !range.count || !framed_root(o,range.root,&parameter)) return;
    if (o->ntouches == o->touch_cap) {
        size_t cap = o->touch_cap ? 2*o->touch_cap : 64;
        struct Touch *grown = ce_alloc(o->persistent,cap*sizeof(*grown));
        if (o->ntouches) memcpy(grown,o->touches,o->ntouches*sizeof(*grown));
        o->touches = grown; o->touch_cap = cap;
    }
    o->touches[o->ntouches++] = (struct Touch){parameter,{range.first,range.count,writing}};
}
/* In the plan, a framed parameter's pointee is its parts: a range of it is
   written in the part that contains it, and the parameter's own loan as that
   part's input. */
static bool plan_range(Ownership *o, const CeTree *site, size_t *via, Range *range) {
    /* The native state gives an (element I) parameter its real object bytes.
       Its admitted plan deliberately retains the counted origin as the one
       whole-view unit already used for dynamic spans.  Every native subrange
       is therefore one conservative logical unit in the plan. */
    if (element_root_in(o->function,range->root)) {
        range->first = 0; range->count = 1;
        return true;
    }
    Footprint *fp = framed_root(o,range->root,NULL);
    if (!fp || !fp->roots) return true;
    for (size_t k = 0; k < fp->nparts; ++k) {
        const BytePart *p = &fp->parts[k];
        if (p->first <= range->first && range->first + range->count <= p->first + p->count) {
            if (*via == range->root) *via = fp->roots[k];
            range->root = fp->roots[k]; range->first -= p->first;
            return true;
        }
    }
    return ce_own_fail(o,site,"a reach outside the derived footprint of its parameter");
}

static bool access_as(Ownership *o, const CeTree *site, size_t via, Range range, bool writing, AccessKind mode) {
    if (!reach(o,site,via,range,writing,mode)) return false;
    touch(o,range,writing);
    if (o->plan) {
        if (!plan_range(o,site,&via,&range)) return false;
        fprintf(o->plan," (access %zu ",via); range_plan(o->plan,range);
        fprintf(o->plan," %s)\n",writing ? "write" : "read");
    }
    return true;
}
static bool access(Ownership *o, const CeTree *site, size_t via, Range range, bool writing) {
    return access_as(o,site,via,range,writing,ORDINARY_ACCESS);
}
static bool drop_fields(Ownership *, const CeTree *, size_t);
static size_t root(Ownership *o, unsigned long long count, bool write, const char *origin, unsigned brand) {
    size_t id = o->state.next++;
    append_loan(o,(Loan){.id=id,.parent=SIZE_MAX,.range={id,0,count},.write=write,.live=true,.family=brand,.scope=o->state.scope});
    if (o->plan) fprintf(o->plan," (root %zu %llu %s %s %u)\n",id,count,write ? "write" : "read",origin,brand);
    return id;
}
/* A unit is an entire dynamic span, not a byte. The emitted whole-root event
 * has an arbitrary-extent interpretation; numeric pointer operations below
 * must never consume this unit as a concrete C pointee. */
static size_t whole_root(Ownership *o, bool write) {
    size_t id = o->state.next++;
    append_loan(o,(Loan){.id=id,.parent=SIZE_MAX,.range={id,0,1},.write=write,.live=true,.scope=o->state.scope});
    if (o->plan) fprintf(o->plan," (whole-root %zu %s)\n",id,write ? "write" : "read");
    return id;
}
/* One selected element retains its complete buffer as the lifetime origin.
 * Native checking uses COUNT bytes so the callee cannot reach another
 * element.  The plan uses the existing whole-view unit: independent
 * admission therefore needs no element-specific trusted action. */
static size_t element_root(Ownership *o, unsigned long long count, bool write) {
    size_t id = o->state.next++;
    append_loan(o,(Loan){.id=id,.parent=SIZE_MAX,.range={id,0,count},.write=write,.live=true,.scope=o->state.scope});
    if (o->plan) fprintf(o->plan," (whole-root %zu %s)\n",id,write ? "write" : "read");
    return id;
}
/* A counted buffer reached by this function: a (buffer INDEX) parameter, or a
 * counted field of a record parameter that the function does not take. Its
 * root is a whole input, as for a view; unlike a view's, its elements are
 * reached natively, like those of an inline array: a subscript borrows the
 * whole buffer, and the bounds stay the program's explicit guards. */

static bool opaque_root(Ownership *o, size_t root) {
    if (opaque_root_in(o->function,root)) return true;
    for (StoredField *s = o->state.fields; s; s = s->next)
        if (s->active && s->spec->opaque && s->value.initialized && !s->value.moved &&
            !s->value.reference.null && s->value.reference.range.root == root) return true;
    return false;
}
/* A dynamic allocation of this function: one logical buffer, owned, whose
 * elements are reached as a counted buffer's; its extent is the program's. */
static bool heap_buffer(const Ownership *o, size_t root) {
    for (size_t i = 0; root && i < o->nheap_buffers; ++i) if (o->heap_buffers[i] == root) return true;
    return false;
}
static void note_heap_buffer(Ownership *o, size_t root) {
    if (o->nheap_buffers == o->heap_buffer_cap) {
        size_t cap = o->heap_buffer_cap ? o->heap_buffer_cap*2 : 8;
        size_t *grown = ce_alloc(o->arena,cap*sizeof(*grown));
        if (o->nheap_buffers) memcpy(grown,o->heap_buffers,o->nheap_buffers*sizeof(*grown));
        o->heap_buffers = grown; o->heap_buffer_cap = cap;
    }
    o->heap_buffers[o->nheap_buffers++] = root;
}
static bool buffer_root(Ownership *o, size_t root) {
    if (buffer_root_in(o->function,root) || heap_buffer(o,root)) return true;
    if (o->related) for (size_t i = 0; i < o->state.nloans; ++i) {
        Loan *l = &o->state.loans[i];
        if (l->live && l->rows && l->range.root == root) return true;
    }
    for (StoredField *s = o->state.fields; s; s = s->next)
        if (s->active && s->spec->counted && s->value.initialized && !s->value.moved &&
            !s->value.reference.null && s->value.reference.range.root == root) return true;
    return false;
}

/* The owning counted field whose buffer, a whole input, R reaches: the cell a
 * replacement of its storage is stored back into.  NULL for anything else. */
static StoredField *owning_buffer_cell(Ownership *o, Reference r) {
    if (r.null) return NULL;
    for (StoredField *s = o->state.fields; s; s = s->next)
        if (s->active && s->spec->counted && s->spec->family && s->value.initialized && !s->value.moved &&
            !s->value.reference.null && s->value.reference.range.root == r.range.root) return s;
    return NULL;
}
/* Whether contract input SOURCE (a parameter, or a record field part after
 * the parameters) is received whole: a view or a counted buffer. */

static bool whole_range(Ownership *o, Range range) {
    Function *f = o->function;
    if (!f || !range.root) return false;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (ce_own_view(o,f->parameters[i]->type) && f->input_roots[i] == range.root) return true;
    for (size_t i = 0; i < f->nfields; ++i)
        if (ce_own_view(o,f->fields[i].field->type) && f->fields[i].input == range.root) return true;
    return buffer_root(o,range.root);
}
/* The elements of a counted buffer hold no references, so reaching one
 * borrows nothing but the buffer itself. */

static bool borrow_as(Ownership *o, const CeTree *site, Reference source, bool write, size_t *id, AccessKind mode) {
    if (source.null) { *id = SIZE_MAX; return true; }
    if (!access_as(o,site,source.via,source.range,write,mode)) return false;
    /* Copying a shared reference preserves the referent's lifetime, rather
     * than making the new copy depend on the storage of an earlier copy. A
     * counted object can outlive what it was read from, so it is its own
     * referent. */
    Loan *parent = loan(o,source.via);
    while (!write && parent && !parent->write && !parent->counted && !parent->product && parent->parent != SIZE_MAX) {
        source.via = parent->parent;
        parent = loan(o,source.via);
    }
    *id = parent && parent->counted ? ce_own_next_object(o) : o->state.next++;
    append_loan(o,(Loan){.id=*id,.parent=source.via,.range=source.range,.write=write,.live=true,.scope=o->state.scope,.site=site,
                         .counted=parent ? parent->counted : 0,.alias=parent && parent->counted});
    if (o->plan) {
        size_t parent = source.via; Range shown = source.range;
        if (!plan_range(o,site,&parent,&shown)) return false;
        fprintf(o->plan," (borrow %zu %zu ",*id,parent); range_plan(o->plan,shown);
        fprintf(o->plan," %s)\n",write ? "write" : "read");
    }
    return true;
}
static bool borrow(Ownership *o, const CeTree *site, Reference source, bool write, size_t *id) {
    return borrow_as(o,site,source,write,id,ORDINARY_ACCESS);
}

/* A region allocation is a child of the arena's authority for lifetime
   purposes, but has its own bytes. It is not a loan of the arena header.
   The checker may forget the product when no client can reach it. This
   does not free storage or change the runtime arena's current position. */
static void sweep_products(Ownership *o, size_t parent) {
    if (!o->related) return;
    State *s = &o->state;
    for (size_t n = s->nloans; n > 0; --n) {
        Loan *p = &s->loans[n-1];
        if (!p->live || !p->product || (parent != SIZE_MAX && !ancestor(o,parent,p))) continue;
        bool held = false;
        for (size_t j = 0; !held && j < s->nloans; ++j)
            held = s->loans[j].live && !s->loans[j].dormant && s->loans[j].parent == p->id;
        for (size_t j = 0; !held && j < s->npending; ++j)
            held = s->pending[j].via == p->id;
        if (held) continue;
        p->live = false;
        if (o->plan) fprintf(o->plan," (end %zu)\n",p->id);
    }
}

static bool region_input(Ownership *o, const CeTree *site, Reference arena, CeType *type) {
    unsigned long long bytes = ce_type_size(o->sema,type);
    if (!arena.exact || arena.null || arena.nullable || !arena.range.root ||
        arena.range.count != bytes || whole_range(o,arena.range))
        return ce_own_fail(o,site,"a region operation requires the precise arena object");
    for (size_t i = 0; i < o->state.nloans; ++i) {
        const Loan *p = &o->state.loans[i];
        if (!p->live || !p->product || apart(p->region,arena.range)) continue;
        if (!same_range(p->region,arena.range) || !ce_type_compatible(o->sema,type,p->region_type))
            return ce_own_fail(o,site,"a region operation overlaps a different arena");
    }
    const Function *f = o->function;
    if (f->preserved_regions)
        for (size_t i = 0; i < f->nparameters; ++i) {
            if (!f->preserved_regions[i] || apart(f->originals[i].range,arena.range)) continue;
            if (!same_range(f->originals[i].range,arena.range) ||
                !ce_type_compatible(o->sema,type,f->parameters[i]->type->base))
                return ce_own_fail(o,site,"a region operation overlaps an arena whose earlier allocations must survive");
        }
    return true;
}

static bool region_rewind(Ownership *o, const CeTree *site, const Function *f, const Reference *args) {
    Reference arena = args[f->arena_parameter];
    Reference token = args[f->mark_parameter];
    Loan *mark = origin_loan(o,token.via);
    if (!mark || mark->product != REGION_MARK || !token.exact ||
        !same_range(mark->range,token.range) || !same_range(mark->region,arena.range))
        return ce_own_fail(o,site,"rewind needs a live mark from the same arena");
    /* Identities are fresh along each path. The relative order of every
       pair of surviving products is unchanged by a move or a branch. */
    for (size_t i = 0; i < o->state.nloans; ++i) {
        Loan *p = &o->state.loans[i];
        if (!p->live || !p->product || apart(p->region,arena.range)) continue;
        if (p->id > mark->id)
            return ce_own_fail(o,site,"rewind would invalidate a live allocation or mark made after the checkpoint");
    }
    if (o->plan) {
        if (!plan_range(o,site,&arena.via,&arena.range)) return false;
        fprintf(o->plan," (rewind %zu %zu)\n",arena.via,mark->id);
    }
    return true;
}

static bool region_result(Ownership *o, const CeTree *site, const Function *f, Reference arena, size_t i,
                          RegionOperation kind, Reference *out) {
    /* A returned owner can depend on several allocations from this call.
       Summarize them at the new end of the prefix. All the caller's
       earlier marks precede it, and every later mark preserves it. */
    bool prefix = kind == REGION_PREFIX;
    CeType *type = f->entity->type;
    unsigned long long bytes = prefix ? 1 : ce_type_size(o->sema,type->base->base);
    size_t id = o->state.next++;
    bool write = !prefix && !read_only(type->base);
    append_loan(o,(Loan){.id=id,.parent=arena.via,.range={id,0,bytes},.write=write,.live=true,
                         .scope=o->state.scope,.site=site,.product=kind,.region=arena.range,
                         .region_type=type->parameters[i]->base});
    if (o->plan) {
        if (!plan_range(o,site,&arena.via,&arena.range)) return false;
        fprintf(o->plan," (%s %zu %zu ",prefix ? "prefix" : kind == REGION_MARK ? "mark" : "allocate-in",id,arena.via);
        range_plan(o->plan,arena.range);
        fprintf(o->plan," %llu %s)\n",bytes,write ? "write" : "read");
    }
    *out = (Reference){.range={id,0,bytes},.via=id,.exact=true,.nullable=!prefix && f->result_nullable};
    return true;
}
static bool end(Ownership *o, const CeTree *site, size_t id);

static bool end_retained(Ownership *o, const CeTree *site, const Retained *list) {
    for (const Retained *p = list; p; p = p->next)
        if (p->loan != SIZE_MAX && !end(o,site,p->loan)) return false;
    return true;
}

static bool end(Ownership *o, const CeTree *site, size_t id) {
    if (id == 0) return ce_own_fail(o,site,"the immutable static lifetime cannot be ended");
    Loan *l = loan(o,id);
    if (!l) return ce_own_fail(o,site,"ending an absent or already ended loan");
    if ((l->id == l->range.root && l->parent == SIZE_MAX) || l->family) {
        size_t root_id = l->range.root;
        if (!drop_fields(o,site,root_id)) return false;
        l = loan(o,id);
    }
    sweep_products(o,id);
    for (size_t i = 0; i < o->state.nloans; ++i)
        if (o->state.loans[i].live && ancestor(o,id,&o->state.loans[i]))
            return ce_own_fail(o,site,"loan outlives the reference or allocation it borrows");
    if (!end_retained(o,site,l->retained)) return false;
    l->live = false;
    if (o->plan) {
        Footprint *fp = framed_root(o,id,NULL);   /* a framed parameter ends as its parts */
        if (fp && fp->roots) for (size_t k = 0; k < fp->nparts; ++k) fprintf(o->plan," (end %zu)\n",fp->roots[k]);
        else fprintf(o->plan," (end %zu)\n",id);
    }
    return true;
}

/* Every input handed to a callee stays borrowed until that call ends.
   Any owner leaving the call can be the one passed in, including inside
   a returned record. Keep the union of their dependencies on each such
   output. A non-escaping consumer discharges them when it returns. */
typedef struct Handoff {
    const Retained *list;
    struct Handoff *next;
} Handoff;

static void handoff(Ownership *o, Loan *l, Handoff **transfers) {
    if (l->retained) {
        Handoff *node = ce_alloc(o->arena,sizeof(*node));
        *node = (Handoff){l->retained,*transfers}; *transfers = node;
    }
    l->live = false;
}

static bool retain_loan(Ownership *o, const CeTree *site, size_t holder, Reference source, size_t input) {
    Loan *owner = loan(o,holder);
    if (!owner || !owner->family || owner->counted)
        return ce_own_fail(o,site,"retained dependencies require a unique live owner");
    size_t id = SIZE_MAX;
    if (input == SIZE_MAX) {
        if (source.null || !source.range.root) return true;
        if (source.range.root == owner->range.root)
            return ce_own_fail(o,site,"an owner cannot retain a borrow of itself");
        Loan *l = loan(o,source.via);
        if (!l || l->counted) return ce_own_fail(o,site,"retained borrow requires a live, non-counted origin");
        for (const Retained *p = owner->retained; p; p = p->next) {
            Loan *old = p->loan == SIZE_MAX ? NULL : loan(o,p->loan);
            if (old && within(old->range,source.range)) return true;
        }
        if (!borrow(o,site,source,false,&id)) return false;
        owner = loan(o,holder);  /* borrow may have grown the loan table */
        if (o->plan) fprintf(o->plan," (retain %zu %zu)\n",holder,id);
    } else {
        for (const Retained *p = owner->retained; p; p = p->next) if (p->input == input) return true;
        if (o->plan) fprintf(o->plan," (inherit %zu %zu)\n",holder,ce_own_plan_index(o->function,input));
    }
    Retained *entry = ce_alloc(o->arena,sizeof(*entry));
    *entry = (Retained){id,input,owner->retained};
    owner->retained = entry;
    return true;
}

static bool copy_retained(Ownership *o, const CeTree *site, size_t holder, const Retained *list) {
    for (const Retained *p = list; p; p = p->next) {
        Reference source = {0};
        if (p->loan != SIZE_MAX) {
            Loan *l = loan(o,p->loan);
            if (!l) return ce_own_fail(o,site,"retained origin has already ended");
            if (l->dormant) continue;
            source = (Reference){.range=l->range,.via=l->id};
        }
        if (!retain_loan(o,site,holder,source,p->input)) return false;
    }
    return true;
}

static bool inherit_input(Ownership *o, const CeTree *site, size_t holder, Reference source) {
    if (source.null || !source.range.root) return true;
    Loan *lender = origin_loan(o,source.via);
    if (!lender) return ce_own_fail(o,site,"inherited dependencies need a live origin");
    if (lender->family) return copy_retained(o,site,holder,lender->retained);
    /* A function accepting a borrowed object need not see its owner's
       lifetime parameters. Preserve this dependency symbolically until
       the checked function returns to a caller that knows them. */
    const Function *f = o->function;
    for (size_t i = 0; i < f->nparameters+f->nfields; ++i)
        if (f->originals[i].range.root == source.range.root)
            return retain_loan(o,site,holder,(Reference){0},i);
    return true;
}

static bool attach_retained(Ownership *o, const CeTree *site, Function *callee,
                            const Retention *r, size_t holder, const Reference *arguments,
                            const Reference *fields, const Handoff *transfers) {
    for (const Handoff *h = transfers; h; h = h->next)
        if (!copy_retained(o,site,holder,h->list)) return false;
    if (!r->origins) return true;
    size_t n = callee->entity->type->nparameters;
    for (size_t i = 0; i < n+callee->nfields; ++i) if (r->origins[i]) {
        Reference source = i < n ? arguments[i] : fields[i-n];
        if ((r->origins[i] & RETAIN_BORROW) && !retain_loan(o,site,holder,source,SIZE_MAX)) return false;
        /* Consumed inputs already contributed their dependencies through
           the handoff above. Their former holder is no longer live. */
        bool consumed = i < n ? callee->families[i] != 0 : callee->fields[i-n].owning;
        if ((r->origins[i] & RETAIN_INHERIT) && !consumed && !inherit_input(o,site,holder,source)) return false;
        if (r->origins[i] & RETAIN_REGION) {
            Reference retained;
            if (!region_result(o,site,callee,source,i,REGION_PREFIX,&retained)) return false;
            if (!retain_loan(o,site,holder,retained,SIZE_MAX)) return false;
        }
    }
    return true;
}

/* A checked body may depend on fewer inputs than its declaration allows.
   A local, a different parameter or a wider footprint may not escape. */
static bool publish_owner(Ownership *o, const CeTree *site, Loan *owner, const Retention *declared) {
    const Function *f = o->function;
    for (const Retained *p = owner->retained; p; p = p->next) {
        bool allowed = false;
        if (p->input != SIZE_MAX) {
            allowed = declared->origins && declared->origins[p->input];
        } else {
            Loan *kept = loan(o,p->loan);
            Loan *source = kept ? origin_loan(o,kept->id) : NULL;
            for (size_t i = 0; kept && !allowed && declared->origins && i < f->nparameters+f->nfields; ++i) {
                Range origin = f->originals[i].range;
                bool allocated = source && (source->product == REGION_ALLOCATE || source->product == REGION_PREFIX);
                if (declared->origins[i] & RETAIN_BORROW)
                    allowed = within(origin,kept->range) || (allocated && within(origin,source->region));
                if ((declared->origins[i] & RETAIN_REGION) && allocated && same_range(origin,source->region))
                    allowed = true;
            }
        }
        if (!allowed) return ce_own_fail(o,site,"owned result escapes its declared retained borrow origins");
    }
    if (!end_retained(o,site,owner->retained)) return false;
    owner->live = false;
    return true;
}

static State clone(Ownership *o) {
    State result = o->state;
    result.variables = ce_alloc(o->arena,o->sema->nentities*sizeof(*result.variables));
    memcpy(result.variables,o->state.variables,o->sema->nentities*sizeof(*result.variables));
    result.loans = ce_alloc(o->arena,result.capacity*sizeof(*result.loans));
    if (result.nloans) memcpy(result.loans,o->state.loans,result.nloans*sizeof(*result.loans));
    if (result.nsuspensions) {
        result.suspensions = ce_alloc(o->arena,result.nsuspensions*sizeof(*result.suspensions));
        memcpy(result.suspensions,o->state.suspensions,result.nsuspensions*sizeof(*result.suspensions));
    }
    if (result.pending_cap) {
        result.pending = ce_alloc(o->arena,result.pending_cap*sizeof(*result.pending));
        memcpy(result.pending,o->state.pending,result.npending*sizeof(*result.pending));
    }
    result.fields = NULL;
    StoredField **tail = &result.fields;
    for (StoredField *f = o->state.fields; f; f = f->next) {
        *tail = ce_alloc(o->arena,sizeof(**tail)); **tail = *f;
        tail = &(*tail)->next;
    }
    *tail = NULL;
    return result;
}
static State clone_from(Ownership *o, State state) {
    State saved = o->state;
    o->state = state;
    State copy = clone(o);
    o->state = saved;
    return copy;
}
/* A reference into static storage: root 0 through the static loan, with no
 * owner, allocator family, function target or callback. */
static bool static_storage(Reference r) {
    return r.range.root == 0 && r.via == 0 && !r.null && !r.family && !r.owner &&
        !r.target && !r.callback;
}
static bool same_reference(Reference a, Reference b) {
    return a.via == b.via && a.null == b.null && a.exact == b.exact &&
        a.family == b.family && a.authority == b.authority && a.range.root == b.range.root &&
        a.range.first == b.range.first && a.range.count == b.range.count &&
        a.target == b.target && a.callback == b.callback;
}
static bool same_reference_origin(Reference a, Reference b) {
    return !a.null && !b.null && !a.family && !b.family && a.authority == b.authority &&
        a.range.root == b.range.root && a.range.first == b.range.first &&
        a.range.count == b.range.count && a.target == b.target && a.callback == b.callback;
}
static bool same_dependencies(const State *a, const Loan *x, const State *b, const Loan *y) {
    if (x->rows != y->rows || x->product != y->product) return false;
    if (x->product && (x->site != y->site || x->parent != y->parent ||
        x->region_type != y->region_type || !same_range(x->region,y->region))) return false;
    const Retained *p = x->retained, *q = y->retained;
    for (; p && q; p = p->next, q = q->next) {
        if (p->loan != q->loan || p->input != q->input) return false;
        if (p->loan == SIZE_MAX) continue;
        const Loan *left = loan_in(a,p->loan), *right = loan_in(b,q->loan);
        if (!left || !right || left->parent != right->parent ||
            !same_range(left->range,right->range)) return false;
    }
    return !p && !q;
}
/* The state after two paths meet. FIRST and SECOND say how the plan reaches
   the meeting; VA and VB are the values, if any, that an expression has on
   the two paths; CHANGED reports that A alone did not cover both. */
static bool join_paths(Ownership *o, const CeTree *site, State a, Path first, State b, Path second,
                       Reference *va, Reference *vb, bool *changed) {
    first.state = &a; second.state = &b;
    if (a.reachable && b.reachable && !ce_own_merge_objects(o,site,first,second,va,vb,changed)) return false;
    size_t next = a.next > b.next ? a.next : b.next;
    if (!a.reachable || !b.reachable) { o->state = a.reachable ? a : b; o->state.next = next; return true; }
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *x = &a.variables[i], *y = &b.variables[i];
        /* An owner known null on one side and not on the other is one nullable
           owner after the join; both sides still hold its authority. */
        if (x->declared && y->declared && !x->moved && !y->moved && x->reference.family &&
            x->reference.family == y->reference.family && x->reference.via == y->reference.via &&
            x->reference.null != y->reference.null) {
            x->reference.null = y->reference.null = false;
            x->reference.nullable = y->reference.nullable = true;
        }
        /* Definite initialization: a variable that holds nothing on one side
           (never written, or moved) and no release authority on the other
           cannot be read after the join, and nothing is owned through it. */
        bool empty_x = !x->initialized || x->moved, empty_y = !y->initialized || y->moved;
        if (x->declared && y->declared && (empty_x || empty_y) &&
            (empty_x || !x->reference.family) && (empty_y || !y->reference.family) &&
            (x->initialized != y->initialized || x->moved != y->moved ||
             !same_reference(x->reference,y->reference))) {
            x->initialized = y->initialized = false; x->moved = y->moved = false;
            x->reference = y->reference = (Reference){.null=true,.via=SIZE_MAX};
        }
        if (x->declared != y->declared || (x->declared &&
            (x->initialized != y->initialized || x->moved != y->moved ||
             !same_reference(x->reference,y->reference))))
            return ce_own_fail(o,site,"branches or loop backedges disagree on ownership or borrow origin");
        if (x->declared) x->reference.nullable |= y->reference.nullable;
        if (x->declared) {
            x->object_written = x->object_written && y->object_written;
            x->output_initialized = x->output_initialized && y->output_initialized;
            if (x->output_initialized && !same_reference(x->output,y->output))
                return ce_own_fail(o,site,"branches disagree on the stored reference's lifetime origin");
            if (x->output_initialized) x->output.nullable |= y->output.nullable;
        }
    }
    for (StoredField *x = a.fields; x; x = x->next) if (x->active) {
        StoredField *y = b.fields;
        while (y && (!y->active || y->entity.id != x->entity.id)) y = y->next;
        if (y && x->value.initialized && y->value.initialized && !x->value.moved && !y->value.moved &&
            x->value.reference.family && x->value.reference.family == y->value.reference.family &&
            x->value.reference.via == y->value.reference.via &&
            x->value.reference.null != y->value.reference.null) {
            x->value.reference.null = y->value.reference.null = false;
            x->value.reference.nullable = y->value.reference.nullable = true;
        }
        if (!y || x->value.initialized != y->value.initialized || x->value.moved != y->value.moved ||
            !same_reference(x->value.reference,y->value.reference))
            return ce_own_fail(o,site,"branches or loop backedges disagree on a stored field's lifetime: %.*s",
                (int)x->spec->name.len,x->spec->name.data);
        x->value.reference.nullable |= y->value.reference.nullable;
        if (changed && x->value.reference.nullable && !x->count_separate && y->count_separate)
            *changed = true;
        x->count_separate |= y->count_separate;
        x->value.output_initialized = x->value.output_initialized && y->value.output_initialized;
    }
    for (StoredField *y = b.fields; y; y = y->next) if (y->active) {
        StoredField *x = a.fields;
        while (x && (!x->active || x->entity.id != y->entity.id)) x = x->next;
        if (!x) return ce_own_fail(o,site,"branches disagree on initialized reference fields: %.*s",
            (int)y->spec->name.len,y->spec->name.data);
    }
    for (size_t i = 0; i < a.nloans; ++i) if (a.loans[i].live) {
        bool found = false;
        for (size_t j = 0; j < b.nloans; ++j) if (b.loans[j].live &&
            a.loans[i].id == b.loans[j].id) {
            if (o->related && !same_dependencies(&a,&a.loans[i],&b,&b.loans[j]))
                return ce_own_fail(o,site,"branches or loop backedges disagree on retained dependencies");
            a.loans[i].dormant &= b.loans[j].dormant;
            found = true; break;
        }
        if (!found) return ce_own_fail(o,site,"branches or loop backedges disagree on live loans");
    }
    for (size_t i = 0; i < b.nloans; ++i) if (b.loans[i].live) {
        bool found = false;
        for (size_t j = 0; j < a.nloans; ++j) if (a.loans[j].live &&
            b.loans[i].id == a.loans[j].id) { found = true; break; }
        if (!found) return ce_own_fail(o,site,"branches or loop backedges disagree on live loans");
    }
    bool agree = a.nsuspensions == b.nsuspensions;
    for (size_t i = 0; agree && i < a.nsuspensions; ++i) {
        bool found = false;
        for (size_t j = 0; j < b.nsuspensions; ++j)
            found |= a.suspensions[i].root == b.suspensions[j].root && a.suspensions[i].link == b.suspensions[j].link;
        agree = found;
    }
    if (!agree) return ce_own_fail(o,site,"branches disagree on a buffer whose storage was released and not replaced");
    o->state = a; o->state.next = next; return true;
}

static bool suspended(Ownership *o, size_t root) {
    for (size_t i = 0; i < o->state.nsuspensions; ++i)
        if (o->state.suspensions[i].root == root) return true;
    return false;
}

static void suspend(Ownership *o, size_t root, size_t link) {
    Suspension *grown = ce_alloc(o->arena,(o->state.nsuspensions+1)*sizeof(*grown));
    if (o->state.nsuspensions) memcpy(grown,o->state.suspensions,o->state.nsuspensions*sizeof(*grown));
    grown[o->state.nsuspensions++] = (Suspension){root,link};
    o->state.suspensions = grown;
}

/* The buffer ROOT is replaced, or a reallocation holding it (LINK) is known
 * null, so it never moved: the suspension ends, and the plan restores what the
 * reallocation held. */
static void resume(Ownership *o, size_t root, size_t link) {
    size_t kept = 0;
    for (size_t i = 0; i < o->state.nsuspensions; ++i) {
        Suspension s = o->state.suspensions[i];
        if (root != SIZE_MAX && s.root == root) continue;
        if (link != SIZE_MAX && s.link == link) {
            if (o->plan) fprintf(o->plan," (restore %zu)\n",s.root);
            continue;
        }
        o->state.suspensions[kept++] = s;
    }
    o->state.nsuspensions = kept;
}
static bool discharge_null_fields(Ownership *, const CeTree *, size_t, const State *);
/* A null owner owns nothing, at a join too: where the OTHER arm moved an owner
 * that ARM knows to be null, ARM discharges it (its plan TEXT ends the loan and
 * releases the authority), so that both arms agree nothing is owned. */
static bool discharge_null_owners(Ownership *o, const CeTree *site, State *arm, const State *other,
                                  FILE *text) {
    State saved = o->state; FILE *plan = o->plan;
    o->state = *arm; o->plan = text;
    bool ok = true;
    for (size_t i = 0; ok && i < o->sema->nentities; ++i) {
        Variable *v = &o->state.variables[i]; const Variable *w = &other->variables[i];
        if (!v->declared || !w->declared || v->moved || !w->moved || !v->initialized ||
            !v->reference.null || !v->reference.family || v->reference.via == SIZE_MAX) continue;
        size_t via = v->reference.via; unsigned family = v->reference.family;
        Loan *record = loan(o,via); size_t root = record ? record->range.root : SIZE_MAX;
        bool fields = false;
        for (const StoredField *f = o->state.fields; f && root != SIZE_MAX && !fields; f = f->next)
            fields = f->active && f->storage.root == root;
        if (!fields) { if (!(ok = end(o,site,via))) break; }
        else {
            /* A record the other arm handed on keeps its fields recorded there:
               the owning ones moved, the others as they were. Here, where it is
               null, its owning fields are null owners too and the others stay;
               its storage ends without taking its fields' references with it. */
            if (!(ok = discharge_null_fields(o,site,root,other))) break;
            for (size_t j = 0; ok && j < o->state.nloans; ++j)
                if (o->state.loans[j].live && ancestor(o,via,&o->state.loans[j]))
                    ok = ce_own_fail(o,site,"loan outlives the reference or allocation it borrows");
            if (!ok) break;
            record = loan(o,via);
            if (!(ok = end_retained(o,site,record->retained))) break;
            record->live = false;
            if (o->plan) fprintf(o->plan," (end %zu)\n",via);
        }
        if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",via,family);
        v->moved = true; v->reference = w->reference;
    }
    *arm = o->state; o->state = saved; o->plan = plan;
    return ok;
}

static bool loop_nullability(Ownership *o, const CeTree *site, State entry, State backedge) {
    if (!backedge.reachable) return true;
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *before = &entry.variables[i], *after = &backedge.variables[i];
        if (!before->declared || !after->declared || ce_own_counted(o,o->sema->entities[i]->type)) continue;
        if ((before->initialized && after->initialized && !before->reference.nullable && after->reference.nullable) ||
            (before->output_initialized && after->output_initialized && !before->output.nullable && after->output.nullable))
            return ce_own_fail(o,site,"loop backedge weakens its non-null invariant; establish a nullable entry and recheck it on each iteration");
    }
    for (StoredField *before = entry.fields; before; before = before->next) if (before->active) {
        for (StoredField *after = backedge.fields; after; after = after->next)
            if (after->active && after->entity.id == before->entity.id &&
                before->value.initialized && after->value.initialized &&
                !before->value.reference.nullable && after->value.reference.nullable)
                return ce_own_fail(o,site,"loop backedge weakens a reference field's non-null invariant");
    }
    return true;
}

static bool expression(Ownership *, const CeTree *, Reference *);
static bool place(Ownership *, const CeTree *, Place *);
static bool statement(Ownership *, const CeTree *);
static bool cleanup(Ownership *, const CeTree *, size_t);
static bool field(Ownership *, const CeTree *, Place, CeType *, CeText, Place *);
static bool checked_reference(Ownership *, const CeTree *, Reference, bool);
static bool view_initializer(Ownership *, const CeTree *, View *, Reference *);
static bool drop_fields(Ownership *, const CeTree *, size_t);
static bool record_initializer(Ownership *, const CeTree *, CeType *, Place);
static StoredField *interface_part_cell(Ownership *, Function *, size_t, const CeTree *);
static bool constant_reference(Ownership *, const CeTree *, Reference *);
static bool call_with_record(Ownership *, const CeTree *, Reference *, const Place *);

static bool view_component(Ownership *o, const CeTree *t) {
    unsigned k = kind(o,t);
    if (k != CE_K_Member && k != CE_K_PointerMember) return false;
    const CeExpr *base = typed(o,t->children[0]);
    return base && ce_own_view(o,k == CE_K_PointerMember && pointer(base->type) ? base->type->base : base->type);
}

static size_t storage_scope_depth(Ownership *o, size_t root_id, size_t depth) {
    if (depth > o->next_field) return o->state.scope;
    for (StoredField *f = o->state.fields; f; f = f->next)
        if (f->active && f->value.initialized && !f->value.moved && f->value.reference.family &&
            f->value.reference.range.root == root_id)
            return storage_scope_depth(o,f->storage.root,depth+1);
    for (size_t i = 0; i < o->state.nloans; ++i) {
        Loan *l = &o->state.loans[i];
        if (l->live && l->range.root == root_id && l->parent == SIZE_MAX) return l->scope;
    }
    return 0;
}
static size_t storage_scope(Ownership *o, size_t root_id) { return storage_scope_depth(o,root_id,0); }
static bool owns_storage(Ownership *o, size_t owner, size_t target, size_t depth) {
    if (owner == target) return true;
    if (depth > o->next_field) return false;
    for (StoredField *f = o->state.fields; f; f = f->next)
        if (f->active && f->storage.root == owner && f->value.initialized &&
            !f->value.moved && f->value.reference.family &&
            owns_storage(o,f->value.reference.range.root,target,depth+1)) return true;
    return false;
}
static StoredField *field_cell(Ownership *o, const CeTree *site, FieldSpec *spec, Range storage) {
    for (StoredField *f = o->state.fields; f; f = f->next)
        if (f->active && f->storage.root == storage.root && f->storage.first == storage.first &&
            f->storage.count == storage.count) {
            if (o->surveying && !o->muted && f->part >= 0 && o->function && o->function->touched)
                o->function->touched[f->part] = true;
            return f;
        }
    FieldIdentity *key = o->field_ids;
    while (key && !(key->storage.root == storage.root && key->storage.first == storage.first &&
        key->storage.count == storage.count && ce_type_similar(key->type,spec->type))) key = key->next;
    if (!key) {
        key = ce_alloc(o->persistent,sizeof(*key));
        *key = (FieldIdentity){storage,spec->type,o->sema->nentities + ++o->next_field,o->field_ids};
        o->field_ids = key;
    }
    StoredField *f = ce_alloc(o->arena,sizeof(*f));
    *f = (StoredField){.entity={.kind=CE_ENTITY_OBJECT,.scope=CE_SCOPE_BLOCK,.id=key->id,
        .name=spec->name,.type=spec->type,.declaration=site},.storage=storage,.spec=spec,
        .value={.declared=true,.scope=storage_scope(o,storage.root),
            .reference={.null=true,.via=SIZE_MAX}},.active=true,.count_separate=spec->count_width != 0,
            .part=-1,.next=o->state.fields};
    o->state.fields = f;
    return f;
}
/* The caller's cell a call reaches through the callee's part THROUGH: in the
 * footprint survey that is an edge from the callee's part to the caller's,
 * not a reach of the caller's own. */
static StoredField *call_cell(Ownership *o, const CeTree *site, FieldSpec *spec, Range slot,
                              Function *callee, size_t through) {
    bool muted = o->muted; o->muted = true;
    StoredField *cell = field_cell(o,site,spec,slot);
    o->muted = muted;
    if (o->surveying && !muted && cell->part >= 0 && o->function) {
        if (o->nreaches == o->reach_cap) {
            size_t cap = o->reach_cap ? 2*o->reach_cap : 64;
            struct Reach *grown = ce_alloc(o->persistent,cap*sizeof(*grown));
            if (o->nreaches) memcpy(grown,o->reaches,o->nreaches*sizeof(*grown));
            o->reaches = grown; o->reach_cap = cap;
        }
        o->reaches[o->nreaches++] = (struct Reach){o->function,callee,(size_t)cell->part,through};
    }
    return cell;
}
static bool flat_static_record(Ownership *o, CeType *type) {
    if (!ce_type_record(type) || type->kind == CE_T_UNION || !ce_own_record_spec(o,type)) return false;
    for (size_t i = 0; i < type->tag->record->nmembers; ++i) {
        CeMember *m = &type->tag->record->members[i];
        if (m->bitfield || (m->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))) return false;
        if (pointer(m->type)) {
            FieldSpec *spec = ce_own_field_spec(o,type,m->name);
            if (!spec || !spec->is_static || ce_own_capability(o,m->type->base)) return false;
        } else if (ce_own_reference_record(m->type,0)) return false;
    }
    return true;
}
/* Unknown row operations preserve the pointwise static contract. Their
 * footprints cover every possible row; equal container ranges do not mean
 * that the selected source and destination indices are equal. */
static bool static_field_summary(Ownership *o, const CeTree *site, Reference header,
                                 CeType *record, FieldSpec *spec, Reference *out) {
    unsigned long long stride = ce_type_size(o->sema,record), offset = 0;
    if (!flat_static_record(o,record) || !stride || !header.range.count || header.range.count % stride)
        return ce_own_fail(o,site,"unknown row needs a complete flat static-reference array");
    bool member = false;
    for (size_t i = 0; i < record->tag->record->nmembers; ++i)
        if (same(record->tag->record->members[i].name,spec->name)) {offset = record->tag->record->members[i].offset; member = true;}
    if (!member) return ce_own_fail(o,site,"static row field has no layout");
    bool nullable = false;
    for (unsigned long long i = 0; i < header.range.count/stride; ++i) {
        Range slot = {header.range.root,header.range.first+i*stride+offset,ce_type_size(o->sema,spec->type)};
        if (!within(header.range,slot)) return ce_own_fail(o,site,"static row field exceeds its container");
        Variable *value = &field_cell(o,site,spec,slot)->value;
        if (!value->initialized || value->moved || value->reference.family || value->reference.authority ||
            (!value->reference.null && value->reference.range.root != 0) ||
            (spec->callback && !callback_accepts(o,spec->callback,value->reference)))
            return ce_own_fail(o,site,"unknown row lacks its pointwise static lifetime contract");
        nullable |= value->reference.null || value->reference.nullable;
    }
    *out = static_reference(nullable); out->callback = spec->callback; return true;
}
static bool static_field_update(Ownership *o, const CeTree *site, Reference header,
                                CeType *record, FieldSpec *spec, Reference source) {
    Reference previous;
    if (!static_field_summary(o,site,header,record,spec,&previous)) return false;
    if ((!source.null && (source.range.root != 0 || source.family || source.authority)) ||
        (!spec->nullable && (source.null || source.nullable)) ||
        (spec->callback && !callback_accepts(o,spec->callback,source)))
        return ce_own_fail(o,site,"unknown row store violates its static field contract");
    unsigned long long stride = ce_type_size(o->sema,record), offset = 0;
    for (size_t i = 0; i < record->tag->record->nmembers; ++i)
        if (same(record->tag->record->members[i].name,spec->name)) offset = record->tag->record->members[i].offset;
    for (unsigned long long i = 0; i < header.range.count/stride; ++i) {
        Range slot = {header.range.root,header.range.first+i*stride+offset,ce_type_size(o->sema,spec->type)};
        Variable *value = &field_cell(o,site,spec,slot)->value;
        value->reference = static_reference(value->reference.nullable || source.null || source.nullable);
        value->reference.callback = spec->callback;
    }
    return true;
}
/* A null owner holds nothing: the owning fields stored in the record it would
   point to are null as well, and so on through their records. Each one's
   authority is discharged as a null owner's. At a join, a field the OTHER arm
   moved takes that arm's value, so that both arms agree. */
static bool discharge_null_fields(Ownership *o, const CeTree *site, size_t root, const State *other) {
    for (StoredField *f = o->state.fields; f; f = f->next)
        if (f->active && f->storage.root == root && f->value.initialized && !f->value.moved &&
            f->value.reference.family) {
            Reference r = f->value.reference;
            Loan *l = loan(o,r.via);
            if (l && l->range.root != root && !discharge_null_fields(o,site,l->range.root,other)) return false;
            if (!end(o,site,r.via)) return false;
            if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",r.via,r.family);
            const StoredField *g = NULL;
            for (const StoredField *h = other ? other->fields : NULL; h && !g; h = h->next)
                if (h->active && h->entity.id == f->entity.id && h->value.moved) g = h;
            if (g) f->value = g->value;
            else { f->value.reference = (Reference){.null=true,.via=SIZE_MAX}; f->value.moved = true; }
        }
    return true;
}
static bool drop_fields(Ownership *o, const CeTree *site, size_t root_id) {
    for (StoredField *f = o->state.fields; f; f = f->next) if (f->active && f->storage.root == root_id) {
        Variable *v = &f->value;
        if (v->initialized && !v->moved && v->reference.family) {
            if (!v->reference.null)
                return ce_own_fail(o,site,"record lifetime ends with an unreleased owning field: %.*s",
                    (int)f->spec->name.len,f->spec->name.data);
            size_t via = v->reference.via; unsigned family = v->reference.family;
            Loan *record = loan(o,via);
            if (record && !discharge_null_fields(o,site,record->range.root,NULL)) return false;
            if (via != SIZE_MAX && !end(o,site,via)) return false;
            if (via != SIZE_MAX && o->plan) fprintf(o->plan," (null-owner %zu %u)\n",via,family);
            v->reference = (Reference){.null=true,.via=SIZE_MAX};
            v->moved = true;
        }
        if (v->initialized && !v->moved && v->reference.via != SIZE_MAX && v->reference.via != 0 &&
            !ce_own_counted(o,f->entity.type) && !end(o,site,v->reference.via)) return false;
        f->active = false;
    }
    return true;
}
static bool pointer_binding_as(Ownership *o, const CeTree *site, CeEntity *e,
                               Reference source, bool shared_opaque) {
    Variable *v = binding_id(o,e->id);
    if (!v) return ce_own_fail(o,site,"reference binding has no live storage identity");
    Capability *target_cap = pointer(e->type) ? ce_own_capability(o,e->type->base) : NULL;
    if (!source.null && source.authority && (!target_cap || source.authority != target_cap->family))
        return ce_own_fail(o,site,"opaque capability cannot lose its typed provenance in a pointer binding");
    if (!source.null && pointer(e->type) && e->type->base->kind == CE_T_VOID &&
        reference_storage(o,source.range))
        return ce_own_fail(o,site,"reference-bearing storage cannot lose its typed lifetime interface");
    StoredField *stored = stored_id(o,e->id);
    if (!stored && ce_own_counted(o,e->type)) return ce_own_name_object(o,site,v,e->name,source);
    FieldPost *post = NULL;
    bool write = !shared_opaque && !ce_own_reference_read_only(o,e->type);
    if (stored && stored->value.initialized && !stored->value.moved && !stored->value.reference.null &&
        suspended(o,stored->value.reference.range.root) && !source.null && source.family &&
        source.family == stored->spec->family) {
        /* Fresh storage for a buffer whose storage was released or moved: the
           buffer keeps its identity (the cell keeps it), and the fresh
           allocation's sole release authority is consumed (Lean's replace).
           Nothing may borrow the fresh allocation, and the buffer is reached
           exclusively, as its whole. */
        Reference w = stored->value.reference;
        Loan *fresh = loan(o,source.via);
        if (fresh && fresh->retained)
            return ce_own_fail(o,site,"a buffer replacement cannot discard retained borrows");
        if (!fresh || fresh->family != source.family)
            return ce_own_fail(o,site,"replacement storage needs its own release authority");
        for (size_t i = 0; i < o->state.nloans; ++i)
            if (o->state.loans[i].live && ancestor(o,fresh->id,&o->state.loans[i]))
                return ce_own_fail(o,site,"cannot replace a buffer's storage with storage that is borrowed");
        /* the plan's replace checks this exclusive access itself */
        resume(o,w.range.root,SIZE_MAX);
        if (!reachable(o,site,w.via,w.range,true)) return false;
        fresh->live = false;
        if (o->plan) fprintf(o->plan," (replace %zu %zu %u)\n",w.via,source.via,source.family);
        Variable *owner = binding_id(o,source.owner);
        if (owner) { owner->moved = true; owner->reference.family = 0; }
        return true;
    }
    if (stored) {
        FieldSpec *spec = stored->spec;
        if (spec->retained_rows && !source.null) {
            Loan *lender = origin_loan(o,source.via);
            if (!lender || !lender->rows || !ce_type_similar(spec->type->base,lender->rows))
                return ce_own_fail(o,site,"a retained record array requires a matching owner with checked origins");
        }
        if (spec->family && spec->counted && !spec->retained_rows && spec->nullable && source.null && !source.family &&
            (!v->initialized || v->moved)) {
            unsigned long long extent = ce_type_size(o->sema,spec->type->base);
            if (!extent) return ce_own_fail(o,site,"nullable owning buffer needs a complete element type");
            size_t id = root(o,extent,true,"heap",spec->family);
            note_heap_buffer(o,id);
            source = (Reference){{id,0,extent},id,true,true,true,spec->family,e->id,0,NULL,NULL};
        }
        if (spec->family && spec->counted && source.null && !source.family &&
            v->initialized && !v->moved && v->reference.family == spec->family &&
            v->reference.null)
            return true;
        if (spec->callback && !callback_accepts(o,spec->callback,source))
            return ce_own_fail(o,site,"callback field requires an admitted implementation");
        if (spec->callback && !source.null) { source.callback = spec->callback; source.target = NULL; }
        v->scope = storage_scope(o,stored->storage.root);
        write = spec->write;
        for (size_t i = 0; i < o->function->nposts; ++i) {
            FieldPost *candidate = &o->function->posts[i];
            Reference original = o->function->originals[candidate->parameter];
            FieldPart *part = &o->function->fields[candidate->part];
            bool same_slot = stored->storage.root == original.range.root &&
                stored->storage.first == original.range.first + part->offset;
            if (part->through >= 0) {
                bool muted = o->muted; o->muted = true;
                StoredField *expected = interface_part_cell(o,o->function,candidate->part,site);
                o->muted = muted;
                same_slot = expected && expected->entity.id == stored->entity.id;
            }
            if (candidate->field == spec && same_slot) post = candidate;
        }
        if (v->initialized && !v->moved &&
            (same_reference(source,v->reference) || same_reference_origin(source,v->reference))) {
            v->reference.nullable |= source.nullable;
            return true;
        }
        if (v->parameter && !spec->is_static && !post)
            return ce_own_fail(o,site,"updating a borrowed record field requires a relational field postcondition: %.*s",
                (int)spec->name.len,spec->name.data);
        /* A relational field contract is a postcondition, not an invariant of
           every intermediate store.  Ordinary lifetime checks still govern
           each assignment; the declared origin is compared with the value
           that remains at each return. */
        if (post) v->output_initialized = true;
        if ((source.null || source.nullable) && !spec->nullable)
            return ce_own_fail(o,site,"nullable value stored under a non-null field contract: %.*s",
                (int)spec->name.len,spec->name.data);
        if (spec->is_static && !source.null && source.range.root != 0)
            return ce_own_fail(o,site,"static field would retain a non-static reference");
        if (spec->family && !source.null && source.family != spec->family && !ce_own_counted(o,e->type))
            return ce_own_fail(o,site,"owning field %.*s requires its declared allocation family",
                (int)spec->name.len,spec->name.data);
        if (spec->family && !source.null && owns_storage(o,source.range.root,stored->storage.root,0))
            return ce_own_fail(o,site,"owning field would create a containment cycle");
        if (spec->family && !source.null && source.family == spec->family &&
            v->initialized && !v->moved && v->reference.family == spec->family &&
            v->reference.null) {
            size_t holder = v->reference.via;
            if (holder != SIZE_MAX && !end(o,site,holder)) return false;
            if (holder != SIZE_MAX && o->plan)
                fprintf(o->plan," (null-owner %zu %u)\n",holder,spec->family);
            v->moved = true;
            v->reference = (Reference){.null=true,.via=SIZE_MAX};
        }
        if (!spec->family) { source.family = 0; source.owner = 0; }
    }
    if (v->initialized && !v->moved && source.via == v->reference.via && same_reference(source,v->reference)) {
        v->reference = source; return true;
    }
    if (v->initialized && !v->moved && v->reference.family)
        return ce_own_fail(o,site,"overwriting an owner would lose its release authority");
    if (v->initialized && !v->moved && v->reference.via != SIZE_MAX && v->reference.via != 0) {
        if (source.via == v->reference.via) {
            Loan *current = loan(o,source.via);
            if (!current || !within(current->range,source.range) || source.family)
                return ce_own_fail(o,site,"self-rebinding cannot widen a loan or change release authority");
            for (size_t i = 0; i < o->state.nloans; ++i)
                if (o->state.loans[i].live && ancestor(o,current->id,&o->state.loans[i]))
                    return ce_own_fail(o,site,"cannot narrow a view while it is borrowed");
            current->range = source.range;
            if (o->plan) {
                size_t id = current->id; Range shown = source.range;
                if (!plan_range(o,site,&id,&shown)) return false;
                fprintf(o->plan," (restrict %zu ",id); range_plan(o->plan,shown); fputs(")\n",o->plan);
            }
            v->reference = source; return true;
        }
        if (!(post && same_reference(v->reference,post->allowed)) && !ce_own_object(o,v->reference) &&
            !end(o,site,v->reference.via)) return false;
    }
    /* Restoring a field to the same caller origin named by its postcondition
       reuses that input root.  A temporary local borrow used to carry the
       value does not become a new field identity, so branch joins see the
       same post-state on the restored and untouched paths. */
    if (post && post->source == (int)(o->function->nparameters + post->part) &&
        same_reference_origin(source,post->allowed)) {
        v->reference = post->allowed;
        v->reference.nullable |= source.nullable;
        v->initialized = true; v->moved = false;
        return true;
    }
    if (stored && !stored->spec->is_static && source.null) {
        v->reference = source; v->initialized = true; v->moved = false; return true;
    }
    if (!stored && source.null && !ce_own_view(o,e->type) && write) {
        v->reference = source; v->initialized = true; v->moved = false; return true;
    }
    if (source.null) {
        /* A null kept in a callback field is still a value under that contract. */
        source = static_reference(true);
        if (stored) source.callback = stored->spec->callback;
    }
    if (stored && stored->spec->family && ce_own_counted(o,e->type)) {
        /* the field holds a share of its own */
        Loan *from = ce_own_object(o,source);
        unsigned long long count = from ? from->range.count : 0; bool alone = from && from->write && !from->nshares;
        if (!ce_own_take_share(o,site,&source,NULL,-1)) return false;
        if (source.null) source = static_reference(false);
        else {
            Range range = {source.via,0,count};
            append_loan(o,(Loan){.id=source.via,.parent=SIZE_MAX,.range=range,.write=alone,.live=true,.family=source.family,
                                 .scope=v->scope,.site=site,.counted=source.family});
            source = (Reference){.range=range,.via=source.via,.exact=true,.family=source.family,.owner=e->id,.authority=source.family};
        }
    } else if (source.family && (stored ? stored->spec->family != 0 : write)) {
        if (source.owner) {
            Variable *previous = binding_id(o,source.owner);
            Loan *old = loan(o,source.via);
            if (!old || !previous->declared || previous->moved || !previous->reference.family)
                return ce_own_fail(o,site,"owned value was already moved or released");
            for (size_t i = 0; i < o->state.nloans; ++i)
                if (o->state.loans[i].live && ancestor(o,old->id,&o->state.loans[i]))
                    return ce_own_fail(o,site,"cannot move an allocation while it is borrowed");
            Loan moved = *old; old->live = false; moved.id = o->state.next++; moved.scope = v->scope;
            append_loan(o,moved);
            if (o->plan) fprintf(o->plan," (move %zu %zu)\n",source.via,moved.id);
            source.via = moved.id;
            previous->moved = true; previous->reference.family = 0;
        }
        if (!source.owner) {
            Loan *fresh = loan(o,source.via);
            if (fresh && fresh->retained) fresh->scope = v->scope;
        }
        source.owner = e->id;
    } else if (source.via != 0 || ce_own_view(o,e->type)) {
        size_t id;
        if (!borrow(o,site,source,write,&id)) return false;
        source.via = id; source.family = 0; source.owner = 0;
    } else if (write) return ce_own_fail(o,site,"immutable static data cannot become an exclusive reference");
    v->reference = source; v->initialized = true; v->moved = false; return true;
}
static bool pointer_binding(Ownership *o, const CeTree *site, CeEntity *e, Reference source) {
    return pointer_binding_as(o,site,e,source,false);
}
static bool narrow_result(Ownership *o, const CeTree *site, Reference *r,
                           CeType *type, const CeAtom *path) {
    if (!path || !path->len || !r->exact) return true;
    if (!pointer(type)) return ce_own_fail(o,site,"borrow result origin is not a pointer");
    type = type->base;
    for (size_t i = 0; i < path->len; ++i) {
        const CeAtom *name = path->items[i];
        if (name->kind != CE_ATOM_SYMBOL) return ce_own_malformed(o,name,"result path requires member names");
        Place before = {r->range,r->via,r->exact,NULL,-1}, after;
        if (!field(o,site,before,type,name->text,&after)) return false;
        r->range = after.range; r->exact = after.exact;
        bool found = false;
        CeRecord *record = type->tag->record;
        for (size_t j = 0; j < record->nmembers; ++j) if (same(record->members[j].name,name->text)) {
            type = record->members[j].type;
            if (ce_own_reference_type(o,type)) {
                Variable *value = after.variable ? binding_id(o,after.variable->id) : NULL;
                if (!value || !value->initialized || value->moved)
                    return ce_own_fail(o,site,"borrow result refers to an unavailable record field");
                *r = value->reference;
                if (ce_own_view(o,type)) {
                    if (i+1 != path->len) return ce_own_fail(o,site,"borrow path must retain a view as one value");
                } else type = type->base;
                reference_authority(o,r,record->members[j].type);
            }
            found = true; break;
        }
        if (!found) return ce_own_fail(o,site,"result path member not found");
    }
    return true;
}

static void call_argument_plan(Ownership *o, Function *f, const CeTree *argument,
                               Reference reference, size_t id, size_t index) {
    CeType *type = typed(o,argument)->type, *ft = f->entity->type;
    bool is_pointer = ce_own_reference_type(o,type) || type->kind == CE_T_ARRAY ||
        (index < ft->nparameters && ce_own_reference_type(o,ft->parameters[index]));
    if (!is_pointer) fputs(" (value)",o->plan);
    else if (index == 0 && f->release_family) {
        /* an owner known null still holds its authority: released as an owner */
        if (reference.null && !reference.family) fputs(" (null)",o->plan);
        else fprintf(o->plan," (released %zu)",reference.via);
    } else if (index < ft->nparameters && f->modes[index] == 2) {
        /* as for a release: a plain null hands on nothing; an owner known null
           still holds its authority, which it hands on */
        if (reference.null && !reference.family) fputs(" (null)",o->plan);
        else fprintf(o->plan," (owned %zu)",reference.via);
    }
    else if (reference.null) fputs(" (null)",o->plan);
    else if (index < ft->nparameters && f->reallocates[index]) fputs(" (loan 0)",o->plan);
    else if (index < ft->nparameters && f->callbacks[index])
        fprintf(o->plan," (%s 0)",reference.nullable ? "maybe" : "loan");
    else fprintf(o->plan," (%s %zu)",reference.nullable ? "maybe" : "loan",id);
}

static bool opaque_contract_input(const Function *f, int source) {
    if (source < 0) return false;
    size_t parameters = f->entity->type->nparameters;
    return (size_t)source < parameters ? f->opaques[source] :
        (size_t)source-parameters < f->nfields && f->fields[(size_t)source-parameters].field->opaque;
}

static bool store_output(Ownership *o, const CeTree *site, size_t parameter, Range destination,
                         CeType *target, Reference r) {
    Function *f = o->function;
    if (parameter >= f->nparameters || f->stores[parameter] < -2 || f->stores[parameter] == -1 ||
        !within(f->originals[parameter].range,destination))
        return ce_own_fail(o,site,"pointer store has no declared lifetime destination");
    int source = f->stores[parameter];
    if (!r.null && source == -2 && r.range.root != 0) return ce_own_fail(o,site,"output would retain a non-static borrow");
    if (!r.null && source >= 0 && !within(f->originals[source].range,r.range))
        return ce_own_fail(o,site,"output borrow has the wrong allocation origin");
    Variable *v = &o->state.variables[f->parameters[parameter]->id-1];
    if (v->output_initialized && v->output.via != 0 && v->output.via != SIZE_MAX && !end(o,site,v->output.via)) return false;
    if (r.null) r = static_reference(true);
    if (r.via != 0) {
        size_t id;
        if (!borrow(o,site,r,!opaque_contract_input(f,source) && !ce_own_reference_read_only(o,target),&id)) return false;
        r.via = id; r.family = 0; r.owner = 0;
    }
    v->output = r; v->output_initialized = true;
    return true;
}

static bool call_target(Ownership *, const CeTree *, Reference *, const Place *, Function *, size_t);
/* The operand E of __builtin_expect(E, C), whose value the call has; NULL for
 * any other expression. */
static const CeTree *expected(Ownership *o, const CeTree *t) {
    CeEntity *callee = kind(o,t) == CE_K_Call ? named_variable(o,t->children[0]) : NULL;
    if (!callee || callee->kind != CE_ENTITY_BUILTIN || !ce_is(callee->name,"__builtin_expect") ||
        kind(o,t->children[1]) != CE_K_Arguments) return NULL;
    const CeTree *list = t->children[1]->children[0];
    return list->len == 2 ? list->children[0] : NULL;
}
/* GCC's and Clang's __builtin_add_overflow, _sub_ and _mul_: two integer
 * operands, and the address of an integer object the call writes; nothing is
 * retained, and the result is a truth value. */
static bool overflow_builtin(Ownership *o, const CeTree *t, Reference *out) {
    const CeTree *args = t->children[1];
    const CeTree *list = kind(o,args) == CE_K_Arguments ? args->children[0] : NULL;
    if (!list || list->len != 3) return ce_own_fail(o,t,"an overflow builtin takes two operands and a result address");
    Reference operand;
    for (size_t i = 0; i < 2; ++i) if (!expression(o,list->children[i],&operand)) return false;
    const CeTree *address = list->children[2];
    const CeExpr *target = typed(o,address);
    if (!target || !pointer(target->type) || !ce_type_integer(target->type->base) || read_only(target->type))
        return ce_own_fail(o,t,"an overflow builtin writes through the address of a writable integer object");
    if (kind(o,address) == CE_K_AddressOf) {   /* it writes the object, as an assignment does */
        Place p;
        if (!place(o,address->children[0],&p) || !access(o,t,p.via,p.range,true)) return false;
        if (p.variable) binding_id(o,p.variable->id)->initialized = true;
    } else {
        Reference result;
        if (!expression(o,address,&result) || !checked_reference(o,t,result,true) ||
            !access(o,t,result.via,result.range,true)) return false;
    }
    *out = (Reference){.null=true,.via=SIZE_MAX};
    return true;
}

/* In (*f)(x) the function designator decays back to f. Keep every
   indirection that actually fetches an object, including a callback
   slot, so the ordinary storage and non-null checks still apply. */
static const CeTree *invoked(Ownership *o, const CeTree *call) {
    const CeTree *t = call->children[0];
    while (kind(o,t) == CE_K_Indirection) {
        const CeExpr *e = typed(o,t);
        if (!e || e->type->kind != CE_T_FUNCTION) break;
        t = t->children[0];
    }
    return t;
}

static bool call_with_record(Ownership *o, const CeTree *t, Reference *out, const Place *result_place) {
    const CeTree *designator = invoked(o,t);
    CeEntity *callee = named_variable(o,designator);
    /* Clang type-checks this operand but never evaluates it. It lends no
       permissions and cannot acquire a share, release one or prove a guard. */
    if (callee && callee->kind == CE_ENTITY_BUILTIN && ce_is(callee->name,"__builtin_assume")) {
        *out = (Reference){.null=true,.via=SIZE_MAX};
        return true;
    }
    if (callee && callee->kind == CE_ENTITY_BUILTIN && (ce_is(callee->name,"__builtin_add_overflow") ||
        ce_is(callee->name,"__builtin_sub_overflow") || ce_is(callee->name,"__builtin_mul_overflow")))
        return overflow_builtin(o,t,out);
    const CeTree *operand = expected(o,t); Reference likely;
    if (operand) return expression(o,t->children[1]->children[0]->children[1],&likely) && expression(o,operand,out);
    Function *f = callee && callee->kind == CE_ENTITY_FUNCTION ? ce_own_function_named(o,callee->name) : NULL;
    if (f && !f->use) f->use = t;
    size_t callee_guard = SIZE_MAX;
    if (!f) {
        Reference callable;
        if (!expression(o,designator,&callable)) return false;
        if (callable.null || callable.nullable) return ce_own_fail(o,t,"callback invocation requires a non-null callable");
        f = callable.target ? callable.target : callable.callback ? callback_prototype(callable.callback) : NULL;
        if (callable.callback) for (size_t i = 0; i < callable.callback->len; ++i)
            if (!callable.callback->targets[i]->use) callable.callback->targets[i]->use = t;
        const CeExpr *callee_type = typed(o,designator);
        if (f && (!callee_type || !pointer(callee_type->type) ||
            !ce_type_compatible(o->sema,callee_type->type->base,f->entity->type)))
            return ce_own_fail(o,t,"callback invocation cannot change its function type");
        if (f && f->global_effects) for (size_t i = 0; i < o->sema->nentities; ++i)
            if (f->global_effects[i]) return ce_own_fail(o,t,"callback effects must use explicit context, not owned globals");
        Place slot;
        if (!place(o,designator,&slot)) return false;
        Reference storage = {slot.range,slot.via,slot.exact,false,false,0,0,0,NULL,NULL};
        if (!borrow(o,t,storage,false,&callee_guard)) return false;
    }
    if (f && !f->use) f->use = t;
    if (!f || (!f->checked && !f->foreign)) {
        if (o->diag && !o->diag->present) {
            o->diag->kind = "unchecked-call";
            if (callee && callee->name.len)
                snprintf(o->diag->symbol,sizeof o->diag->symbol,"%.*s",
                         (int)callee->name.len,(const char *)callee->name.data);
            else if (f && f->name.len)
                snprintf(o->diag->symbol,sizeof o->diag->symbol,"%.*s",
                         (int)f->name.len,(const char *)f->name.data);
        }
        return ce_own_fail(o,t,"call requires a checked body or an explicit foreign obligation");
    }
    if (!call_target(o,t,out,result_place,f,callee_guard)) return false;
    /* outputs written on every return are initialized now */
    for (size_t i = 0; i < o->noutputs; ++i)
        if (o->outputs[i].call == t && o->outputs[i].mode == 1) binding_id(o,o->outputs[i].variable)->initialized = true;
    return true;
}

/* An evaluated argument waits for its call; what later arguments do to the
   object it stands on reaches it here. */
static void wait_for_call(Ownership *o, Reference argument) {
    State *s = &o->state;
    if (s->npending == s->pending_cap) {
        size_t cap = s->pending_cap ? 2*s->pending_cap : 16;
        Reference *grown = ce_alloc(o->arena,cap*sizeof(*grown));
        if (s->npending) memcpy(grown,s->pending,s->npending*sizeof(*grown));
        s->pending = grown; s->pending_cap = cap;
    }
    s->pending[s->npending++] = argument;
}

/* An allocation, or a share of a counted object, that a call hands over. */
static size_t owned_root(Ownership *o, const CeTree *site, CeType *type, unsigned long long count, unsigned family,
                         bool alone, bool present) {
    unsigned counted = ce_own_counted(o,type);
    if (!counted) return root(o,count,true,"heap",family);
    size_t id = ce_own_next_object(o);
    append_loan(o,(Loan){.id=id,.parent=SIZE_MAX,.range={id,0,count},.write=alone,.live=true,.family=family,
                         .scope=o->state.scope,.site=site,.counted=counted,.present=present});
    if (o->plan) fprintf(o->plan," (root %zu %llu write heap %u)\n",id,count,family);
    return id;
}

static bool call_target(Ownership *o, const CeTree *t, Reference *out,
                        const Place *result_place, Function *f, size_t callee_guard) {
    Handoff *transfers = NULL;
    size_t suspensions_before = o->state.nsuspensions;   /* a reallocation's own, linked to its result */
    const CeTree *args = t->children[1];
    const CeTree *list = kind(o,args) == CE_K_Arguments ? args->children[0] : NULL;
    size_t count = list ? list->len : 0;
    CeType *ft = f->entity->type;
    if (ce_own_record_spec(o,ft->base) && (!f->nresults || !result_place))
        return ce_own_fail(o,t,"reference-record call needs a returns-record contract and a receiving record");
    if (count < ft->nparameters || (!ft->variadic && count != ft->nparameters))
        return ce_own_fail(o,t,"call arity disagrees with the ownership contract");
    Reference *refs = ce_alloc(o->arena,(count ? count : 1)*sizeof(*refs));
    size_t *loans = ce_alloc(o->arena,(count ? count : 1)*sizeof(*loans));
    size_t **part_loans = ce_alloc(o->arena,(count ? count : 1)*sizeof(*part_loans));   /* framed parameters */
    if (o->surveying && o->function) {
        if (o->nedges == o->edge_cap) {
            size_t cap = o->edge_cap ? 2*o->edge_cap : 64;
            struct Edge *grown = ce_alloc(o->persistent,cap*sizeof(*grown));
            if (o->nedges) memcpy(grown,o->edges,o->nedges*sizeof(*grown));
            o->edges = grown; o->edge_cap = cap;
        }
        o->edges[o->nedges++] = (struct Edge){o->function,f};
    }
    Reference *field_refs = ce_alloc(o->arena,(f->nfields ? f->nfields : 1)*sizeof(*field_refs));
    size_t *field_loans = ce_alloc(o->arena,(f->nfields ? f->nfields : 1)*sizeof(*field_loans));
    for (size_t i = 0; i < f->nfields; ++i) field_loans[i] = SIZE_MAX;
    size_t *global_loans = f->global_effects ? ce_alloc(o->arena,o->sema->nentities*sizeof(*global_loans)) : NULL;
    size_t nglobals = 0;
    /* C evaluates every argument before entering the callee. Call loans start
     * after preparation, including nested calls in later arguments. */
    for (size_t i = 0; i < count; ++i) {
        bool output = i < ft->nparameters && f->initializes[i];
        o->output_argument = output ? list->children[i] : NULL;
        o->output_call = t; o->output_mode = output ? f->initializes[i] : 0;
        bool evaluated = expression(o,list->children[i],&refs[i]);
        o->output_argument = NULL;
        if (!evaluated) return false;
        wait_for_call(o,refs[i]);
    }
    if (callee_guard != SIZE_MAX && !end(o,t,callee_guard)) return false;
    /* Shares are handed on first: what the call borrows has to outlive that. */
    size_t waiting = o->state.npending-count;
    for (size_t i = 0; i < count && i < ft->nparameters; ++i) if (ce_own_counted(o,ft->parameters[i])) {
        const CeTree *arg = list->children[i]; Reference *given = &o->state.pending[waiting+i];
        if (f->objects[i] && !given->null && !ce_own_reads_object(o,arg,*given,f->name,f->objects[i] == 2)) return false;
        if (f->modes[i] == 2) {
            if ((given->null || given->nullable) && !f->nullable[i])
                return ce_own_fail(o,arg,"nullable reference requires a non-null branch before access");
            if (!ce_own_take_share(o,arg,given,"handoff",-1)) return false;
        } else if (f->unshared[i] && !ce_own_lend_unshared(o,arg,*given)) return false;
    }
    if (count) memcpy(refs,&o->state.pending[waiting],count*sizeof(*refs));
    o->state.npending = waiting;
    for (size_t i = 0; i < count; ++i) {
        loans[i] = SIZE_MAX; part_loans[i] = NULL;
        const CeTree *arg = list->children[i]; const CeExpr *at = typed(o,arg);
        CeType *object_type = pointer(at->type) ? at->type->base : at->type;
        Capability *opaque = ce_own_capability(o,object_type);
        if (!opaque) opaque = ce_own_capability_family(o,refs[i].authority);
        CeType *parameter = i < ft->nparameters ? ft->parameters[i] : NULL;
        if (i < ft->nparameters && f->callbacks[i] && !callback_accepts(o,f->callbacks[i],refs[i]))
            return ce_own_fail(o,arg,"callback argument requires an admitted implementation");
        if (i < ft->nparameters && f->contexts[i]) {
            bool typed_context = pointer(at->type) && !ce_type_void(at->type->base) &&
                ce_type_compatible(o->sema,at->type->base,f->contexts[i]);
            CeEntity *named = named_variable(o,arg);
            for (size_t k = 0; !typed_context && named && o->function && k < o->function->nparameters; ++k)
                typed_context = o->function->parameters[k] == named && o->function->contexts[k] &&
                    ce_type_compatible(o->sema,o->function->contexts[k],f->contexts[i]);
            if (!typed_context || refs[i].null || refs[i].nullable || !refs[i].exact ||
                refs[i].range.count < ce_type_size(o->sema,f->contexts[i]))
                return ce_own_fail(o,arg,"context argument does not name one exact object of its declared type");
        }
        bool consumes_opaque = opaque && i < ft->nparameters &&
            ((f->modes[i] == 2 && f->families[i] == opaque->family) || f->release_family == opaque->family);
        if (opaque && (!pointer(parameter) || ce_own_capability(o,parameter->base) != opaque) && !consumes_opaque)
            return ce_own_fail(o,arg,"opaque capability cannot bypass its typed interface");
        if (pointer(at->type) && pointer(parameter) && parameter->base->kind == CE_T_VOID && !refs[i].null &&
            (ce_own_reference_record(object_type,0) || reference_storage(o,refs[i].range)) && !consumes_opaque &&
            !(i < ft->nparameters && f->contexts[i]) &&
            !(f->release_family && refs[i].family == f->release_family))
            return ce_own_fail(o,arg,"reference-bearing storage cannot be erased through a void pointer interface");
        /* A typed foreign obligation may preserve an opaque native record
           whose private pointer fields Cesta must not invent contracts for
           (FILE is the common example).  The exact C pointer type remains at
           the boundary; source-defined code and erased void interfaces do not
           gain this exception. */
        bool typed_foreign_opaque = f->foreign && !f->unchecked && i < ft->nparameters && pointer(at->type) &&
            pointer(parameter) && ce_type_similar(at->type,parameter) &&
            !ce_own_view(o,object_type) &&
            f->stores[i] == -1 && !f->families[i] && !f->callbacks[i] && !f->reallocates[i];
        bool typed_capability = opaque && !opaque->counted && pointer(parameter) &&
            ce_own_capability(o,parameter->base) == opaque;
        if (opaque_root(o,refs[i].range.root) &&
            (i >= ft->nparameters || !(f->opaques[i] || typed_foreign_opaque)))
            return ce_own_fail(o,arg,"opaque native handle must retain its typed boundary at the next call");
        if (ce_type_record(object_type) && ce_own_reference_record(object_type,0) && !ce_own_record_spec(o,object_type) &&
            (pointer(at->type) || !ce_own_view(o,object_type)) && !typed_foreign_opaque && !typed_capability &&
            !(i < ft->nparameters && f->opaques[i]))
            return ce_own_fail(o,arg,"reference-bearing record pointers need field effects at %.*s argument %zu; pass a declared view by value",
                (int)f->name.len,f->name.data,i);
        for (size_t j = 0; j < f->nfields; ++j) if (f->fields[j].parameter == i) {
            FieldPart *part = &f->fields[j];
            Reference header = part->through >= 0 ? field_refs[part->through] : refs[i];
            if (o->surveying && f->kept && !f->kept[j]) {
                /* a part the survey has not yet seen the callee take: its
                   reach is recorded, and nothing is lent or required */
                if (header.exact && !header.null && !header.nullable)
                    (void)call_cell(o,arg,part->field,(Range){header.range.root,header.range.first+part->offset,
                                    ce_type_size(o->sema,part->field->type)},f,j);
                field_refs[j] = (Reference){.null=true,.via=SIZE_MAX};
                continue;
            }
            /* An owned record parameter that admits null takes the record's
               fields with it: a null record lends null for each, and a record
               that may be null hands on the fields it would hold, which the
               callee releases or, where the record is null, discharges. */
            bool owned_nullable = i < ft->nparameters && f->nullable[i] && (f->modes[i] == 2 || f->families[i]);
            if (header.null && owned_nullable) { field_refs[j] = (Reference){.null=true,.via=SIZE_MAX}; continue; }
            if (header.null || (header.nullable && !owned_nullable))
                return ce_own_fail(o,arg,"record field arguments require a precise non-null record location");
            if (!header.exact) {
                if (f->result_from >= 0) return ce_own_fail(o,arg,"unknown-row calls with borrowed results need an element-origin contract");
                for (size_t k = 0; k < f->nposts; ++k) if (f->posts[k].parameter == i)
                    return ce_own_fail(o,arg,"unknown-row relational postconditions need an element contract");
                if (!part->field->is_static || !pointer(ft->parameters[i]))
                    return ce_own_fail(o,arg,"unknown row arguments require flat static-reference contracts");
                CeType *record = part->through >= 0 ? f->fields[part->through].field->type->base : ft->parameters[i]->base;
                if (!static_field_summary(o,arg,header,record,part->field,&field_refs[j])) return false;
                continue;
            }
            Range slot = {header.range.root,header.range.first+part->offset,ce_type_size(o->sema,part->field->type)};
            StoredField *cell = call_cell(o,arg,part->field,slot,f,j);
            if (initializes_record(f,i)) {
                /* The callee writes every owning field before returning.
                   Nothing currently owned may be silently overwritten. */
                field_refs[j] = (Reference){.null=true,.via=SIZE_MAX};
                if (cell->value.initialized && !cell->value.moved) {
                    if (!cell->value.reference.null)
                        return ce_own_fail(o,arg,"initializing this output would overwrite a live owner");
                    field_refs[j] = cell->value.reference;
                }
                continue;
            }
            if (!cell->value.initialized || cell->value.moved)
                return ce_own_fail(o,arg,"call reads an uninitialized or moved record field: %.*s",
                    (int)part->field->name.len,part->field->name.data);
            if (!access(o,arg,header.via,slot,false)) return false;
            if (part->field->retained_rows && !count_established(o,arg,cell)) return false;
            field_refs[j] = cell->value.reference;
            if (part->field->is_static && !field_refs[j].null && field_refs[j].range.root != 0)
                return ce_own_fail(o,arg,"record argument violates its static field contract");
            if (!part->field->nullable && (field_refs[j].null || field_refs[j].nullable))
                return ce_own_fail(o,arg,"record argument does not establish a non-null field");
        }
        bool is_pointer = ce_own_reference_type(o,at->type) || at->type->kind == CE_T_ARRAY ||
            (i < ft->nparameters && ce_own_reference_type(o,ft->parameters[i]));
        if (!is_pointer) continue;
        if (element_root_in(o->function,refs[i].range.root) &&
            (i >= ft->nparameters || !(f->elements[i] || f->buffers[i] || ce_own_view(o,ft->parameters[i]))))
            return ce_own_fail(o,arg,"an element-origin pointer must retain that origin at the next call boundary");
        if (whole_range(o,refs[i].range) &&
            !(i == 0 && f->release_family && (heap_buffer(o,refs[i].range.root) || owning_buffer_cell(o,refs[i]))) &&
            (i >= ft->nparameters ? !f->variadic_read :
             !(ce_own_view(o,ft->parameters[i]) || f->buffers[i] || f->elements[i])))
            return ce_own_fail(o,arg,"whole dynamic spans require a view parameter; a fixed pointee cannot establish their bounds");
        if (i < ft->nparameters && f->elements[i]) {
            /* An element is either one precise C object or a nonnull pointer
               selected from a declared counted buffer.  An unknown interior
               pointer with no such origin cannot acquire invented bounds. */
            if (refs[i].null || refs[i].nullable)
                return ce_own_fail(o,arg,"element argument requires a non-null selected object");
            if (!refs[i].exact && !buffer_root(o,refs[i].range.root))
                return ce_own_fail(o,arg,"element argument requires an exact object or a counted-buffer origin");
        }
        if (i < ft->nparameters && f->stores[i] == -4) {
            /* A growth may move the buffer: it is exclusively the callee's for
               the call, so no pointer into it may be live across the call. */
            StoredField *cell = NULL;
            for (StoredField *s = o->state.fields; s && !cell; s = s->next)
                if (s->active && s->storage.root == refs[i].range.root &&
                    s->storage.first == refs[i].range.first && s->storage.count == refs[i].range.count) cell = s;
            if (!cell || !cell->spec->counted)
                return ce_own_fail(o,arg,"grows requires the address of a counted buffer field");
            if (f->slots[i] && cell->spec->family != f->slots[i]->family)
                return ce_own_fail(o,arg,"grows takes a buffer of the allocator family it names");
            Reference b = cell->value.reference;
            if (!cell->value.initialized || cell->value.moved || b.null || !buffer_root(o,b.range.root))
                return ce_own_fail(o,arg,"growing a buffer needs its whole input root");
            if (!access(o,arg,b.via,b.range,true)) return false;
        }
        if (i < ft->nparameters && f->foreign && !f->release_family &&
            pointer(ft->parameters[i]) && pointer(ft->parameters[i]->base) &&
            !read_only(ft->parameters[i]) && f->stores[i] == -1)
            return ce_own_fail(o,arg,"native pointer output requires a stores or preserves lifetime contract");
        if (i == 0 && f->release_family) {
            Reference r = refs[i];
            if (r.null && !r.family) continue;   /* a plain null releases nothing */
            Loan *source = loan(o,r.via);
            if (f->reallocate_family && source && (source->retained || source->rows))
                return ce_own_fail(o,arg,"cannot reallocate an owner with retained borrows");
            StoredField *cell = owning_buffer_cell(o,r);
            bool replaces = cell && (f->reallocate_family ||
                (cell->part >= 0 && o->function && (size_t)cell->part < o->function->nfields &&
                 !o->function->fields[cell->part].owning));
            if (replaces && cell->spec->family == f->release_family) {
                /* The storage of a whole buffer held for writing, released to
                   be replaced: no pointer into it may be live now, and nothing
                   reaches it until fresh storage is stored back (the plan's
                   replace) or a reallocation that moved nothing restores it.
                   The plan vacates the input, which checks this exclusive
                   access itself, and passes its storage to the call as
                   released. */
                if (!reachable(o,arg,r.via,r.range,true)) return false;
                suspend(o,r.range.root,SIZE_MAX);
                if (o->plan) fprintf(o->plan," (vacate %zu %u)\n",r.range.root,f->release_family);
                refs[i] = (Reference){.via=r.range.root,.family=f->release_family};
                continue;
            }
            Loan *l = loan(o,r.via);
            if (r.family != f->release_family || !l || l->family != r.family)
                return ce_own_fail(o,arg,"release requires an owner from the matching allocator family");
            if (r.null && !discharge_null_fields(o,arg,l->range.root,NULL)) return false;
            Variable *owner = binding_id(o,r.owner);
            if ((owner && (!owner->declared || owner->moved)) || !end(o,arg,r.via)) return false;
            if (o->plan) fprintf(o->plan," (release %zu %u)\n",r.via,r.family);
            if (owner) { owner->moved = true; owner->reference.family = 0; }
            continue;
        }
        if (i < ft->nparameters && f->nullable[i] && refs[i].null) continue;
        if (i < ft->nparameters && f->modes[i] == 2 && ce_own_counted(o,ft->parameters[i])) continue;   /* handed on above */
        if (i < ft->nparameters && f->reallocates[i]) {
            if (refs[i].null || refs[i].target != ce_own_reallocation(o,f->reallocates[i]))
                return ce_own_fail(o,arg,"a reallocation parameter takes its family's reallocation interface");
            continue;
        }
        if (i < ft->nparameters && f->callbacks[i]) {
            if (!checked_reference(o,arg,refs[i],!f->nullable[i])) return false;
            continue;
        }
        if (i < ft->nparameters && pointer(ft->parameters[i]) && !f->buffers[i] && !f->elements[i] &&
            ce_type_size(o->sema,ft->parameters[i]->base) > refs[i].range.count)
            return ce_own_fail(o,arg,"argument extent is smaller than the callee's complete pointee");
        if (i < ft->nparameters && f->modes[i] == 2) {
            Reference r = refs[i];
            if (r.owner && binding_id(o,r.owner)->moved)
                return ce_own_fail(o,arg,"call consumes an already moved value");
            if (r.family != f->families[i] || !checked_reference(o,arg,r,!f->nullable[i]))   /* a parameter that admits null takes a maybe-null owner */
                return ce_own_fail(o,arg,"owned parameter requires matching, live release authority");
            Loan *l = loan(o,r.via);
            if (l->family != r.family) return ce_own_fail(o,arg,"owned argument has no release authority");
            for (size_t j = 0; j < o->state.nloans; ++j)
                if (o->state.loans[j].live && ancestor(o,l->id,&o->state.loans[j]))
                    return ce_own_fail(o,arg,"cannot transfer an owner while it is borrowed");
            handoff(o,l,&transfers);
            if (o->plan) fprintf(o->plan," (handoff %zu %u)\n",r.via,r.family);
            if (r.owner) { Variable *v = binding_id(o,r.owner); v->moved = true; v->reference.family = 0; }
            continue;
        }
        if (i >= ft->nparameters && !f->variadic_read)
            return ce_own_fail(o,arg,"pointer variadic argument requires a non-retaining read contract");
        bool write = i < ft->nparameters && !f->opaques[i] &&
            (f->unshared[i] || !ce_own_reference_read_only(o,ft->parameters[i]));
        bool optional = i < ft->nparameters && f->nullable[i];
        if (optional && refs[i].null) continue;
        if (!checked_reference(o,arg,refs[i],!optional)) return false;
        if (i < ft->nparameters && f->footprints && f->footprints[i].framed) {
            /* a framed parameter is lent its parts alone, each read or written */
            const Footprint *fp = &f->footprints[i];
            part_loans[i] = ce_alloc(o->arena,(fp->nparts ? fp->nparts : 1)*sizeof(**part_loans));
            for (size_t k = 0; k < fp->nparts; ++k) {
                Reference r = refs[i]; r.range.first += fp->parts[k].first; r.range.count = fp->parts[k].count;
                if (!borrow(o,arg,r,fp->parts[k].write,&part_loans[i][k])) return false;
            }
            continue;
        }
        bool preserving = (f->region && i == f->arena_parameter) ||
                          (i < ft->nparameters && f->preserved_regions && f->preserved_regions[i]);
        if (preserving && !region_input(o,arg,refs[i],ft->parameters[i]->base)) return false;
        AccessKind mode = preserving ? PRESERVE_REGION :
            i < ft->nparameters && initializes_record(f,i) ? INITIALIZE_RECORD : ORDINARY_ACCESS;
        if (!borrow_as(o,arg,refs[i],write,&loans[i],mode)) return false;
    }
    for (size_t i = 0; i < f->nfields; ++i) {
        if (o->surveying && f->kept && !f->kept[i]) continue;
        FieldPart *part = &f->fields[i]; Reference r = field_refs[i];
        if (initializes_record(f,part->parameter) && !r.family) continue;
        if (r.null && r.family && !part->owning && part->field->counted && field_posted(f,i)) {
            r.null = false;
            r.nullable = true;
            field_refs[i] = r;
        }
        if (part->field->callback && !callback_accepts(o,part->field->callback,r))
            return ce_own_fail(o,t,"callback field requires an admitted implementation");
        if (whole_range(o,r.range) && !ce_own_view(o,part->field->type) &&
            !part->field->counted && !part->field->opaque)
            return ce_own_fail(o,t,"whole dynamic spans cannot satisfy fixed-pointee record field contracts");
        /* A callee that may grow an owning buffer can give it a new
           allocation; only a caller that holds the buffer as a whole input,
           never as its own allocation or null, keeps a model that remains
           true across the call. Creating the buffer stays with its owner. */
        if (part->field->counted && !part->owning && part->writing && part->field->family &&
            (r.null || !buffer_root(o,r.range.root)))
            return ce_own_fail(o,t,"a counted buffer the callee may grow must be a whole input of the caller: %.*s",
                (int)part->field->name.len,part->field->name.data);
        /* The callee receives a counted buffer as a whole input, which is a
           loan and never null. */
        Loan *origin = r.nullable ? origin_loan(o,r.via) : NULL;
        if (whole_input_required(f,i) && ((r.null && !field_posted(f,i)) || (origin && origin->rows)))
            return ce_own_fail(o,t,"a counted buffer passed in a record must exist; field %.*s may be null here",
                (int)part->field->name.len,part->field->name.data);
        if (r.null) {
            if (!part->field->nullable) return ce_own_fail(o,t,"null record field violates the call contract");
            if (part->owning && r.family && r.via != SIZE_MAX) {
                Loan *owned = loan(o,r.via);
                if (owned && !discharge_null_fields(o,t,owned->range.root,NULL)) return false;
                if (!end(o,t,r.via)) return false;
                if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",r.via,r.family);
            }
            if (part->owning && r.owner) {
                Variable *owner = binding_id(o,r.owner);
                owner->moved = true;
                owner->reference.family = 0;
            }
            continue;
        }
        if (part->owning && ce_own_counted(o,part->field->type)) {
            Variable *owner = binding_id(o,r.owner);
            if (!ce_own_take_share(o,t,&r,"handoff",-1)) return false;
            field_refs[i] = r;
            if (owner) { owner->moved = true; owner->reference = (Reference){.null=true,.via=SIZE_MAX}; }
        } else if (part->owning) {
            Loan *l = loan(o,r.via);
            if (r.family != part->field->family || !l || l->family != r.family)
                return ce_own_fail(o,t,"record call requires matching release authority for field: %.*s",
                    (int)part->field->name.len,part->field->name.data);
            for (size_t j = 0; j < o->state.nloans; ++j)
                if (o->state.loans[j].live && ancestor(o,l->id,&o->state.loans[j]))
                    return ce_own_fail(o,t,"cannot transfer a record field while borrowed");
            handoff(o,l,&transfers);
            if (o->plan) fprintf(o->plan," (handoff %zu %u)\n",r.via,r.family);
            Variable *owner = binding_id(o,r.owner);
            if (owner) { owner->moved = true; owner->reference.family = 0; }
        } else if (!part->field->is_static &&
            (!checked_reference(o,t,r,!part->field->nullable) || !borrow(o,t,r,part->writing,&field_loans[i]))) return false;
    }
    for (size_t i = 0; f->global_effects && i < o->sema->nentities; ++i) {
        if (f->global_effects[i]) {
            Loan *l = loan(o,o->function->global_roots[i]);
            if (!l || !l->live) return ce_own_fail(o,t,"call lacks the global permission required by its transitive effects");
            Reference r = {l->range,l->id,true,false,false,0,0,0,NULL,NULL};
            if (!borrow(o,t,r,true,&global_loans[nglobals++])) return false;
        }
    }
    if (f->region == REGION_REWIND && !region_rewind(o,t,f,refs)) return false;
    if (o->plan) {
        fprintf(o->plan," (invoke %.*s (arguments",(int)f->name.len,f->name.data);
        for (size_t i = 0; i < ft->nparameters; ++i)
            if (part_loans[i]) for (size_t k = 0; k < f->footprints[i].nparts; ++k) fprintf(o->plan," (loan %zu)",part_loans[i][k]);
            else call_argument_plan(o,f,list->children[i],refs[i],loans[i],i);
        for (size_t i = 0; i < f->nfields; ++i) {
            FieldPart *part = &f->fields[i]; Reference r = field_refs[i];
            if (initializes_record(f,part->parameter)) fputs(" (output)",o->plan);
            else if (r.null) fputs(" (null)",o->plan);
            else if (part->owning) fprintf(o->plan," (owned %zu)",r.via);
            else fprintf(o->plan," (%s %zu)",r.nullable ? "maybe" : "loan",part->field->is_static ? 0 : field_loans[i]);
        }
        for (size_t i = 0; i < nglobals; ++i) fprintf(o->plan," (loan %zu)",global_loans[i]);
        for (size_t i = ft->nparameters; i < count; ++i)
            call_argument_plan(o,f,list->children[i],refs[i],loans[i],i);
        fputs("))\n",o->plan);
    }
    for (size_t i = nglobals; i > 0; --i) if (!end(o,t,global_loans[i-1])) return false;
    for (size_t i = f->nfields; i > 0; --i) if (field_loans[i-1] != SIZE_MAX && !end(o,t,field_loans[i-1])) return false;
    for (size_t i = count; i > 0; --i) {
        if (part_loans[i-1]) for (size_t k = f->footprints[i-1].nparts; k > 0; --k)
            if (!end(o,t,part_loans[i-1][k-1])) return false;
        if (loans[i-1] != SIZE_MAX && !end(o,t,loans[i-1])) return false;
    }
    for (size_t i = 0; i < f->nfields; ++i) if (!(o->surveying && f->kept && !f->kept[i]) && !f->fields[i].owning && f->fields[i].field->is_static &&
        pointer(ft->parameters[f->fields[i].parameter]) && !read_only(ft->parameters[f->fields[i].parameter])) {
        FieldPart *part = &f->fields[i];
        Reference header = part->through >= 0 ? field_refs[part->through] : refs[part->parameter];
        if (!header.exact) {
            Reference updated = static_reference(part->field->nullable); updated.callback = part->field->callback;
            CeType *record = part->through >= 0 ? f->fields[part->through].field->type->base :
                (f->contexts[part->parameter] ? f->contexts[part->parameter] : ft->parameters[part->parameter]->base);
            if (!static_field_update(o,t,header,record,part->field,
                                     updated)) return false;
            continue;
        }
        Range slot = {header.range.root,header.range.first+part->offset,ce_type_size(o->sema,part->field->type)};
        StoredField *cell = call_cell(o,t,part->field,slot,f,i);
        cell->value.reference = static_reference(part->field->nullable);
        cell->value.reference.callback = part->field->callback;
    }
    for (size_t i = 0; i < f->nposts; ++i) {
        FieldPost *post = &f->posts[i]; FieldPart *part = &f->fields[post->part];
        if (post->preserve) {
            if (post->update && post->field->counted) {
                Reference header = part->through >= 0 ? field_refs[part->through] : refs[post->parameter];
                Range slot = {header.range.root,header.range.first+part->offset,
                    ce_type_size(o->sema,post->field->type)};
                StoredField *cell = call_cell(o,t,post->field,slot,f,post->part);
                if (cell->value.reference.null && cell->value.reference.family) {
                    cell->value.reference.null = false;
                    cell->value.reference.nullable = true;
                }
            }
            continue;
        }
        Reference header = part->through >= 0 ? field_refs[part->through] : refs[post->parameter];
        Range slot = {header.range.root,header.range.first+part->offset,ce_type_size(o->sema,post->field->type)};
        StoredField *cell = call_cell(o,t,post->field,slot,f,post->part);
        Reference value;
        if (post->source == -3) {
            unsigned long long extent = post->field->retained_rows ? 1 : ce_type_size(o->sema,post->field->type->base);
            if (!extent) return ce_own_fail(o,t,"owned field result needs a complete element type");
            Reference before = field_refs[post->part];
            size_t id;
            if (!before.null && before.via != SIZE_MAX && before.family == post->field->family &&
                !ce_own_counted(o,post->field->type)) {
                id = before.via;
                append_loan(o,(Loan){.id=id,.parent=SIZE_MAX,.range={id,0,extent},.write=true,.live=true,
                    .family=post->field->family,.scope=o->state.scope});
                if (o->plan) fprintf(o->plan," (root %zu %llu write heap %u)\n",
                    id,extent,post->field->family);
            } else id = owned_root(o,t,post->field->type,extent,post->field->family,false,false);
            if (!attach_retained(o,t,f,&post->retention,id,refs,field_refs,transfers)) return false;
            if (post->field->retained_rows) loan(o,id)->rows = post->field->type->base;
            value = (Reference){{id,0,extent},id,true,false,post->field->nullable,
                post->field->family,0,0,NULL,NULL};
        } else {
            value = post->source == -4 ? (Reference){.null=true,.via=SIZE_MAX} :
                post->source == -2 ? static_reference(post->field->nullable) :
                (post->source < (int)ft->nparameters ? refs[post->source] :
                 field_refs[post->source-ft->nparameters]);
            value.family = 0; value.owner = 0;
        }
        if (post->source != -3 && !ce_own_view(o,post->field->type)) value.exact = false;
        value.nullable = field_result_nullable(o,f,post);
        if (post->source == -2) value.callback = post->field->callback;
        if (!pointer_binding(o,t,&cell->entity,value)) return false;
        cell->count_separate = post->field->count_width && !paired_result(f,post);
    }
    for (size_t i = 0; i < ft->nparameters; ++i) if (f->stores && f->stores[i] >= -2 && f->stores[i] != -1) {
        const CeTree *arg = list->children[i];
        Reference r = f->stores[i] == -2 ? static_reference(true) :
            (f->stores[i] < (int)ft->nparameters ? refs[f->stores[i]] :
             field_refs[f->stores[i]-ft->nparameters]);
        if (kind(o,arg) == CE_K_AddressOf) {
            Place target;
            if (!place(o,arg->children[0],&target) || !target.variable || !pointer(target.variable->type))
                return ce_own_fail(o,arg,"output reference requires a local pointer slot");
            if (!pointer_binding_as(o,arg,target.variable,r,
                                    opaque_contract_input(f,f->stores[i]))) return false;
        } else {
            CeEntity *e = named_variable(o,arg); size_t parameter = SIZE_MAX;
            for (size_t j = 0; j < o->function->nparameters; ++j)
                if (e == o->function->parameters[j]) parameter = j;
            if (parameter == SIZE_MAX || !pointer(e->type) || !pointer(e->type->base) ||
                !store_output(o,arg,parameter,refs[i].range,e->type->base,r))
                return ce_own_fail(o,arg,"output reference requires a local pointer slot or a contracted output parameter");
        }
    }
    /* A callee that borrows an object may add a share of it and keep that. */
    for (size_t i = 0; i < ft->nparameters; ++i)
        if (ce_own_counted(o,ft->parameters[i]) && !f->unshared[i] && !f->reads[i]) ce_own_may_share(o,refs[i]);
    for (size_t i = 0; i < f->nfields; ++i)
        if (ce_own_counted(o,f->fields[i].field->type) && !(o->surveying && f->kept && !f->kept[i])) ce_own_may_share(o,field_refs[i]);
    for (size_t i = 0; i < ft->nparameters; ++i) if (f->shares[i]) {
        size_t n = 1;
        if (f->share_counts[i] >= 0) {
            const CeExpr *many = typed(o,list->children[f->share_counts[i]]);
            if (!many->constant) return ce_own_fail(o,list->children[f->share_counts[i]],"the number of shares a call adds must be a constant");
            n = (size_t)many->value;
        }
        if (!ce_own_add_shares(o,list->children[i],refs[i],n)) return false;
    }
    *out = (Reference){.null=true,.via=SIZE_MAX};
    if (result_place) {
        if (!f->nresults || !result_place->exact) return ce_own_fail(o,t,"record result requires a precise destination");
        for (size_t i = 0; i < f->nresults; ++i) {
            FieldPost *post = &f->results[i];
            Range slot = {result_place->range.root,result_place->range.first+post->offset,
                          ce_type_size(o->sema,post->field->type)};
            if (!within(result_place->range,slot)) return ce_own_fail(o,t,"record result field exceeds its destination");
            StoredField *cell = field_cell(o,t,post->field,slot);
            Reference value;
            if (post->source == -3) {
                unsigned long long extent = post->field->retained_rows ? 1 : ce_type_size(o->sema,post->field->type->base);
                if (!extent) return ce_own_fail(o,t,"owned record result needs a complete field target type");
                size_t id = owned_root(o,t,post->field->type,extent,post->field->family,false,false);
                if (!attach_retained(o,t,f,&post->retention,id,refs,field_refs,transfers)) return false;
                if (post->field->retained_rows) loan(o,id)->rows = post->field->type->base;
                value = (Reference){{id,0,extent},id,true,false,post->field->nullable,post->field->family,0,0,NULL,NULL};
            } else {
                value = post->source == -2 ? static_reference(post->field->nullable) :
                    (post->source < (int)ft->nparameters ? refs[post->source] : field_refs[post->source-ft->nparameters]);
                value.family = 0; value.owner = 0;
                if (!ce_own_view(o,post->field->type)) value.exact = false;
            }
            /* The result contract permits an empty slice independently
               of the lifetime and extent of its source. */
            value.nullable = field_result_nullable(o,f,post);
            if (post->source == -2) value.callback = post->field->callback;
            if (!pointer_binding(o,t,&cell->entity,value)) return false;
            cell->count_separate = post->field->count_width && !paired_result(f,post);
        }
    }
    if (ce_own_reference_type(o,ft->base)) {
        if (f->result_family) {
            unsigned long long count = ce_type_size(o->sema,ft->base->base);
            bool dynamic = false;
            if (f->allocation_count >= 0) {
                const CeExpr *size = typed(o,list->children[f->allocation_count]);
                if (size->constant) count = (unsigned long long)size->value; else dynamic = true;
            } else if (f->allocation_count == -2) {   /* a count of elements of a size */
                const CeExpr *n = typed(o,list->children[0]), *size = typed(o,list->children[1]);
                if (n->constant && size->constant) {
                    if (size->value && (unsigned long long)n->value > ~0ULL / (unsigned long long)size->value)
                        return ce_own_fail(o,t,"allocation extent overflows");
                    count = (unsigned long long)n->value * (unsigned long long)size->value;
                } else dynamic = true;
            }
            if (dynamic) {
                /* A dynamic extent is one logical buffer: an owned unit whose
                   elements are reached as a counted buffer's are. */
                size_t id = root(o,1,true,"heap",f->result_family);
                note_heap_buffer(o,id);
                *out = (Reference){{id,0,1},id,true,false,f->result_nullable,f->result_family,0,0,NULL,NULL};
            } else {
                if (!count) return ce_own_fail(o,t,"owned result requires a nonempty declared extent");
                /* A checked body is not held to what its typedef says of an
                   object, so nobody can rely on that. */
                bool present = f->result_is == CE_IS_OBJECT && !(f->checked && f->result_typed);
                size_t id = owned_root(o,t,ft->base,count,f->result_family,f->result_unshared,present);
                if (f->result_is == CE_IS_UNCOUNTED) loan(o,id)->vacant = true;
                *out = (Reference){{id,0,count},id,true,false,f->result_nullable,f->result_family,0,0,NULL,NULL};
            }
            /* a reallocation: the buffer it suspended moved into this storage,
               unless this is known null */
            if (f->reallocate_family && o->state.nsuspensions == suspensions_before + 1)
                o->state.suspensions[suspensions_before].link = out->via;
            if (!attach_retained(o,t,f,&f->retention,out->via,refs,field_refs,transfers)) return false;
        }
        else if (f->region == REGION_ALLOCATE || f->region == REGION_MARK) {
            if (!region_result(o,t,f,refs[f->arena_parameter],f->arena_parameter,f->region,out)) return false;
        }
        else if (f->result_static) *out = static_reference(f->result_nullable);
        else if (f->result_from >= 0 && ce_own_counted(o,ft->base))
            *out = ce_own_borrow_object(o,t,refs[f->result_from],ce_own_counted(o,ft->base),f->result_nullable);
        else if (f->result_from >= 0) {
            *out = refs[f->result_from]; out->nullable = f->result_nullable;
            out->family = 0; out->owner = 0;
            /* what the interface shows of a counted object is not the object */
            if (ce_own_counted(o,ft->parameters[f->result_from])) out->authority = 0;
            if (ce_own_view(o,ft->base) && !out->exact)
                return ce_own_fail(o,t,"returned view requires a precise input extent");
            if (!narrow_result(o,t,out,ft->parameters[f->result_from],f->result_path)) return false;
            out->family = 0; out->owner = 0; out->nullable = f->result_nullable;
            if (!ce_own_view(o,ft->base)) out->exact = false;
        } else return ce_own_fail(o,t,"pointer result needs a declared borrow, static or ownership origin");
    }
    if (f->pointer_results && !out->null) {
        if (!out->exact) return ce_own_fail(o,t,"owned record pointer result requires a precise allocation");
        for (size_t i = 0; i < f->nresults; ++i) {
            FieldPost *post = &f->results[i];
            Range slot = {out->range.root,out->range.first+post->offset,
                          ce_type_size(o->sema,post->field->type)};
            if (!within(out->range,slot)) return ce_own_fail(o,t,"owned record pointer field exceeds its allocation");
            StoredField *cell = field_cell(o,t,post->field,slot);
            Reference value;
            if (post->source == -3) {
                unsigned long long extent = post->field->retained_rows ? 1 : ce_type_size(o->sema,post->field->type->base);
                if (!extent) return ce_own_fail(o,t,"owned record pointer field needs a complete target type");
                size_t id = owned_root(o,t,post->field->type,extent,post->field->family,false,false);
                if (!attach_retained(o,t,f,&post->retention,id,refs,field_refs,transfers)) return false;
                if (post->field->retained_rows) loan(o,id)->rows = post->field->type->base;
                value = (Reference){{id,0,extent},id,true,false,post->field->nullable,
                    post->field->family,0,0,NULL,NULL};
            } else {
                value = post->source == -2 ? static_reference(post->field->nullable) :
                    (post->source < (int)ft->nparameters ? refs[post->source] :
                     field_refs[post->source-ft->nparameters]);
                value.family = 0; value.owner = 0;
                if (!ce_own_view(o,post->field->type)) value.exact = false;
            }
            value.nullable = field_result_nullable(o,f,post);
            if (post->source == -2) value.callback = post->field->callback;
            if (!pointer_binding(o,t,&cell->entity,value)) return false;
            cell->count_separate = post->field->count_width && !paired_result(f,post);
        }
    }
    for (const Handoff *h = transfers; h; h = h->next)
        if (!end_retained(o,t,h->list)) return false;
    /* A checked wrapper may initialize its output by forwarding the
       complete destination to another initializer of the same type. */
    if (f->record_posts && o->function->record_posts)
        for (size_t i = 0; i < ft->nparameters; ++i) if (initializes_record(f,i))
            for (size_t j = 0; j < o->function->nparameters; ++j)
                if (initializes_record(o->function,j) && same_range(refs[i].range,o->function->originals[j].range) &&
                    ce_type_compatible(o->sema,ft->parameters[i]->base,o->function->parameters[j]->type->base))
                    o->state.variables[o->function->parameters[j]->id-1].object_written = true;
    reference_authority(o,out,ft->base);
    return true;
}

static bool call(Ownership *o, const CeTree *t, Reference *out) {
    return call_with_record(o,t,out,NULL);
}

/* A null owner owns nothing. On the edge where an allocation is known to be
 * null, the owner keeps its authority (joins with the non-null edge stay in
 * agreement), and where it would leave scope still known null, the plan
 * discharges that authority instead of reporting a leak (scope_exit). */
static void null_owner(Ownership *o, Variable *v) {
    Loan *l = v->initialized && !v->moved && v->reference.nullable ? ce_own_object(o,v->reference) : NULL;
    if (l) l->vacant = true;   /* its other names are as empty, and stay nullable */
    if (v->initialized && !v->moved && v->reference.family && !v->reference.null &&
        v->reference.nullable && v->reference.via != SIZE_MAX) {
        v->reference.null = true;
        /* There is no dependent object on this edge. Keep the identities
           so a join with a non-null edge can restore the may-depend facts. */
        Loan *owner = loan(o,v->reference.via);
        for (const Retained *p = owner ? owner->retained : NULL; p; p = p->next) {
            Loan *kept = p->loan == SIZE_MAX ? NULL : loan(o,p->loan);
            if (kept) {
                if (!kept->dormant && o->plan)
                    fprintf(o->plan," (empty-retention %zu %zu)\n",owner->id,kept->id);
                kept->dormant = true;
            }
        }
        resume(o,SIZE_MAX,v->reference.via);   /* a failed reallocation moved nothing */
    }
}

/* The variable or record field that T names, if it holds a value. */
static Variable *held_by(Ownership *o, const CeTree *t) {
    CeEntity *e = named_variable(o,t); Variable *v = NULL; Place p;
    unsigned k = kind(o,t);
    if (e && (e->kind == CE_ENTITY_OBJECT || e->kind == CE_ENTITY_PARAMETER)) v = &o->state.variables[e->id-1];
    else if ((k == CE_K_Member || k == CE_K_PointerMember) && place(o,t,&p) && p.variable) v = binding_id(o,p.variable->id);
    return v && v->initialized && !v->moved ? v : NULL;
}
/* The call returned a value other than 0, or not: what its contract's
   (tests INDEX FACT) then states of the arguments. */
static void tested(Ownership *o, const CeTree *call, bool truth) {
    CeEntity *callee = named_variable(o,call->children[0]);
    const Function *f = callee && callee->kind == CE_ENTITY_FUNCTION ? ce_own_function_named(o,callee->name) : NULL;
    for (size_t i = 0; f && i < f->entity->type->nparameters; ++i) if (f->tests[i]) {
        Variable *v = held_by(o,call->children[1]->children[0]->children[i]);
        Loan *l = v ? ce_own_object(o,v->reference) : NULL;
        if (!l) continue;
        if (f->tests[i] == CE_TEST_UNCOUNTED) { if (truth) l->vacant = true; else l->present = !l->vacant; }
        else if (truth && l->family && !l->nshares) l->write = true;
    }
}

/* A nonzero declared count rules out the empty representation. Match
   the count in this particular record without evaluating an expression
   a second time. Separate stores and mutable aliases break the pairing. */
static void nonempty_count(Ownership *o, const CeTree *count) {
    unsigned k = kind(o,count);
    if (k != CE_K_Member && k != CE_K_PointerMember) return;
    CeEntity *base = named_variable(o,count->children[0]);
    if (!base || (base->kind != CE_ENTITY_OBJECT && base->kind != CE_ENTITY_PARAMETER)) return;
    const Variable *variable = binding_id(o,base->id);
    if (!variable || !variable->declared || !variable->initialized || variable->moved) return;
    CeType *record = base->type;
    Range storage;
    if (k == CE_K_PointerMember) {
        Reference r = variable->reference;
        if (!pointer(record) || r.null || r.nullable || !r.exact) return;
        record = record->base;
        storage = r.range;
    } else {
        const Loan *slot = loan(o,variable->slot);
        if (!slot) return;
        storage = slot->range;
    }
    CeText member = ce_sema_name(o->sema,count->children[1]);
    for (StoredField *s = o->state.fields; s; s = s->next) {
        if (!s->active || s->count_separate || !s->spec->count_width ||
            s->storage.root != storage.root || s->storage.first != storage.first+s->spec->member_offset ||
            !same(member,s->spec->count) || ce_own_field_spec(o,record,s->spec->name) != s->spec) continue;
        if (s->value.initialized && !s->value.moved && !s->value.reference.null)
            s->value.reference.nullable = false;
    }
}

/* A short-circuit test is used twice: to check its right operand, then
   at the join to enter the branch body. The second use cannot assume
   the original fields survived an intervening write or call. */
static bool preserves_guard(Ownership *o, const CeTree *t) {
    if (!t) return true;
    unsigned k = kind(o,t);
    if (k == CE_K_Call && kind(o,t->children[1]) == CE_K_Arguments) {
        const CeTree *args = t->children[1]->children[0];
        for (size_t i = 0; i < args->len; ++i) {
            const CeExpr *a = typed(o,args->children[i]);
            if (a && pointer(a->type) && !read_only(a->type) &&
                (ce_type_void(a->type->base) || ce_own_reference_record(a->type->base,0))) return false;
        }
    }
    if (k == CE_K_Assign || (k >= CE_K_MultiplyAssign && k <= CE_K_BitOrAssign) ||
        k == CE_K_PreIncrement || k == CE_K_PreDecrement || k == CE_K_PostIncrement ||
        k == CE_K_PostDecrement) return false;
    for (size_t i = 0; i < t->len; ++i) if (!preserves_guard(o,t->children[i])) return false;
    return true;
}

static void refine(Ownership *o, const CeTree *condition, bool truth) {
    const CeTree *operand = expected(o,condition);
    if (operand) { refine(o,operand,truth); return; }
    unsigned k = kind(o,condition);
    if (k == CE_K_SomeFullExpression || k == CE_K_SomeExpression) {
        refine(o,condition->children[0],truth); return;
    }
    if (k == CE_K_Not) { refine(o,condition->children[0],!truth); return; }
    if ((k == CE_K_And && truth) || (k == CE_K_Or && !truth)) {
        if (preserves_guard(o,condition->children[1])) refine(o,condition->children[0],truth);
        refine(o,condition->children[1],truth);
        return;
    }
    if (k == CE_K_Call) {
        /* refine reaches a call only on an edge where it was evaluated (a
           short-circuit operand is refined only where it ran): its outputs
           written on every return are initialized there, and the ones written
           when it returns a value other than 0 on its true edge */
        for (size_t i = 0; i < o->noutputs; ++i)
            if (o->outputs[i].call == condition && (o->outputs[i].mode == 1 || truth))
                binding_id(o,o->outputs[i].variable)->initialized = true;
        tested(o,condition,truth);
        return;
    }
    if ((truth && (k == CE_K_Less || k == CE_K_Greater)) ||
        (!truth && (k == CE_K_GreaterEqual || k == CE_K_LessEqual))) {
        unsigned smaller = k == CE_K_Less || k == CE_K_GreaterEqual ? 0 : 1;
        const CeExpr *i = typed(o,condition->children[smaller]);
        if (i && ce_type_integer(i->type) && preserves_guard(o,condition->children[smaller]) &&
            ((i->constant && i->value == 0) ||
            !ce_kind_signed(o->sema->abi,ce_type_integer_kind(i->type))))
            nonempty_count(o,condition->children[1-smaller]);
        return;
    }
    const CeTree *candidate = condition;
    if (k == CE_K_Equal || k == CE_K_NotEqual) {
        const CeExpr *r = typed(o,condition->children[1]);
        if (!r || !r->null_pointer) return;
        candidate = condition->children[0]; truth = k == CE_K_NotEqual ? truth : !truth;
    }
    while (kind(o,candidate) == CE_K_SomeExpression) candidate = candidate->children[0];
    if (truth && typed(o,candidate) && ce_type_integer(typed(o,candidate)->type))
        nonempty_count(o,candidate);
    if (kind(o,candidate) == CE_K_Assign) candidate = candidate->children[0];   /* the value it has now */
    CeEntity *e = named_variable(o,candidate);
    if (truth && e && pointer(e->type) && o->state.variables[e->id-1].declared) {
        o->state.variables[e->id-1].reference.null = false;
        o->state.variables[e->id-1].reference.nullable = false;
    } else if (truth && typed(o,candidate) && pointer(typed(o,candidate)->type) &&
        (kind(o,candidate) == CE_K_Member || kind(o,candidate) == CE_K_PointerMember)) {
        Place p;
        if (place(o,candidate,&p) && p.variable) {
            Variable *v = binding_id(o,p.variable->id);
            if (v && v->initialized && !v->moved) { v->reference.null = false; v->reference.nullable = false; }
        }
    } else if (!truth && e && pointer(e->type) && o->state.variables[e->id-1].declared) {
        null_owner(o,&o->state.variables[e->id-1]);
    } else if (!truth && typed(o,candidate) && pointer(typed(o,candidate)->type) &&
        (kind(o,candidate) == CE_K_Member || kind(o,candidate) == CE_K_PointerMember)) {
        Place p;
        if (place(o,candidate,&p) && p.variable) {
            Variable *v = binding_id(o,p.variable->id);
            if (v && v->initialized && !v->moved) null_owner(o,v);
        }
    }
}

/* A loop's exit edge has no plan text of its own, so a reallocation found null
 * there cannot record the restore of the buffer it held. */
static bool exit_refine(Ownership *o, const CeTree *site, const CeTree *condition) {
    size_t held = o->state.nsuspensions;
    refine(o,condition,false);
    return o->state.nsuspensions == held ||
        ce_own_fail(o,site,"a loop condition tests a reallocation's result; test it with if, whose null edge restores the buffer");
}

/* The guard is evaluated anew each iteration. A pointer tested by that guard
 * may enter the invariant as nullable and be refined again on the true edge. */
static void loop_guard_entry(Ownership *o, const CeTree *condition) {
    const CeTree *operand = expected(o,condition);
    if (operand) { loop_guard_entry(o,operand); return; }
    unsigned k = kind(o,condition);
    if (k == CE_K_SomeFullExpression || k == CE_K_SomeExpression || k == CE_K_Not) {
        loop_guard_entry(o,condition->children[0]); return;
    }
    if (k == CE_K_And || k == CE_K_Or) {
        loop_guard_entry(o,condition->children[0]); loop_guard_entry(o,condition->children[1]); return;
    }
    const CeTree *candidate = condition;
    if (k == CE_K_Equal || k == CE_K_NotEqual) {
        const CeExpr *right = typed(o,condition->children[1]);
        const CeExpr *left = typed(o,condition->children[0]);
        if (right && right->null_pointer) candidate = condition->children[0];
        else if (left && left->null_pointer) candidate = condition->children[1];
        else return;
    }
    CeEntity *e = named_variable(o,candidate);
    if (e && pointer(e->type)) {
        Variable *v = &o->state.variables[e->id-1];
        if (v->declared && v->initialized && !v->moved) v->reference.nullable = true;
    }
}

static bool initializer(Ownership *o, const CeTree *t) {
    unsigned k = kind(o,t);
    if (k == CE_K_InitializerExpression) { Reference ignored; return expression(o,t->children[0],&ignored); }
    if (k == CE_K_DesignatedInitializerElement) return initializer(o,t->children[1]);
    if (k == CE_K_InitializerElement) return initializer(o,t->children[0]);
    if (k == CE_K_InitializerList || k == CE_K_InitializerListComma ||
        k == CE_K_CompoundLiteral || k == CE_K_CompoundLiteralComma) {
        const CeTree *list = t->children[k == CE_K_CompoundLiteral || k == CE_K_CompoundLiteralComma ? 1 : 0];
        for (size_t i = 0; i < list->len; ++i) if (!initializer(o,list->children[i])) return false;
    } else if (k != CE_K_GNUEmptyInitializer && k != CE_K_GNUEmptyCompoundLiteral)
        return ce_own_fail(o,t,"unsupported initializer in checked ownership body");
    return true;
}

/* A reference in an unknown element of a retained array can always be
   borrowed under the lifetime of the array itself. Keep that whole range
   even when the element is selected by a constant or copied into a local. */
static bool retained_storage(Ownership *o, Place p) {
    if (p.exact || !o->related) return false;
    Loan *origin = origin_loan(o,p.via);
    return origin && origin->rows;
}

static bool row_reference(Ownership *o, const CeTree *site, Place storage,
                          const FieldSpec *spec, Reference *out) {
    if (!spec || spec->write || spec->family || spec->is_static || spec->opaque || spec->callback)
        return ce_own_fail(o,site,"an indexed retained field needs a shared borrow contract");
    *out = (Reference){.range=storage.range,.via=storage.via,.nullable=spec->nullable};
    return true;
}

static bool record_copy(Ownership *o, const CeTree *site, CeType *type, Place destination, Place source) {
    bool retained = retained_storage(o,source);
    if ((!destination.exact || (!source.exact && !retained)) && !flat_static_record(o,type))
        return ce_own_fail(o,site,"unknown record copy requires a flat static-reference row; owning/shared origins need a precise element");
    if (!access(o,site,source.via,source.range,false)) return false;
    if (!access(o,site,destination.via,destination.range,true)) return false;
    if (type->kind == CE_T_ARRAY) {
        unsigned long long stride = ce_type_size(o->sema,type->base);
        if (type->length < 0 || !stride) return ce_own_fail(o,site,"reference array needs a complete constant extent");
        for (unsigned long long i = 0; i < (unsigned long long)type->length; ++i) {
            Place to = destination, from = source;
            to.range.first += i*stride; to.range.count = stride;
            from.range.first += i*stride; from.range.count = stride;
            to.variable = from.variable = NULL;
            if (!record_copy(o,site,type->base,to,from)) return false;
        }
        return true;
    }
    CeRecord *record = type->tag->record;
    for (size_t i = 0; i < record->nmembers; ++i) {
        CeMember *m = &record->members[i]; Place to, from;
        if (!field(o,site,destination,type,m->name,&to) || !field(o,site,source,type,m->name,&from)) return false;
        if (ce_own_reference_type(o,m->type)) {
            FieldSpec *spec = ce_own_field_spec(o,type,m->name);
            Reference saved;
            bool separate = false;
            if (retained) {
                if (!row_reference(o,site,source,spec,&saved)) return false;
            } else if (!source.exact) {
                Reference header = {source.range,source.via,false,false,false,0,0,0,NULL,NULL};
                if (!static_field_summary(o,site,header,type,spec,&saved)) return false;
            } else {
                Variable *value = from.variable ? binding_id(o,from.variable->id) : NULL;
                if (!value || !value->initialized || value->moved)
                    return ce_own_fail(o,site,"record copy reads an uninitialized or moved reference field");
                saved = value->reference;
                StoredField *cell = stored_id(o,from.variable->id);
                separate = cell && cell->count_separate;
            }
            if (!destination.exact) {
                Reference header = {destination.range,destination.via,false,false,false,0,0,0,NULL,NULL};
                if (!static_field_update(o,site,header,type,spec,saved)) return false;
            } else {
                if (!pointer_binding(o,site,to.variable,saved)) return false;
                StoredField *cell = stored_id(o,to.variable->id);
                if (cell) cell->count_separate = separate;
            }
        } else if (ce_type_record(m->type) && ce_own_reference_record(m->type,0)) {
            if (!ce_own_record_spec(o,m->type) || !record_copy(o,site,m->type,to,from)) return false;
        } else if (m->type->kind == CE_T_ARRAY && ce_own_reference_record(m->type,0)) {
            if (!reference_contracts(o,m->type,0) || !record_copy(o,site,m->type,to,from)) return false;
        }
    }
    return true;
}

static bool record_initializer(Ownership *o, const CeTree *t, CeType *type, Place destination) {
    if (!destination.exact) return ce_own_fail(o,t,"record initialization requires a precise storage location");
    unsigned k = kind(o,t);
    if (k == CE_K_Call) {
        Reference ignored;
        return call_with_record(o,t,&ignored,&destination);
    }
    if (type->kind == CE_T_ARRAY) {
        if (type->length < 0 || !ce_type_size(o->sema,type->base))
            return ce_own_fail(o,t,"reference array needs a complete constant extent");
        if (t && k != CE_K_GNUEmptyInitializer && k != CE_K_InitializerList && k != CE_K_InitializerListComma)
            return ce_own_fail(o,t,"reference array initialization needs element initializers");
        const CeTree *elements = t && k != CE_K_GNUEmptyInitializer ? t->children[0] : NULL;
        bool zero = false;
        if (elements && elements->len == 1 && kind(o,elements->children[0]) == CE_K_InitializerElement) {
            const CeTree *value = elements->children[0]->children[0];
            const CeExpr *literal = kind(o,value) == CE_K_InitializerExpression ? typed(o,value->children[0]) : NULL;
            zero = literal && kind(o,value->children[0]) == CE_K_IntConst && literal->constant && literal->value == 0;
        }
        if (elements && elements->len > (size_t)type->length) return ce_own_fail(o,t,"too many reference-array initializers");
        for (size_t i = 0; i < (size_t)type->length; ++i) {
            const CeTree *value = NULL;
            if (!zero && elements && i < elements->len) {
                if (kind(o,elements->children[i]) != CE_K_InitializerElement)
                    return ce_own_fail(o,t,"reference arrays require positional element initializers");
                value = elements->children[i]->children[0];
            }
            Place target = destination;
            target.range.first += i*ce_type_size(o->sema,type->base);
            target.range.count = ce_type_size(o->sema,type->base); target.variable = NULL;
            if (!record_initializer(o,value,type->base,target)) return false;
        }
        return true;
    }
    if (k == CE_K_InitializerExpression) {
        const CeTree *expression_tree = t->children[0];
        unsigned ek = kind(o,expression_tree);
        if (ek == CE_K_Call || ek == CE_K_CompoundLiteral || ek == CE_K_CompoundLiteralComma || ek == CE_K_GNUEmptyCompoundLiteral)
            return record_initializer(o,expression_tree,type,destination);
        Place source;
        if (!place(o,expression_tree,&source)) return false;
        return record_copy(o,expression_tree,type,destination,source);
    }
    bool zero = !t || k == CE_K_GNUEmptyInitializer || k == CE_K_GNUEmptyCompoundLiteral;
    const CeTree *elements = zero ? NULL :
        t->children[k == CE_K_CompoundLiteral || k == CE_K_CompoundLiteralComma ? 1 : 0];
    if (!zero && k != CE_K_CompoundLiteral && k != CE_K_CompoundLiteralComma &&
        k != CE_K_InitializerList && k != CE_K_InitializerListComma)
        return ce_own_fail(o,t,"unsupported reference-record initializer");
    if (elements && elements->len == 1 && kind(o,elements->children[0]) == CE_K_InitializerElement) {
        const CeTree *value = elements->children[0]->children[0];
        const CeExpr *literal = kind(o,value) == CE_K_InitializerExpression ? typed(o,value->children[0]) : NULL;
        if (literal && kind(o,value->children[0]) == CE_K_IntConst && literal->constant && literal->value == 0)
            elements = NULL;
    }
    CeRecord *record = type->tag->record;
    const CeTree **values = ce_alloc(o->arena,record->nmembers*sizeof(*values));
    memset(values,0,record->nmembers*sizeof(*values));
    size_t position = 0;
    if (elements) for (size_t i = 0; i < elements->len; ++i) {
        const CeTree *item = elements->children[i], *value;
        if (kind(o,item) == CE_K_DesignatedInitializerElement) {
            const CeTree *designators = item->children[0];
            if (designators->len != 1 || kind(o,designators->children[0]) != CE_K_MemberDesignator)
                return ce_own_fail(o,item,"reference-record initialization needs direct member designators");
            CeText name = ce_sema_name(o->sema,designators->children[0]->children[0]);
            position = record->nmembers;
            for (size_t j = 0; j < record->nmembers; ++j) if (same(record->members[j].name,name)) position = j;
            value = item->children[1];
        } else if (kind(o,item) == CE_K_InitializerElement) value = item->children[0];
        else return ce_own_fail(o,item,"unsupported reference-record initializer element");
        if (position >= record->nmembers || values[position]) return ce_own_fail(o,item,"duplicate or unknown record initializer");
        values[position++] = value;
    }
    for (size_t i = 0; i < record->nmembers; ++i) {
        CeMember *m = &record->members[i]; Place target;
        if (!field(o,t,destination,type,m->name,&target)) return false;
        if (ce_own_reference_type(o,m->type)) {
            if (!target.variable) return ce_own_fail(o,t,"pointer field has no lifetime declaration");
            Reference source = {.null=true,.via=SIZE_MAX};
            if (ce_own_view(o,m->type)) {
                if (!values[i] || !view_initializer(o,values[i],ce_own_view(o,m->type),&source))
                    return ce_own_fail(o,t,"view field requires an explicit whole pointer/length initializer");
            } else if (values[i]) {
                if (kind(o,values[i]) != CE_K_InitializerExpression ||
                    !expression(o,values[i]->children[0],&source)) return false;
            }
            if (!pointer_binding(o,t,target.variable,source)) return false;
            StoredField *cell = stored_id(o,target.variable->id);
            if (cell && cell->spec->count_width) {
                /* An omitted member is zero-initialized. An arbitrary
                   length beside a nullable pointer proves no relation. */
                cell->count_separate = false;
                for (size_t j = 0; j < record->nmembers; ++j) {
                    if (!values[j] || !same(record->members[j].name,cell->spec->count)) continue;
                    const CeExpr *n = kind(o,values[j]) == CE_K_InitializerExpression ?
                        typed(o,values[j]->children[0]) : NULL;
                    cell->count_separate = !n || !n->constant || n->value != 0;
                }
            }
        } else if (ce_type_record(m->type) && ce_own_reference_record(m->type,0)) {
            if (!ce_own_record_spec(o,m->type)) return ce_own_fail(o,t,"nested record requires a reference-field declaration");
            if (!record_initializer(o,values[i],m->type,target)) return false;
        } else if (m->type->kind == CE_T_ARRAY && ce_own_reference_record(m->type,0)) {
            if (!reference_contracts(o,m->type,0) || !record_initializer(o,values[i],m->type,target)) return false;
        }
        else if (values[i] && !initializer(o,values[i])) return false;
    }
    return true;
}

static bool view_initializer(Ownership *o, const CeTree *t, View *spec, Reference *out) {
    unsigned k = kind(o,t);
    if (k == CE_K_InitializerExpression) return expression(o,t->children[0],out);
    if (k != CE_K_InitializerList && k != CE_K_InitializerListComma &&
        k != CE_K_CompoundLiteral && k != CE_K_CompoundLiteralComma)
        return ce_own_fail(o,t,"bounded view requires both pointer and length initializers");
    const CeTree *items = t->children[k == CE_K_CompoundLiteral || k == CE_K_CompoundLiteralComma ? 1 : 0];
    const CeTree *data = NULL, *length = NULL;
    size_t position = 0; CeRecord *record = spec->type->tag->record;
    for (size_t i = 0; i < items->len; ++i) {
        const CeTree *item = items->children[i], *value = NULL;
        if (kind(o,item) == CE_K_DesignatedInitializerElement) {
            const CeTree *designators = item->children[0];
            if (designators->len != 1 || kind(o,designators->children[0]) != CE_K_MemberDesignator)
                return ce_own_fail(o,item,"bounded view initializer needs direct member designators");
            CeText name = ce_sema_name(o->sema,designators->children[0]->children[0]);
            position = 2;
            for (size_t m = 0; m < 2; ++m) if (same(record->members[m].name,name)) position = m;
            value = item->children[1];
        } else if (kind(o,item) == CE_K_InitializerElement) value = item->children[0];
        else return ce_own_fail(o,item,"unsupported bounded view initializer element");
        if (position >= 2 || kind(o,value) != CE_K_InitializerExpression)
            return ce_own_fail(o,item,"bounded view initializer must initialize its two scalar fields once");
        const CeTree **target = &record->members[position] == spec->data ? &data : &length;
        if (*target) return ce_own_fail(o,item,"duplicate bounded view field initializer");
        *target = value->children[0]; ++position;
    }
    if (!data || !length) return ce_own_fail(o,t,"bounded view requires explicit pointer and length");
    const CeExpr *extent = typed(o,length);
    unsigned long long count = extent && extent->constant ? extent->value : 0;
    bool known = extent && extent->constant, whole = false, length_checked = false;
    Reference length_source = {.null=true,.via=SIZE_MAX};
    if (!known && kind(o,length) == CE_K_Member) {
        const CeExpr *base = typed(o,length->children[0]);
        View *parent = base ? ce_own_view(o,base->type) : NULL;
        if (parent && same(parent->length->name,ce_sema_name(o->sema,length->children[1]))) {
            if (!expression(o,length->children[0],&length_source) ||
                !checked_reference(o,length,length_source,false)) return false;
            length_checked = true; known = true;
            whole = whole_range(o,length_source.range);
            if (whole && parent->stride != spec->stride)
                return ce_own_fail(o,length,"whole-view reconstruction must preserve element width");
            count = whole ? 1 : length_source.range.count / parent->stride;
        }
    }
    if (!known) return ce_own_fail(o,length,"dynamic view length needs a checked span constructor");
    if (count > ULLONG_MAX / spec->stride) return ce_own_fail(o,length,"view element count overflows its byte extent");
    if (!whole) count *= spec->stride;
    Reference ignored;
    if (!length_checked && !expression(o,length,&ignored)) return false;
    Reference source;
    if (!expression(o,data,&source)) return false;
    if (whole) {
        if (!whole_range(o,source.range) || !source.exact ||
            source.range.root != length_source.range.root || source.range.first != length_source.range.first ||
            source.range.count != length_source.range.count)
            return ce_own_fail(o,t,"whole-view pointer and length must have the same origin");
    } else if (whole_range(o,source.range))
        return ce_own_fail(o,t,"a numeric length cannot establish a subextent of a dynamic span");
    if (source.authority) return ce_own_fail(o,data,"opaque capabilities cannot be exposed as byte views");
    if (spec->family) {
        if (source.family != spec->family || count != source.range.count)
            return ce_own_fail(o,data,"owning view requires the whole allocation from its declared family");
    } else if (source.family && !source.owner) return ce_own_fail(o,data,"view cannot discard a temporary allocation owner");
    if (source.null && count == 0 && !spec->write) source = (Reference){{0,0,0},0,true,false,false,0,0,0,NULL,NULL};
    if (!source.exact || !checked_reference(o,data,source,true))
        return ce_own_fail(o,data,"bounded view requires a precise, non-null source extent");
    if (count > source.range.count) return ce_own_fail(o,length,"view length exceeds the source allocation range");
    source.range.count = count;
    if (!spec->family) { source.family = 0; source.owner = 0; }
    if (!access(o,t,source.via,source.range,spec->write)) return false;
    if (o->plan) {
        if (whole) fprintf(o->plan," (whole-view %zu %zu %s)\n",source.via,source.range.root,spec->write ? "write" : "read");
        else {
            size_t via = source.via; Range shown = source.range;
            if (!plan_range(o,t,&via,&shown)) return false;
            fprintf(o->plan," (view %zu ",via); range_plan(o->plan,shown);
            fprintf(o->plan," %llu %s)\n",count,spec->write ? "write" : "read");
        }
    }
    *out = source;
    return true;
}

/* Unknown element reads need a common referent, not an invented element
 * address. Recheck every pointwise field; do not cache an index-dependent
 * non-null fact or infer that distinct index variables denote distinct rows. */
static bool uniform_array_reference(Ownership *o, const CeTree *site, Place storage, Reference *out) {
    if (kind(o,site) != CE_K_Member || kind(o,site->children[0]) != CE_K_Subscript)
        return ce_own_fail(o,site,"unknown reference field requires a precise index or uniform array origin");
    const CeTree *element = site->children[0];
    const CeExpr *array = typed(o,element->children[0]);
    CeType *type = array ? array->type : NULL;
    if (!type || type->kind != CE_T_ARRAY || type->length <= 0 || !ce_type_record(type->base) ||
        storage.range.count != ce_type_size(o->sema,type))
        return ce_own_fail(o,site,"uniform reference read requires the complete typed array footprint");
    CeText name = ce_sema_name(o->sema,site->children[1]);
    FieldSpec *spec = ce_own_field_spec(o,type->base,name);
    if (!spec || spec->write || spec->family)
        return ce_own_fail(o,site,"unknown element cannot copy an owning or exclusive reference field");
    CeMember *member = NULL;
    for (size_t i = 0; i < type->base->tag->record->nmembers; ++i)
        if (same(type->base->tag->record->members[i].name,name)) member = &type->base->tag->record->members[i];
    if (!member) return ce_own_fail(o,site,"uniform field has no C member layout");
    unsigned long long stride = ce_type_size(o->sema,type->base);
    if (!stride) return ce_own_fail(o,site,"uniform reference array has no complete element extent");
    Reference common = {.null=true,.via=SIZE_MAX}; bool found = false, nullable = false;
    for (unsigned long long i = 0; i < (unsigned long long)type->length; ++i) {
        Range range = {storage.range.root,storage.range.first+i*stride+member->offset,
                       ce_type_size(o->sema,member->type)};
        if (!within(storage.range,range)) return ce_own_fail(o,site,"array field exceeds its container footprint");
        StoredField *field = field_cell(o,site,spec,range);
        Variable *value = &field->value;
        if (!value->initialized || value->moved)
            return ce_own_fail(o,site,"uniform array read sees an uninitialized or moved field");
        Reference r = value->reference;
        reference_authority(o,&r,member->type);
        if (r.null) { nullable = true; continue; }
        if (r.family || r.authority || (spec->is_static && r.range.root != 0))
            return ce_own_fail(o,site,"uniform shared origin cannot carry release or capability authority");
        if (!checked_reference(o,site,r,false)) return false;
        nullable |= r.nullable;
        if (!found) { common = r; found = true; }
        else {
            if (common.range.root != r.range.root || common.range.first != r.range.first ||
                common.range.count != r.range.count)
                return ce_own_fail(o,site,"unknown array element has different reference origins");
            common.exact &= r.exact;
        }
    }
    common.nullable |= nullable; *out = common; return true;
}

/* The plans of a branch's two arms are kept apart until the arms meet, which
   may add to the end of either. */
typedef struct { FILE *outer, *arm[2]; char *text[2]; size_t length[2]; } Branch;
static bool open_branch(Ownership *o, const CeTree *site, Branch *b) {
    *b = (Branch){.outer=o->plan};
    for (int a = 0; b->outer && a < 2; ++a) if (!(b->arm[a] = open_memstream(&b->text[a],&b->length[a]))) {
        if (a) { fclose(b->arm[0]); free(b->text[0]); }
        return ce_own_fail(o,site,"cannot allocate ownership plan");
    }
    return true;
}
static void close_branch(Ownership *o, Branch *b, bool ok) {
    o->plan = b->outer;
    for (int a = 0; b->outer && a < 2; ++a) fclose(b->arm[a]);
    if (b->outer && ok) {
        fputs(" (branch (then\n",b->outer); if (b->length[0]) fwrite(b->text[0],1,b->length[0],b->outer);
        fputs(" ) (else\n",b->outer); if (b->length[1]) fwrite(b->text[1],1,b->length[1],b->outer);
        fputs(" ))\n",b->outer);
    }
    free(b->text[0]); free(b->text[1]);
}

/* The value of T is used no further. Only one that owes nothing can be dropped. */
static bool dropped(Ownership *o, const CeTree *t, Reference value) {
    const Loan *object = ce_own_object(o,value);
    return !value.family || value.owner || (object && object->vacant) ||
        ce_own_fail(o,t,"discarded owned result loses its release authority");
}

static bool expression(Ownership *o, const CeTree *t, Reference *out) {
    *out = (Reference){.null=true,.via=SIZE_MAX};
    unsigned k = kind(o,t); const CeExpr *type = typed(o,t);
    if (k == CE_K_NoFullExpression || k == CE_K_NoExpression) return true;
    if (k == CE_K_SomeFullExpression || k == CE_K_SomeExpression) return expression(o,t->children[0],out);
    if (k == CE_K_SizeofType || k == CE_K_SizeofExpression || k == CE_K_Alignof || k == CE_K_GNUOffsetof)
        return (type && type->constant) || ce_own_fail(o,t,"runtime type-layout expression requires an explicit checked operation");
    if (k == CE_K_IntConst || k == CE_K_FloatConst || k == CE_K_CharConst) return true;
    if (k == CE_K_StringLiterals) { *out = static_reference(false); return true; }
    if (k == CE_K_Var) {
        CeEntity *e = entity(o,t->children[0]);
        if (e && e->kind == CE_ENTITY_ENUMERATOR) return true;
        if (e && e->kind == CE_ENTITY_FUNCTION) {
            *out = static_reference(false); out->target = ce_own_function_named(o,e->name);
            if (out->target && !out->target->use) out->target->use = t;
            return true;
        }
        if (type->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
            return ce_own_fail(o,t,"volatile and atomic accesses require a native resource contract");
        Place p;
        if (!place(o,t,&p)) return false;
        Variable *v = &o->state.variables[p.variable->id-1];
        if ((!v->initialized && !ce_own_record_spec(o,type->type)) || v->moved)
            return ce_own_fail(o,t,"read of an uninitialized or moved value: %.*s",(int)e->name.len,e->name.data);
        if (type->type->kind == CE_T_ARRAY) {
            *out = (Reference){p.range,p.via,p.exact,false,false,0,0,0,NULL,NULL}; return true;
        }
        if (!access(o,t,p.via,p.range,false)) return false;
        if (ce_own_record_spec(o,type->type)) { *out = (Reference){p.range,p.via,p.exact,false,false,0,0,0,NULL,NULL}; return true; }
        if (ce_own_reference_type(o,type->type)) {
            if (!v->immortal || o->statics[e->id-1] || !constant_reference(o,t,out)) *out = v->reference;
            reference_authority(o,out,type->type); ce_own_read_object(o,out,e->id);
        }
        return true;
    }
    if (k == CE_K_AddressOf) {
        CeEntity *function = named_variable(o,t->children[0]);
        if (function && function->kind == CE_ENTITY_FUNCTION) return expression(o,t->children[0],out);
        if (view_component(o,t->children[0])) return ce_own_fail(o,t,"view fields cannot escape their pointer/length contract");
        Place p; if (!place(o,t->children[0],&p)) return false;
        if (p.variable && !binding_id(o,p.variable->id)->initialized) {
            /* lent whole, as the argument of an output parameter: initialized
               once the call returns (or returns a value other than 0) */
            const CeTree *argument = o->output_argument;
            while (argument && (kind(o,argument) == CE_K_SomeExpression || kind(o,argument) == CE_K_SomeFullExpression))
                argument = argument->children[0];
            if (argument != t || !named_variable(o,t->children[0]) || !p.exact)
                return ce_own_fail(o,t,"borrow of uninitialized storage needs an output-initialization contract");
            if (o->noutputs == o->output_cap) {
                size_t cap = o->output_cap ? 2*o->output_cap : 8;
                struct Output *grown = ce_alloc(o->arena,cap*sizeof(*grown));
                if (o->noutputs) memcpy(grown,o->outputs,o->noutputs*sizeof(*grown));
                o->outputs = grown; o->output_cap = cap;
            }
            o->outputs[o->noutputs++] = (struct Output){o->output_call,p.variable->id,o->output_mode};
        }
        *out = (Reference){p.range,p.via,p.exact,false,false,0,0,0,NULL,NULL};
        reference_authority(o,out,type->type); return true;
    }
    if (k == CE_K_Member && view_component(o,t)) {
        if (type->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
            return ce_own_fail(o,t,"volatile and atomic view metadata require a native resource contract");
        Reference span;
        if (!expression(o,t->children[0],&span) || !checked_reference(o,t,span,false)) return false;
        if (pointer(type->type)) *out = span;
        return true;
    }
    if (k == CE_K_Member || k == CE_K_PointerMember || k == CE_K_Indirection || k == CE_K_Subscript) {
        if (type->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
            return ce_own_fail(o,t,"volatile and atomic accesses require a native resource contract");
        if (k == CE_K_Member && typed(o,t->children[0])->category == CE_RVALUE) {
            const CeType *base = typed(o,t->children[0])->type;
            if (base->kind != CE_T_STRUCT || !base->tag || !base->tag->record ||
                !base->tag->record->complete || base->tag->record->flexible ||
                (base->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC)) ||
                ce_own_reference_record(base,0) || ce_own_contains_capability(o,base,0))
                return ce_own_fail(o,t,"temporary member projection requires a plain value structure");
            if (type->type->kind == CE_T_ARRAY)
                return ce_own_fail(o,t,"temporary array projection requires a checked lifetime");
            Reference ignored;
            if (!expression(o,t->children[0],&ignored)) return false;
            return (ignored.null && !ignored.family && !ignored.owner && !ignored.authority) ||
                ce_own_fail(o,t,"temporary value projection cannot discard reference or release authority");
        }
        Place p;
        if (!place(o,t,&p) || !access(o,t,p.via,p.range,false)) return false;
        if (p.output >= 0 && o->function->initializes[p.output] &&
            !o->state.variables[o->function->parameters[p.output]->id-1].object_written)
            return ce_own_fail(o,t,"an output's object is read before it is written");
        if (type->type->kind == CE_T_ARRAY) *out = (Reference){p.range,p.via,p.exact,false,false,0,0,0,NULL,NULL};
        else if (ce_own_reference_type(o,type->type)) {
            if (k == CE_K_Subscript && constant_reference(o,t,out)) return true;
            if (retained_storage(o,p) && (k == CE_K_Member || k == CE_K_PointerMember)) {
                CeType *base = typed(o,t->children[0])->type;
                CeType *record = k == CE_K_PointerMember ? base->base : base;
                return row_reference(o,t,p,ce_own_field_spec(o,record,ce_sema_name(o->sema,t->children[1])),out);
            }
            if (!p.exact && !p.variable && k == CE_K_Member)
                return uniform_array_reference(o,t,p,out);
            if (p.variable && p.variable->id > o->sema->nentities) {
                Variable *v = binding_id(o,p.variable->id);
                if (!v || !v->initialized || v->moved) return ce_own_fail(o,t,"reference field is uninitialized or moved");
                *out = v->reference; reference_authority(o,out,type->type); ce_own_read_object(o,out,p.variable->id);
                return true;
            }
            if (p.output < 0) return ce_own_fail(o,t,"pointer-valued subobject requires a field lifetime contract");
            Variable *v = &o->state.variables[o->function->parameters[p.output]->id-1];
            if (!v->output_initialized) return ce_own_fail(o,t,"output reference read before initialization");
            *out = v->output;
        }
        reference_authority(o,out,type->type); ce_own_read_object(o,out,0);
        return true;
    }
    if (k == CE_K_Call) return call(o,t,out);
    if (k == CE_K_Cast) {
        Reference r;
        if (!expression(o,t->children[1],&r)) return false;
        if (ce_type_void(type->type) && !dropped(o,t,r)) return false;
        if (pointer(type->type)) {
            const CeExpr *from = typed(o,t->children[1]);
            if (!r.null && opaque_root(o,r.range.root) &&
                !ce_type_similar(type->type,from->type))
                return ce_own_fail(o,t,"opaque native handle cannot change its pointer type");
            Capability *target = ce_own_capability(o,type->type->base);
            Capability *origin = pointer(from->type) ? ce_own_capability(o,from->type->base) : NULL;
            if (!r.null && r.authority && (!target || target->family != r.authority))
                return ce_own_fail(o,t,"opaque capability representation cannot be exposed by a pointer cast");
            if (reference_storage(o,r.range) && !ce_type_similar(type->type,from->type))
                return ce_own_fail(o,t,"reference-bearing storage cannot be reinterpreted through a pointer cast");
            if (target && !from->null_pointer && origin != target && r.family != target->family)
                return ce_own_fail(o,t,"opaque capability cannot be forged from another allocation or representation");
            if (!pointer(from->type) && !from->null_pointer) return ce_own_fail(o,t,"integer-to-pointer cast cannot manufacture ownership");
            if (pointer(from->type) && !ce_type_similar(type->type,from->type) &&
                !(r.family && from->type->base->kind == CE_T_VOID))
                return ce_own_fail(o,t,"pointer reinterpretation needs an explicit representation obligation");
            if (r.family && ce_type_size(o->sema,type->type->base) > r.range.count)
                return ce_own_fail(o,t,"owned allocation is smaller than the requested pointee");
            *out = r;
        } else if (pointer(typed(o,t->children[1])->type) && !ce_type_void(type->type))
            return ce_own_fail(o,t,"pointer-to-integer conversion cannot escape a checked borrow");
        return true;
    }
    if (k == CE_K_CompoundLiteral || k == CE_K_CompoundLiteralComma || k == CE_K_GNUEmptyCompoundLiteral) {
        if (ce_own_contains_capability(o,type->type,0)) return ce_own_fail(o,t,"opaque capability values require their declared issuer");
        View *spec = ce_own_view(o,type->type);
        if (spec) return view_initializer(o,t,spec,out);
        if (ce_own_reference_record(type->type,0)) return ce_own_fail(o,t,"reference-bearing compound literal needs field ownership contracts");
        return initializer(o,t);
    }
    if (k == CE_K_Assign || (k >= CE_K_MultiplyAssign && k <= CE_K_BitOrAssign)) {
        if (view_component(o,t->children[0])) return ce_own_fail(o,t,"replace a view as one value; its fields cannot be updated independently");
        Place p; Reference r;
        if (ce_own_record_spec(o,typed(o,t->children[0])->type)) {
            if (k != CE_K_Assign || !place(o,t->children[0],&p) || !access(o,t,p.via,p.range,true)) return false;
            const CeTree *value = t->children[1];
            CeType *record_type = typed(o,t->children[0])->type;
            unsigned vk = kind(o,value);
            if (vk == CE_K_Call || vk == CE_K_CompoundLiteral || vk == CE_K_CompoundLiteralComma || vk == CE_K_GNUEmptyCompoundLiteral) {
                if (!record_initializer(o,value,record_type,p)) return false;
            } else {
                Place source;
                if (!place(o,value,&source) || !record_copy(o,t,record_type,p,source)) return false;
            }
            if (p.variable) binding_id(o,p.variable->id)->initialized = true;
            return true;
        }
        if (!place(o,t->children[0],&p) || !expression(o,t->children[1],&r) || !access(o,t,p.via,p.range,true)) return false;
        const CeExpr *target = typed(o,t->children[0]);
        if (target->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
            return ce_own_fail(o,t,"volatile and atomic accesses require a native resource contract");
        if (ce_own_reference_type(o,target->type)) {
            if (k != CE_K_Assign) return ce_own_fail(o,t,"pointer arithmetic assignment requires a bounded view");
            if (p.variable) { if (!pointer_binding(o,t,p.variable,r)) return false; }
            else if (!p.exact && kind(o,t->children[0]) == CE_K_Member &&
                     kind(o,t->children[0]->children[0]) == CE_K_Subscript) {
                const CeTree *member = t->children[0];
                CeType *record = typed(o,member->children[0])->type;
                FieldSpec *spec = ce_own_field_spec(o,record,ce_sema_name(o->sema,member->children[1]));
                Reference header = {p.range,p.via,false,false,false,0,0,0,NULL,NULL};
                if (!spec) return ce_own_fail(o,t,"unknown indexed pointer store requires a field contract");
                if (!static_field_update(o,t,header,record,spec,r)) return false;
            }
            else if (p.output >= 0 && o->function->stores[p.output] >= -2 && o->function->stores[p.output] != -1) {
                if (!store_output(o,t,(size_t)p.output,p.range,target->type,r)) return false;
            } else return ce_own_fail(o,t,"pointer store has no declared lifetime destination");
            *out = p.variable ? binding_id(o,p.variable->id)->reference : r;
        } else if (p.variable) binding_id(o,p.variable->id)->initialized = true;
        else if (p.output >= 0 && o->function->initializes[p.output]) {
            Variable *v = &o->state.variables[o->function->parameters[p.output]->id-1];
            if (k != CE_K_Assign && !v->object_written)
                return ce_own_fail(o,t,"an output's object is read before it is written");
            v->object_written = true;
        }
        return true;
    }
    if (k == CE_K_PreIncrement || k == CE_K_PreDecrement || k == CE_K_PostIncrement || k == CE_K_PostDecrement) {
        if (view_component(o,t->children[0])) return ce_own_fail(o,t,"view fields cannot be updated independently");
        if (typed(o,t->children[0])->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
            return ce_own_fail(o,t,"volatile and atomic accesses require a native resource contract");
        if (pointer(typed(o,t->children[0])->type)) return ce_own_fail(o,t,"pointer increment requires a bounded view");
        Place p; return place(o,t->children[0],&p) && access(o,t,p.via,p.range,true);
    }
    if (k == CE_K_And || k == CE_K_Or || k == CE_K_Conditional) {
        Reference first;
        if (!expression(o,t->children[0],&first)) return false;
        State start = clone(o); Reference yes = {.null=true,.via=SIZE_MAX}, no = yes;
        State left = {0}, right = {0}; Branch arms;
        if (!open_branch(o,t,&arms)) return false;
        o->plan = arms.arm[0];
        refine(o,t->children[0],true);
        bool ok = k == CE_K_Or || expression(o,t->children[1],&yes);
        if (ok) {
            left = clone(o); o->state = start; o->plan = arms.arm[1];
            refine(o,t->children[0],false);
            ok = k == CE_K_And || expression(o,t->children[k == CE_K_Or ? 1 : 2],&no);
            if (ok) right = clone(o);
        }
        bool counted = ok && k == CE_K_Conditional &&
            (ce_own_counted(o,type->type) || names_object(&left,yes) || names_object(&right,no));
        ok = ok && join_paths(o,t,left,(Path){.text=arms.arm[0]},right,(Path){.text=arms.arm[1]},
                              counted ? &yes : NULL,counted ? &no : NULL,NULL);
        close_branch(o,&arms,ok);
        if (!ok) return false;
        if (counted) { *out = yes; ce_own_read_object(o,out,0); return true; }
        if (k == CE_K_Conditional && ce_own_reference_type(o,type->type)) {
            /* A borrowed origin or null keeps that origin's lifetime on both
             * paths. An optional owner instead needs a branch-specific move.
             * Static storage lives as long as the program and is not written
             * through a read-only result, so a read-only conditional whose one
             * side is static keeps the other side's borrowed origin. */
            bool reading = read_only(type->type);
            if (yes.null && !no.family) { *out = no; out->nullable = true; }
            else if (no.null && !yes.family) { *out = yes; out->nullable = true; }
            else if (same_reference(yes,no)) { *out = yes; out->nullable |= no.nullable; }
            else if (reading && static_storage(yes) && !no.null && !no.family && !no.owner) { *out = no; }
            else if (reading && static_storage(no) && !yes.null && !yes.family && !yes.owner) { *out = yes; }
            else return ce_own_fail(o,t,"conditional reference needs a common lifetime origin");
        }
        return true;
    }
    if (k == CE_K_Comma) {
        Reference ignored;
        return expression(o,t->children[0],&ignored) && dropped(o,t,ignored) && expression(o,t->children[1],out);
    }
    if (k == CE_K_UnaryPlus || k == CE_K_Negate || k == CE_K_BitNot || k == CE_K_Not) {
        Reference ignored; return expression(o,t->children[0],&ignored);
    }
    if (k >= CE_K_Multiply && k <= CE_K_BitOr) {
        Reference a, b;
        if (!expression(o,t->children[0],&a) || !expression(o,t->children[1],&b)) return false;
        if (pointer(type->type)) {
            /* An offset into a counted buffer stays a reference to the whole
               buffer; its bounds are the program's explicit guards. */
            const Reference *into = pointer(typed(o,t->children[0])->type) ? &a : &b;
            if (opaque_root(o,into->range.root))
                return ce_own_fail(o,t,"opaque native handle does not admit pointer arithmetic");
            if (into->null || !buffer_root(o,into->range.root))
                return ce_own_fail(o,t,"pointer arithmetic requires a bounded view");
            if (!checked_reference(o,t,*into,false)) return false;
            *out = *into;
            return true;
        }
        return true;
    }
    return ce_own_fail(o,t,"unsupported expression in a checked ownership body (kind %u)",k);
}

static bool bind_variable(Ownership *o, CeEntity *e, const CeTree *site, bool initialized) {
    if (!e || e->kind != CE_ENTITY_OBJECT) return ce_own_fail(o,site,"local declaration has no object identity");
    if (e->scope == CE_SCOPE_FILE) return ce_own_fail(o,site,"mutable static storage requires an explicit owner");
    if (ce_own_contains_capability(o,e->type,0)) return ce_own_fail(o,site,"opaque capability values require their declared issuer");
    if (e->type->kind == CE_T_ARRAY && ce_own_reference_record(e->type,0) && !reference_contracts(o,e->type,0))
        return ce_own_fail(o,site,"reference-bearing arrays require declared element field contracts");
    if (ce_type_record(e->type) && !ce_own_view(o,e->type) && !ce_own_record_spec(o,e->type) && ce_own_reference_record(e->type,0))
        return ce_own_fail(o,site,"reference-bearing aggregate needs field ownership contracts");
    Variable *v = &o->state.variables[e->id-1];
    if (v->declared) return ce_own_fail(o,site,"object redeclared in the current ownership state");
    *v = (Variable){.declared=true,.initialized=initialized,.scope=o->state.scope};
    v->reference.null = true; v->reference.via = SIZE_MAX;
    unsigned long long size = ce_type_size(o->sema,e->type);
    if (!size) return ce_own_fail(o,site,"incomplete or variable-size local object");
    v->slot = root(o,size,!object_read_only(e->type),"local",0);
    return true;
}

static bool checked_reference(Ownership *o, const CeTree *site, Reference r, bool dereference) {
    if (r.null || (dereference && r.nullable)) return ce_own_fail(o,site,"nullable reference requires a non-null branch before access");
    return loan(o,r.via) != NULL || ce_own_fail(o,site,"use after move, release or end of borrow");
}

static bool field(Ownership *o, const CeTree *site, Place base, CeType *record, CeText name, Place *out) {
    if (ce_own_capability(o,record)) return ce_own_fail(o,site,"opaque capability representation is private");
    if (!record || !ce_type_record(record) || !record->tag || !record->tag->record)
        return ce_own_fail(o,site,"member has no complete record layout");
    if (record->kind == CE_T_UNION) return ce_own_fail(o,site,"overlapping union fields require an explicit representation obligation");
    CeRecord *layout = record->tag->record;
    for (size_t i = 0; i < layout->nmembers; ++i) if (same(layout->members[i].name,name)) {
        CeMember *m = &layout->members[i]; *out = base;
        if (m->bitfield) return ce_own_fail(o,site,"bit-field access requires a checked layout accessor");
        if (base.exact) {
            out->range.first += m->offset;
            out->range.count = ce_type_size(o->sema,m->type);
            if (!within(base.range,out->range)) return ce_own_fail(o,site,"member range exceeds the borrowed object");
        }
        out->variable = NULL;
        FieldSpec *spec = ce_own_field_spec(o,record,name);
        if (spec && base.exact) out->variable = &field_cell(o,site,spec,out->range)->entity;
        return true;
    }
    return ce_own_fail(o,site,"anonymous member projection is not an ownership place");
}

/* A file-scope constant pointer, or an array of them, holds what C lets its
   initializer name: static storage or null. */
static bool constant_pointers(const CeEntity *e) {
    const CeType *type = e->type;
    if (e->kind != CE_ENTITY_OBJECT || e->scope != CE_SCOPE_FILE || !object_read_only(type)) return false;
    while (type->kind == CE_T_ARRAY) type = type->base;
    return pointer(type);
}
static const CeTree *initializer_of(Ownership *o, const CeEntity *e) {
    const CeTree *items = o->unit->children[0];
    for (size_t i = 0; i < items->len; ++i) {
        const CeTree *d = kind(o,items->children[i]) == CE_K_ExternalDeclaration ? items->children[i]->children[0] : NULL;
        if (kind(o,d) != CE_K_Declaration || kind(o,d->children[1]) == CE_K_NoInitDeclarators) continue;
        const CeTree *list = d->children[1]->children[0];
        for (size_t j = 0; j < list->len; ++j)
            if (kind(o,list->children[j]) == CE_K_InitDeclaratorValue &&
                entity(o,ce_declarator_name(o->sema,list->children[j]->children[0])) == e) return list->children[j]->children[1];
    }
    return NULL;
}
/* Whether every pointer that initializes an object of TYPE is a string. */
static bool all_strings(Ownership *o, const CeType *type, const CeTree *t) {
    unsigned k = kind(o,t);
    if (type->kind != CE_T_ARRAY) return k == CE_K_InitializerExpression && kind(o,t->children[0]) == CE_K_StringLiterals;
    if (k != CE_K_InitializerList && k != CE_K_InitializerListComma) return false;
    const CeTree *list = t->children[0]; bool all = (long long)list->len == type->length;
    for (size_t i = 0; all && i < list->len; ++i)
        all = kind(o,list->children[i]) == CE_K_InitializerElement && all_strings(o,type->base,list->children[i]->children[0]);
    return all;
}
/* What a read of a constant pointer yields. */
static bool constant_reference(Ownership *o, const CeTree *t, Reference *out) {
    while (kind(o,t) == CE_K_Subscript) t = t->children[0];
    const CeEntity *e = named_variable(o,t);
    if (!e || !constant_pointers(e)) return false;
    const CeTree *value = initializer_of(o,e);
    *out = static_reference(!value || !all_strings(o,e->type,value));
    return true;
}

static bool place(Ownership *o, const CeTree *t, Place *out) {
    unsigned k = kind(o,t);
    if (k == CE_K_Var) {
        CeEntity *e = entity(o,t->children[0]);
        if (!e || (e->kind != CE_ENTITY_OBJECT && e->kind != CE_ENTITY_PARAMETER))
            return ce_own_fail(o,t,"place does not name an object");
        if (ce_own_contains_capability(o,e->type,0)) return ce_own_fail(o,t,"opaque capability values require their declared issuer");
        if (e->scope == CE_SCOPE_FILE && o->global_owners[e->id-1].len &&
            !same(o->global_owners[e->id-1],o->function->name) && !object_read_only(e->type))
            return ce_own_fail(o,t,"global access requires its declared owner");
        Variable *v = &o->state.variables[e->id-1];
        if (o->statics[e->id-1] && !o->statics[e->id-1]->use) o->statics[e->id-1]->use = t;
        if (!v->declared && e->scope == CE_SCOPE_FILE && object_read_only(e->type) &&
            !ce_own_reference_record(e->type,0))
            *v = (Variable){.declared=true,.initialized=true,.immortal=true,.slot=0,
                .reference={.null=true,.via=SIZE_MAX}};
        if (!v->declared) return ce_own_fail(o,t,"global or out-of-scope object has no declared owner");
        Loan *l = loan(o,v->slot);
        if (!l) return ce_own_fail(o,t,"object lifetime has ended");
        Range range = v->immortal ? (Range){0,0,ce_type_size(o->sema,e->type)} : l->range;
        *out = (Place){range,v->slot,true,e,-1}; return true;
    }
    if (k == CE_K_Indirection || k == CE_K_PointerMember) {
        Reference r;
        if (!expression(o,t->children[0],&r)) return false;
        if (opaque_root(o,r.range.root))
            return ce_own_fail(o,t,"opaque native handle representation is private");
        bool buffer = !r.null && buffer_root(o,r.range.root);
        if (!checked_reference(o,t,r,true)) return false;
        if (whole_range(o,r.range) && !buffer) return ce_own_fail(o,t,"dereferencing a dynamic span needs a checked bounded operation");
        if (buffer && heap_buffer(o,r.range.root) && !ce_own_plain_elements(o,typed(o,t->children[0])->type->base))
            return ce_own_fail(o,t,"the elements of a dynamic allocation must be plain data");
        /* An element of a counted buffer: the place is the whole buffer. */
        Place base = {r.range,r.via,r.exact && !buffer,NULL,-1};
        if (k == CE_K_Indirection) {
            *out = base;
            /* An output parameter's slot is an independently checked place;
               a grown slot is the one field of its record. */
            if (kind(o,t->children[0]) == CE_K_Var) {
                CeEntity *e = entity(o,t->children[0]->children[0]);
                for (size_t i = 0; i < o->function->nparameters; ++i)
                    if (o->function->parameters[i] == e) {
                        if (o->function->slots[i] && base.exact)
                            out->variable = &field_cell(o,t,o->function->slots[i],base.range)->entity;
                        else out->output = (int)i;
                    }
            }
            return true;
        }
        const CeExpr *p = typed(o,t->children[0]);
        return field(o,t,base,p->type->base,ce_sema_name(o->sema,t->children[1]),out);
    }
    if (k == CE_K_Member) {
        Place base;
        return place(o,t->children[0],&base) &&
            field(o,t,base,typed(o,t->children[0])->type,ce_sema_name(o->sema,t->children[1]),out);
    }
    if (k == CE_K_Subscript) {
        const CeTree *base = t->children[0], *index = t->children[1];
        const CeExpr *bt = typed(o,base), *it = typed(o,index);
        Place p;
        if (bt->type->kind == CE_T_ARRAY) {
            if (!place(o,base,&p)) return false;
        } else if (!it->constant) {
            /* Only a counted buffer is indexed by a dynamic subscript; as for
               an inline array, the subscript borrows the whole buffer. */
            Reference r;
            if (!expression(o,base,&r)) return false;
            if (opaque_root(o,r.range.root))
                return ce_own_fail(o,t,"opaque native handle representation is private");
            if (r.null || !buffer_root(o,r.range.root))
                return ce_own_fail(o,t,"dynamic pointer subscript requires a checked bounded view");
            /* Optional whole buffers use the ordinary (NULL, 0) convention.
               The explicit source guard must refine the pointer before an
               element is reached; the contract never infers that from an
               unrelated numeric count. */
            if (!checked_reference(o,t,r,true)) return false;
            if (heap_buffer(o,r.range.root) && !ce_own_plain_elements(o,typed(o,t)->type))
                return ce_own_fail(o,t,"the elements of a dynamic allocation must be plain data");
            p = (Place){r.range,r.via,false,NULL,-1};
        } else {
            Reference r;
            if (!expression(o,base,&r)) return false;
            if (opaque_root(o,r.range.root))
                return ce_own_fail(o,t,"opaque native handle representation is private");
            bool buffer = !r.null && buffer_root(o,r.range.root);
            if (!checked_reference(o,t,r,true)) return false;
            if (whole_range(o,r.range) && !buffer) return ce_own_fail(o,t,"indexing a dynamic span needs a checked bounded operation");
            p = (Place){r.range,r.via,r.exact && !buffer,NULL,-1};
            if (!p.exact && it->value != 0 && !buffer)
                return ce_own_fail(o,t,"interior reference has no precise remaining extent; use a bounded view");
        }
        Reference ignored;
        if (!expression(o,index,&ignored)) return false;
        unsigned long long size = ce_type_size(o->sema,typed(o,t)->type);
        if (p.exact && it->constant) {
            unsigned long long at = it->value;
            if (!size || at >= p.range.count/size) return ce_own_fail(o,t,"constant subscript exceeds the borrowed range");
            p.range.first += at*size; p.range.count = size;
        } else p.exact = false; /* unknown indices conservatively borrow the whole range */
        p.variable = NULL; *out = p; return true;
    }
    return ce_own_fail(o,t,"expression is not a supported ownership place");
}

static bool cleanup(Ownership *o, const CeTree *site, size_t scope) {
    /* Find the range containing this scope's live names once. Diagnose a
       forgotten dependent owner before ending any of its input loans. */
    size_t first = o->sema->nentities, past = 0;
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        const Variable *v = &o->state.variables[i];
        if (!v->declared || v->scope < scope) continue;
        if (!past) first = i;
        past = i+1;
        if (!o->related || !v->initialized || v->moved || !v->reference.family || v->reference.null) continue;
        const Loan *holder = loan(o,v->reference.via);
        if (holder && holder->retained)
            return ce_own_fail(o,site,"owned allocation leaves scope without release or transfer: %.*s retains a borrow",
                               (int)o->sema->entities[i]->name.len,o->sema->entities[i]->name.data);
    }
    for (size_t n = o->state.nloans; n > 0; --n) {
        Loan *l = &o->state.loans[n-1];
        if (!l->live || !l->id) continue;
        for (size_t i = first; i < past; ++i) {
            Variable *v = &o->state.variables[i];
            if (!v->declared || v->scope < scope) continue;
            bool output = v->output_initialized && v->output.via == l->id;
            bool binding = v->initialized && !v->moved && !v->reference.family && v->reference.via == l->id;
            if ((!output && !binding) || ce_own_counted(o,o->sema->entities[i]->type)) continue;
            if (output) {
                if (!end(o,site,l->id)) return false;
                v->output_initialized = false;
            }
            if (binding) {
                if (!end(o,site,l->id)) return false;
                v->reference.via = SIZE_MAX;
            }
        }
        if (l->counted) continue;
        for (StoredField *f = o->state.fields; f; f = f->next)
            if (f->active && f->value.initialized && !f->value.moved && !f->value.reference.family &&
                f->value.reference.via == l->id && storage_scope(o,f->storage.root) >= scope) {
                if (!end(o,site,l->id)) return false;
                f->active = false;
            }
    }
    if (!ce_own_close_objects(o,site,scope)) return false;
    for (size_t n = past; n > first; --n) {
        Variable *v = &o->state.variables[n-1];
        if (!v->declared || v->scope < scope) continue;
        if (v->immortal) { v->declared = false; continue; }
        if (v->reference.family && !v->moved) {
            if (!v->reference.null) return ce_own_fail(o,site,
                "owned allocation leaves scope without release or transfer: %.*s",
                (int)o->sema->entities[n-1]->name.len,o->sema->entities[n-1]->name.data);
            /* known null: nothing was allocated, so its authority is discharged,
               and so is that of every owning field of the record it would
               point to */
            size_t via = v->reference.via; unsigned family = v->reference.family;
            Loan *record = loan(o,via);
            if (record && !discharge_null_fields(o,site,record->range.root,NULL)) return false;
            if (!end(o,site,via)) return false;
            if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",via,family);
            v->reference = (Reference){.null=true,.via=SIZE_MAX};
        }
        if (!v->moved && v->initialized && v->reference.via != SIZE_MAX && v->reference.via != 0 &&
            !ce_own_counted(o,o->sema->entities[n-1]->type) && !end(o,site,v->reference.via)) return false;
        if (!end(o,site,v->slot)) return false;
        v->declared = false;
    }
    for (size_t i = 0; i < o->state.nloans; ++i)
        if (o->state.loans[i].live && o->state.loans[i].family && o->state.loans[i].scope >= scope) {
            bool retained = false;
            for (StoredField *f = o->state.fields; f; f = f->next)
                if (f->active && f->value.initialized && !f->value.moved && f->value.reference.family &&
                    f->value.reference.via == o->state.loans[i].id && storage_scope(o,f->storage.root) < scope) retained = true;
            if (!retained) return ce_own_fail(o,site,
                "owned allocation leaves scope without release or transfer (holder %zu, root %zu, family %u)",
                o->state.loans[i].id,o->state.loans[i].range.root,o->state.loans[i].family);
        }
    return true;
}

static void decl_storage_flags(Ownership *o, const CeTree *t, bool *is_static, bool *is_tls) {
    if (!t) return;
    if (t->production == -2) {
        for (size_t i = 0; i < t->len; ++i) decl_storage_flags(o,t->children[i],is_static,is_tls);
        return;
    }
    switch (kind(o,t)) {
    case CE_K_UniqueDeclarationSpecifiers:
    case CE_K_PrimitiveDeclarationSpecifiers:
    case CE_K_GNUAttributeSpecifiers:
        decl_storage_flags(o,t->children[1],is_static,is_tls);
        break;
    case CE_K_PrefixedDeclarationSpecifiers:
        decl_storage_flags(o,t->children[0],is_static,is_tls);
        decl_storage_flags(o,t->children[1],is_static,is_tls);
        break;
    case CE_K_PrimitiveSpecifierTail:
    case CE_K_NonTypeSpecifierTail:
    case CE_K_StorageSpecifier:
        for (size_t i = 0; i < t->len; ++i) decl_storage_flags(o,t->children[i],is_static,is_tls);
        break;
    case CE_K_Static: *is_static = true; break;
    case CE_K_ThreadLocal: case CE_K_GNUThread: *is_tls = true; break;
    default: break;
    }
}

static bool declaration(Ownership *o, const CeTree *t) {
    unsigned k = kind(o,t);
    if (k == CE_K_StaticAssertionDeclaration) return true;
    if (k != CE_K_Declaration) return ce_own_fail(o,t,"unsupported declaration in checked ownership body");
    bool is_static = false, is_tls = false;
    decl_storage_flags(o,t->children[0],&is_static,&is_tls);
    const CeTree *items = t->children[1];
    if (kind(o,items) == CE_K_NoInitDeclarators) return true;
    const CeTree *list = items->children[0];
    for (size_t i = 0; i < list->len; ++i) {
        const CeTree *item = list->children[i], *decl = item->children[0];
        CeEntity *e = entity(o,ce_declarator_name(o->sema,decl));
        if (e && (e->kind == CE_ENTITY_TYPEDEF || e->kind == CE_ENTITY_FUNCTION)) continue;
        if (is_tls) return ce_own_fail(o,item,"thread-local storage is not permitted in checked ownership bodies");
        if (is_static && e && e->kind == CE_ENTITY_OBJECT &&
            (!object_read_only(e->type) || ce_own_reference_type(o,e->type) || ce_own_reference_record(e->type,0)))
            return ce_own_fail(o,item,"mutable static storage requires an explicit owner");
        bool initialized = kind(o,item) == CE_K_InitDeclaratorValue;
        if (!bind_variable(o,e,item,false)) return false;
        if (initialized) {
            const CeTree *init = item->children[1];
            if (ce_own_record_spec(o,e->type) || (e->type->kind == CE_T_ARRAY && ce_own_reference_record(e->type,0))) {
                Loan *storage = loan(o,o->state.variables[e->id-1].slot);
                Place destination = {storage->range,storage->id,true,e,-1};
                if (!record_initializer(o,init,e->type,destination)) return false;
                o->state.variables[e->id-1].initialized = true;
            } else if (ce_own_reference_type(o,e->type)) {
                Reference r;
                View *spec = ce_own_view(o,e->type);
                if (spec) {
                    if (!view_initializer(o,init,spec,&r)) return false;
                } else if (kind(o,init) != CE_K_InitializerExpression || !expression(o,init->children[0],&r)) return false;
                if (!pointer_binding(o,item,e,r)) return false;
            } else {
                if (!initializer(o,init)) return false;
                o->state.variables[e->id-1].initialized = true;
            }
        }
    }
    return true;
}

/* The share of a counted object that a record field hands to the caller as the
   plan's record result KEY. */
static bool give_field_share(Ownership *o, const CeTree *site, Variable *field, size_t key) {
    Reference given = field->reference;
    if (!ce_own_take_share(o,site,&given,"record-give",(long long)key)) return false;
    if (given.null && o->plan) fprintf(o->plan," (null-record-result %zu)\n",key);
    field->moved = true; field->reference = (Reference){.null=true,.via=SIZE_MAX};
    return true;
}

static bool field_postconditions(Ownership *o, const CeTree *site) {
    Function *f = o->function;
    for (size_t i = 0; i < f->nparameters; ++i) if (f->shares[i] || f->unshared[i]) {
        Loan *l = loan(o,f->input_roots[i]); CeText name = f->parameters[i]->name;
        if (f->unshared[i] && !l->write)
            return ce_own_fail(o,site,"%.*s is lent as the object's one share, and may be shared here",(int)name.len,name.data);
        if (!f->shares[i]) continue;
        if (!l->nshares && !l->vacant)
            return ce_own_fail(o,site,"the contract adds an owned share of %.*s for the caller, and none is left here",(int)name.len,name.data);
        Reference given = {.range=l->range,.via=l->id};
        size_t key = ce_own_plan_index(f,i);
        if (!ce_own_take_share(o,site,&given,"record-give",(long long)key)) return false;
        if (given.null && o->plan) fprintf(o->plan," (null-record-result %zu)\n",key);
    }
    for (size_t i = 0; i < f->nposts; ++i) {
        FieldPost *post = &f->posts[i];
        StoredField *cell = interface_part_cell(o,f,post->part,site);
        if (!cell) return false;
        if (!cell->value.initialized || cell->value.moved)
            return ce_own_fail(o,site,"field postcondition is not established on every return path: %.*s",
                (int)post->field->name.len,post->field->name.data);
        Reference value = cell->value.reference;
        if (!post->preserve && !check_field_result(o,site,post,cell)) return false;
        if (post->source == -3) {
            size_t key = ce_own_plan_index(f,f->nparameters+post->part);
            if (ce_own_counted(o,post->field->type)) {
                if ((value.null || value.nullable) && !post->field->nullable)
                    return ce_own_fail(o,site,"owned field postcondition is null but not nullable");
                if (!give_field_share(o,site,&cell->value,key)) return false;
                continue;
            }
            if (value.null) {
                if (!post->field->nullable)
                    return ce_own_fail(o,site,"owned field postcondition is null but not nullable");
                if (value.family && value.via != SIZE_MAX) {
                    if (!end(o,site,value.via)) return false;
                    if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",value.via,value.family);
                }
                if (o->plan) fprintf(o->plan," (null-record-result %zu)\n",key);
            } else {
                Loan *l = loan(o,value.via);
                if (!value.family || value.family != post->field->family || !l || !l->live ||
                    l->family != value.family)
                    return ce_own_fail(o,site,"owned field postcondition lacks its declared release authority");
                for (size_t j = 0; j < o->state.nloans; ++j)
                    if (o->state.loans[j].live && ancestor(o,l->id,&o->state.loans[j]))
                        return ce_own_fail(o,site,"cannot publish an owning field while it is borrowed");
                if (!publish_owner(o,site,l,&post->retention)) return false;
                if (o->plan) fprintf(o->plan," (record-give %zu %zu %u)\n",key,value.via,value.family);
            }
            cell->value.moved = true;
            cell->value.reference.family = 0;
            continue;
        }
        if (post->preserve && !(same_reference(value,post->allowed) ||
            same_reference_origin(value,post->allowed)))
            return ce_own_fail(o,site,"preserved field does not retain its original lifetime");
        if (value.null && !(post->allowed.null || post->allowed.nullable))
            return ce_own_fail(o,site,"field postcondition is not established on every return path");
        if (!value.null && !within(post->allowed.range,value.range))
            return ce_own_fail(o,site,"stored field escapes its declared input lifetime: %.*s",
                (int)post->field->name.len,post->field->name.data);
        if (!value.null && ce_own_view(o,post->field->type) &&
            (!value.exact || value.range.first != post->allowed.range.first ||
             value.range.count != post->allowed.range.count))
            return ce_own_fail(o,site,"stored view must preserve the complete declared input extent");
        if (o->plan) {
            size_t key = ce_own_plan_index(f,f->nparameters+post->part);
            if (value.null) fprintf(o->plan," (null-field-result %zu)\n",key);
            else {
                fprintf(o->plan," (field-result %zu %zu ",key,value.via); range_plan(o->plan,value.range);
                fprintf(o->plan," %s)\n",post->field->write ? "write" : "read");
            }
        }
    }
    return true;
}

static bool return_record_at(Ownership *o, const CeTree *site, Place storage, bool temporary) {
    Function *f = o->function;
    if (!storage.exact || !access(o,site,storage.via,storage.range,false))
        return ce_own_fail(o,site,"returned record requires a precise live value");
    for (size_t i = 0; i < f->nresults; ++i) {
        FieldPost *post = &f->results[i];
        Range slot = {storage.range.root,storage.range.first+post->offset,ce_type_size(o->sema,post->field->type)};
        StoredField *cell = field_cell(o,site,post->field,slot);
        if (!cell->value.initialized || cell->value.moved)
            return ce_own_fail(o,site,"returned record has an uninitialized or moved reference field");
        Reference r = cell->value.reference;
        if ((r.null || r.nullable) && !post->field->nullable)
            return ce_own_fail(o,site,"nullable record result violates its non-null field contract");
        if (!check_field_result(o,site,post,cell)) return false;
        if (post->source == -3 && ce_own_counted(o,post->field->type)) {
            if (!give_field_share(o,site,&cell->value,post->offset)) return false;
            continue;
        }
        if (post->source == -3 && r.null) {
            if (!post->field->nullable)
                return ce_own_fail(o,site,"returned owning field is null but not nullable");
            if (r.family && r.via != SIZE_MAX) {
                Loan *owned = loan(o,r.via);
                if (owned && !discharge_null_fields(o,site,owned->range.root,NULL)) return false;
                if (!end(o,site,r.via)) return false;
                if (o->plan) fprintf(o->plan," (null-owner %zu %u)\n",r.via,r.family);
            }
            if (o->plan) fprintf(o->plan," (null-record-result %llu)\n",post->offset);
            if (r.owner) {
                Variable *owner = binding_id(o,r.owner);
                owner->moved = true;
                owner->reference.family = 0;
            }
            continue;
        }
        if (post->source == -3) {
            Loan *l = loan(o,r.via);
            if (!r.family || r.family != post->field->family || !l || !l->live || l->family != r.family)
                return ce_own_fail(o,site,"returned owning field lacks its declared release authority");
            for (size_t j = 0; j < o->state.nloans; ++j)
                if (o->state.loans[j].live && ancestor(o,l->id,&o->state.loans[j]))
                    return ce_own_fail(o,site,"cannot return an owning field while it is borrowed");
            if (!publish_owner(o,site,l,&post->retention)) return false;
            if (o->plan) fprintf(o->plan," (record-give %llu %zu %u)\n",post->offset,r.via,r.family);
            if (r.owner) {
                Variable *owner = binding_id(o,r.owner);
                owner->moved = true; owner->reference.family = 0;
            }
            continue;
        }
        if (r.family) return ce_own_fail(o,site,"returned owning field requires an ownership-transfer result contract");
        if (!r.null) {
            if (!within(post->allowed.range,r.range))
                return ce_own_fail(o,site,"returned record field escapes its declared input lifetime");
            if (ce_own_view(o,post->field->type) && (!r.exact || r.range.first != post->allowed.range.first ||
                r.range.count != post->allowed.range.count))
                return ce_own_fail(o,site,"returned view must preserve the complete declared input extent");
            if (!access(o,site,r.via,r.range,post->field->write)) return false;
        }
        if (o->plan) {
            if (r.null) fprintf(o->plan," (null-record-result %llu)\n",post->offset);
            else {
                fprintf(o->plan," (record-result %llu %zu ",post->offset,r.via);
                range_plan(o->plan,r.range);
                fprintf(o->plan," %s)\n",post->field->write ? "write" : "read");
            }
        }
    }
    if (temporary && (!drop_fields(o,site,storage.range.root) || !end(o,site,storage.via))) return false;
    return true;
}

static bool return_record(Ownership *o, const CeTree *site, const CeTree *value) {
    Function *f = o->function;
    while (kind(o,value) == CE_K_SomeFullExpression || kind(o,value) == CE_K_SomeExpression)
        value = value->children[0];
    unsigned vk = kind(o,value);
    Place storage; bool temporary = false;
    CeType *type = f->entity->type->base;
    if (vk == CE_K_Call || vk == CE_K_CompoundLiteral || vk == CE_K_CompoundLiteralComma ||
        vk == CE_K_GNUEmptyCompoundLiteral) {
        size_t id = root(o,ce_type_size(o->sema,type),true,"local",0);
        storage = (Place){{id,0,ce_type_size(o->sema,type)},id,true,NULL,-1};
        temporary = true;
        if (!record_initializer(o,value,type,storage)) return false;
    } else if (!place(o,value,&storage)) return false;
    return return_record_at(o,site,storage,temporary);
}

/* Returns a value that points to a counted object. What it leaves unsettled is
   a borrow, whose origin is still to be compared with the contract. */
static bool object_result(Ownership *o, const CeTree *t, Reference r, bool *settled) {
    const Function *f = o->function; const Loan *l = ce_own_object(o,r);
    if (f->result_unshared && l && !l->vacant && (l->nshares || !l->family || !l->write))
        return ce_own_fail(o,t,"the result may be shared, and its contract promises the object's one share");
    if (f->result_is == CE_IS_UNCOUNTED && !(l && l->vacant))
        return ce_own_fail(o,t,"the result may be a counted object, and its contract says that it is none");
    if (f->result_is == CE_IS_OBJECT && (l ? l->vacant || (!f->result_typed && !l->present) : !f->result_typed))
        return ce_own_fail(o,t,l && l->vacant ? "the result is no counted object, and its contract promises one" :
                           "the result may be no counted object, and its contract promises one");
    if (f->result_family && !ce_own_take_share(o,t,&r,"give",-1)) return false;
    bool nothing = f->result_family ? r.null : !r.via || (l && l->vacant);
    if (nothing && o->plan) fputs(" (null-result)\n",o->plan);
    *settled = nothing || f->result_family;
    return true;
}
static bool return_statement(Ownership *o, const CeTree *t) {
    Function *f = o->function;
    Reference r = {.null=true,.via=SIZE_MAX};
    if (f->nresults && !f->pointer_results) {
        if (!return_record(o,t,t->children[0])) return false;
    } else if (!expression(o,t->children[0],&r)) return false;
    if (o->state.nsuspensions)
        return ce_own_fail(o,t,"a buffer's storage was released or moved and not replaced before this return");
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->stores[i] >= -2 && f->stores[i] != -1 && !o->state.variables[f->parameters[i]->id-1].output_initialized)
            return ce_own_fail(o,t,"output lifetime contract must be established on every return path");
    /* an output is written before every return, or before every return of a
       value other than the constant 0 */
    const CeTree *value = t->children[0];
    while (value && (kind(o,value) == CE_K_SomeExpression || kind(o,value) == CE_K_SomeFullExpression))
        value = value->children[0];
    const CeExpr *returned = value ? typed(o,value) : NULL;
    bool returns_zero = returned && returned->constant && returned->value == 0;
    for (size_t i = 0; i < f->nparameters; ++i)
        if (f->initializes[i] && !o->state.variables[f->parameters[i]->id-1].object_written &&
            (f->initializes[i] == 1 || !returns_zero))
            return ce_own_fail(o,t,f->initializes[i] == 1 ? "an output's object must be written before every return"
                : "an output's object must be written before every return of a value other than 0");
    if (ce_own_reference_type(o,f->entity->type->base)) {
        CeType *result_type = f->entity->type->base;
        Capability *result_cap = pointer(result_type) ? ce_own_capability(o,result_type->base) : NULL;
        if (!r.null && r.authority && (!result_cap || result_cap->family != r.authority))
            return ce_own_fail(o,t,"opaque capability return must retain its typed provenance");
        if (r.nullable && !f->result_nullable) return ce_own_fail(o,t,"nullable value returned under a non-null contract");
        bool settled = false;
        if (ce_own_counted(o,result_type) && !r.null && !object_result(o,t,r,&settled)) return false;
        if (settled) {
            /* a share went to the caller, or there was no counted object */
        } else if (r.null) {
            if (!f->result_nullable) return ce_own_fail(o,t,"null return requires a nullable result contract");
            if (o->plan) fputs(" (null-result)\n",o->plan);
        } else if (f->result_family) {
            if (r.family != f->result_family) return ce_own_fail(o,t,"owned result lacks matching release authority");
            if (f->pointer_results &&
                !return_record_at(o,t,(Place){r.range,r.via,r.exact,NULL,-1},false)) return false;
            Loan *l = loan(o,r.via);
            if (!l || l->family != r.family) return ce_own_fail(o,t,"owned result was already consumed");
            for (size_t i = 0; i < o->state.nloans; ++i)
                if (o->state.loans[i].live && ancestor(o,l->id,&o->state.loans[i]))
                    return ce_own_fail(o,t,"cannot return an owner while it is borrowed");
            if (!publish_owner(o,t,l,&f->retention)) return false;
            if (o->plan) fprintf(o->plan," (give %zu %u)\n",r.via,r.family);
            if (r.owner) { Variable *v = binding_id(o,r.owner); v->moved = true; v->reference.family = 0; }
        } else if (f->result_static) {
            if (r.range.root != 0) return ce_own_fail(o,t,"returned reference does not have static lifetime");
            if (o->plan) { fprintf(o->plan," (result %zu ",r.via); range_plan(o->plan,r.range); fputs(" read)\n",o->plan); }
        } else if (f->result_from >= 0) {
            Reference allowed = f->allowed_result;
            if (!within(allowed.range,r.range)) return ce_own_fail(o,t,"returned borrow escapes its declared input subobject");
            if (ce_own_view(o,f->entity->type->base) && (!r.exact || r.range.first != allowed.range.first ||
                r.range.count != allowed.range.count)) return ce_own_fail(o,t,"returned view extent differs from its declared input subobject");
            if (!ce_own_reference_read_only(o,f->entity->type->base) && !access(o,t,r.via,r.range,true)) return false;
            if (o->plan) {
                size_t via = r.via; Range shown = r.range;
                if (!plan_range(o,t,&via,&shown)) return false;
                fprintf(o->plan," (result %zu ",via); range_plan(o->plan,shown);
                fputs(ce_own_reference_read_only(o,f->entity->type->base) ? " read)\n" : " write)\n",o->plan);
            }
        } else return ce_own_fail(o,t,"pointer return has no declared lifetime origin");
    }
    if (!field_postconditions(o,t) || !cleanup(o,t,0)) return false;
    if (o->plan) fputs(" (return)\n",o->plan);
    o->state.reachable = false; return true;
}

/* Whether T names TARGET anywhere. */
static bool names(Ownership *o, const CeTree *t, const CeEntity *target) {
    if (!t) return false;
    if (kind(o,t) == CE_K_Var && entity(o,t->children[0]) == target) return true;
    for (size_t i = 0; i < t->len; ++i) if (names(o,t->children[i],target)) return true;
    return false;
}
/* A borrow ends at its last use. After item INDEX of a block, the borrow held by
   a reference variable declared in that block ends when no later item of the
   block names the variable. Its name can occur nowhere else: the declaration
   scopes it to the block, a jump back within the block is refused, and an
   enclosing loop enters the block again only after its scope has ended. The
   borrow must also be its variable's alone: no other variable, output or stored
   field holds the loan, and no live loan derives from it or from the variable's
   own storage (a pointer to the variable reaches the borrow without naming it). */
static bool end_dead_borrows(Ownership *o, const CeTree *items, size_t index, size_t scope) {
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *v = &o->state.variables[i];
        if (!v->declared || v->scope != scope || !v->initialized || v->moved || v->reference.family ||
            v->reference.null || v->reference.via == 0 || v->reference.via == SIZE_MAX || v->output_initialized)
            continue;
        Loan *l = loan(o,v->reference.via);
        if (!l || l->parent == SIZE_MAX || ce_own_counted(o,o->sema->entities[i]->type)) continue;   /* a root is storage, not a borrow */
        bool held = false;
        for (size_t j = 0; j < o->sema->nentities && !held; ++j) {
            const Variable *w = &o->state.variables[j];
            if (j == i || !w->declared) continue;
            held = (w->initialized && !w->moved && w->reference.via == l->id) ||
                   (w->output_initialized && w->output.via == l->id);
        }
        for (StoredField *f = o->state.fields; f && !held; f = f->next)
            held = f->active && f->value.initialized && !f->value.moved && f->value.reference.via == l->id;
        for (size_t j = 0; j < o->state.nloans && !held; ++j)
            held = o->state.loans[j].live &&
                   (ancestor(o,l->id,&o->state.loans[j]) || ancestor(o,v->slot,&o->state.loans[j]));
        for (size_t j = index+1; j < items->len && !held; ++j)
            held = names(o,items->children[j],o->sema->entities[i]);
        if (held) continue;
        if (!end(o,items->children[index],l->id)) return false;
        v->reference.via = SIZE_MAX; v->moved = true;
    }
    /* Borrowed fields of a local non-owning record variable also end at the
       record's last use when no later item names the variable, no live loan
       reaches the variable's storage, and no other binding or derived loan
       retains those field loans. */
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        Variable *v = &o->state.variables[i];
        if (!v->declared || v->parameter || v->scope != scope || !v->initialized || v->moved ||
            v->slot == 0 || v->slot == SIZE_MAX) continue;
        bool has_borrowed = false, has_owning = false;
        for (StoredField *f = o->state.fields; f; f = f->next) {
            if (!f->active || f->storage.root != v->slot) continue;
            if (f->value.initialized && !f->value.moved && f->value.reference.family) has_owning = true;
            if (f->value.initialized && !f->value.moved && !f->value.reference.family &&
                !f->value.reference.null && f->value.reference.via != 0 && f->value.reference.via != SIZE_MAX)
                has_borrowed = true;
        }
        if (!has_borrowed || has_owning) continue;
        bool held = false;
        for (size_t j = 0; j < o->state.nloans && !held; ++j)
            held = o->state.loans[j].live && ancestor(o,v->slot,&o->state.loans[j]);
        for (size_t j = index+1; j < items->len && !held; ++j)
            held = names(o,items->children[j],o->sema->entities[i]);
        if (held) continue;
        for (StoredField *f = o->state.fields; f; f = f->next) {
            if (!f->active || f->storage.root != v->slot || !f->value.initialized || f->value.moved ||
                f->value.reference.family || f->value.reference.null ||
                f->value.reference.via == 0 || f->value.reference.via == SIZE_MAX) continue;
            Loan *l = loan(o,f->value.reference.via);
            if (!l || !l->live || l->parent == SIZE_MAX || l->family || l->counted) continue;
            bool field_held = false;
            for (size_t j = 0; j < o->sema->nentities && !field_held; ++j) {
                const Variable *w = &o->state.variables[j];
                if (!w->declared) continue;
                field_held = (w->initialized && !w->moved && w->reference.via == l->id) ||
                             (w->output_initialized && w->output.via == l->id);
            }
            for (StoredField *g = o->state.fields; g && !field_held; g = g->next)
                if (g->active && g->storage.root != v->slot &&
                    g->value.initialized && !g->value.moved && g->value.reference.via == l->id)
                    field_held = true;
            for (size_t j = 0; j < o->state.nloans && !field_held; ++j)
                field_held = o->state.loans[j].live && ancestor(o,l->id,&o->state.loans[j]);
            if (field_held) continue;
            if (!end(o,items->children[index],l->id)) return false;
            f->value.reference.via = SIZE_MAX; f->value.moved = true;
        }
    }
    return true;
}

static bool block(Ownership *o, const CeTree *t) {
    size_t scope = ++o->state.scope;
    const CeTree *items = t->children[0];
    for (size_t i = 0; i < items->len; ++i) {
        if (!o->state.reachable) break;
        const CeTree *item = items->children[i];
        if (kind(o,item) == CE_K_BlockDeclaration) { if (!declaration(o,item->children[0])) return false; }
        else if (kind(o,item) == CE_K_BlockStatement) { if (!statement(o,item->children[0])) return false; }
        else return ce_own_fail(o,item,"unsupported block item in checked ownership body");
        if (o->state.reachable && (!end_dead_borrows(o,items,i,scope) || !ce_own_sweep_objects(o,item))) return false;
        if (o->state.reachable) sweep_products(o,SIZE_MAX);
    }
    if (o->state.reachable && !cleanup(o,t,scope)) return false;
    o->state.scope = scope-1; return true;
}

static const CeTree *unwrap(Ownership *o, const CeTree *t) {
    for (;;) {
        unsigned k = kind(o,t);
        if (k == CE_K_CompoundStatement || k == CE_K_SelectionStatement || k == CE_K_IterationStatement ||
            k == CE_K_JumpStatement || k == CE_K_LabeledStatement) t = t->children[0];
        else return t;
    }
}

/* Follow a forward function-body cleanup tail with this edge's actual state.
   Replaying its permission actions preserves distinct ownership on each path;
   the native C and its labels are not rewritten. */
static bool cleanup_jump(Ownership *o, const CeTree *jump) {
    const CeTree *body = unwrap(o,o->function->body);
    if (kind(o,body) != CE_K_Block) return ce_own_fail(o,jump,"cleanup jump needs a function compound body");
    const CeTree *items = body->children[0], *target = NULL; size_t at = 0;
    CeText name = ce_sema_name(o->sema,jump->children[0]);
    for (size_t i = 0; i < items->len && !target; ++i) {
        const CeTree *label = kind(o,items->children[i]) == CE_K_BlockStatement ?
            unwrap(o,items->children[i]->children[0]) : NULL;
        while (kind(o,label) == CE_K_Label) {
            if (same(name,ce_sema_name(o->sema,label->children[0]))) { target=label; at=i; break; }
            label=unwrap(o,label->children[1]);
        }
    }
    if (!target) return ce_own_fail(o,jump,"cleanup jump target must be a label in the function's outer block");
    if (target->offset <= jump->offset) return ce_own_fail(o,jump,"backward goto requires a checked loop invariant");
    if (!cleanup(o,jump,2)) return false;
    /* Fixed automatic storage is in scope at the label even when its
       initializer was bypassed. Create its slot without checking/executing
       that initializer; every later read still requires initialization. */
    for (size_t i=0; i<at; ++i) {
        const CeTree *item=items->children[i];
        if (item->offset<=jump->offset || kind(o,item)!=CE_K_BlockDeclaration) continue;
        const CeTree *decl=item->children[0];
        if (kind(o,decl)==CE_K_StaticAssertionDeclaration) continue;
        if (kind(o,decl)!=CE_K_Declaration) return ce_own_fail(o,jump,"unsupported declaration crossed by cleanup jump");
        const CeTree *declarations=decl->children[1];
        if (kind(o,declarations)==CE_K_NoInitDeclarators) continue;
        declarations=declarations->children[0];
        for (size_t j=0; j<declarations->len; ++j) {
            const CeTree *definition=declarations->children[j];
            CeEntity *e=entity(o,ce_declarator_name(o->sema,definition->children[0]));
            if (e && e->kind!=CE_ENTITY_TYPEDEF && e->kind!=CE_ENTITY_FUNCTION &&
                !o->state.variables[e->id-1].declared && !bind_variable(o,e,definition,false)) return false;
        }
    }
    State *saved_entry=o->loop_entry, *saved_exits=o->loop_exits, *saved_latch=o->loop_latch;
    State *saved_switch=o->switch_entry, *saved_target=o->switch_target; const CeTree *saved_step=o->loop_step;
    bool *saved_switch_again=o->switch_again, *saved_again=o->loop_again, saved_out=o->break_out;
    size_t saved_loops=o->loops, saved_scope=o->loop_scope, saved_switches=o->switches,
           saved_switch_scope=o->switch_scope;
    o->loop_entry=o->loop_exits=o->loop_latch=o->switch_entry=o->switch_target=NULL;
    o->loop_step=NULL; o->switch_again=o->loop_again=NULL; o->loops=o->switches=0;
    o->state.scope=1;
    bool ok=statement(o,target->children[1]);
    for (size_t i=at+1; ok && o->state.reachable && i<items->len; ++i) {
        const CeTree *item=items->children[i];
        if (kind(o,item)==CE_K_BlockDeclaration) ok=declaration(o,item->children[0]);
        else if (kind(o,item)==CE_K_BlockStatement) ok=statement(o,item->children[0]);
        else ok=ce_own_fail(o,item,"unsupported cleanup block item");
    }
    if (ok && o->state.reachable) {
        if (!ce_type_void(o->function->entity->type->base)) ok=ce_own_fail(o,target,"cleanup tail may reach the function end without a result");
        else {
            for (size_t i=0; ok && i<o->function->nparameters; ++i)
                if (o->function->stores[i]>=-2 && o->function->stores[i]!=-1 &&
                    !o->state.variables[o->function->parameters[i]->id-1].output_initialized)
                    ok=ce_own_fail(o,target,"cleanup tail leaves its output lifetime uninitialized");
            if (ok) ok=field_postconditions(o,target) && cleanup(o,target,0);
            if (ok && o->plan) fputs(" (return)\n",o->plan);
            o->state.reachable=false;
        }
    }
    o->loop_entry=saved_entry; o->loop_exits=saved_exits; o->loop_latch=saved_latch;
    o->switch_entry=saved_switch; o->loop_step=saved_step; o->switch_target=saved_target;
    o->switch_again=saved_switch_again; o->loop_again=saved_again; o->break_out=saved_out;
    o->loops=saved_loops; o->loop_scope=saved_scope; o->switches=saved_switches;
    o->switch_scope=saved_switch_scope;
    return ok;
}

/* A path back to a loop's entry keeps what the entry promises. What it
   promises of counted objects is found by trying: a path that keeps less
   weakens ENTRY, and the loop is checked AGAIN from there. Every such step
   takes away a name, a common object or a fact, so the steps end. */
static bool return_to(Ownership *o, const CeTree *site, State *entry, State outgoing, bool *again) {
    bool changed = false; State promised = clone_from(o,*entry);
    if (!join_paths(o,site,promised,(Path){.apart=true,.entry=true},outgoing,(Path){.text=o->plan},NULL,NULL,&changed)) return false;
    if (changed) { *again = true; *entry = clone(o); }
    return true;
}
/* A path that leaves a loop or a switch arm agrees with its ENTRY, except on
   counted objects, which go on as the path has them. */
static bool leave(Ownership *o, const CeTree *site, const State *entry) {
    State outgoing = clone(o), promised = clone_from(o,*entry);
    ce_own_graft_objects(o,&promised,&outgoing);
    if (!join_paths(o,site,promised,(Path){.apart=true},outgoing,(Path){.apart=true},NULL,NULL,NULL)) return false;
    o->state.loans = outgoing.loans; o->state.nloans = outgoing.nloans; o->state.capacity = outgoing.capacity;
    return true;
}
/* The present path joins the others that left by the same door. The plan has
   led each of them back to the entry. */
static bool gather(Ownership *o, const CeTree *site, State *exits) {
    if (exits->reachable && !join_paths(o,site,clone_from(o,*exits),(Path){.apart=true},clone(o),(Path){.apart=true},
                                        NULL,NULL,NULL)) return false;
    *exits = clone(o);
    return true;
}
/* The present path arrives where the paths of TARGET met before; the plan then
   follows TARGET's names. AGAIN says that those paths need another round, since
   what a plan says of them is already written. */
static bool arrive(Ownership *o, const CeTree *site, State *target, bool *again) {
    bool changed = false; State arriving = clone(o);
    if (target->reachable && !join_paths(o,site,clone_from(o,*target),(Path){.apart=true},arriving,(Path){.text=o->plan},
                                         NULL,NULL,&changed)) return false;
    if (changed && o->plan) *again = true;
    *target = clone(o);
    return true;
}

/* A loop whose condition never fails is left by its jumps alone. A recorded
   plan has no word for that: there the exit by the condition stays possible. */
static bool endless(Ownership *o, const CeTree *condition) {
    const CeExpr *value = typed(o,condition);
    return !o->recorded && (kind(o,condition) == CE_K_NoFullExpression || (value && value->constant && value->value));
}

/* The state in which a recorded loop ends. In the plan every way out of a loop
   passes through its ENTRY, and from there the names go over to the state that
   the check has at the end. */
static bool after_loop(Ownership *o, const CeTree *t, State *entry, State *leaving) {
    if (!o->plan) return true;
    State through = clone_from(o,*entry);
    ce_own_carry_facts(o,&through,leaving);
    if (!join_paths(o,t,clone_from(o,*leaving),(Path){.apart=true},through,(Path){.text=o->plan},NULL,NULL,NULL)) return false;
    *leaving = clone(o);
    return true;
}
/* Goes round a loop until ROUND leaves its entry as it found it. RESUME starts
   from the entry that settled when the loop around it was at its last round. */
typedef bool (*Round)(Ownership *, const CeTree *, State *leaving);
static bool go_round(Ownership *o, const CeTree *t, Round round, State *leaving, Head *head, bool resume) {
    State before = clone(o), entry = before, exits = {.reachable=false}, *saved_entry = o->loop_entry, *saved_exits = o->loop_exits;
    bool again = true, ok = true, *saved_again = o->loop_again;
    FILE *outer = o->plan;
    State left = *leaving, latched = o->loop_latch ? *o->loop_latch : left;
    Heads within = {.of=t,.first=head && (resume || !head->settled) ? head->inner : NULL}, *saved_heads = o->heads;
    if (resume) {
        entry = clone_from(o,before);
        State earlier = clone_from(o,head->entry);
        if (!ce_own_resume_objects(o,t,&entry,&earlier)) entry = before;
    }
    o->heads = &within;
    o->loop_entry = &entry; o->loop_exits = &exits; o->loop_again = &again;
    while (ok && again) {
        char *text = NULL; size_t length = 0;
        if (outer && !(o->plan = open_memstream(&text,&length))) {
            o->plan = outer; ok = ce_own_fail(o,t,"cannot allocate ownership plan"); break;
        }
        again = false; exits = (State){.reachable=false}; within.visits = 0;
        if (!outer) {   /* a plan needs the names under which the paths of the last round met */
            *leaving = left;
            if (o->loop_latch) *o->loop_latch = latched;
        }
        o->state = clone_from(o,entry);
        for (size_t i = 0; i < o->state.nloans; ++i) o->state.loans[i].moving = o->state.loans[i].displaced = false;
        ok = round(o,t,leaving);
        if (outer) {
            fclose(o->plan); o->plan = outer;
            if (ok && !again) {   /* the plan enters the loop with the objects as every round leaves them */
                bool changed = false;
                ok = join_paths(o,t,clone_from(o,entry),(Path){.apart=true},before,(Path){.text=outer},NULL,NULL,&changed) &&
                    (!changed || ce_own_fail(o,t,"the plan cannot enter this loop with the objects that every round leaves"));
                if (ok) fwrite(text,1,length,outer);
            }
            free(text);
        }
    }
    o->loop_entry = saved_entry; o->loop_exits = saved_exits; o->loop_again = saved_again; o->heads = saved_heads;
    if (!ok) return false;
    if (head) { head->entry = entry; head->settled = true; head->inner = within.first; }
    if (exits.reachable) {
        if (!join_paths(o,t,leaving->reachable ? clone_from(o,*leaving) : *leaving,(Path){.apart=true},
                        exits,(Path){.apart=true},NULL,NULL,NULL)) return false;
        *leaving = clone(o);
    }
    return after_loop(o,t,&entry,leaving);
}
static bool settle_loop(Ownership *o, const CeTree *t, Round round, State *leaving) {
    Head *head = ce_own_loop_head(o,t);
    if (head && (head->settled || head->inner)) {
        State start = clone(o), left = *leaving, latched = o->loop_latch ? *o->loop_latch : left;
        CeError error = *o->error; CeDiagnostic said = o->diag ? *o->diag : (CeDiagnostic){0};
        if (go_round(o,t,round,leaving,head,head->settled)) return true;
        /* What helped before does not fit here: only the plain entry decides. */
        o->state = start; *leaving = left; *o->error = error;
        if (o->loop_latch) *o->loop_latch = latched;
        if (o->diag) *o->diag = said;
        *head = (Head){.loop=head->loop,.visit=head->visit,.next=head->next};
    }
    return go_round(o,t,round,leaving,head,false);
}

/* The body and the condition of a do statement once more; the paths that go on
   to the condition meet at the latch. */
static bool repeat_round(Ownership *o, const CeTree *t, State *leaving) {
    const CeTree *condition=t->children[1]; Reference ignored;
    if (o->plan) fputs(" (loop (iteration (first\n",o->plan);
    if (!statement(o,t->children[0])) return false;
    if (o->state.reachable && (!cleanup(o,t,o->loop_scope+1) || !arrive(o,t,o->loop_latch,o->loop_again))) return false;
    if (o->plan) fputs(" ) (next\n",o->plan);
    if (o->loop_latch->reachable) {
        o->state=clone_from(o,*o->loop_latch); o->state.scope=o->loop_scope;
        if (!expression(o,condition,&ignored) || !ce_own_sweep_objects(o,t)) return false;
        State tested=clone(o);
        if (!exit_refine(o,t,condition)) return false;
        State ends=clone(o); ends.reachable=!endless(o,condition);
        if (!join_paths(o,t,clone_from(o,*leaving),(Path){.apart=true},ends,(Path){.apart=true},NULL,NULL,NULL)) return false;
        *leaving=clone(o);
        o->state=tested; refine(o,condition,true);
        State back=clone(o);
        if (!loop_nullability(o,t,*o->loop_entry,back) || !return_to(o,t,o->loop_entry,back,o->loop_again)) return false;
    }
    if (leaving->next < o->state.next) leaving->next=o->state.next;
    if (o->plan) fputs(" )))\n",o->plan);
    return true;
}
static bool do_round(Ownership *o, const CeTree *t, State *latch, State *after, bool *again) {
    const CeTree *condition=t->children[1]; Reference ignored;
    size_t scope=o->loop_scope;
    o->loop_latch=latch; o->loop_exits=after; o->loop_again=again; o->break_out=true;
    if (o->plan) fputs(" (once (first\n",o->plan);
    if (!statement(o,t->children[0])) return false;
    if (o->state.reachable && (!cleanup(o,t,scope+1) || !arrive(o,t,latch,again))) return false;
    if (o->plan) fputs(" ) (next\n",o->plan);
    if (latch->reachable) {
        o->state=clone_from(o,*latch); o->state.scope=scope;
        if (!expression(o,condition,&ignored) || !ce_own_sweep_objects(o,t)) return false;
        State tested=clone(o);
        if (!exit_refine(o,t,condition)) return false;
        State ends=clone(o); ends.reachable=!endless(o,condition);
        const CeExpr *constant=typed(o,condition);
        if (!constant || !constant->constant || constant->value!=0) {
            State repeated={.reachable=false};
            o->state=tested; refine(o,condition,true);
            o->loop_latch=&repeated; o->break_out=false;
            if (!settle_loop(o,t,repeat_round,&ends)) return false;
        }
        o->state=ends;
        if (ends.reachable && !arrive(o,t,after,again)) return false;
    }
    if (o->plan) fputs(" ))\n",o->plan);
    return true;
}
/* The first pass through a do statement usually is like all later ones: then
   the state before it is the entry of a loop that tests at its end, and the
   body is checked once. A break takes along what its path knows, as it does
   from a first pass that is checked by itself. AFTER is the state behind. */
static bool do_as_loop(Ownership *o, const CeTree *t, State *after) {
    State latch={.reachable=false};
    *after=clone(o); after->reachable=false;   /* no path has left it yet */
    o->loop_latch=&latch; o->break_out=true;
    return settle_loop(o,t,repeat_round,after);
}
static bool do_statement(Ownership *o, const CeTree *t) {
    size_t scope=++o->state.scope;
    State *saved_entry=o->loop_entry, *saved_exits=o->loop_exits, *saved_latch=o->loop_latch;
    const CeTree *saved_step=o->loop_step;
    size_t saved_scope=o->loop_scope, saved_switches=o->switches;
    bool *saved_again=o->loop_again, saved_out=o->break_out, again=true, ok=true;
    State start=clone(o), latch={.reachable=false}, after={.reachable=false};
    Head *head=ce_own_loop_head(o,t);
    Heads within={.of=t,.first=head ? head->inner : NULL}, *saved_heads=o->heads;
    o->heads=&within;
    o->loop_step=NULL; o->loop_scope=scope; o->switches=0; ++o->loops;
    FILE *outer=o->plan;
    const CeExpr *condition=typed(o,t->children[1]);
    bool saved_one=o->one_body, saved_two=o->two_bodies;
    if (!o->recorded && !o->two_bodies && !(condition && condition->constant && !condition->value)) {
        CeError error=*o->error; CeDiagnostic said=o->diag ? *o->diag : (CeDiagnostic){0};
        o->one_body=true;
        ok=do_as_loop(o,t,&after); again=false;
        o->one_body=saved_one;
        /* Otherwise the first pass is checked by itself; the outermost do
           statement decides that for those within it. */
        if (!ok && !o->one_body) {
            *o->error=error; if (o->diag) *o->diag=said;
            within=(Heads){.of=t}; after=(State){.reachable=false}; ok=again=o->two_bodies=true;
        }
    }
    while (ok && again) {
        char *text=NULL; size_t length=0;
        if (outer && !(o->plan=open_memstream(&text,&length))) {
            o->plan=outer; return ce_own_fail(o,t,"cannot allocate ownership plan");
        }
        again=false; within.visits=0; o->state=clone_from(o,start); o->loop_entry=&start;
        ok=do_round(o,t,&latch,&after,&again);
        if (outer) {
            fclose(o->plan); o->plan=outer;
            if (ok && !again) fwrite(text,1,length,outer);
            free(text);
        } else again=false;
    }
    if (ok && after.reachable) o->state=after;
    else if (ok) { o->state=clone_from(o,start); o->state.reachable=false; }
    o->loop_entry=saved_entry; o->loop_exits=saved_exits; o->loop_latch=saved_latch;
    o->loop_step=saved_step; o->loop_scope=saved_scope; o->switches=saved_switches; --o->loops;
    o->loop_again=saved_again; o->break_out=saved_out; o->heads=saved_heads; o->two_bodies=saved_two;
    if (head) head->inner=within.first;
    if (ok && o->state.reachable) ok=cleanup(o,t,scope);
    o->state.scope=scope-1;
    return ok;
}

static bool switch_arms(Ownership *o, const CeTree *t, const CeTree *items, const State *start, size_t *next) {
    for (size_t i = 0; i < items->len;) {
        const CeTree *item = items->children[i];
        const CeTree *label = kind(o,item) == CE_K_BlockStatement ? unwrap(o,item->children[0]) : NULL;
        if (kind(o,label) != CE_K_Case && kind(o,label) != CE_K_Default)
            return ce_own_fail(o,item,"checked switch requires explicit arms without fall-through");
        o->state = clone_from(o,*start); o->state.next = *next;
        ++o->state.scope;
        if (o->plan) fputs(" (arm\n",o->plan);
        const CeTree *arm_body = label;
        /* Adjacent labels form one arm in the C tree, rather than separate
           block items. Their shared statement has one permission effect. */
        do {
            arm_body = unwrap(o,arm_body->children[kind(o,arm_body) == CE_K_Case ? 1 : 0]);
        } while (kind(o,arm_body) == CE_K_Case || kind(o,arm_body) == CE_K_Default);
        if (!statement(o,arm_body)) return false;
        ++i;
        while (i < items->len) {
            const CeTree *following = items->children[i];
            const CeTree *st = kind(o,following) == CE_K_BlockStatement ? unwrap(o,following->children[0]) : NULL;
            if (kind(o,st) == CE_K_Case || kind(o,st) == CE_K_Default) break;
            if (o->state.reachable) {
                if (kind(o,following) == CE_K_BlockDeclaration) { if (!declaration(o,following->children[0])) return false; }
                else if (!st || !statement(o,st)) return false;
            }
            ++i;
        }
        if (o->state.reachable && i < items->len)
            return ce_own_fail(o,label,"checked switch forbids fall-through between distinct arms");
        if (o->state.reachable && !cleanup(o,t,start->scope+1)) return false;
        /* break is represented as an arm exit, while return remains terminal. */
        o->state.scope = start->scope;
        if (o->state.next > *next) *next = o->state.next;
        if (o->state.reachable && !arrive(o,t,o->switch_target,o->switch_again)) return false;
        if (o->plan) fputs(" )\n",o->plan);
    }
    return true;
}

static bool switch_statement(Ownership *o, const CeTree *t) {
    Reference ignored;
    if (!expression(o,t->children[0],&ignored) || !ce_own_sweep_objects(o,t)) return false;
    const CeTree *body = unwrap(o,t->children[1]);
    if (kind(o,body) != CE_K_Block) return ce_own_fail(o,t,"checked switch requires a compound body");
    State start = clone(o), target = {.reachable=false};
    const CeTree *items = body->children[0];
    bool has_default = false;
    for (size_t i = 0; i < items->len; ++i) {
        const CeTree *label = kind(o,items->children[i]) == CE_K_BlockStatement ? unwrap(o,items->children[i]->children[0]) : NULL;
        while (kind(o,label) == CE_K_Case || kind(o,label) == CE_K_Default) {
            has_default |= kind(o,label) == CE_K_Default;
            label = unwrap(o,label->children[kind(o,label) == CE_K_Case ? 1 : 0]);
        }
    }
    State *saved_entry = o->switch_entry, *saved_target = o->switch_target; size_t saved_scope = o->switch_scope;
    bool *saved_again = o->switch_again, again = true, ok = true;
    o->switch_target = &target; o->switch_again = &again;
    o->switch_entry = &start; o->switch_scope = start.scope; ++o->switches;
    size_t next = start.next;
    FILE *outer = o->plan;
    /* The plan of an arm that has ended cannot follow what a later arm changes
       about the meeting, so a recorded switch is gone through again until its
       arms meet as they did before. */
    while (ok && again) {
        char *text = NULL, *unmatched = NULL; size_t length = 0, rest = 0;
        if (outer && !(o->plan = open_memstream(&text,&length))) {
            o->plan = outer; return ce_own_fail(o,t,"cannot allocate ownership plan");
        }
        again = false;
        ok = switch_arms(o,t,items,&start,&next);
        if (outer) fclose(o->plan);
        if (ok && !has_default) {   /* no arm matches */
            if (outer && !(o->plan = open_memstream(&unmatched,&rest))) {
                o->plan = outer; free(text); return ce_own_fail(o,t,"cannot allocate ownership plan");
            }
            o->state = start; o->state = clone(o); o->state.next = next;
            ok = arrive(o,t,&target,&again);
            if (outer) fclose(o->plan);
        }
        o->plan = outer;
        if (outer && ok && !again) {
            fputs(has_default || rest ? " (switch-total\n" : " (switch\n",outer);
            fwrite(text,1,length,outer);
            if (rest) { fputs(" (arm\n",outer); fwrite(unmatched,1,rest,outer); fputs(" )\n",outer); }
            fputs(" )\n",outer);
        }
        free(text); free(unmatched);
        if (!outer) again = false;
    }
    --o->switches; o->switch_entry = saved_entry; o->switch_scope = saved_scope;
    o->switch_target = saved_target; o->switch_again = saved_again;
    if (!ok) return false;
    if (!target.reachable) { target = start; target.reachable = false; }   /* every arm returns or jumps */
    if (target.next < next) target.next = next;
    o->state = target;
    return true;
}

static bool loop_round(Ownership *o, const CeTree *t, State *leaving) {
    unsigned k = kind(o,t); Reference ignored;
    const CeTree *condition = t->children[k == CE_K_While ? 0 : 1];
    if (o->plan) fputs(" (loop\n",o->plan);
    if (!expression(o,condition,&ignored) || !ce_own_sweep_objects(o,t)) return false;
    State evaluated = clone(o);
    if (!exit_refine(o,t,condition)) return false;
    *leaving = clone(o); leaving->reachable = !endless(o,condition);
    o->state = evaluated;
    refine(o,condition,true);
    if (!statement(o,t->children[k == CE_K_While ? 1 : 3])) return false;
    if (o->state.reachable && k != CE_K_While &&
        (!expression(o,t->children[2],&ignored) || !ce_own_sweep_objects(o,t))) return false;
    if (o->state.reachable && !cleanup(o,t,o->loop_scope+1)) return false;
    State backedge = clone(o);
    if (!loop_nullability(o,t,*o->loop_entry,backedge) ||
        !return_to(o,t,o->loop_entry,backedge,o->loop_again)) return false;
    if (leaving->next < o->state.next) leaving->next = o->state.next;
    if (o->plan) fputs(" )\n",o->plan);
    return true;
}
static bool loop_statement(Ownership *o, const CeTree *t) {
    unsigned k = kind(o,t); Reference ignored;
    size_t scope = ++o->state.scope;
    if (k == CE_K_ForDeclaration && !declaration(o,t->children[0])) return false;
    if (k == CE_K_For && !expression(o,t->children[0],&ignored)) return false;
    if (!ce_own_sweep_objects(o,t)) return false;
    loop_guard_entry(o,t->children[k == CE_K_While ? 0 : 1]);
    State *saved_latch = o->loop_latch, leaving = {.reachable=false};
    const CeTree *saved_step = o->loop_step;
    size_t saved_scope = o->loop_scope, saved_switches = o->switches;
    o->loop_latch = NULL; o->loop_scope = scope; o->switches = 0; ++o->loops;
    o->loop_step = k == CE_K_While ? NULL : t->children[2];
    bool ok = settle_loop(o,t,loop_round,&leaving);
    o->loop_scope = saved_scope; o->switches = saved_switches; --o->loops;
    o->loop_latch = saved_latch; o->loop_step = saved_step;
    if (!ok) return false;
    o->state = leaving;
    if (o->state.reachable && !cleanup(o,t,scope)) return false;
    o->state.scope = scope-1; return true;
}

static bool statement(Ownership *o, const CeTree *raw) {
    const CeTree *t = unwrap(o,raw); unsigned k = kind(o,t); Reference ignored;
    if (k == CE_K_Block) return block(o,t);
    if (k == CE_K_ExpressionStatement) {
        return expression(o,t->children[0],&ignored) && dropped(o,t,ignored);
    }
    if (k == CE_K_Return) return return_statement(o,t);
    if (k == CE_K_Label) return statement(o,t->children[1]);
    if (k == CE_K_Goto) return cleanup_jump(o,t);
    if (k == CE_K_DoWhile) return do_statement(o,t);
    if (k == CE_K_If || k == CE_K_IfElse) {
        if (!expression(o,t->children[0],&ignored) || !ce_own_sweep_objects(o,t)) return false;
        State start = clone(o);
        State left = {0}, right = {0}; Branch arms;
        if (!open_branch(o,t,&arms)) return false;
        o->plan = arms.arm[0];
        refine(o,t->children[0],true);
        bool ok = statement(o,t->children[1]);
        if (ok) {
            left = clone(o); o->state = start; o->plan = arms.arm[1];
            refine(o,t->children[0],false);
            ok = k != CE_K_IfElse || statement(o,t->children[2]);
            if (ok) right = clone(o);
        }
        if (ok && left.reachable && right.reachable)
            ok = discharge_null_owners(o,t,&left,&right,arms.arm[0]) && discharge_null_owners(o,t,&right,&left,arms.arm[1]);
        ok = ok && join_paths(o,t,left,(Path){.text=arms.arm[0]},right,(Path){.text=arms.arm[1]},NULL,NULL,NULL);
        close_branch(o,&arms,ok);
        return ok;
    }
    if (k == CE_K_While || k == CE_K_For || k == CE_K_ForDeclaration) return loop_statement(o,t);
    if (k == CE_K_Continue || k == CE_K_Break) {
        if (k == CE_K_Break && o->switches) {
            if (!cleanup(o,t,o->switch_scope+1) || !leave(o,t,o->switch_entry) ||
                !arrive(o,t,o->switch_target,o->switch_again)) return false;
            if (o->plan) fputs(" (arm-exit)\n",o->plan);
            o->state.reachable = false;
            return true;
        }
        if (!o->loop_entry || !cleanup(o,t,o->loop_scope+1)) return ce_own_fail(o,t,"loop transfer outside a checked loop");
        if (o->loop_latch && (k == CE_K_Continue || o->break_out)) {
            /* to the condition of a do statement, or past it */
            o->state.scope=o->loop_scope;
            if (!arrive(o,t,k==CE_K_Continue ? o->loop_latch : o->loop_exits,o->loop_again)) return false;
            if (o->plan) fputs(k==CE_K_Break ? " (break)\n" : " (continue)\n",o->plan);
            o->state.reachable=false; return true;
        }
        if (k == CE_K_Break) {
            if (!leave(o,t,o->loop_entry)) return false;
            if (!ce_own_restore_objects(o,o->loop_entry,&o->state)) *o->loop_again = true;
            if (!gather(o,t,o->loop_exits)) return false;
        } else {
            if (o->loop_step && (!expression(o,o->loop_step,&ignored) || !ce_own_sweep_objects(o,t))) return false;
            State outgoing = clone(o);
            if (!loop_nullability(o,t,*o->loop_entry,outgoing) ||
                !return_to(o,t,o->loop_entry,outgoing,o->loop_again)) return false;
        }
        if (o->plan) fputs(k == CE_K_Break ? " (break)\n" : " (continue)\n",o->plan);
        o->state.reachable = false; return true;
    }
    if (k == CE_K_Switch) return switch_statement(o,t);
    return ce_own_fail(o,t,"unsupported control transfer in checked ownership body (kind %u)",k);
}

static StoredField *interface_part_cell(Ownership *o, Function *f, size_t index, const CeTree *site) {
    FieldPart *part = &f->fields[index]; Range storage;
    if (part->through >= 0) {
        StoredField *parent = interface_part_cell(o,f,(size_t)part->through,site);
        if (!parent || !parent->value.initialized || parent->value.moved ||
            parent->value.reference.null || parent->value.reference.nullable ||
            !parent->value.reference.exact) {
            ce_own_fail(o,site,"pointee field interface requires a precise non-null parent record");
            return NULL;
        }
        storage = parent->value.reference.range;
    } else {
        CeEntity *parameter = f->parameters[part->parameter];
        Variable *v = &o->state.variables[parameter->id-1];
        storage = pointer(parameter->type) ? v->reference.range : loan(o,v->slot)->range;
    }
    storage.first += part->offset; storage.count = ce_type_size(o->sema,part->field->type);
    return field_cell(o,site,part->field,storage);
}

/* A scoped callback can designate static code whose environment is lent
   for this call alone. Check the uses of the bound parameter, including
   its address, before the ordinary checker treats the code as static.
   The permission applies to the operand itself, never a subexpression. */
static bool scoped_uses(Ownership *o, const Function *f, const CeTree *t, bool allowed) {
    unsigned k = kind(o,t);
    if (k == CE_K_Var) {
        CeEntity *v = named_variable(o,t);
        for (size_t i = 0; !allowed && v && i < f->nparameters; ++i)
            if (f->scoped_callbacks[i] && f->parameters[i] == v)
                return ce_own_fail(o,t,"scoped callback may only be tested, called or forwarded to a scoped parameter");
        return true;
    }
    if (k == CE_K_Call) {
        const CeTree *designator = invoked(o,t);
        if (!scoped_uses(o,f,designator,true)) return false;
        const CeTree *args = t->children[1];
        if (kind(o,args) != CE_K_Arguments) return true;
        CeEntity *callee = named_variable(o,designator);
        const Function *to = callee && callee->kind == CE_ENTITY_FUNCTION ?
            ce_own_function_named(o,callee->name) : NULL;
        const CeTree *list = args->children[0];
        for (size_t i = 0; i < list->len; ++i) {
            bool scoped = to && to->scoped_callbacks && i < to->entity->type->nparameters && to->scoped_callbacks[i];
            if (!scoped_uses(o,f,list->children[i],scoped)) return false;
        }
        return true;
    }
    for (size_t i = 0; i < t->len; ++i) {
        bool test = k == CE_K_Not || k == CE_K_And || k == CE_K_Or ||
            (i == 0 && (k == CE_K_If || k == CE_K_IfElse || k == CE_K_While || k == CE_K_Conditional));
        if (k == CE_K_Equal || k == CE_K_NotEqual) {
            const CeExpr *other = typed(o,t->children[1-i]);
            test = other && other->null_pointer;
        }
        if (!scoped_uses(o,f,t->children[i],test)) return false;
    }
    return true;
}

bool ce_own_function_body(Ownership *o, Function *f) {
    o->function = f;
    if (f->scoped_callbacks && !scoped_uses(o,f,f->body,false)) return false;
    o->nheap_buffers = 0;   /* root names are per function */
    o->noutputs = 0;        /* output-initialization facts are per function */
    if (ce_own_record_spec(o,f->entity->type->base) && !f->nresults)
        return ce_own_fail(o,f->body,"reference-record results require field result contracts");
    o->state = (State){.next=1,.reachable=true};
    o->objects = CE_FIRST_OBJECT;
    o->state.variables = ce_alloc(o->arena,o->sema->nentities*sizeof(*o->state.variables));
    memset(o->state.variables,0,o->sema->nentities*sizeof(*o->state.variables));
    append_loan(o,(Loan){.parent=SIZE_MAX,.range={0,0,ULLONG_MAX},.live=true});
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        CeEntity *e = o->sema->entities[i];
        if (e->kind == CE_ENTITY_OBJECT && e->scope == CE_SCOPE_FILE && object_read_only(e->type) &&
            (!ce_own_reference_record(e->type,0) || constant_pointers(e)))
            o->state.variables[e->id-1] = (Variable){.declared=true,.initialized=true,.immortal=true,.slot=0,
                .reference={.null=true,.via=SIZE_MAX}};
        if (o->statics[i]) o->state.variables[i] = (Variable){.declared=true,.initialized=true,.immortal=true,.slot=0,
            .reference=static_reference(false)};
    }
    for (size_t i = 0; f->global_effects && i < o->sema->nentities; ++i) if (f->global_effects[i]) {
        CeEntity *e = o->sema->entities[i]; Variable *v = &o->state.variables[e->id-1];
        *v = (Variable){.declared=true,.initialized=true,.reference={.null=true,.via=SIZE_MAX}};
        v->slot = root(o,ce_type_size(o->sema,e->type),true,"input",0);
        f->global_roots[i] = v->slot;
    }
    for (size_t i = 0; i < f->nparameters; ++i) {
        CeEntity *e = f->parameters[i]; Variable *v = &o->state.variables[e->id-1];
        *v = (Variable){.declared=true,.initialized=true,.parameter=true};
        v->reference.null = true; v->reference.via = SIZE_MAX;
        v->slot = root(o,ce_type_size(o->sema,e->type),!(e->type->qualifiers & CE_Q_CONST),"local",0);
        if (f->stores[i] == -4 && !f->slots[i])
            return ce_own_fail(o,e->declaration,"a checked growth names the buffer's allocator family: (grows INDEX FAMILY)");
        if (f->callbacks[i]) {
            v->reference = static_reference(f->nullable[i]); v->reference.callback = f->callbacks[i];
        } else if (f->reallocates[i]) {   /* the family's reallocation interface */
            v->reference = static_reference(false); v->reference.target = ce_own_reallocation(o,f->reallocates[i]);
        } else if (f->contexts[i]) {
            unsigned long long size = ce_type_size(o->sema,f->contexts[i]);
            size_t id = root(o,size,!read_only(e->type),"input",0);
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,size},id,true,false,false,0,0,0,NULL,NULL};
        } else if (f->elements[i]) {
            unsigned long long size = ce_type_size(o->sema,e->type->base);
            size_t id = element_root(o,size,!read_only(e->type));
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,size},id,true,false,false,0,0,0,NULL,NULL};
        } else if (f->opaques[i]) {
            unsigned long long size = ce_type_size(o->sema,e->type->base);
            if (!size) size = 1;
            size_t id = root(o,size,false,"input",0);
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,size},id,true,false,f->nullable[i],0,0,0,NULL,NULL};
        } else if (f->buffers[i]) {   /* a whole, possibly empty, buffer */
            size_t id = whole_root(o,!read_only(e->type));
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,1},id,true,false,f->nullable[i],0,0,0,NULL,NULL};
        } else if (pointer(e->type)) {
            unsigned long long size = ce_type_size(o->sema,e->type->base);
            if (!size) return ce_own_fail(o,e->declaration,"pointer parameter requires a complete pointee or a byte view");
            Footprint *fp = f->footprints && f->footprints[i].framed ? &f->footprints[i] : NULL;
            FILE *plan = o->plan;
            if (fp) o->plan = NULL;   /* a framed parameter's inputs in the plan are its parts */
            unsigned counted = ce_own_counted(o,e->type);
            bool writing = counted ? f->families[i] || f->unshared[i] : !read_only(e->type);
            size_t id = root(o,size,writing,f->families[i] ? "heap" : "input",f->families[i]);
            o->plan = plan;
            if (fp) {
                fp->roots = ce_alloc(o->arena,(fp->nparts ? fp->nparts : 1)*sizeof(*fp->roots));
                for (size_t k = 0; k < fp->nparts; ++k) {
                    fp->roots[k] = o->state.next++;
                    if (o->plan) fprintf(o->plan," (root %zu %llu %s input 0)\n",fp->roots[k],fp->parts[k].count,
                                         fp->parts[k].write ? "write" : "read");
                }
            }
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,size},id,true,false,f->nullable[i],f->families[i],f->families[i] ? e->id : 0,0,NULL,NULL};
            if (counted) {
                Loan *l = loan(o,id); l->counted = counted; l->write = f->unshared[i]; l->present = f->objects[i] == 2;
                v->reference.family = 0; v->reference.owner = 0; v->reference.authority = counted;
            }
        } else if (ce_own_view(o,e->type)) {
            View *span = ce_own_view(o,e->type);
            if (span->family || f->families[i])
                return ce_own_fail(o,e->declaration,"owned dynamic inputs need an allocation-extent contract");
            size_t id = whole_root(o,span->write);
            f->input_roots[i] = id;
            v->reference = (Reference){{id,0,1},id,true,false,false,0,0,0,NULL,NULL};
        }
        else if (!ce_own_record_spec(o,e->type) && ce_own_reference_record(e->type,0)) return ce_own_fail(o,e->declaration,"value parameter contains undeclared reference fields");
    }
    for (size_t i = 0; i < f->nfields; ++i) {
        FieldPart *part = &f->fields[i];
        StoredField *cell = interface_part_cell(o,f,i,f->body);
        if (!cell) return false;
        cell->part = (int)i;
        if (initializes_record(f,part->parameter)) {
            part->input = 0;
            cell->value.parameter = true;
            continue;
        }
        if (part->field->is_static) {
            cell->value.reference = static_reference(part->field->nullable);
            cell->value.reference.callback = part->field->callback;
        }
        else {
            /* A counted buffer the function does not take is a whole input:
               its elements are reached by the program's explicit guards. */
            bool buffer = part->field->counted && !part->owning;
            bool whole = ce_own_view(o,part->field->type) != NULL || buffer;
            unsigned long long size = whole || part->field->retained_rows ? 1 : ce_type_size(o->sema,part->field->type->base);
            if (part->field->opaque && !size) size = 1;
            if (!size) return ce_own_fail(o,f->body,"record field parameter needs a complete target type");
            size_t id = whole ? whole_root(o,part->writing) :
                root(o,size,part->writing,part->owning ? "heap" : "input",part->owning ? part->field->family : 0);
            part->input = id;
            if (part->field->retained_rows) loan(o,id)->rows = part->field->type->base;
            cell->value.reference = (Reference){{id,0,size},id,true,false,
                part->field->nullable && !whole_input_required(f,i),
                part->owning ? part->field->family : 0,part->owning ? cell->entity.id : 0,0,NULL,NULL};
            unsigned counted = ce_own_counted(o,part->field->type);
            if (counted) { Loan *l = loan(o,id); l->counted = counted; l->write = false; }
        }
        cell->value.initialized = true; cell->value.parameter = !part->owning;
        if (part->field->retained_rows) cell->count_separate = false;
    }
    f->originals = ce_alloc(o->arena,(f->nparameters+f->nfields+1)*sizeof(*f->originals));
    for (size_t i = 0; i < f->nparameters; ++i) f->originals[i] = o->state.variables[f->parameters[i]->id-1].reference;
    o->muted = true;   /* recording the interface reaches nothing */
    for (size_t i = 0; i < f->nfields; ++i) {
        StoredField *cell = interface_part_cell(o,f,i,f->body);
        if (!cell) { o->muted = false; return false; }
        f->originals[f->nparameters+i] = cell->value.reference;
    }
    o->muted = false;
    for (size_t i = 0; i < f->nposts; ++i)
        f->posts[i].allowed = f->posts[i].source == -3 ? (Reference){.family=f->posts[i].field->family} :
            f->posts[i].source == -4 ? (Reference){.null=true,.via=SIZE_MAX} :
            f->posts[i].source == -2 ? static_reference(true) : f->originals[f->posts[i].source];
    for (size_t i = 0; i < f->nresults; ++i)
        f->results[i].allowed = f->results[i].source < 0 ? static_reference(true) : f->originals[f->results[i].source];
    if (f->result_from >= 0) {
        f->allowed_result = o->state.variables[f->parameters[f->result_from]->id-1].reference;
        if (!narrow_result(o,f->body,&f->allowed_result,f->entity->type->parameters[f->result_from],f->result_path)) return false;
    }
    if (!block(o,f->body)) return false;
    if (o->state.reachable && o->state.nsuspensions)
        return ce_own_fail(o,f->body,"a buffer's storage was released or moved and not replaced before the function ends");
    if (o->state.reachable) {
        if (!ce_type_void(f->entity->type->base)) return ce_own_fail(o,f->body,"value function may reach its end without a result");
        for (size_t i = 0; i < f->nparameters; ++i)
            if (initializes_record(f,i) && !o->state.variables[f->parameters[i]->id-1].object_written)
                return ce_own_fail(o,f->body,"an output record must be initialized before the function ends");
        for (size_t i = 0; i < f->nparameters; ++i)
            if (f->stores[i] >= -2 && f->stores[i] != -1 && !o->state.variables[f->parameters[i]->id-1].output_initialized)
                return ce_own_fail(o,f->body,"output lifetime contract must be established on every fall-through path");
        if (!field_postconditions(o,f->body) || !cleanup(o,f->body,0)) return false;
    }
    return true;
}
