#define _POSIX_C_SOURCE 200809L
#include "ownership_internal.h"




void ce_own_collect_parameters(Ownership *o, const CeTree *t, Function *f) {
    if (kind(o,t) == CE_K_NamedParameter) {
        CeEntity *e = entity(o,ce_declarator_name(o->sema,t->children[1]));
        if (e && f->nparameters < f->entity->type->nparameters) f->parameters[f->nparameters++] = e;
        return;
    }
    for (size_t i = 0; i < t->len; ++i) ce_own_collect_parameters(o,t->children[i],f);
}

static void collect_calls(Ownership *o, const CeTree *t, bool *edges) {
    if (kind(o,t) == CE_K_Call) {
        CeEntity *callee = named_variable(o,t->children[0]);
        Function *f = callee && callee->kind == CE_ENTITY_FUNCTION ? ce_own_function_named(o,callee->name) : NULL;
        if (f) edges[(size_t)(f-o->functions)] = true;
    }
    for (size_t i = 0; i < t->len; ++i) collect_calls(o,t->children[i],edges);
}

bool ce_own_global_effects(Ownership *o) {
    bool any = false;
    for (size_t i = 0; i < o->sema->nentities; ++i) any |= o->global_owners[i].len != 0;
    if (!any) return true;
    size_t n = o->nfunctions;
    if (n && n > SIZE_MAX/n) return ce_own_fail(o,NULL,"global effect graph is too large");
    bool *edges = ce_alloc(o->arena,n*n*sizeof(*edges));
    memset(edges,0,n*n*sizeof(*edges));
    for (size_t i = 0; i < n; ++i) {
        edges[i*n+i] = true;
        if (o->functions[i].body) collect_calls(o,o->functions[i].body,edges+i*n);
    }
    for (size_t k = 0; k < n; ++k)
        for (size_t i = 0; i < n; ++i) if (edges[i*n+k])
            for (size_t j = 0; j < n; ++j) edges[i*n+j] |= edges[k*n+j];
    for (size_t i = 0; i < n; ++i) {
        Function *f = &o->functions[i];
        f->global_effects = ce_alloc(o->arena,o->sema->nentities*sizeof(*f->global_effects));
        memset(f->global_effects,0,o->sema->nentities*sizeof(*f->global_effects));
        for (size_t j = 0; j < o->sema->nentities; ++j) if (o->global_owners[j].len) {
            Function *owner = ce_own_function_named(o,o->global_owners[j]);
            f->global_effects[j] = edges[i*n+(size_t)(owner-o->functions)];
        }
    }
    return true;
}

/* Inline record/array paths stop at the reference field. Following that
   reference would require an additional lifetime contract for its target. */
bool ce_own_reference_field_path(Ownership *o, CeType *type, const CeAtom *path,
                                 FieldSpec **field, unsigned long long *offset) {
    *offset = 0; *field = NULL;
    if (!path || path->kind != CE_ATOM_LIST || !path->len)
        return ce_own_malformed(o,path ? path : o->declaration,"reference path must name a field");
    for (size_t i = 0; i < path->len; ++i) {
        const CeAtom *part = path->items[i];
        if (type->kind == CE_T_ARRAY) {
            size_t index;
            unsigned long long stride = ce_type_size(o->sema,type->base);
            if (!ce_own_natural(part,&index) || type->length < 0 || index >= (unsigned long long)type->length ||
                !stride || index > (ULLONG_MAX-*offset)/stride)
                return ce_own_malformed(o,part,"reference path array index is outside its declared extent");
            *offset += index*stride; type = type->base; continue;
        }
        if (part->kind != CE_ATOM_SYMBOL || !ce_type_record(type) || !type->tag || !type->tag->record)
            return ce_own_malformed(o,part,"reference path requires inline record members or constant array indices");
        CeMember *member = NULL;
        for (size_t j = 0; j < type->tag->record->nmembers; ++j)
            if (same(type->tag->record->members[j].name,part->text)) member = &type->tag->record->members[j];
        if (!member || member->bitfield || member->offset > ULLONG_MAX-*offset)
            return ce_own_malformed(o,part,"reference path member is absent or has no ordinary layout");
        *offset += member->offset;
        if (i+1 == path->len) *field = ce_own_field_spec(o,type,member->name);
        type = member->type;
    }
    return *field != NULL || ce_own_malformed(o,path,"reference path must end at a declared pointer or whole-view field");
}

CeType *ce_own_parameter_record_type(const Function *f, size_t parameter) {
    CeType *type = f->entity->type->parameters[parameter];
    return f->contexts[parameter] ? f->contexts[parameter] : pointer(type) ? type->base : type;
}

static bool field_expands_pointee(const Function *f, size_t parameter, int through, const FieldSpec *spec) {
    if (!spec) return false;
    bool expand = spec->pointee;
    if (through < 0) {
        for (size_t j = 0; j < f->npointees; ++j)
            expand |= f->pointees[j].parameter == parameter && f->pointees[j].field == spec;
        for (size_t j = 0; j < f->nupdate_pointees; ++j)
            expand |= f->update_pointees[j].parameter == parameter && f->update_pointees[j].field == spec;
    }
    return expand;
}

bool ce_own_find_field_part(const Function *f, size_t parameter, int through,
                            unsigned long long offset, const FieldSpec *field, size_t *out) {
    for (size_t k = 0; k < f->nfields; ++k)
        if (f->fields[k].parameter == parameter && f->fields[k].through == through &&
            f->fields[k].offset == offset && f->fields[k].field == field) {
            *out = k;
            return true;
        }
    return false;
}

bool ce_own_resolve_field_part(Ownership *o, Function *f, size_t parameter,
                               const CeAtom *path, bool allow_pointer, size_t *part_out) {
    CeType *type = ce_own_parameter_record_type(f,parameter);
    int through = -1;
    unsigned long long offset = 0;
    if (!path || path->kind != CE_ATOM_LIST || !path->len)
        return ce_own_fail(o,f->body,"field postcondition path must name a field");
    for (size_t i = 0; i < path->len; ++i) {
        const CeAtom *part = path->items[i];
        if (type->kind == CE_T_ARRAY) {
            size_t index;
            unsigned long long stride = ce_type_size(o->sema,type->base);
            if (!ce_own_natural(part,&index) || type->length < 0 || index >= (unsigned long long)type->length ||
                !stride || index > (ULLONG_MAX-offset)/stride)
                return ce_own_fail(o,f->body,"field postcondition array index is outside its declared extent");
            offset += index*stride; type = type->base; continue;
        }
        if (part->kind != CE_ATOM_SYMBOL || !ce_type_record(type) || !type->tag || !type->tag->record)
            return ce_own_fail(o,f->body,"field postcondition path requires ordinary record members");
        CeMember *member = NULL;
        for (size_t j = 0; j < type->tag->record->nmembers; ++j)
            if (same(type->tag->record->members[j].name,part->text)) member = &type->tag->record->members[j];
        if (!member || member->bitfield || member->offset > ULLONG_MAX-offset)
            return ce_own_fail(o,f->body,"field postcondition member is absent or has no ordinary layout");
        offset += member->offset;
        FieldSpec *spec = ce_own_field_spec(o,type,member->name);
        if (i+1 == path->len) {
            if (spec && ce_own_find_field_part(f,parameter,through,offset,spec,part_out)) return true;
            return ce_own_fail(o,f->body,"field postcondition is absent from the parameter interface");
        }
        if (pointer(member->type)) {
            size_t parent = 0;
            if (!allow_pointer || !field_expands_pointee(f,parameter,through,spec) ||
                !ce_type_record(member->type->base) ||
                !ce_own_find_field_part(f,parameter,through,offset,spec,&parent))
                return ce_own_fail(o,f->body,"field postcondition crosses a pointer absent from the parameter interface");
            through = (int)parent;
            offset = 0;
            type = member->type->base;
        } else type = member->type;
    }
    return ce_own_fail(o,f->body,"field postcondition is absent from the parameter interface");
}

/* A field path in a function interface may cross a pointer field only when
   that field is declared as a pointee for this parameter.  Offsets after a
   pointer crossing are relative to the pointed-to record, as FieldPart is. */
static bool interface_field_path(Ownership *o, Function *f, size_t parameter,
                                 const CeAtom *path, FieldSpec **field,
                                 unsigned long long *offset) {
    CeType *type = ce_own_parameter_record_type(f,parameter);
    bool crossed = false;
    *field = NULL; *offset = 0;
    if (!path || path->kind != CE_ATOM_LIST || !path->len)
        return ce_own_malformed(o,path ? path : f->spec,"interface field path must name a field");
    for (size_t i = 0; i < path->len; ++i) {
        const CeAtom *name = path->items[i];
        if (type->kind == CE_T_ARRAY) {
            size_t index;
            unsigned long long stride = ce_type_size(o->sema,type->base);
            if (!ce_own_natural(name,&index) || type->length < 0 || index >= (unsigned long long)type->length ||
                !stride || index > (ULLONG_MAX-*offset)/stride)
                return ce_own_malformed(o,name,"interface field path array index is outside its declared extent");
            *offset += index*stride; type = type->base; continue;
        }
        if (name->kind != CE_ATOM_SYMBOL || !ce_type_record(type) || !type->tag || !type->tag->record)
            return ce_own_malformed(o,name,"interface field path requires ordinary record members");
        CeMember *member = NULL;
        for (size_t j = 0; j < type->tag->record->nmembers; ++j)
            if (same(type->tag->record->members[j].name,name->text)) member = &type->tag->record->members[j];
        if (!member || member->bitfield || member->offset > ULLONG_MAX-*offset)
            return ce_own_malformed(o,name,"interface field path member is absent or has no ordinary layout");
        *offset += member->offset;
        FieldSpec *spec = ce_own_field_spec(o,type,member->name);
        if (i+1 == path->len) {
            *field = spec;
            return spec != NULL || ce_own_malformed(o,path,"interface field path must end at a declared reference field");
        }
        if (pointer(member->type)) {
            if (!field_expands_pointee(f,parameter,crossed ? 0 : -1,spec) || !ce_type_record(member->type->base))
                return ce_own_malformed(o,name,"interface field path crosses a pointer without a pointee contract");
            type = member->type->base;
            *offset = 0;
            crossed = true;
        } else type = member->type;
    }
    return false;
}

static bool append_field_post(Ownership *o, Function *f, const CeAtom *site,
                              size_t parameter, FieldSpec *field, unsigned long long offset,
                              const CeAtom *target_path, int source, const CeAtom *source_path,
                              bool preserve) {
    FieldPost **items = parameter == SIZE_MAX ? &f->results : &f->posts;
    size_t *count = parameter == SIZE_MAX ? &f->nresults : &f->nposts;
    for (size_t i = 0; i < *count; ++i) {
        if (parameter == SIZE_MAX) {
            if ((*items)[i].offset == offset)
                return ce_own_malformed(o,site,"duplicate field postcondition for the same field");
        } else if ((*items)[i].parameter == parameter &&
                   (*items)[i].target_path && target_path &&
                   ce_atom_equal((*items)[i].target_path,target_path)) {
            return ce_own_malformed(o,site,"duplicate field postcondition for the same field");
        }
    }
    FieldPost *posts = ce_alloc(o->arena,(*count+1)*sizeof(*posts));
    if (*count) memcpy(posts,*items,*count*sizeof(*posts));
    posts[(*count)++] = (FieldPost){.parameter=parameter,.field=field,.source=source,
        .offset=offset,.target_path=target_path,.source_path=source_path,.site=site,.preserve=preserve};
    *items = posts;
    return true;
}

bool ce_own_resolve_post_origin(Ownership *o, Function *f, FieldPost *post) {
    if (!post->source_path) {
        if (post->source >= (int)f->entity->type->nparameters)
            return (size_t)post->source < f->entity->type->nparameters + f->nfields &&
                ce_own_whole_destination(o,f,post);
        if (post->source >= 0 && f->families[post->source])
            return ce_own_fail(o,f->body,"borrowed record result cannot retain a consumed owning input");
        if (post->source >= 0 && (ce_own_view(o,post->field->type) != NULL) !=
            (ce_own_view(o,f->entity->type->parameters[post->source]) != NULL))
            return ce_own_fail(o,f->body,"a whole-view result must retain a whole-view input");
        if (post->source >= 0 && ce_own_view(o,post->field->type) &&
            !ce_own_view_origin_compatible(o,post->field->type,f->entity->type->parameters[post->source]))
            return ce_own_fail(o,f->body,"whole-view result has incompatible elements or access rights");
        if (post->source < 0 && ce_own_view(o,post->field->type))
            return ce_own_fail(o,f->body,"whole-view results require an explicit input extent");
        return ce_own_whole_destination(o,f,post);
    }
    FieldSpec *field; unsigned long long offset; size_t k = 0;
    if (!ce_own_reference_field_path(o,ce_own_parameter_record_type(f,(size_t)post->source),
                              post->source_path,&field,&offset)) return false;
    if (ce_own_find_field_part(f,(size_t)post->source,-1,offset,field,&k)) {
        if (f->fields[k].owning) return ce_own_fail(o,f->body,"stored reference cannot outlive a consumed input field");
        if ((ce_own_view(o,post->field->type) != NULL) != (ce_own_view(o,field->type) != NULL))
            return ce_own_fail(o,f->body,"a whole-view field result must retain a whole-view origin");
        if (ce_own_view(o,post->field->type) && !ce_own_view_origin_compatible(o,post->field->type,field->type))
            return ce_own_fail(o,f->body,"whole-view field result has incompatible elements or access rights");
        post->source = field->is_static ? -2 : (int)(f->entity->type->nparameters+k);
        return ce_own_whole_destination(o,f,post);
    }
    return ce_own_fail(o,f->body,"stored reference origin is absent from the parameter interface");
}

bool ce_own_complete_record_result(Ownership *o, Function *f, CeType *type, unsigned long long offset) {
    if (type->kind == CE_T_ARRAY) {
        unsigned long long stride = ce_type_size(o->sema,type->base);
        if (type->length < 0 || !stride) return ce_own_fail(o,f->body,"result array requires a complete extent");
        for (unsigned long long i = 0; i < (unsigned long long)type->length; ++i) {
            if (i > (ULLONG_MAX-offset)/stride) return ce_own_fail(o,f->body,"result array offset overflows");
            if (!ce_own_complete_record_result(o,f,type->base,offset+i*stride)) return false;
        }
        return true;
    }
    if (!ce_type_record(type) || !ce_own_record_spec(o,type))
        return !ce_own_reference_record(type,0) || ce_own_fail(o,f->body,"nested result record requires declared field contracts");
    for (size_t i = 0; i < type->tag->record->nmembers; ++i) {
        CeMember *member = &type->tag->record->members[i];
        if (member->offset > ULLONG_MAX-offset) return ce_own_fail(o,f->body,"result member offset overflows");
        if (ce_own_reference_type(o,member->type)) {
            bool found = false;
            for (size_t j = 0; j < f->nresults; ++j)
                found |= f->results[j].offset == offset+member->offset;
            if (!found) return ce_own_fail(o,f->body,"returns-record must specify every reference field");
        } else if (ce_own_reference_record(member->type,0) &&
                   !ce_own_complete_record_result(o,f,member->type,offset+member->offset)) return false;
    }
    return true;
}


unsigned char ce_own_result_is(const CeAtom *word) {
    return symbol(word,"object") ? CE_IS_OBJECT : symbol(word,"uncounted") ? CE_IS_UNCOUNTED : 0;
}

/* Resolve a declaration after the ordinary field contracts and handoffs.
   The same indices feed the body checker and the portable signature. */
static bool arena_input(Ownership *o, const Function *f, size_t i) {
    const CeType *type = f->entity->type->parameters[i];
    Capability *handle = pointer(type) ? ce_own_capability(o,type->base) : NULL;
    return pointer(type) && !read_only(type) && !f->nullable[i] && !f->families[i] &&
        f->stores[i] == -1 && !f->initializes[i] && !f->buffers[i] && !f->elements[i] &&
        !f->opaques[i] && !f->contexts[i] && !f->shallow[i] &&
        (ce_own_plain_elements(o,type->base) ||
         (handle && !handle->counted && ce_type_complete(type->base) && ce_type_size(o->sema,type->base)));
}

static bool retain_source(Ownership *o, Function *f, Retention *r, size_t input,
                          unsigned char mode, const CeAtom *site) {
    const CeType *ft = f->entity->type;
    size_t n = ft->nparameters;
    const FieldPart *part = input < n ? NULL : &f->fields[input-n];
    CeType *type = part ? part->field->type : ft->parameters[input];
    if (part && initializes_record(f,part->parameter))
        return ce_own_malformed(o,site,"retained borrow cannot name a field of an uninitialized output");
    if ((mode == RETAIN_BORROW && (part ? part->owning : f->families[input] != 0)) ||
        (!part && input == 0 && f->release_family))
        return ce_own_malformed(o,site,"retained borrow cannot name a consumed owner");
    if (ce_own_counted(o,type))
        return ce_own_malformed(o,site,"a counted share needs a share of its own to survive the call");
    if (part ? part->field->callback != NULL : f->callbacks[input] || f->reallocates[input] ||
        f->initializes[input] || f->stores[input] != -1)
        return ce_own_malformed(o,site,"retained origin must name a borrowed input, not a callback or output");
    if (!ce_own_reference_type(o,type) || (pointer(type) && type->base->kind == CE_T_FUNCTION))
        return ce_own_malformed(o,site,"retained origin must be a pointer, view or declared reference field");
    r->origins[input] |= mode;
    return true;
}

static bool resolve_retention(Ownership *o, Function *f, Retention *r, CeType *owner) {
    const CeAtom *spec = r->declaration;
    if (!spec) return true;
    if (!head(spec,"retains") || spec->len < 2)
        return ce_own_malformed(o,spec,"retains requires at least one borrowed origin");
    if (ce_own_counted(o,owner))
        return ce_own_malformed(o,spec,"retains requires a unique owner, not a counted share");
    CeType *ft = f->entity->type;
    size_t n = ft->nparameters, count = n + f->nfields;
    r->origins = ce_alloc(o->arena,count ? count : 1);
    memset(r->origins,0,count);
    for (size_t j = 1; j < spec->len; ++j) {
        const CeAtom *item = spec->items[j];
        unsigned char mode = head(item,"borrow") ? RETAIN_BORROW : head(item,"inherits") ? RETAIN_INHERIT :
                             head(item,"in") ? RETAIN_REGION : 0;
        size_t i;
        if (!mode || item->len < 2 || !ce_own_natural(item->items[1],&i) || i >= n)
            return ce_own_malformed(o,item,"retains expects (borrow INPUT [FIELD ...]), (inherits INPUT [FIELD ...]) or (in ARENA)");
        for (size_t k = 1; k < j; ++k)
            if (ce_atom_equal(item,spec->items[k]))
                return ce_own_malformed(o,item,"duplicate retained origin");
        if (mode == RETAIN_REGION) {
            if (item->len != 2 || !arena_input(o,f,i))
                return ce_own_malformed(o,item,"a retained allocation needs one writable arena handle");
            if (!f->preserved_regions) {
                f->preserved_regions = ce_alloc(o->arena,n*sizeof(*f->preserved_regions));
                memset(f->preserved_regions,0,n*sizeof(*f->preserved_regions));
            }
            f->preserved_regions[i] = true;
            r->origins[i] |= mode;
            continue;
        }
        size_t part = SIZE_MAX;
        if (item->len > 2) {
            CeAtom path = {.kind=CE_ATOM_LIST,.items=item->items+2,.len=item->len-2,.offset=item->offset};
            if (!ce_own_resolve_field_part(o,f,i,&path,true,&part)) return false;
            if (!retain_source(o,f,r,n+part,mode,item)) return false;
        } else if (ce_own_reference_type(o,ft->parameters[i])) {
            if (!retain_source(o,f,r,i,mode,item)) return false;
        } else if (!ce_own_record_spec(o,ft->parameters[i]) || mode != RETAIN_BORROW) {
            return ce_own_malformed(o,item,"retained origin requires a pointer, view or reference record");
        }
        /* A pointer to a record keeps its storage and the parts it can
           reach. A record passed by value lends only the referents. */
        if (mode == RETAIN_BORROW) {
            bool found = part != SIZE_MAX || ce_own_reference_type(o,ft->parameters[i]);
            for (size_t k = 0; k < f->nfields; ++k) {
                if (f->fields[k].parameter != i || k == part) continue;
                if (part != SIZE_MAX) {
                    int parent = f->fields[k].through;
                    while (parent >= 0 && (size_t)parent != part) parent = f->fields[parent].through;
                    if (parent < 0) continue;
                }
                if (f->fields[k].field->is_static) continue;
                if (!retain_source(o,f,r,n+k,mode,item)) return false;
                found = true;
            }
            if (!found) return ce_own_malformed(o,item,"record contains no retained origin");
        }
    }
    o->related = f->related = true;
    return true;
}

bool ce_own_resolve_retention(Ownership *o, Function *f) {
    const CeType *ft = f->entity->type;
    for (size_t i = 0; i < ft->nparameters; ++i) {
        if (!f->initializes[i] || !ce_own_record_spec(o,ft->parameters[i]->base)) continue;
        if (!initializes_record(f,i) || f->initializes[i] != 1 || f->families[i] || f->nullable[i] ||
            f->takes_records[i] || f->updates_records[i] || f->stores[i] != -1)
            return ce_own_malformed(o,f->spec,"initializing a reference record requires a complete unconditional stores-record output");
        for (size_t k = 0; k < f->nfields; ++k)
            if (f->fields[k].parameter == i && f->fields[k].through >= 0)
                return ce_own_malformed(o,f->spec,"an uninitialized output cannot lend a pointee's fields");
        for (size_t k = 0; k < f->nposts; ++k)
            if (f->posts[k].parameter == i && f->posts[k].source != -3)
                return ce_own_malformed(o,f->spec,"an initialized owner record requires owning postconditions");
        o->related = f->related = true;
    }
    if (!resolve_retention(o,f,&f->retention,f->entity->type->base)) return false;
    for (size_t i = 0; i < f->nfields; ++i)
        if (f->fields[i].field->retained_rows) f->related = true;
    for (size_t i = 0; i < f->nresults + f->nposts; ++i) {
        FieldPost *p = i < f->nresults ? &f->results[i] : &f->posts[i-f->nresults];
        if (p->field->retained_rows && p->source == -3 && !p->retention.declaration)
            return ce_own_malformed(o,p->site ? p->site : f->spec,"an owned array of borrowed records must declare the origins it retains");
        if (!resolve_retention(o,f,&p->retention,p->field->type)) return false;
    }
    return true;
}

bool ce_own_signature(Ownership *o, Function *f, const CeAtom *spec) {
    f->spec = spec;
    for (size_t i = 2; i < spec->len; ++i) {
        const CeAtom *part = spec->items[i];
        if (head(part,"despite-types") && part->len == 1 && i == 2) {   /* the declaration states it wrongly */
            for (size_t j = 0; j < f->entity->type->nparameters; ++j) if (f->typed[j]) {
                f->modes[j] = 1; f->families[j] = 0; f->unshared[j] = f->typed[j] = false;
            }
            if (f->result_typed) { f->result_family = 0; f->result_from = -1; f->result_typed = false; }
            continue;
        }
        if (head(part,"calls") && (part->len == 3 || part->len == 4)) {
            size_t index;
            Callback *callback = part->items[2]->kind == CE_ATOM_SYMBOL ? ce_own_callback_named(o,part->items[2]->text) : NULL;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters || !callback || f->callbacks[index] ||
                !ce_type_compatible(o->sema,f->entity->type->parameters[index],callback->type))
                return ce_own_malformed(o,part,"calls requires a function-pointer parameter and matching callback declaration");
            f->callbacks[index] = callback;
            if (part->len == 4) {
                if (!symbol(part->items[3],"scoped"))
                    return ce_own_malformed(o,part,"calls takes only scoped after the callback name");
                if (!f->scoped_callbacks)
                    f->scoped_callbacks = ce_alloc(o->arena,f->entity->type->nparameters*sizeof(bool));
                f->scoped_callbacks[index] = true;
            }
        } else if (head(part,"obligation") && part->len == 2 && part->items[1]->kind == CE_ATOM_TEXT && part->items[1]->text.len) {
            if (f->obligation.len) return ce_own_malformed(o,part,"duplicate foreign obligation");
            f->obligation = part->items[1]->text;
        } else if (head(part,"variadic-read") && part->len == 1) {
            if (f->variadic_read || !f->entity->type->variadic)
                return ce_own_malformed(o,part,"variadic-read requires one variadic function contract");
            f->variadic_read = true;
        }
        else if (head(part,"retains")) {
            if (f->retention.declaration)
                return ce_own_malformed(o,part,"duplicate retains clause for one owner");
            f->retention.declaration = part;
        } else if (head(part,"returns-in") || head(part,"returns-mark") || head(part,"rewind")) {
            RegionOperation operation = head(part,"returns-in") ? REGION_ALLOCATE :
                head(part,"returns-mark") ? REGION_MARK : REGION_REWIND;
            bool optional = operation == REGION_ALLOCATE && part->len == 3 && symbol(part->items[2],"nullable");
            if (f->region || !f->foreign || part->len != (operation == REGION_REWIND || optional ? 3u : 2u) ||
                !ce_own_natural(part->items[1],&f->arena_parameter) ||
                f->arena_parameter >= f->entity->type->nparameters)
                return ce_own_malformed(o,part,"a region operation requires one foreign contract and its arena parameter");
            if (operation == REGION_REWIND &&
                (!ce_own_natural(part->items[2],&f->mark_parameter) || f->mark_parameter >= f->entity->type->nparameters))
                return ce_own_malformed(o,part,"rewind requires the arena and its mark");
            f->region = operation;
            if (optional) f->result_nullable = true;
            o->related = f->related = true;
        } else if (head(part,"returns-static") && (part->len == 1 || (part->len == 2 && symbol(part->items[1],"nullable")))) {
            if (!pointer(f->entity->type->base) || f->result_static || f->result_from >= 0 || f->result_family)
                return ce_own_malformed(o,part,"duplicate, conflicting or non-pointer result contract");
            f->result_static = true; f->result_nullable = part->len == 2;
        } else if (head(part,"returns-own") && part->len >= 2 && part->len <= 4 && part->items[1]->kind == CE_ATOM_SYMBOL) {
            unsigned family = ce_own_family(o,part->items[1]->text);
            bool unshared = part->len > 2 && symbol(part->items[part->len-1],"unshared");
            unsigned char is = part->len > 2 ? ce_own_result_is(part->items[part->len-1]) : 0;
            size_t facts = part->len-2-(unshared || is);
            if (facts > 1 || (facts && !symbol(part->items[2],"nullable")) || (is && facts) ||
                ((unshared || is) && !ce_own_counted(o,f->entity->type->base)))
                return ce_own_malformed(o,part,"returns-own takes a family, then nullable, then unshared, object or uncounted for a counted object");
            if (!pointer(f->entity->type->base) || f->result_static || f->result_from >= 0 ||
                (f->result_family && !(f->result_typed && f->result_family == family)))
                return ce_own_malformed(o,part,"duplicate, conflicting or non-pointer result contract");
            f->result_family = family; f->result_typed = false;
            f->result_nullable = facts != 0; f->result_unshared = unshared; f->result_is = unshared && !facts ? CE_IS_OBJECT : is;
        } else if (head(part,"owns") && part->len == 3) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !ce_own_reference_type(o,f->entity->type->parameters[index]) || part->items[2]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,part,"owns requires a pointer parameter index and allocator family");
            if (f->typed[index] && f->families[index] == ce_own_family(o,part->items[2]->text)) f->typed[index] = false;
            else if (f->families[index] || f->typed[index]) return ce_own_malformed(o,part,"duplicate or conflicting owner parameter contract");
            if (f->buffers[index]) return ce_own_malformed(o,part,"an owned buffer parameter needs an allocation-extent contract");
            f->modes[index] = 2; f->families[index] = ce_own_family(o,part->items[2]->text);
            View *v = ce_own_view(o,f->entity->type->parameters[index]);
            if (v && v->family != f->families[index]) return ce_own_malformed(o,part,"owned view parameter has a different allocation family");
        } else if ((head(part,"unshared") || head(part,"reads")) && part->len == 2) {
            size_t index; bool alone = head(part,"unshared");
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !ce_own_counted(o,f->entity->type->parameters[index]) || f->families[index])
                return ce_own_malformed(o,part,"unshared and reads name a borrowed parameter that points to a counted object");
            if (alone && f->typed[index] && f->unshared[index]) { f->typed[index] = false; continue; }
            if (f->unshared[index] || f->reads[index]) return ce_own_malformed(o,part,"duplicate or conflicting borrow contract");
            if (alone) f->unshared[index] = true; else f->reads[index] = true;
        } else if (head(part,"shares") && (part->len == 3 || part->len == 4)) {
            size_t index, many = 0; CeType *ft = f->entity->type;
            if (!ce_own_natural(part->items[1],&index) || index >= ft->nparameters || part->items[2]->kind != CE_ATOM_SYMBOL ||
                !ce_own_counted(o,ft->parameters[index]) ||
                ce_own_counted(o,ft->parameters[index]) != ce_own_family(o,part->items[2]->text) ||
                (part->len == 4 && (!ce_own_natural(part->items[3],&many) || many >= ft->nparameters ||
                                    !ce_type_integer(ft->parameters[many]))))
                return ce_own_malformed(o,part,"shares names a parameter that points to a counted object, its family, and optionally the parameter that counts the shares");
            if (f->shares[index] || f->families[index] || f->unshared[index] || f->reads[index])
                return ce_own_malformed(o,part,"duplicate or conflicting share contract");
            f->shares[index] = ce_own_family(o,part->items[2]->text);
            if (part->len == 4) f->share_counts[index] = (int)many;
        } else if (head(part,"tests") && part->len == 3) {
            size_t index;
            unsigned char fact = symbol(part->items[2],"uncounted") ? CE_TEST_UNCOUNTED :
                symbol(part->items[2],"unshared") ? CE_TEST_UNSHARED : 0;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters || !fact || f->tests[index] ||
                !ce_own_counted(o,f->entity->type->parameters[index]) || !ce_type_scalar(f->entity->type->base))
                return ce_own_malformed(o,part,"tests names a parameter that points to a counted object and one fact: uncounted or unshared");
            f->tests[index] = fact;
        } else if (head(part,"object") && (part->len == 2 || (part->len == 3 && symbol(part->items[2],"known")))) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters || f->objects[index] ||
                !ce_own_counted(o,f->entity->type->parameters[index]))
                return ce_own_malformed(o,part,"object names a parameter that points to a counted object");
            f->objects[index] = (unsigned char)(part->len-1);
        } else if (head(part,"returns-borrow") && part->len >= 2) {
            if (f->result_typed && !f->result_family) f->result_from = -1;   /* its type names the same origin, or none */
            f->result_typed = false;
            if (!ce_own_reference_type(o,f->entity->type->base) || f->result_static || f->result_from >= 0 || f->result_family)
                return ce_own_malformed(o,part,"duplicate, conflicting or non-pointer result contract");
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !ce_own_reference_type(o,f->entity->type->parameters[index])) return ce_own_malformed(o,part,"invalid borrowed-result parameter");
            f->result_from = (int)index;
            size_t n = part->len-2;
            if (n && symbol(part->items[part->len-1],"nullable")) { f->result_nullable = true; --n; }
            if (ce_own_view(o,f->entity->type->parameters[index]) &&
                (!ce_own_view(o,f->entity->type->base) || n || f->result_nullable))
                return ce_own_malformed(o,part,"whole-view result requires the complete nonnullable input view");
            if (ce_own_view(o,f->entity->type->parameters[index]) &&
                !ce_own_view_origin_compatible(o,f->entity->type->base,f->entity->type->parameters[index]))
                return ce_own_malformed(o,part,"whole-view result has incompatible elements or access rights");
            CeAtom *path = ce_alloc(o->arena,sizeof(*path));
            *path = (CeAtom){.kind=CE_ATOM_LIST,.items=part->items+2,.len=n}; f->result_path = path;
        } else if (head(part,"stores") && part->len == 3) {
            size_t index, source;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || !pointer(f->entity->type->parameters[index]->base))
                return ce_own_malformed(o,part,"stores requires a pointer-to-pointer parameter");
            if (f->stores[index] != -1) return ce_own_malformed(o,part,"duplicate or conflicting pointer lifetime effect");
            if (symbol(part->items[2],"static")) f->stores[index] = -2;
            else if (ce_own_natural(part->items[2],&source) && source < f->entity->type->nparameters && pointer(f->entity->type->parameters[source]))
                f->stores[index] = (int)source;
            else if (head(part->items[2],"borrow") && part->items[2]->len > 2 &&
                ce_own_natural(part->items[2]->items[1],&source) && source < f->entity->type->nparameters &&
                pointer(f->entity->type->parameters[source])) {
                CeAtom *path = ce_alloc(o->arena,sizeof(*path));
                *path = (CeAtom){.kind=CE_ATOM_LIST,.items=part->items[2]->items+2,
                    .len=part->items[2]->len-2,.offset=part->items[2]->offset};
                f->stores[index] = (int)source; f->store_paths[index] = path;
            } else return ce_own_malformed(o,part,"stores requires static, a pointer input index, or borrow with an input field path");
        } else if (head(part,"preserves") && part->len == 2) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || !pointer(f->entity->type->parameters[index]->base))
                return ce_own_malformed(o,part,"preserves requires a pointer-to-pointer parameter index");
            if (f->stores[index] != -1) return ce_own_malformed(o,part,"duplicate or conflicting pointer lifetime effect");
            f->stores[index] = -3;
        } else if (head(part,"grows") && (part->len == 2 || part->len == 3)) {
            /* The slot holds a counted buffer field; the callee may move the
               buffer to a larger allocation of the same family.  Naming the
               family lets a body be checked: it sees the slot as a record of
               one counted field of that family. */
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || !pointer(f->entity->type->parameters[index]->base) ||
                read_only(f->entity->type->parameters[index]))
                return ce_own_malformed(o,part,"grows requires an exclusive pointer-to-pointer parameter index");
            if (f->stores[index] != -1) return ce_own_malformed(o,part,"duplicate or conflicting pointer lifetime effect");
            f->stores[index] = -4;
            if (part->len == 3) {
                CeType *slot = f->entity->type->parameters[index]->base;
                if (part->items[2]->kind != CE_ATOM_SYMBOL)
                    return ce_own_malformed(o,part,"grows names the buffer's allocator family");
                if (read_only(slot) || !ce_own_plain_elements(o,slot->base))
                    return ce_own_malformed(o,part,"a grown buffer holds writable plain-data elements");
                FieldSpec *spec = ce_alloc(o->arena,sizeof(*spec));
                *spec = (FieldSpec){.name=part->items[0]->text,.type=slot,.write=true,.nullable=true,.counted=true,
                    .family=ce_own_family(o,part->items[2]->text)};
                f->slots[index] = spec;
            }
        } else if (head(part,"reallocates") && part->len == 3) {
            /* The parameter is the family's reallocation interface, (resize
               NAME): a call through it is a call to NAME. */
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                part->items[2]->kind != CE_ATOM_SYMBOL || !pointer(f->entity->type->parameters[index]) ||
                f->entity->type->parameters[index]->base->kind != CE_T_FUNCTION)
                return ce_own_malformed(o,part,"reallocates requires a function-pointer parameter index and an allocator family");
            if (f->reallocates[index] || f->callbacks[index])
                return ce_own_malformed(o,part,"duplicate or conflicting function-pointer contract");
            f->reallocates[index] = ce_own_family(o,part->items[2]->text);
        } else if (head(part,"initializes") && (part->len == 2 || part->len == 3)) {
            /* An output written before return. A reference record additionally
               requires complete field postconditions, resolved below. */
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || read_only(f->entity->type->parameters[index]) ||
                pointer(f->entity->type->parameters[index]->base) ||
                (!ce_own_plain_elements(o,f->entity->type->parameters[index]->base) &&
                 !ce_own_record_spec(o,f->entity->type->parameters[index]->base)))
                return ce_own_malformed(o,part,"initializes requires a parameter that points to writable plain data");
            if (part->len == 3 && !(part->items[2]->kind == CE_ATOM_SYMBOL && ce_is(part->items[2]->text,"when-true")))
                return ce_own_malformed(o,part,"initializes takes when-true or nothing after the index");
            if (f->initializes[index] || f->stores[index] != -1 || f->slots[index])
                return ce_own_malformed(o,part,"duplicate or conflicting output contract");
            f->initializes[index] = part->len == 3 ? 2 : 1;
        } else if (head(part,"buffer") && part->len == 2) {
            size_t index;
            /* void: a buffer of bytes, as memset and memcmp take */
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || ce_own_view(o,f->entity->type->parameters[index]) ||
                !(ce_type_void(f->entity->type->parameters[index]->base) ||
                  ce_own_plain_elements(o,f->entity->type->parameters[index]->base)))
                return ce_own_malformed(o,part,"buffer requires a pointer parameter to plain-data elements");
            /* A whole input may also be nullable, for the ordinary C
               (NULL, 0) representation of an empty span. */
            if (f->buffers[index] || f->families[index] || f->callbacks[index])
                return ce_own_malformed(o,part,"duplicate or conflicting buffer parameter contract");
            f->buffers[index] = true;
        } else if (head(part,"element") && part->len == 2) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || ce_own_view(o,f->entity->type->parameters[index]) ||
                !ce_own_plain_elements(o,f->entity->type->parameters[index]->base))
                return ce_own_malformed(o,part,"element requires a pointer parameter to one complete plain-data object");
            if (f->elements[index]) return ce_own_malformed(o,part,"duplicate element parameter contract");
            f->elements[index] = true;
        } else if (head(part,"opaque") && part->len == 2) {
            size_t index;
            CeType *type;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) ||
                !(type = f->entity->type->parameters[index]->base) ||
                !(ce_type_void(type) || (ce_type_record(type) && ce_type_complete(type) &&
                  ce_type_size(o->sema,type) && ce_own_reference_record(type,0) && !ce_own_record_spec(o,type))))
                return ce_own_malformed(o,part,"opaque requires void pointer context or a complete native record with private reference fields");
            if (f->opaques[index]) return ce_own_malformed(o,part,"duplicate opaque parameter contract");
            f->opaques[index] = true;
        } else if (head(part,"shallow") && part->len == 2) {
            size_t index;
            CeType *type;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) ||
                !(type = f->entity->type->parameters[index]->base) ||
                !ce_type_record(type) || !ce_type_complete(type) || !ce_own_record_spec(o,type))
                return ce_own_malformed(o,part,"shallow requires a pointer to one complete declared reference record");
            if (f->shallow[index]) return ce_own_malformed(o,part,"duplicate shallow parameter contract");
            f->shallow[index] = true;
        } else if (head(part,"context") && part->len == 3) {
            size_t index;
            CeEntity *named = part->items[2]->kind == CE_ATOM_SYMBOL ? ce_own_typedef_named(o,part->items[2]->text) : NULL;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) ||
                !ce_type_void(f->entity->type->parameters[index]->base) || !named ||
                !ce_type_record(named->type) || !ce_type_complete(named->type) ||
                !ce_type_size(o->sema,named->type))
                return ce_own_malformed(o,part,"context requires a void-pointer parameter and complete record typedef");
            if (f->contexts[index]) return ce_own_malformed(o,part,"duplicate context parameter contract");
            f->contexts[index] = named->type;
        } else if (head(part,"nullable") && part->len == 2) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || f->nullable[index])
                return ce_own_malformed(o,part,"nullable requires a distinct pointer parameter index");
            f->nullable[index] = true;
        } else if (head(part,"pointee") && part->len == 3) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || part->items[2]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,part,"pointee requires a record pointer parameter index and pointer field name");
            CeType *record = f->contexts[index] ? f->contexts[index] : f->entity->type->parameters[index]->base;
            FieldSpec *field = ce_own_field_spec(o,record,part->items[2]->text);
            if (!field || !pointer(field->type) || !ce_own_record_spec(o,field->type->base) || field->nullable)
                return ce_own_malformed(o,part,"pointee field must be a nonnull pointer to a declared reference record");
            for (size_t j = 0; j < f->npointees; ++j)
                if (f->pointees[j].parameter == index && f->pointees[j].field == field)
                    return ce_own_malformed(o,part,"duplicate pointee field contract");
            FieldTake *items = ce_alloc(o->arena,(f->npointees+1)*sizeof(*items));
            if (f->npointees) memcpy(items,f->pointees,f->npointees*sizeof(*items));
            items[f->npointees++] = (FieldTake){index,field}; f->pointees = items;
        } else if (head(part,"updates-pointee") && part->len == 3) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || part->items[2]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,part,"updates-pointee requires a record pointer parameter index and pointer field name");
            CeType *record = f->contexts[index] ? f->contexts[index] : f->entity->type->parameters[index]->base;
            FieldSpec *field = ce_own_field_spec(o,record,part->items[2]->text);
            if (!field || !pointer(field->type) || !ce_own_record_spec(o,field->type->base) || field->nullable)
                return ce_own_malformed(o,part,"updates-pointee field must be a nonnull pointer to a declared reference record");
            for (size_t j = 0; j < f->nupdate_pointees; ++j)
                if (f->update_pointees[j].parameter == index && f->update_pointees[j].field == field)
                    return ce_own_malformed(o,part,"duplicate updates-pointee contract");
            FieldTake *items = ce_alloc(o->arena,(f->nupdate_pointees+1)*sizeof(*items));
            if (f->nupdate_pointees)
                memcpy(items,f->update_pointees,f->nupdate_pointees*sizeof(*items));
            items[f->nupdate_pointees++] = (FieldTake){index,field};
            f->update_pointees = items;
        } else if (head(part,"takes-record") && part->len == 2) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) ||
                read_only(f->entity->type->parameters[index]) ||
                !ce_type_record(f->entity->type->parameters[index]->base) ||
                !ce_own_record_spec(o,f->entity->type->parameters[index]->base))
                return ce_own_malformed(o,part,"takes-record requires a writable pointer to a declared reference record");
            if (f->takes_records[index]) return ce_own_malformed(o,part,"duplicate takes-record contract");
            f->takes_records[index] = true;
        } else if (head(part,"updates-record") && part->len == 2) {
            size_t index;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) ||
                read_only(f->entity->type->parameters[index]) ||
                !ce_type_record(f->entity->type->parameters[index]->base) ||
                !ce_own_record_spec(o,f->entity->type->parameters[index]->base))
                return ce_own_malformed(o,part,"updates-record requires a writable pointer to a declared reference record");
            if (f->updates_records[index]) return ce_own_malformed(o,part,"duplicate updates-record contract");
            f->updates_records[index] = true;
        } else if ((head(part,"stores-record") && part->len >= 3) ||
                   (head(part,"returns-record") && part->len >= 2) ||
                   (head(part,"returns-pointee") && part->len >= 2)) {
            bool pointee = head(part,"returns-pointee");
            bool returned = head(part,"returns-record") || pointee;
            size_t parameter = SIZE_MAX;
            CeType *record_type = f->entity->type->base;
            if (pointee) {
                if (!pointer(record_type) || !ce_own_record_spec(o,record_type->base) || f->nresults || f->pointer_results)
                    return ce_own_malformed(o,part,"returns-pointee requires an owned pointer to a declared reference record and one complete contract");
                record_type = record_type->base;
                f->pointer_results = true;
            } else if (returned) {
                if (!ce_own_record_spec(o,record_type) || f->nresults)
                    return ce_own_malformed(o,part,"returns-record requires a declared reference record and one complete contract");
            } else {
                if (!ce_own_natural(part->items[1],&parameter) || parameter >= f->entity->type->nparameters ||
                    !pointer(f->entity->type->parameters[parameter]) || read_only(f->entity->type->parameters[parameter]))
                    return ce_own_malformed(o,part,"stores-record requires an exclusive record pointer parameter");
                record_type = f->entity->type->parameters[parameter]->base;
                if (!f->record_posts) f->record_posts = ce_alloc(o->arena,f->entity->type->nparameters*sizeof(*f->record_posts));
                if (f->record_posts[parameter]) return ce_own_malformed(o,part,"duplicate stores-record contract");
                f->record_posts[parameter] = true;
            }
            for (size_t j = returned ? 1 : 2; j < part->len; ++j) {
                const CeAtom *entry = part->items[j];
                if (entry->kind != CE_ATOM_LIST || entry->len != 2)
                    return ce_own_malformed(o,entry,"stores-record entries pair a field path with its lifetime");
                FieldSpec *field; unsigned long long offset;
                if (!ce_own_reference_field_path(o,record_type,entry->items[0],&field,&offset)) return false;
                const CeAtom *origin = entry->items[1];
                int source = -2; const CeAtom *source_path = NULL;
                if (head(origin,"owns")) {
                    if (!field->family || (origin->len != 2 && !(origin->len == 3 && head(origin->items[2],"retains"))) ||
                        origin->items[1]->kind != CE_ATOM_SYMBOL ||
                        field->family != ce_own_family(o,origin->items[1]->text))
                        return ce_own_malformed(o,origin,"owned record postcondition requires its field's allocation family");
                    source = -3;
                } else if (field->family) {
                    return ce_own_malformed(o,entry,"owning result field requires an explicit owns contract");
                } else if (!symbol(origin,"static")) {
                    size_t index;
                    if (!head(origin,"borrow") || origin->len < 2 || !ce_own_natural(origin->items[1],&index) ||
                        index >= f->entity->type->nparameters || !ce_own_reference_type(o,f->entity->type->parameters[index]))
                        return ce_own_malformed(o,origin,"record lifetime requires static or borrow with an input index");
                    source = (int)index;
                    if (origin->len > 2) {
                        if (ce_own_view(o,f->entity->type->parameters[index]))
                            return ce_own_malformed(o,origin,"whole-view origin cannot be split into field paths");
                        CeAtom *path = ce_alloc(o->arena,sizeof(*path));
                        *path = (CeAtom){.kind=CE_ATOM_LIST,.items=origin->items+2,.len=origin->len-2,.offset=origin->offset};
                        source_path = path;
                    }
                }
                if (!append_field_post(o,f,entry,parameter,field,offset,entry->items[0],source,source_path,false)) return false;
                if (source == -3 && origin->len == 3) {
                    FieldPost *post = returned ? &f->results[f->nresults-1] : &f->posts[f->nposts-1];
                    post->retention.declaration = origin->items[2];
                }
            }
        } else if ((head(part,"stores-field") && part->len == 4) ||
                   (head(part,"preserves-field") && part->len == 3) ||
                   (head(part,"takes-field") && part->len == 3) ||
                   (head(part,"updates-field") && part->len == 3)) {
            size_t index, source = 0;
            if (!ce_own_natural(part->items[1],&index) || index >= f->entity->type->nparameters ||
                !pointer(f->entity->type->parameters[index]) || read_only(f->entity->type->parameters[index]))
                return ce_own_malformed(o,part,"field effect requires an exclusive record pointer parameter and field path");
            const CeAtom *path = part->items[2];
            if (path->kind == CE_ATOM_SYMBOL) {
                CeAtom *direct = ce_alloc(o->arena,sizeof(*direct));
                *direct = (CeAtom){.kind=CE_ATOM_LIST,.items=part->items+2,.len=1,.offset=path->offset};
                path = direct;
            }
            FieldSpec *field; unsigned long long offset;
            if (!interface_field_path(o,f,index,path,&field,&offset)) return false;
            if (head(part,"takes-field")) {
                if (path->len != 1) return ce_own_malformed(o,part,"takes-field currently names one direct owning field");
                if (!field->family) return ce_own_malformed(o,part,"takes-field requires an owning field");
                for (size_t i = 0; i < f->ntakes; ++i) if (f->takes[i].parameter == index && f->takes[i].field == field)
                    return ce_own_malformed(o,part,"duplicate field transfer contract");
                FieldTake *items = ce_alloc(o->arena,(f->ntakes+1)*sizeof(*items));
                if (f->ntakes) memcpy(items,f->takes,f->ntakes*sizeof(*items));
                items[f->ntakes++] = (FieldTake){index,field}; f->takes = items;
            } else if (head(part,"updates-field")) {
                if (!field->family) return ce_own_malformed(o,part,"updates-field requires an owning field");
                size_t post = f->nposts;
                if (!append_field_post(o,f,part,index,field,offset,path,-3,NULL,false)) return false;
                f->posts[post].update = true;
            } else if (head(part,"preserves-field")) {
                if (field->family) return ce_own_malformed(o,part,"preserves-field requires a borrowed field");
                if (!append_field_post(o,f,part,index,field,offset,path,-5,NULL,true)) return false;
            } else {
                const CeAtom *origin = part->items[3]; const CeAtom *source_path = NULL;
                bool is_static = symbol(origin,"static");
                bool is_null = symbol(origin,"null");
                if (!is_static && !is_null && !ce_own_natural(origin,&source)) {
                    if (!head(origin,"borrow") || origin->len < 2 || !ce_own_natural(origin->items[1],&source) ||
                        source >= f->entity->type->nparameters || !pointer(f->entity->type->parameters[source]))
                        return ce_own_malformed(o,part,"stores-field requires static, a pointer input index, or borrow with an input field path");
                    if (origin->len > 2) {
                        CeAtom *spath = ce_alloc(o->arena,sizeof(*spath));
                        *spath = (CeAtom){.kind=CE_ATOM_LIST,.items=origin->items+2,.len=origin->len-2,.offset=origin->offset};
                        source_path = spath;
                    }
                }
                if ((is_null && !field->nullable) || field->family || (!is_static && !is_null &&
                    (source >= f->entity->type->nparameters ||
                     !pointer(f->entity->type->parameters[source]))))
                    return ce_own_malformed(o,part,"stores-field requires a nullable borrowed field for null, or a declared reference origin");
                if (!append_field_post(o,f,part,index,field,offset,path,
                        is_null ? -4 : is_static ? -2 : (int)source,source_path,false)) return false;
            }
        } else return ce_own_malformed(o,part,"unknown or malformed function ownership contract");
    }
    /* A signature must not both confine a callback to this invocation and
       make it the origin of a reference that survives the invocation. */
    if (f->scoped_callbacks) {
        size_t n = f->entity->type->nparameters;
        if (f->result_from >= 0 && (size_t)f->result_from < n && f->scoped_callbacks[f->result_from])
            return ce_own_malformed(o,spec,"a result cannot borrow a scoped callback");
        for (size_t i = 0; i < n; ++i)
            if (f->stores[i] >= 0 && (size_t)f->stores[i] < n && f->scoped_callbacks[f->stores[i]])
                return ce_own_malformed(o,spec,"an output cannot borrow a scoped callback");
        for (size_t i = 0; i < f->nposts+f->nresults; ++i) {
            const FieldPost *p = i < f->nposts ? f->posts+i : f->results+(i-f->nposts);
            if (p->source >= 0 && (size_t)p->source < n && f->scoped_callbacks[p->source])
                return ce_own_malformed(o,spec,"a field cannot borrow a scoped callback");
        }
    }
    if (f->foreign && !f->obligation.len) return ce_own_malformed(o,spec,"foreign function requires a named obligation");
    if (f->retention.declaration && !f->result_family)
        return ce_own_malformed(o,f->retention.declaration,"retains requires an owned result");
    if (f->region) {
        CeType *ft = f->entity->type;
        size_t a = f->arena_parameter, m = f->mark_parameter;
        if (f->result_family || f->result_from >= 0 || f->result_static || !arena_input(o,f,a))
            return ce_own_malformed(o,spec,"a region operation needs one writable arena handle and its own result contract");
        if (f->region == REGION_REWIND) {
            if (m == a || !ce_type_void(ft->base) || !read_only(ft->parameters[m]) || f->nullable[m] ||
                f->families[m] || f->buffers[m] || f->elements[m] || f->initializes[m] ||
                !ce_own_plain_elements(o,ft->parameters[m]->base))
                return ce_own_malformed(o,spec,"rewind requires a distinct nonnull read-only mark and returns void");
        } else if (!pointer(ft->base) || !ce_own_plain_elements(o,ft->base->base) ||
                   (f->region == REGION_MARK && !read_only(ft->base))) {
            return ce_own_malformed(o,spec,"a region result must point to a complete plain object, read-only for a mark");
        }
    }
    if (f->pointer_results && (!f->result_family || !pointer(f->entity->type->base) ||
        !ce_own_record_spec(o,f->entity->type->base->base)))
        return ce_own_malformed(o,spec,"returns-pointee accompanies returns-own for the same declared record pointer");
    for (size_t i = 0; i < f->entity->type->nparameters; ++i) if (f->elements[i]) {
        if (f->buffers[i] || f->nullable[i] || f->families[i] || f->modes[i] == 2 || f->callbacks[i] ||
            f->slots[i] || f->reallocates[i] || f->stores[i] != -1 || f->initializes[i] ||
            (i == 0 && f->release_family))
            return ce_own_malformed(o,spec,"element is a distinct nonnull borrow and cannot own, release, resize, initialize or retain through its parameter");
    }
    for (size_t i = 0; i < f->entity->type->nparameters; ++i) if (f->opaques[i]) {
        if (f->buffers[i] || f->elements[i] || f->families[i] || f->modes[i] == 2 ||
            f->callbacks[i] || f->slots[i] || f->reallocates[i] || f->stores[i] != -1 ||
            f->initializes[i] || (i == 0 && f->release_family))
            return ce_own_malformed(o,spec,"opaque is a distinct typed borrow and cannot expose, own, resize or retain its representation");
    }
    for (size_t i = 0; i < f->entity->type->nparameters; ++i) if (f->shallow[i]) {
        if (f->buffers[i] || f->elements[i] || f->opaques[i] || f->contexts[i] ||
            f->nullable[i] || f->families[i] || f->modes[i] == 2 || f->callbacks[i] ||
            f->slots[i] || f->reallocates[i] || f->stores[i] != -1 || f->initializes[i] ||
            f->takes_records[i] || (i == 0 && f->release_family))
            return ce_own_malformed(o,spec,"shallow is a distinct nonnull record-storage borrow");
    }
    for (size_t i = 0; i < f->entity->type->nparameters; ++i) if (f->contexts[i]) {
        if (f->buffers[i] || f->elements[i] || f->opaques[i] || f->nullable[i] || f->families[i] ||
            f->modes[i] == 2 || f->callbacks[i] || f->slots[i] || f->reallocates[i] ||
            f->stores[i] != -1 || f->initializes[i] || (i == 0 && f->release_family))
            return ce_own_malformed(o,spec,"context is a distinct nonnull typed borrow of one erased pointer parameter");
    }
    if (f->foreign && f->body && !f->unchecked)
        return ce_own_malformed(o,spec,"a defined function must be checked, or named unchecked with its obligation");
    for (size_t i = 0; !f->foreign && i < f->entity->type->nparameters; ++i)
        if (f->tests[i] || f->reads[i] || f->objects[i] == 1 || f->share_counts[i] >= 0)
            return ce_own_malformed(o,spec,"tests, reads, object and a counted number of shares state facts that a check of the body does not establish");
    /* An unchecked definition may leave its pointer result without an origin;
       a checked call that receives that result is then refused. */
    if (ce_own_reference_type(o,f->entity->type->base) && !f->result_static && f->result_from < 0 && !f->result_family &&
        !f->unchecked && !f->region)
        return ce_own_malformed(o,spec,"pointer return requires a lifetime origin");
    if (ce_own_view(o,f->entity->type->base) && f->result_nullable)
        return ce_own_malformed(o,spec,"view results carry an exact extent; optional values require a variant contract");
    return true;
}

bool ce_own_record_parts(Ownership *o, Function *f, size_t parameter, CeType *type,
                         unsigned long long offset, bool header_writing, int through) {
    if (type->kind == CE_T_ARRAY) {
        unsigned long long stride = ce_type_size(o->sema,type->base);
        if (type->length < 0 || !stride) return ce_own_fail(o,f->body,"reference array parameter needs a complete extent");
        for (unsigned long long i = 0; i < (unsigned long long)type->length; ++i)
            if (!ce_own_record_parts(o,f,parameter,type->base,offset+i*stride,header_writing,through)) return false;
        return true;
    }
    RecordSpec *spec = ce_own_record_spec(o,type);
    if (!spec) {
        if (!ce_own_reference_record(type,0)) return true;
        CeText name = type->tag && type->tag->name.len ? type->tag->name :
            (type->tag && type->tag->naming_alias ? type->tag->naming_alias->name : (CeText){0});
        if (name.len) return ce_own_fail(o,f->body,"nested reference record %.*s needs its field declaration",
            (int)name.len,name.data);
        return ce_own_fail(o,f->body,"nested anonymous reference record needs its field declaration");
    }
    for (size_t i = 0; i < type->tag->record->nmembers; ++i) {
        CeMember *member = &type->tag->record->members[i];
        FieldSpec *field = ce_own_field_spec(o,type,member->name);
        if (field) {
            FieldPart *parts = ce_alloc(o->arena,(f->nfields+1)*sizeof(*parts));
            if (f->nfields) memcpy(parts,f->fields,f->nfields*sizeof(*parts));
            bool owning = field->family && ((f->takes_records[parameter] && through < 0) || f->families[parameter] ||
                !pointer(f->entity->type->parameters[parameter]));
            if (through < 0)
                for (size_t j = 0; j < f->ntakes; ++j)
                    if (f->takes[j].parameter == parameter && f->takes[j].field == field) owning = true;
            size_t part = f->nfields;
            bool part_writing = owning || (header_writing && field->write);
            parts[f->nfields++] = (FieldPart){parameter,field,offset+member->offset,0,
                part_writing,owning,through};
            f->fields = parts;
            if (field_expands_pointee(f,parameter,through,field)) {
                CeType *target = field->type->base;
                bool cycle = ce_own_parameter_record_type(f,parameter) == target;
                for (int anc = (int)part; !cycle && anc >= 0; anc = f->fields[(size_t)anc].through)
                    if (anc != (int)part && f->fields[(size_t)anc].field->type->base == target) cycle = true;
                if (cycle) return ce_own_fail(o,f->body,"cyclic pointee field expansion is not permitted");
                if (!ce_own_record_parts(o,f,parameter,target,0,part_writing,(int)part)) return false;
            }
        } else if (ce_type_record(member->type) && ce_own_reference_record(member->type,0)) {
            if (!ce_own_record_parts(o,f,parameter,member->type,offset+member->offset,header_writing,through)) return false;
        } else if (member->type->kind == CE_T_ARRAY && ce_own_reference_record(member->type,0)) {
            if (!ce_own_record_parts(o,f,parameter,member->type,offset+member->offset,header_writing,through)) return false;
        }
    }
    return true;
}

bool ce_own_part_below_pointee(const Function *f, size_t part, FieldTake update) {
    int through = f->fields[part].through;
    if (through < 0) return false;
    const FieldPart *parent = &f->fields[(size_t)through];
    return parent->through < 0 && parent->parameter == update.parameter && parent->field == update.field;
}


static bool result_description(Ownership *o, Function *f, size_t *input, Range *relative) {
    CeType *parameter = f->entity->type->parameters[f->result_from];
    bool element = f->elements[f->result_from];
    *input = (size_t)f->result_from;
    /* A view, or a pointer into a counted buffer: the result borrows the
       whole input, one abstract unit, not a byte range of it. */
    if (ce_own_view(o,parameter) || f->buffers[f->result_from]) { *relative = (Range){0,0,1}; return true; }
    CeType *type = parameter->base;
    *relative = (Range){0,0,ce_type_size(o->sema,type)};
    if (!f->result_path) {
        if (element) *relative = (Range){0,0,1};
        return true;
    }
    bool followed_pointer = false;
    for (size_t i = 0; i < f->result_path->len; ++i) {
        CeText name = f->result_path->items[i]->text;
        if (!ce_type_record(type) || !type->tag || !type->tag->record)
            return ce_own_fail(o,f->body,"result path is not a record member path");
        CeMember *member = NULL;
        for (size_t j = 0; j < type->tag->record->nmembers; ++j)
            if (same(type->tag->record->members[j].name,name)) member = &type->tag->record->members[j];
        if (!member) return ce_own_fail(o,f->body,"result path member not found");
        relative->first += member->offset;
        FieldSpec *member_contract = ce_own_field_spec(o,type,member->name);
        type = member->type;
        if (ce_own_reference_type(o,type)) {
            if (followed_pointer) return ce_own_fail(o,f->body,"result paths through multiple pointer fields require a path contract");
            followed_pointer = true;
            size_t found_part = 0;
            if (!ce_own_find_field_part(f,(size_t)f->result_from,-1,relative->first,member_contract,&found_part))
                return ce_own_fail(o,f->body,"returned pointer field has no input contract");
            const FieldPart *found = &f->fields[found_part];
            *input = f->entity->type->nparameters + found_part;
            relative->first = 0;
            if (ce_own_view(o,type) || (found->field->counted && !found->owning)) {
                if (i+1 != f->result_path->len) return ce_own_fail(o,f->body,"whole-view result path must stop at the view");
                relative->count = 1; return true;
            }
            type = type->base;
        }
        relative->count = ce_type_size(o->sema,type);
    }
    if (element) { *input = (size_t)f->result_from; *relative = (Range){0,0,1}; }
    return true;
}

static CeType *contract_input_type(Function *f, size_t input) {
    return input < f->entity->type->nparameters ? f->entity->type->parameters[input] :
        f->fields[input-f->entity->type->nparameters].field->type;
}


/* A family is numbered in the order a unit first names it; another unit may
   number it differently, so a portable signature names it. */
static void family_out(Ownership *o, FILE *destination, unsigned brand, bool portable) {
    if (!portable) { fprintf(destination,"%u",brand); return; }
    ce_own_abi_text(destination,brand && brand <= o->nfamilies ? o->families[brand-1] : (CeText){0});
}

/* The function's admitted interface, as the plan records it. The portable
   form is the same interface for another unit: families and callbacks by
   name, and without the effects on this unit's private globals, which no
   other unit can reach. A pointer result with no origin, allowed only to an
   unchecked definition, is written as unadmitted. */
/* The plan's index of contract input I (the parameters, then the record
   fields): a framed parameter is one plan input per part. */
size_t ce_own_plan_index(const Function *f, size_t i) {
    size_t index = 0;
    for (size_t j = 0; j < i && j < f->nparameters; ++j)
        index += f->footprints && f->footprints[j].framed ? f->footprints[j].nparts : 1;
    return i < f->nparameters ? index : index + (i - f->nparameters);
}
static int plan_source(const Function *f, int source) {
    return source < 0 ? source : (int)ce_own_plan_index(f,(size_t)source);
}

/* A value that is no counted object hands nothing on, so in the plan every
   owned share is optional. */
static bool optional_share(Ownership *o, const CeType *type, bool nullable, bool portable) {
    return nullable || (!portable && ce_own_counted(o,type));
}

static void write_retention(FILE *out, const Function *f, const FieldPost *p) {
    const Retention *r = p ? &p->retention : &f->retention;
    if (!r->origins) return;
    size_t n = f->entity->type->nparameters;
    fputs(" (retains ",out);
    if (!p) fputs("result",out);
    else if (p->parameter == SIZE_MAX) fprintf(out,"(field %llu)",p->offset);
    else fprintf(out,"(output %zu)",ce_own_plan_index(f,n+p->part));
    for (size_t i = 0; i < n+f->nfields; ++i) {
        if (r->origins[i] & RETAIN_BORROW) fprintf(out," (borrow %zu)",ce_own_plan_index(f,i));
        if (r->origins[i] & RETAIN_INHERIT) fprintf(out," (inherits %zu)",ce_own_plan_index(f,i));
        if (r->origins[i] & RETAIN_REGION) fprintf(out," (in %zu)",ce_own_plan_index(f,i));
    }
    fputc(')',out);
}

/* The C layout alone does not say which pointer is nullable or which
   integer counts its elements. Record this information recursively, in
   member order, so separately compiled readers agree on each row. */
static void write_count(FILE *out, const FieldSpec *field) {
    if (field->counted) fprintf(out," (count %llu %llu %llu)",
        field->count_offset,field->count_width,field->count_scale);
}

static void write_row(Ownership *o, FILE *out, CeType *type) {
    if (type->kind == CE_T_ARRAY) {
        fprintf(out," (array %lld",type->length);
        write_row(o,out,type->base);
        fputc(')',out);
        return;
    }
    View *view = ce_own_view(o,type);
    if (view) {
        fprintf(out," (view %llu %llu %llu)",view->data->offset,view->length->offset,view->stride);
        return;
    }
    CeRecord *layout = type->tag->record;
    for (size_t i = 0; i < layout->nmembers; ++i) {
        CeMember *member = &layout->members[i];
        if (!ce_own_reference_record(member->type,0)) continue;
        fprintf(out," (slot %llu",member->offset);
        if (pointer(member->type)) {
            FieldSpec *field = ce_own_field_spec(o,type,member->name);
            fputs(field->nullable ? " nullable" : " nonnull",out);
            write_count(out,field);
        } else write_row(o,out,member->type);
        fputc(')',out);
    }
}

static void write_rows(Ownership *o, FILE *out, const FieldSpec *field) {
    write_count(out,field);
    write_row(o,out,field->type->base);
    fputc(')',out);
}

/* Whole-viewed specifies the extent of the loan. A caller in another
   unit also needs to know whether the pointer field can be null. */
static void write_whole_field(FILE *out, const Function *f, const FieldPost *post, bool portable) {
    fprintf(out,"whole-viewed %d %s",plan_source(f,post->source),post->field->write ? "write" : "read");
    if (portable && post->field->counted && post->field->nullable && projected_field(f,post))
        fputs(" nullable",out);
}

static void write_result_count(FILE *out, const FieldPost *post, bool portable) {
    if (portable && post->field->nullable && post->field->count_width && !post->field->retained_rows)
        write_count(out,post->field);
}

bool ce_own_write_signature_as(Ownership *o, FILE *destination, Function *f, bool portable) {
    CeType *ft = f->entity->type;
    fputs(" (signature (parameters",destination);
    for (size_t i = 0; i < ft->nparameters; ++i) {
        CeType *type = ft->parameters[i];
        unsigned long long count = f->contexts[i] ? ce_type_size(o->sema,f->contexts[i]) :
            pointer(type) ? ce_type_size(o->sema,type->base) : 0;
        if (i == 0 && f->release_family) {
            /* a reallocation's source moves to its result unless that is null */
            fputs(f->reallocate_family ? " (resized " : " (released ",destination);
            family_out(o,destination,f->release_family,portable); fputc(')',destination);
        } else if (ce_own_counted(o,type)) {
            bool optional = f->families[i] ? optional_share(o,type,f->nullable[i],portable) : f->nullable[i];
            fprintf(destination," (%s%s %llu ",optional ? "optional-" : "",f->families[i] ? "owned" : "borrowed",count);
            if (f->families[i]) family_out(o,destination,f->families[i],portable);
            else fputs(f->unshared[i] ? "write" : "read",destination);
            if (portable && f->reads[i]) fputs(" reads",destination);
            if (portable && f->tests[i]) fputs(f->tests[i] == CE_TEST_UNCOUNTED ? " tests-uncounted" : " tests-unshared",destination);
            if (portable && f->objects[i]) fputs(f->objects[i] == 1 ? " object" : " object-known",destination);
            if (portable && f->share_counts[i] >= 0) fprintf(destination," shares-by %d",f->share_counts[i]);
            fputc(')',destination);
        } else if (f->families[i]) {
            fprintf(destination," (%s %llu ",f->nullable[i] ? "optional-owned" : "owned",count);
            family_out(o,destination,f->families[i],portable); fputc(')',destination);
        } else if (f->reallocates[i] && portable) {
            fputs(" (reallocates ",destination); family_out(o,destination,f->reallocates[i],true);
            fputc(')',destination);
        } else if (f->reallocates[i]) fputs(" (static nonnull)",destination);
        else if (f->callbacks[i] && portable) {
            fputs(" (callback ",destination); ce_own_abi_text(destination,f->callbacks[i]->name);
            fprintf(destination," %s%s)",f->nullable[i] ? "nullable" : "nonnull",
                f->scoped_callbacks && f->scoped_callbacks[i] ? " scoped" : "");
        }
        else if (f->callbacks[i]) fprintf(destination," (static %s)",f->nullable[i] ? "nullable" : "nonnull");
        else if (f->opaques[i])
            fprintf(destination," (%s %llu read)",f->nullable[i] ? "optional-borrowed" : "borrowed",count);
        else if (f->buffers[i] && f->nullable[i])
            fprintf(destination," (optional-viewed %s)",ce_own_reference_read_only(o,type) ? "read" : "write");
        else if (ce_own_view(o,type) || f->buffers[i] || f->elements[i])
            fprintf(destination," (viewed %s)",ce_own_reference_read_only(o,type) ? "read" : "write");
        else if (!pointer(type)) fputs(" (value)",destination);
        else if (f->footprints && f->footprints[i].framed)
            for (size_t k = 0; k < f->footprints[i].nparts; ++k)
                fprintf(destination," (borrowed %llu %s)",f->footprints[i].parts[k].count,
                        f->footprints[i].parts[k].write ? "write" : "read");
        else fprintf(destination," (%s %llu %s)",f->nullable[i] ? "optional-borrowed" : "borrowed",count,read_only(type) ? "read" : "write");
    }
    for (size_t i = 0; i < f->nfields; ++i) {
        FieldPart *part = &f->fields[i];
        if (initializes_record(f,part->parameter)) fputs(" (output)",destination);
        else if (part->field->is_static && part->field->callback && portable) {
            fputs(" (callback ",destination); ce_own_abi_text(destination,part->field->callback->name);
            fprintf(destination," %s)",part->field->nullable ? "nullable" : "nonnull");
        }
        else if (part->field->is_static) fprintf(destination," (static %s)",part->field->nullable ? "nullable" : "nonnull");
        else if (part->field->opaque)
            fprintf(destination," (%s 1 read)",part->field->nullable ? "optional-borrowed" : "borrowed");
        else if (part->field->counted && !part->owning && part->field->nullable)
            fprintf(destination," (optional-viewed %s)",part->writing ? "write" : "read");
        else if (ce_own_view(o,part->field->type) ||
                (part->field->counted && !part->owning))
            fprintf(destination," (viewed %s)",part->writing ? "write" : "read");
        else if (part->owning) {
            fprintf(destination," (%s %llu ",optional_share(o,part->field->type,part->field->nullable,portable) ?
                "optional-owned" : "owned",part->field->retained_rows ? 1ULL : ce_type_size(o->sema,part->field->type->base));
            family_out(o,destination,part->field->family,portable); fputc(')',destination);
        }
        else fprintf(destination," (%s %llu %s)",part->field->nullable ? "optional-borrowed" : "borrowed",
            ce_type_size(o->sema,part->field->type->base),part->writing ? "write" : "read");
    }
    for (size_t i = 0; !portable && f->global_effects && i < o->sema->nentities; ++i)
        if (f->global_effects[i]) fprintf(destination," (borrowed %llu write)",ce_type_size(o->sema,o->sema->entities[i]->type));
    fprintf(destination,") (variadic %s) (result ",f->variadic_read ? "read" : "none");
    if (!ce_own_reference_type(o,ft->base)) fputs("value",destination);
    else if (f->result_family) {
        fputs("owned ",destination); family_out(o,destination,f->result_family,portable);
        fprintf(destination," %s%s",optional_share(o,ft->base,f->result_nullable,portable) ? "nullable" : "nonnull",
                !portable ? "" : f->result_unshared ? " unshared" : f->result_is == CE_IS_OBJECT ? " object" :
                f->result_is ? " uncounted" : "");
    }
    else if (f->region) fprintf(destination,"%s %zu %s",
        f->region == REGION_MARK ? "mark" : "in",ce_own_plan_index(f,f->arena_parameter),
        f->result_nullable ? "nullable" : "nonnull");
    else if (f->result_static) fprintf(destination,"static %s",f->result_nullable ? "nullable" : "nonnull");
    else if (f->result_from >= 0) {
        size_t input; Range result;
        if (!result_description(o,f,&input,&result)) return false;
        /* A pointer into a counted buffer borrows the whole buffer input. */
        size_t declared = f->entity->type->nparameters;
        bool buffer_input = input < declared ? f->buffers[input] || f->elements[input] :
            f->fields[input-declared].field->counted && !f->fields[input-declared].owning;
        if (!ce_own_view(o,ft->base) && buffer_input && f->result_nullable)
            return ce_own_fail(o,f->body,"a pointer into a counted buffer is returned as the whole buffer, which is never null");
        if ((ce_own_view(o,ft->base) && ce_own_view(o,contract_input_type(f,input))) || (!ce_own_view(o,ft->base) && buffer_input))
            fprintf(destination,"whole-viewed %zu %s",ce_own_plan_index(f,input),ce_own_reference_read_only(o,ft->base) ? "read" : "write");
        else if (ce_own_view(o,ft->base)) fprintf(destination,"viewed %zu %llu %llu %s",ce_own_plan_index(f,input),result.first,result.count,
            ce_own_reference_read_only(o,ft->base) ? "read" : "write");
        else fprintf(destination,"borrowed %zu %llu %llu %s %s",ce_own_plan_index(f,input),result.first,result.count,
            ce_own_reference_read_only(o,ft->base) ? "read" : "write",
            f->result_nullable || (!portable && ce_own_counted(o,ft->base)) ? "nullable" : "nonnull");
    } else if (portable && f->unchecked) fputs("unadmitted",destination);
    else return ce_own_fail(o,f->body,"pointer return requires an admitted lifetime contract");
    fputs(") (fields",destination);
    for (size_t i = 0; i < f->nposts; ++i) {
        FieldPost *post = &f->posts[i];
        if (post->source == -3) continue;
        fprintf(destination," (field %zu (",ce_own_plan_index(f,f->entity->type->nparameters+post->part));
        if (post->field->is_static)
            fprintf(destination,"static %s",post->field->nullable ? "nullable" : "nonnull");
        else if (post->source == -4) fputs("static nullable",destination);
        else if (post->source == -2) fprintf(destination,"static %s",post->field->nullable ? "nullable" : "nonnull");
        else if (ce_own_view(o,post->field->type) || ce_own_whole_source(o,f,post->source))
            write_whole_field(destination,f,post,portable);
        else fprintf(destination,"borrowed %d 0 %llu %s %s",plan_source(f,post->source),
            ce_type_size(o->sema,post->source < (int)ft->nparameters ? ft->parameters[post->source]->base :
                         f->fields[post->source-ft->nparameters].field->type->base),
            post->field->write ? "write" : "read",post->field->nullable ? "nullable" : "nonnull");
        write_result_count(destination,post,portable);
        fputs("))",destination);
    }
    fputc(')',destination);
    bool owner_posts = false;
    for (size_t i = 0; i < f->nposts; ++i) owner_posts |= f->posts[i].source == -3;
    for (size_t i = 0; i < ft->nparameters; ++i) owner_posts |= f->shares[i] != 0;
    if (f->nresults || owner_posts) {
        fputs(" (records",destination);
        for (size_t i = 0; i < ft->nparameters; ++i) if (f->shares[i]) {   /* a share more of the parameter's object */
            fprintf(destination," (field %zu (owned ",ce_own_plan_index(f,i));
            family_out(o,destination,f->shares[i],portable); fputs(" nullable))",destination);
        }
        for (size_t i = 0; i < f->nposts; ++i) if (f->posts[i].source == -3) {
            FieldPost *post = &f->posts[i];
            fprintf(destination," (field %zu (owned ",
                ce_own_plan_index(f,f->entity->type->nparameters+post->part));
            family_out(o,destination,post->field->family,portable);
            fprintf(destination," %s",optional_share(o,post->field->type,post->field->nullable,portable) ? "nullable" : "nonnull");
            write_result_count(destination,post,portable);
            fputs("))",destination);
        }
        for (size_t i = 0; i < f->nresults; ++i) {
            FieldPost *post = &f->results[i];
            fprintf(destination," (field %llu (",post->offset);
            if (post->source == -3) {
                fputs("owned ",destination); family_out(o,destination,post->field->family,portable);
                fprintf(destination," %s",optional_share(o,post->field->type,post->field->nullable,portable) ? "nullable" : "nonnull");
            }
            else if (post->source == -2) fprintf(destination,"static %s",post->field->nullable ? "nullable" : "nonnull");
            else if (ce_own_view(o,post->field->type) || ce_own_whole_source(o,f,post->source))
                write_whole_field(destination,f,post,portable);
            else fprintf(destination,"borrowed %d 0 %llu %s %s",plan_source(f,post->source),
                ce_type_size(o->sema,post->source < (int)ft->nparameters ? ft->parameters[post->source]->base :
                             f->fields[post->source-ft->nparameters].field->type->base),
                post->field->write ? "write" : "read",post->field->nullable ? "nullable" : "nonnull");
            write_result_count(destination,post,portable);
            fputs("))",destination);
        }
        fputc(')',destination);
    }
    if (f->related) {
        fputs(" (lifetimes",destination);
        if (f->region == REGION_ALLOCATE || f->region == REGION_MARK)
            fprintf(destination," (preserves-prefix %zu)",ce_own_plan_index(f,f->arena_parameter));
        for (size_t i = 0; i < ft->nparameters; ++i)
            if (initializes_record(f,i)) fprintf(destination," (initializes %zu)",ce_own_plan_index(f,i));
        write_retention(destination,f,NULL);
        for (size_t i = 0; i < f->nfields; ++i)
            if (f->fields[i].field->retained_rows) {
                fprintf(destination," (rows %zu",ce_own_plan_index(f,ft->nparameters+i));
                write_rows(o,destination,f->fields[i].field);
            }
        for (size_t i = 0; i < f->nposts; ++i) write_retention(destination,f,&f->posts[i]);
        for (size_t i = 0; i < f->nresults; ++i) {
            if (f->results[i].field->retained_rows) {
                fprintf(destination," (result-rows %llu",f->results[i].offset);
                write_rows(o,destination,f->results[i].field);
            }
            write_retention(destination,f,&f->results[i]);
        }
        if (f->region == REGION_REWIND)
            fprintf(destination," (rewind %zu %zu)",ce_own_plan_index(f,f->arena_parameter),
                    ce_own_plan_index(f,f->mark_parameter));
        fputc(')',destination);
    }
    fputc(')',destination);
    return true;
}

bool ce_own_write_signature(Ownership *o, FILE *destination, Function *f) {
    return ce_own_write_signature_as(o,destination,f,false);
}

const CeAtom *ce_own_function_signature(Ownership *o, Function *f) {
    if (f->portable_signature) return f->portable_signature;
    char *buffer = NULL; size_t length = 0;
    FILE *file = open_memstream(&buffer,&length);
    if (!file) return NULL;
    bool ok = ce_own_write_signature_as(o,file,f,true);
    ok = fclose(file) == 0 && ok;
    CeText text = ok ? ce_text(o->persistent,(unsigned char *)buffer,length) : (CeText){0};
    free(buffer);
    CeAtom *parsed = NULL; CeError local = {{0},0};
    if (!ok || !ce_atom_read(o->persistent,text,&parsed,&local)) return NULL;
    f->portable_signature = parsed;
    return parsed;
}

/* A body check constructs a complete abstract execution state.  Nothing in
 * that state survives the body: the survey retains only its reach/call
 * summaries, and the final check has already printed its plan.  Keeping this
 * state in a body arena bounds memory by the largest body rather than the sum
 * of every body in every survey round. */
static void finish_body_arena(Ownership *o, Function *f, CeArena *body, CeArena *previous) {
    o->arena = previous;
    f->originals = NULL;
    if (f->footprints) for (size_t i = 0; i < f->nparameters; ++i) f->footprints[i].roots = NULL;
    o->state = (State){0};
    o->heap_buffers = NULL; o->nheap_buffers = o->heap_buffer_cap = 0;
    o->outputs = NULL; o->noutputs = o->output_cap = 0;
    o->loops = o->loop_scope = o->switches = o->switch_scope = 0;
    o->loop_entry = o->loop_exits = o->loop_latch = o->switch_entry = o->switch_target = NULL; o->loop_again = NULL;
    o->loop_step = NULL; o->switch_again = NULL;
    o->output_argument = o->output_call = NULL; o->output_mode = 0;
    ce_arena_free(body);
}

/* A function whose interface only this unit's checked calls use: internal,
 * with a body, and no callback's implementation or callable interface. */
static bool frameable(Ownership *o, const Function *f) {
    if (!f->checked || f->foreign || f->unchecked || f->interface_callable || f->related ||
        f->entity->linkage != CE_LINKAGE_INTERNAL) return false;
    for (size_t i = 0; i < f->entity->type->nparameters; ++i)
        if (f->contexts[i] || f->callbacks[i]) return false;
    for (size_t i = 0; i < o->ncallbacks; ++i) {
        const Callback *c = &o->callbacks[i];
        for (size_t j = 0; j < c->len; ++j) if (c->targets[j] == f) return false;
        for (size_t j = 0; j < c->nimplementations; ++j) if (c->implementations[j] == f) return false;
    }
    return true;
}

/* The frame rule: a function's interface lists the parts of its record
 * parameters that its body or its callees reach, so a plan carries no field
 * the function never touches. A survey checks every body with its whole
 * interface and records the parts each reaches itself and the parts each
 * call reaches through the callee's; the reached parts are closed under the
 * calls, and every frameable function keeps only those and the parts its
 * contract names. The bodies are then checked again with these interfaces,
 * and that is the check that counts.
 *
 * The same holds for a borrowed record's own storage: a framed parameter's
 * footprint is the byte ranges its body reaches and the parts its calls lend
 * of it, each read or written, and a call lends the callee only those parts,
 * so a live loan on another part of the record does not stand in its way.
 * Footprints start empty and grow, callees first, until no body reaches more;
 * the check that counts then proves every reach lies in its parameter's
 * footprint, and each plan's inputs are the parts. */
/* Whether the result F borrows from a parameter is reached through one of its
   pointer fields: then it borrows the field's target, none of the parameter's
   own storage. */
static bool result_through_field(Ownership *o, Function *f) {
    size_t input; Range relative;
    return f->result_from >= 0 && f->result_path && result_description(o,f,&input,&relative) &&
           input >= f->entity->type->nparameters;
}
static bool byte_frameable(Ownership *o, Function *f, size_t i) {
    CeType *type = f->entity->type->parameters[i];
    if (i >= f->nparameters || !frameable(o,f) || !pointer(type) || !type->base || !ce_type_record(type->base) ||
        type->base->kind == CE_T_UNION || (type->base->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC)) ||
        !ce_type_size(o->sema,type->base)) return false;
    if (ce_own_view(o,type) || f->buffers[i] || f->elements[i] || f->opaques[i] || f->shallow[i] || f->contexts[i] ||
        f->nullable[i] || f->families[i] || f->modes[i] == 2 || ce_own_counted(o,type) ||
        f->reallocates[i] || f->callbacks[i] || f->slots[i] || f->stores[i] != -1 || f->initializes[i] ||
        f->takes_records[i] || f->updates_records[i] ||
        (f->result_from == (int)i && !result_through_field(o,f)) || (i == 0 && f->release_family) ||
        (f->record_posts && f->record_posts[i]))
        return false;
    for (size_t k = 0; k < f->nposts; ++k)
        if (f->fields[f->posts[k].part].parameter == i || f->posts[k].source == (int)i) return false;
    for (size_t k = 0; k < f->nresults; ++k) if (f->results[k].source == (int)i) return false;
    for (size_t k = 0; k < f->entity->type->nparameters; ++k) if (f->stores[k] == (int)i) return false;
    for (size_t k = 0; k < f->ntakes; ++k) if (f->takes[k].parameter == i) return false;
    return true;
}
static int byte_part_order(const void *a, const void *b) {
    const BytePart *x = a, *y = b;
    if (x->first != y->first) return x->first < y->first ? -1 : 1;
    return x->count < y->count ? -1 : x->count > y->count;
}
/* Joins what the surveyed body of F reached into its footprints, merging the
   ranges that overlap; whether a footprint grew. */
static bool settle_footprint(Ownership *o, Function *f) {
    bool grew = false;
    for (size_t i = 0; f->footprints && i < f->nparameters; ++i) {
        Footprint *fp = &f->footprints[i];
        if (!fp->framed) continue;
        size_t n = fp->nparts, m = 0, out = 0;
        for (size_t t = 0; t < o->ntouches; ++t) n += o->touches[t].parameter == i;
        BytePart *all = ce_alloc(o->arena,(n ? n : 1)*sizeof(*all));
        for (size_t k = 0; k < fp->nparts; ++k) all[m++] = fp->parts[k];
        for (size_t t = 0; t < o->ntouches; ++t) if (o->touches[t].parameter == i) all[m++] = o->touches[t].part;
        qsort(all,m,sizeof(*all),byte_part_order);
        for (size_t k = 0; k < m; ++k) {
            BytePart *last = out ? &all[out-1] : NULL;
            if (last && all[k].first < last->first + last->count) {
                unsigned long long end = all[k].first + all[k].count;
                if (end > last->first + last->count) last->count = end - last->first;
                last->write = last->write || all[k].write;
            } else all[out++] = all[k];
        }
        bool same = out == fp->nparts;
        for (size_t k = 0; same && k < out; ++k)
            same = all[k].first == fp->parts[k].first && all[k].count == fp->parts[k].count &&
                   all[k].write == fp->parts[k].write;
        if (!same) { fp->parts = all; fp->nparts = out; grew = true; }
    }
    return grew;
}
/* The functions with every callee before its callers, as far as the calls the
   survey met allow (the members of a cycle in any order). */
static void order_callees_first(Ownership *o, size_t *order) {
    size_t n = o->nfunctions ? o->nfunctions : 1, done = 0;
    unsigned char *seen = ce_alloc(o->arena,n); memset(seen,0,n);
    size_t *stack = ce_alloc(o->arena,n*sizeof(*stack)), *next = ce_alloc(o->arena,n*sizeof(*next));
    for (size_t s = 0; s < o->nfunctions; ++s) {
        if (seen[s]) continue;
        size_t depth = 1; stack[0] = s; next[0] = 0; seen[s] = 1;
        while (depth) {
            const Function *caller = &o->functions[stack[depth-1]];
            bool deeper = false;
            while (next[depth-1] < o->nedges) {
                const struct Edge *e = &o->edges[next[depth-1]++];
                if (e->caller != caller) continue;
                size_t w = (size_t)(e->callee - o->functions);
                if (w < o->nfunctions && !seen[w]) { seen[w] = 1; stack[depth] = w; next[depth] = 0; ++depth; deeper = true; break; }
            }
            if (!deeper) order[done++] = stack[--depth];
        }
    }
}
/* The parts each function keeps: those its body reached, those its contract
   names, and those its calls reach through the callees' kept parts. */
static bool close_fields(Ownership *o) {
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i]; size_t declared = f->entity->type->nparameters;
        bool whole = !frameable(o,f);
        for (size_t k = 0; k < f->nfields; ++k)
            if (whole || f->fields[k].owning || f->slots[f->fields[k].parameter] == f->fields[k].field)
                f->touched[k] = true;
        for (size_t k = 0; k < f->nposts; ++k) {
            f->touched[f->posts[k].part] = true;
            if (f->posts[k].source >= (int)declared) f->touched[f->posts[k].source-declared] = true;
        }
        for (size_t k = 0; k < f->nresults; ++k)
            if (f->results[k].source >= (int)declared) f->touched[f->results[k].source-declared] = true;
        for (size_t k = 0; k < declared; ++k)
            if (f->stores[k] >= (int)declared) f->touched[f->stores[k]-declared] = true;
        if (f->result_from >= 0 && f->result_path) {   /* a result returned from a pointer field */
            size_t input; Range relative;
            if (!result_description(o,f,&input,&relative)) return false;
            if (input >= declared) f->touched[input-declared] = true;
        }
        for (bool changed = true; changed;) {
            changed = false;
            for (size_t k = 0; k < f->nfields; ++k)
                if (f->touched[k] && f->fields[k].through >= 0 &&
                    !f->touched[f->fields[k].through]) {
                    f->touched[f->fields[k].through] = true;
                    changed = true;
                }
        }
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t i = 0; i < o->nreaches; ++i) {
            struct Reach *r = &o->reaches[i];
            if (r->callee->touched[r->through] && !r->caller->touched[r->part]) {
                r->caller->touched[r->part] = true; changed = true;
            }
        }
    }
    return true;
}
/* The survey starts from interfaces that hold only what contracts name, and
   in each round a call lends the callee only the parts and bytes known so far
   to be reached; rounds repeat, callees first, until nothing more is reached.
   A part that a callee never takes is thus never lent, nor required. */
bool ce_own_frame_interfaces(Ownership *o) {
    size_t *order = ce_alloc(o->arena,(o->nfunctions ? o->nfunctions : 1)*sizeof(*order));
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i]; size_t n = f->nfields ? f->nfields : 1, np = f->entity->type->nparameters;
        f->touched = ce_alloc(o->arena,n*sizeof(*f->touched)); memset(f->touched,0,n*sizeof(*f->touched));
        f->kept = ce_alloc(o->arena,n*sizeof(*f->kept));
        f->footprints = ce_alloc(o->arena,(np ? np : 1)*sizeof(*f->footprints));
        for (size_t j = 0; j < np; ++j) f->footprints[j] = (Footprint){.framed = byte_frameable(o,f,j)};
        order[i] = i;
    }
    o->nreaches = 0;
    if (!close_fields(o)) return false;
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        memcpy(f->kept,f->touched,(f->nfields ? f->nfields : 1)*sizeof(*f->kept));
    }
    FILE *plan = o->plan; o->plan = NULL; o->surveying = true;
    bool ok = true, grew = true;
    for (size_t round = 0; ok && grew; ++round) {
        grew = false; o->nreaches = 0; o->nedges = 0;
        for (size_t i = 0; i < o->nfunctions; ++i) {
            Function *f = &o->functions[i];
            memset(f->touched,0,(f->nfields ? f->nfields : 1)*sizeof(*f->touched));
        }
        for (size_t r = 0; ok && r < o->nfunctions; ++r) {
            Function *f = &o->functions[order[r]];
            if (!f->checked) continue;
            if (!f->body) { ok = ce_own_malformed(o,f->spec,"checked function has no body"); break; }
            o->ntouches = 0;
            CeArena body = {0}; CeArena *previous = o->arena; o->arena = &body;
            ok = ce_own_function_body(o,f);
            finish_body_arena(o,f,&body,previous);
            if (ok && settle_footprint(o,f)) grew = true;
        }
        if (ok && round == 0) order_callees_first(o,order);
        if (ok) ok = close_fields(o);
        for (size_t i = 0; ok && i < o->nfunctions; ++i) {
            Function *f = &o->functions[i];
            for (size_t k = 0; k < f->nfields; ++k)
                if (f->touched[k] && !f->kept[k]) { f->kept[k] = true; grew = true; }
        }
    }
    o->surveying = false; o->plan = plan; o->function = NULL;
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        f->portable_signature = NULL;
        memcpy(f->touched,f->kept,(f->nfields ? f->nfields : 1)*sizeof(*f->touched));
        f->kept = NULL;
    }
    if (!ok) return false;
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i]; size_t declared = f->entity->type->nparameters, kept = 0;
        if (!frameable(o,f)) continue;
        size_t *place = ce_alloc(o->arena,(f->nfields ? f->nfields : 1)*sizeof(*place));
        FieldPart *parts = ce_alloc(o->arena,(f->nfields ? f->nfields : 1)*sizeof(*parts));
        for (size_t k = 0; k < f->nfields; ++k) {
            place[k] = kept;
            if (f->touched[k]) parts[kept++] = f->fields[k];
        }
        if (kept == f->nfields) continue;
        for (size_t k = 0; k < f->nposts; ++k) {
            f->posts[k].part = place[f->posts[k].part];
            if (f->posts[k].source >= (int)declared) f->posts[k].source = (int)(declared + place[f->posts[k].source-declared]);
        }
        for (size_t k = 0; k < f->nresults; ++k)
            if (f->results[k].source >= (int)declared) f->results[k].source = (int)(declared + place[f->results[k].source-declared]);
        for (size_t k = 0; k < declared; ++k)
            if (f->stores[k] >= (int)declared) f->stores[k] = (int)(declared + place[f->stores[k]-declared]);
        for (size_t k = 0; k < kept; ++k)
            if (parts[k].through >= 0) parts[k].through = (int)place[parts[k].through];
        f->fields = parts; f->nfields = kept;
        bool *touched = ce_alloc(o->arena,(kept ? kept : 1)*sizeof(*touched));
        for (size_t k = 0; k < kept; ++k) touched[k] = true;
        f->touched = touched; f->portable_signature = NULL;
    }
    return true;
}

bool ce_own_check_function(Ownership *o, Function *f) {
    FILE *destination = o->plan;
    char *buffer = NULL; size_t length = 0;
    if (destination && !(o->plan = open_memstream(&buffer,&length))) return ce_own_fail(o,f->body,"cannot allocate ownership plan");
    CeArena body = {0}; CeArena *previous = o->arena; o->arena = &body;
    bool ok = ce_own_function_body(o,f);
    if (destination) {
        if (fclose(o->plan)) ok = false;
        o->plan = destination;
        if (ok) {
            fprintf(destination," (function %.*s",(int)f->name.len,f->name.data);
            if (!ce_own_write_signature(o,destination,f)) ok = false;
            fputs(" (inputs",destination);
            for (size_t i = 0; i < f->nparameters; ++i)
                if (f->footprints && f->footprints[i].framed)
                    for (size_t k = 0; k < f->footprints[i].nparts; ++k) fprintf(destination," %zu",f->footprints[i].roots[k]);
                else fprintf(destination," %zu",f->input_roots[i]);
            for (size_t i = 0; i < f->nfields; ++i) fprintf(destination," %zu",f->fields[i].input);
            for (size_t i = 0; i < o->sema->nentities; ++i) if (f->global_roots[i])
                fprintf(destination," %zu",f->global_roots[i]);
            fputs(") (ambient) (returns ",destination);
            if (!ce_own_reference_type(o,f->entity->type->base)) fputs("value",destination);
            else if (f->result_family) fprintf(destination,"own %u %s",f->result_family,
                f->result_nullable || ce_own_counted(o,f->entity->type->base) ? "nullable" : "nonnull");
            else if (f->result_static) fprintf(destination,"static %s",f->result_nullable ? "nullable" : "nonnull");
            else if (ce_own_view(o,f->entity->type->base) || buffer_root_in(f,f->allowed_result.range.root) ||
                     element_root_in(f,f->allowed_result.range.root)) {
                Range shown = f->allowed_result.range;
                if (element_root_in(f,shown.root)) { shown.first = 0; shown.count = 1; }
                fputs("view ",destination); range_plan(destination,shown);
                fprintf(destination," %s",ce_own_reference_read_only(o,f->entity->type->base) ? "read" : "write");
            }
            else {
                fputs("borrow ",destination); range_plan(destination,f->allowed_result.range);
                fprintf(destination," %s %s",ce_own_reference_read_only(o,f->entity->type->base) ? "read" : "write",
                    f->result_nullable || ce_own_counted(o,f->entity->type->base) ? "nullable" : "nonnull");
            }
            fputs(") (body\n",destination);
            if (fwrite(buffer,1,length,destination) != length) ok = false;
            fputs(" ))\n",destination);
        }
        free(buffer);
    }
    finish_body_arena(o,f,&body,previous);
    return ok;
}
