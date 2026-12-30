#define _POSIX_C_SOURCE 200809L
#include "ownership_internal.h"


static const char *infer_ownership_kind(const char *message) {
    if (strstr(message,"overlapping loan")) return "loan-conflict";
    if (strstr(message,"write through a shared loan")) return "permission-violation";
    if (strstr(message,"no live loan")) return "missing-loan";
    if (strstr(message,"was released or moved") || strstr(message,"already ended")) return "use-after-release";
    if (strstr(message,"uninitialized or moved")) return "use-after-move";
    if (strstr(message,"not released") || strstr(message,"unconsumed") || strstr(message,"live owner")) return "resource-leak";
    if (strstr(message,"only borrowed") || strstr(message,"may be shared")) return "permission-violation";
    if (strstr(message,"outlives") || strstr(message,"non-static borrow") || strstr(message,"escapes")) return "lifetime-escape";
    if (strstr(message,"branches") || strstr(message,"backedge") || strstr(message,"paths that meet")) return "join-mismatch";
    if (strstr(message,"checked body or an explicit foreign obligation")) return "unchecked-call";
    if (strstr(message,"null") || strstr(message,"nullable")) return "nullability-error";
    return "ownership-error";
}

bool ce_own_fail(Ownership *o, const CeTree *site, const char *format, ...) {
    char message[640]; va_list args;
    va_start(args,format); vsnprintf(message,sizeof(message),format,args); va_end(args);
    const CePPOrigin *origin = site ? ce_pp_origin(o->pp,site->offset) : NULL;
    if (o->diag && !o->diag->present) {
        o->diag->present = true;
        o->diag->severity = "error";
        if (!o->diag->kind) o->diag->kind = infer_ownership_kind(message);
        if (!o->diag->file[0]) {
            if (origin) {
                snprintf(o->diag->file,sizeof o->diag->file,"%s",origin_file(origin));
                o->diag->line = origin_line(origin);
            } else if (o->identity) {
                snprintf(o->diag->file,sizeof o->diag->file,"%s",o->identity);
            }
        }
        if (!o->diag->function[0] && o->function)
            snprintf(o->diag->function,sizeof o->diag->function,"%.*s",
                     (int)o->function->name.len,(const char *)o->function->name.data);
        if (!o->diag->has_region && o->function) {
            o->diag->has_region = true;
            o->diag->region = o->state.scope;
        }
        snprintf(o->diag->message,sizeof o->diag->message,"%s",message);
    }
    return ce_error(o->error,o->declaration->offset,"ownership%s%.*s%s%s%s%u: %s",
        o->function ? " in " : "",o->function ? (int)o->function->name.len : 0,
        o->function ? o->function->name.data : (const unsigned char *)"",
        origin ? " at " : "",origin ? origin_file(origin) : "",origin ? ":" : "",
        origin ? origin_line(origin) : 0,message);
}
static bool atom_within(const CeAtom *root, const CeAtom *site) {
    if (root == site) return true;
    if (root->kind == CE_ATOM_LIST) for (size_t i = 0; i < root->len; ++i)
        if (atom_within(root->items[i],site)) return true;
    return false;
}
unsigned ce_own_text_line(CeText text, size_t offset) {
    unsigned line = 1;
    for (size_t i = 0; i < offset && i < text.len; ++i) line += text.data[i] == '\n';
    return line;
}
/* A contract error is placed at its own item: in the unit, or at the line of
   the interface file that supplied it. */
bool ce_own_malformed(Ownership *o, const CeAtom *site, const char *message) {
    o->contract_error = true;
    if (o->contract) message = ce_format(o->arena,"%.*s: %s",(int)o->contract->name.len,(const char *)o->contract->name.data,message);
    for (size_t i = 0; i < o->ninterfaces; ++i) if (atom_within(o->interfaces[i].root,site)) {
        unsigned line = ce_own_text_line(o->interfaces[i].text,site->offset);
        if (o->diag && !o->diag->present) {
            o->diag->present = true;
            o->diag->severity = "error";
            o->diag->kind = "contract-error";
            snprintf(o->diag->file,sizeof o->diag->file,"%s",o->interfaces[i].path);
            o->diag->line = line;
            snprintf(o->diag->message,sizeof o->diag->message,"%s",message);
        }
        return ce_error(o->error,o->declaration->offset,"ownership: %s (%s:%u)",message,
                        o->interfaces[i].name,line);
    }
    if (o->diag && !o->diag->present) {
        o->diag->present = true;
        o->diag->severity = "error";
        o->diag->kind = "contract-error";
        if (o->contract_file) {
            snprintf(o->diag->file,sizeof o->diag->file,"%s",o->contract_file);
            if (o->contract_source.data) o->diag->line = ce_own_text_line(o->contract_source,site->offset);
        } else if (o->identity) {
            snprintf(o->diag->file,sizeof o->diag->file,"%s",o->identity);
        }
        snprintf(o->diag->message,sizeof o->diag->message,"%s",message);
    }
    return ce_error(o->error,site->offset,"ownership: %s",message);
}

View *ce_own_view(Ownership *o, const CeType *type) {
    if (!ce_type_record(type)) return NULL;
    for (size_t i = 0; i < o->nviews; ++i) if (o->views[i].type->tag == type->tag) return &o->views[i];
    return NULL;
}
bool ce_own_reference_type(Ownership *o, const CeType *type) { return pointer(type) || ce_own_view(o,type); }
/* A counted object may have other holders, whatever C's qualifiers say. */
bool ce_own_reference_read_only(Ownership *o, const CeType *type) {
    View *v = ce_own_view(o,type); return v ? !v->write : read_only(type) || ce_own_counted(o,type);
}
bool ce_own_view_origin_compatible(Ownership *o, const CeType *target, const CeType *source) {
    View *to = ce_own_view(o,target), *from = ce_own_view(o,source);
    return to && from && !from->family && (!to->write || from->write) &&
        to->stride == from->stride && ce_type_similar(to->data->type->base,from->data->type->base);
}
Capability *ce_own_capability(Ownership *o, const CeType *type) {
    if (!ce_type_record(type)) return NULL;
    for (size_t i = 0; i < o->ncapabilities; ++i)
        if (o->capabilities[i].type->tag == type->tag) return &o->capabilities[i];
    return NULL;
}
Capability *ce_own_capability_family(Ownership *o, unsigned brand) {
    for (size_t i = 0; i < o->ncapabilities; ++i)
        if (o->capabilities[i].family == brand) return &o->capabilities[i];
    return NULL;
}

bool ce_own_contains_capability(Ownership *o, const CeType *type, unsigned depth) {
    if (!type || depth > 64) return true;
    if (pointer(type)) return false;
    if (ce_own_capability(o,type)) return true;
    if (type->kind == CE_T_ARRAY) return ce_own_contains_capability(o,type->base,depth+1);
    if (ce_type_record(type) && type->tag && type->tag->record)
        for (size_t i = 0; i < type->tag->record->nmembers; ++i)
            if (ce_own_contains_capability(o,type->tag->record->members[i].type,depth+1)) return true;
    return false;
}
RecordSpec *ce_own_record_spec(Ownership *o, const CeType *type) {
    if (!ce_type_record(type)) return NULL;
    for (size_t i = 0; i < o->nrecords; ++i) if (o->records[i].type->tag == type->tag) return &o->records[i];
    return NULL;
}
FieldSpec *ce_own_field_spec(Ownership *o, const CeType *type, CeText name) {
    RecordSpec *r = ce_own_record_spec(o,type);
    if (r) for (size_t i = 0; i < r->len; ++i) if (same(r->fields[i].name,name)) return &r->fields[i];
    return NULL;
}

bool ce_own_reference_record(const CeType *type, unsigned depth) {
    if (!type || depth > 64) return true;
    if (pointer(type)) return true;
    if (type->kind == CE_T_ARRAY) return ce_own_reference_record(type->base,depth+1);
    if (ce_type_record(type) && type->tag && type->tag->record)
        for (size_t i = 0; i < type->tag->record->nmembers; ++i)
            if (ce_own_reference_record(type->tag->record->members[i].type,depth+1)) return true;
    return false;
}

unsigned ce_own_family(Ownership *o, CeText name) {
    for (size_t i = 0; i < o->nfamilies; ++i) if (same(name,o->families[i])) return (unsigned)i+1;
    CeText *values = ce_alloc(o->arena,(o->nfamilies+1)*sizeof(*values));
    if (o->nfamilies) memcpy(values,o->families,o->nfamilies*sizeof(*values));
    values[o->nfamilies++] = name; o->families = values; return (unsigned)o->nfamilies;
}
Function *ce_own_function_named(Ownership *o, CeText name) {
    for (size_t i = 0; i < o->nfunctions; ++i) if (same(o->functions[i].name,name)) return &o->functions[i];
    return NULL;
}
/* The family's reallocation interface, (resize NAME) in its allocator. */
Function *ce_own_reallocation(Ownership *o, unsigned family) {
    for (size_t i = 0; family && i < o->nfunctions; ++i)
        if (o->functions[i].reallocate_family == family) return &o->functions[i];
    return NULL;
}
Callback *ce_own_callback_named(Ownership *o, CeText name) {
    for (size_t i = 0; i < o->ncallbacks; ++i) if (same(o->callbacks[i].name,name)) return &o->callbacks[i];
    return NULL;
}


bool ce_own_natural(const CeAtom *a, size_t *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    size_t value = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9' || value > (SIZE_MAX-(c-'0'))/10) return false;
        value = value*10+(c-'0');
    }
    *out = value; return true;
}

bool ce_own_whole_source(Ownership *o, const Function *f, int source) {
    size_t declared = f->entity->type->nparameters;
    if (source < 0) return false;
    if ((size_t)source < declared) return f->buffers[source] || f->elements[source] ||
        ce_own_view(o,f->entity->type->parameters[source]);
    const FieldPart *part = &f->fields[(size_t)source-declared];
    return ce_own_view(o,part->field->type) || (part->field->counted && !part->owning);
}
/* A pointer field that receives a whole input must hold it whole: a view or
 * a counted buffer, never a fixed pointee. */
bool ce_own_whole_destination(Ownership *o, const Function *f, const FieldPost *post) {
    return !ce_own_whole_source(o,f,post->source) || ce_own_view(o,post->field->type) || post->field->counted ||
        ce_own_fail(o,f->body,"a pointer field that is not counted cannot hold a whole buffer");
}

bool ce_own_plain_elements(Ownership *o, const CeType *element) {
    return element && ce_type_complete(element) && !ce_type_void(element) &&
        ce_type_size(o->sema,element) && !ce_type_contains_pointer(element) &&
        !ce_own_view(o,element) && !ce_own_capability(o,element) && !ce_own_contains_capability(o,element,0);
}

/* A reference-bearing row can be traversed as a single frozen extent
   only when every pointer it exposes is a declared shared borrow. There
   is no per-index proof of exclusive access or transfer of authority. */
static bool shared_elements(Ownership *o, const CeType *type, unsigned depth) {
    if (!type || depth > 64 || !ce_type_complete(type) ||
        (type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))) return false;
    if (type->kind == CE_T_ARRAY)
        return type->length > 0 && shared_elements(o,type->base,depth+1);
    if (ce_own_plain_elements(o,type)) return true;
    View *view = ce_own_view(o,type);
    if (view) return !view->family && !view->write;
    if (type->kind != CE_T_STRUCT || !ce_own_record_spec(o,type)) return false;
    CeRecord *layout = type->tag->record;
    for (size_t i = 0; i < layout->nmembers; ++i) {
        CeMember *member = &layout->members[i];
        if (member->bitfield || member->anonymous) return false;
        if (!pointer(member->type)) {
            if (!shared_elements(o,member->type,depth+1)) return false;
            continue;
        }
        FieldSpec *field = ce_own_field_spec(o,type,member->name);
        if (!field || field->write || field->family || field->opaque || field->callback ||
            field->is_static || !ce_own_plain_elements(o,member->type->base)) return false;
    }
    return true;
}

CeEntity *ce_own_typedef_named(Ownership *o, CeText name) {
    for (size_t j = 0; j < o->sema->nentities; ++j) {
        CeEntity *e = o->sema->entities[j];
        if (e->kind == CE_ENTITY_TYPEDEF && e->scope == CE_SCOPE_FILE && same(e->name,name)) return e;
    }
    return NULL;
}

static bool check_pragmas(Ownership *o, const CeTree *t) {
    if (t->production == -1 && t->spelling.len >= 8 && !memcmp(t->spelling.data,"#pragma ",8)) {
        CeText rest = {t->spelling.data+8,t->spelling.len-8};
        while (rest.len && (rest.data[0] == ' ' || rest.data[0] == '\t')) { ++rest.data; --rest.len; }
        const char *accepted[] = {"GCC diagnostic ","clang diagnostic ","GCC visibility ","STDC "};
        bool known = false;
        for (size_t i = 0; i < sizeof(accepted)/sizeof(*accepted); ++i) {
            size_t n = strlen(accepted[i]);
            if (rest.len >= n && !memcmp(rest.data,accepted[i],n)) known = true;
        }
        if (!known) return ce_own_fail(o,t,"pragma has no admitted layout or ownership semantics");
    }
    for (size_t i = 0; i < t->len; ++i) if (!check_pragmas(o,t->children[i])) return false;
    return true;
}


static bool has_post_test(Ownership *o, const CeTree *tree) {
    if (!tree) return false;
    if (kind(o,tree)==CE_K_DoWhile) return true;
    for (size_t i=0; i<tree->len; ++i) if (has_post_test(o,tree->children[i])) return true;
    return false;
}

/* Two items for one function state one contract when they have the same
   kind and the same parts, whether the name stands alone or in a group. */
static bool one_contract(const CeAtom *a, const CeAtom *b) {
    if (a->len != b->len || !ce_atom_equal(a->items[0],b->items[0])) return false;
    for (size_t i = 2; i < a->len; ++i) if (!ce_atom_equal(a->items[i],b->items[i])) return false;
    return true;
}

/* What a function type states by a typedef name of parameter J, or of the
   result, which comes after the parameters. */
static const Convention *convention(const Ownership *o, const CeType *function, size_t j) {
    bool result = j == function->nparameters;
    const CeType *type = result ? function->base : function->parameters[j];
    for (size_t i = 0; type->alias && i < o->nconventions; ++i)
        if (o->conventions[i].entity == type->alias && o->conventions[i].result == result) return &o->conventions[i];
    return NULL;
}
/* What all declarations of F together state of it. */
static const Convention *stated(const Ownership *o, Function *f, size_t j) {
    const CeType *type = f->entity->type; const Convention *c = convention(o,type,j);
    for (size_t i = 0; i < o->sema->nredeclarations; ++i) {
        const CeRedeclaration *r = &o->sema->redeclarations[i];
        if (r->entity != f->entity || r->type->nparameters != type->nparameters) continue;
        const Convention *here = convention(o,r->type,j);
        if (!here) continue;
        bool free = c && (c->is == CE_IS_UNCOUNTED || here->is == CE_IS_UNCOUNTED);   /* nothing is owed */
        if (c && !f->contradicted && (free ? c->is && here->is && c->is != here->is :
            here->owned != c->owned || here->unshared != c->unshared || here->family != c->family)) f->contradicted = r->node;
        if (!c || here->is > c->is) c = here;
    }
    return c;
}
/* The ownership that the declarations of F state of its counted pointers. A
   borrowed result comes from the one parameter that they borrow. Of other
   pointers a declaration states nothing. */
static void declared_ownership(Ownership *o, Function *f) {
    CeType *ft = f->entity->type; int lender = -1; size_t lenders = 0;
    f->unstated = ft->variadic || !ft->prototype;
    for (size_t j = 0; j < ft->nparameters; ++j) {
        CeType *type = ft->parameters[j];
        const Convention *c = ce_own_counted(o,type) ? stated(o,f,j) : NULL;
        if (!c) { f->unstated |= pointer(type) || ce_own_reference_record(type,0); continue; }
        f->typed[j] = true; f->unshared[j] = c->unshared;
        if (c->owned) { f->modes[j] = 2; f->families[j] = c->family; }
        else { lender = (int)j; ++lenders; }
    }
    if (!ce_own_counted(o,ft->base)) { f->unstated |= pointer(ft->base) || ce_own_reference_record(ft->base,0); return; }
    const Convention *c = stated(o,f,ft->nparameters);
    if (!c || (!c->owned && lenders != 1)) { f->unstated = true; return; }
    f->result_typed = true;
    f->result_is = c->is;
    if (c->owned) f->result_family = c->family; else f->result_from = lender;
}

static void function_init(Ownership *o, Function *f, CeEntity *entity) {
    *f = (Function){.name=entity->name,.entity=entity,.result_from=-1,.allocation_count=-1};
    size_t n = entity->type->nparameters;
    f->parameters = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->parameters));
    f->stores = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->stores));
    f->store_paths = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->store_paths));
    memset(f->store_paths,0,(n ? n : 1)*sizeof(*f->store_paths));
    f->modes = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->modes));
    f->families = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->families));
    f->nullable = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->nullable));
    f->buffers = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->buffers));
    f->elements = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->elements));
    f->opaques = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->opaques));
    f->shallow = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->shallow));
    f->contexts = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->contexts));
    f->callbacks = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->callbacks));
    memset(f->callbacks,0,(n ? n : 1)*sizeof(*f->callbacks));
    f->takes_records = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->takes_records));
    memset(f->takes_records,0,(n ? n : 1)*sizeof(*f->takes_records));
    f->updates_records = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->updates_records));
    memset(f->updates_records,0,(n ? n : 1)*sizeof(*f->updates_records));
    f->slots = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->slots));
    memset(f->slots,0,(n ? n : 1)*sizeof(*f->slots));
    f->reallocates = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->reallocates));
    memset(f->reallocates,0,(n ? n : 1)*sizeof(*f->reallocates));
    f->initializes = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->initializes));
    memset(f->initializes,0,(n ? n : 1)*sizeof(*f->initializes));
    f->shares = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->shares)); memset(f->shares,0,(n ? n : 1)*sizeof(*f->shares));
    f->share_counts = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->share_counts));
    f->unshared = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->unshared)); memset(f->unshared,0,(n ? n : 1)*sizeof(*f->unshared));
    f->reads = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->reads)); memset(f->reads,0,(n ? n : 1)*sizeof(*f->reads));
    f->tests = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->tests)); memset(f->tests,0,(n ? n : 1)*sizeof(*f->tests));
    f->objects = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->objects)); memset(f->objects,0,(n ? n : 1)*sizeof(*f->objects));
    f->typed = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->typed)); memset(f->typed,0,(n ? n : 1)*sizeof(*f->typed));
    memset(f->nullable,0,(n ? n : 1)*sizeof(*f->nullable));
    memset(f->buffers,0,(n ? n : 1)*sizeof(*f->buffers));
    memset(f->elements,0,(n ? n : 1)*sizeof(*f->elements));
    memset(f->opaques,0,(n ? n : 1)*sizeof(*f->opaques));
    memset(f->shallow,0,(n ? n : 1)*sizeof(*f->shallow));
    memset(f->contexts,0,(n ? n : 1)*sizeof(*f->contexts));
    f->input_roots = ce_alloc(o->arena,(n ? n : 1)*sizeof(*f->input_roots));
    memset(f->input_roots,0,(n ? n : 1)*sizeof(*f->input_roots));
    f->global_roots = ce_alloc(o->arena,o->sema->nentities*sizeof(*f->global_roots));
    memset(f->global_roots,0,o->sema->nentities*sizeof(*f->global_roots));
    for (size_t j = 0; j < n; ++j) {
        f->stores[j] = -1; f->share_counts[j] = -1;
        f->modes[j] = pointer(entity->type->parameters[j]) && !read_only(entity->type->parameters[j]);
        f->families[j] = 0;
    }
    declared_ownership(o,f);
}

static bool signature(Ownership *o, Function *f, const CeAtom *spec) {
    o->contract = f;
    if (!ce_own_signature(o,f,spec)) return false;
    o->contract = NULL;
    return true;
}

static const char *pp_invocation_file(const CePPOrigin *origin) {
    if (!origin) return NULL;
    const CePPExpansion *chain = origin->expansion ? origin->expansion : origin->argument;
    if (chain) {
        while (chain->parent) chain = chain->parent;
        if (chain->file) return chain->file;
    }
    return origin->file;
}

static bool function_in_unit(const Ownership *o, const CeTree *def, const CeTree *body) {
    const char *def_file = pp_invocation_file(ce_pp_origin(o->pp,def->offset));
    const char *body_file = pp_invocation_file(ce_pp_origin(o->pp,body->offset));
    return (def_file && ce_same_file(def_file,o->identity)) ||
           (body_file && ce_same_file(body_file,o->identity));
}

/* (header "NAME" (obligation "...")): what NAME declares and no item names is
   native under the ownership that its declaration states. A declaration that
   leaves the ownership of a pointer open gives a caller nothing to go by, so a
   checked body cannot call it. */
static bool in_header(const Ownership *o, const CeTree *site, CeText name) {
    const CePPOrigin *origin = site ? ce_pp_origin(o->pp,site->offset) : NULL;
    size_t length = origin && origin->file ? strlen(origin->file) : 0;
    return length >= name.len && !memcmp(origin->file+length-name.len,name.data,name.len) &&
        (length == name.len || origin->file[length-name.len-1] == '/');
}
static bool trusted_headers(Ownership *o) {
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (!head(spec,"header")) continue;
        if (spec->len != 3 || spec->items[1]->kind != CE_ATOM_TEXT || !spec->items[1]->text.len || !head(spec->items[2],"obligation") ||
            spec->items[2]->len != 2 || spec->items[2]->items[1]->kind != CE_ATOM_TEXT || !spec->items[2]->items[1]->text.len)
            return ce_own_malformed(o,spec,"header requires the end of a header's path and an obligation");
        for (size_t j = 0; j < o->nfunctions; ++j) {
            Function *f = &o->functions[j];
            if (f->spec || !in_header(o,f->entity->declaration,spec->items[1]->text) ||
                (f->body && !in_header(o,f->body,spec->items[1]->text))) continue;
            f->checked = false;
            if (f->unstated) continue;
            f->implied = f->foreign = true; f->unchecked = f->body != NULL;
            f->obligation = spec->items[2]->items[1]->text;
        }
    }
    return true;
}
/* (static NAME (obligation "...")): the pointer object NAME always refers to
   static storage. In the records a read of it is a call that returns that
   reference, under the obligation. */
static bool static_object(Ownership *o, const CeAtom *spec, bool beside_header) {
    CeEntity *e = NULL;
    if (spec->len != 3 || spec->items[1]->kind != CE_ATOM_SYMBOL || !head(spec->items[2],"obligation") ||
        spec->items[2]->len != 2 || spec->items[2]->items[1]->kind != CE_ATOM_TEXT || !spec->items[2]->items[1]->text.len)
        return ce_own_malformed(o,spec,"static requires a pointer object and an obligation");
    for (size_t j = 0; j < o->sema->nentities; ++j) {
        CeEntity *candidate = o->sema->entities[j];
        if (candidate->kind == CE_ENTITY_OBJECT && candidate->scope == CE_SCOPE_FILE && same(candidate->name,spec->items[1]->text)) e = candidate;
    }
    if (!e && beside_header) return true;
    if (!e || !pointer(e->type) || o->statics[e->id-1] || o->global_owners[e->id-1].len)
        return ce_own_malformed(o,spec,"static names one file-scope pointer object without another contract");
    CeType *read = ce_type_new(o->sema,CE_T_FUNCTION); read->base = e->type; read->prototype = true;
    CeEntity *entity = ce_alloc(o->arena,sizeof(*entity));
    *entity = (CeEntity){.kind=CE_ENTITY_FUNCTION,.scope=CE_SCOPE_FILE,.linkage=CE_LINKAGE_EXTERNAL,.type=read,
                         .name=ce_cstr(o->arena,ce_format(o->arena,"@static/%.*s",(int)e->name.len,(const char *)e->name.data))};
    Function *f = &o->functions[o->nfunctions++]; function_init(o,f,entity);
    f->spec = spec; f->foreign = f->interface_callable = true; f->imported = beside_header;
    f->result_static = true; f->result_family = 0; f->result_from = -1;
    f->obligation = spec->items[2]->items[1]->text;
    o->statics[e->id-1] = f;
    return true;
}
/* The functions and static objects that a checked body names. */
static void mark_named(Ownership *o, const CeTree *t) {
    CeEntity *e = named_variable(o,t);
    Function *f = e && e->kind == CE_ENTITY_FUNCTION ? ce_own_function_named(o,e->name) : e && e->id ? o->statics[e->id-1] : NULL;
    if (f) f->named = true;
    for (size_t i = 0; i < t->len; ++i) mark_named(o,t->children[i]);
}

static bool check(Ownership *o, const CeTree *tree) {
    if (!check_pragmas(o,tree)) return false;
    if (kind(o,tree) == CE_K_GNUEmptyTranslationUnit) return ce_own_malformed(o,o->declaration,"ownership declaration checked no function bodies");
    o->functions = ce_alloc(o->arena,(o->sema->nentities+o->declaration->len)*sizeof(*o->functions));
    o->callbacks = ce_alloc(o->arena,o->declaration->len*sizeof(*o->callbacks));
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (!head(spec,"callback")) continue;
        if (spec->len < 3 || spec->items[1]->kind != CE_ATOM_SYMBOL || ce_own_callback_named(o,spec->items[1]->text))
            return ce_own_malformed(o,spec,"callback requires a distinct name and a field or nonempty targets");
        const CeAtom *selector = spec->items[2];
        bool field = head(selector,"field");
        CeEntity *anchor = NULL; CeType *type = NULL;
        if (field) {
            if (selector->len != 3 || selector->items[1]->kind != CE_ATOM_SYMBOL || selector->items[2]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,selector,"callback field expects a structure typedef and member");
            anchor = ce_own_typedef_named(o,selector->items[1]->text);
            if (imported(o,i) && (!anchor || (anchor->type->kind == CE_T_STRUCT &&
                (!anchor->type->tag || !anchor->type->tag->record || !anchor->type->tag->record->complete)))) continue;
            if (!anchor || anchor->type->kind != CE_T_STRUCT || !anchor->type->tag || !anchor->type->tag->record ||
                !anchor->type->tag->record->complete)
                return ce_own_malformed(o,selector,"callback field requires a complete structure typedef");
            for (size_t j = 0; j < anchor->type->tag->record->nmembers; ++j) {
                CeMember *member = &anchor->type->tag->record->members[j];
                if (same(member->name,selector->items[2]->text)) type = member->type;
            }
        } else {
            if (spec->len != 3 || !head(selector,"targets") || selector->len < 2)
                return ce_own_malformed(o,spec,"callback requires a function-pointer typedef and nonempty targets");
            anchor = ce_own_typedef_named(o,spec->items[1]->text);
            type = anchor ? anchor->type : NULL;
            if (!type && imported(o,i)) continue;
        }
        if (!pointer(type) || type->base->kind != CE_T_FUNCTION || !type->base->prototype || type->base->variadic)
            return ce_own_malformed(o,spec,"callback requires a nonvariadic function-pointer prototype typedef");
        o->callbacks[o->ncallbacks++] = (Callback){.name=spec->items[1]->text,.type=type,.spec=spec,.anchor=anchor};
    }
    o->unit = tree;
    o->global_owners = ce_alloc(o->arena,o->sema->nentities*sizeof(*o->global_owners));
    memset(o->global_owners,0,o->sema->nentities*sizeof(*o->global_owners));
    o->statics = ce_alloc(o->arena,o->sema->nentities*sizeof(*o->statics));
    memset(o->statics,0,o->sema->nentities*sizeof(*o->statics));
    o->capabilities = ce_alloc(o->arena,o->declaration->len*sizeof(*o->capabilities));
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (!head(spec,"capability")) continue;
        bool counted = spec->len == 4 && symbol(spec->items[3],"counted");
        if ((spec->len != 3 && !counted) || spec->items[1]->kind != CE_ATOM_SYMBOL || spec->items[2]->kind != CE_ATOM_SYMBOL)
            return ce_own_malformed(o,spec,"capability requires a structure typedef and an authority family, and may be counted");
        CeType *type = NULL;
        for (size_t j = 0; j < o->sema->nentities; ++j) {
            CeEntity *e = o->sema->entities[j];
            if (e->kind == CE_ENTITY_TYPEDEF && e->scope == CE_SCOPE_FILE && same(e->name,spec->items[1]->text)) type = e->type;
        }
        if (!type && imported(o,i)) continue;
        if (!type || type->kind != CE_T_STRUCT || !type->tag || !type->tag->record ||
            !type->tag->record->complete || type->tag->record->flexible || ce_own_capability(o,type))
            return ce_own_malformed(o,spec,"capability requires a distinct complete structure typedef");
        unsigned brand = ce_own_family(o,spec->items[2]->text);
        if (ce_own_capability_family(o,brand)) return ce_own_malformed(o,spec,"distinct capability types require distinct authority families");
        o->capabilities[o->ncapabilities++] = (Capability){type,brand,counted};
    }
    o->conventions = ce_alloc(o->arena,o->declaration->len*sizeof(*o->conventions));
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i]; bool result = head(spec,"result");
        if (!result && !head(spec,"parameter")) continue;
        CeEntity *named = spec->len > 1 && spec->items[1]->kind == CE_ATOM_SYMBOL ? ce_own_typedef_named(o,spec->items[1]->text) : NULL;
        if (!named && imported(o,i)) continue;
        unsigned family = named ? ce_own_counted(o,named->type) : 0;
        const CeAtom *states = spec->len == 3 ? spec->items[2] : NULL;
        unsigned char is = result && states && states->kind == CE_ATOM_LIST && states->len == 3 ? ce_own_result_is(states->items[2]) : 0;
        bool owned = states && head(states,result ? "returns-own" : "owns") && states->len == (is ? 3 : 2) &&
            states->items[1]->kind == CE_ATOM_SYMBOL && family == ce_own_family(o,states->items[1]->text);
        bool unshared = states && !result && head(states,"unshared") && states->len == 1;
        bool borrowed = states && head(states,result ? "returns-borrow" : "borrows") && states->len == 1;
        if (!family || (!owned && !unshared && !borrowed)) return ce_own_malformed(o,spec,result ?
            "result names a pointer typedef of a counted object and states (returns-own FAMILY [object | uncounted]) or (returns-borrow)" :
            "parameter names a pointer typedef of a counted object and states (owns FAMILY), (unshared) or (borrows)");
        for (size_t j = 0; j < o->nconventions; ++j) if (o->conventions[j].entity == named && o->conventions[j].result == result)
            return ce_own_malformed(o,spec,"one typedef states one ownership");
        o->conventions[o->nconventions++] = (Convention){named,result,owned,unshared,family,is};
    }
    o->views = ce_alloc(o->arena,o->declaration->len*sizeof(*o->views));
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (!head(spec,"view")) continue;
        if ((spec->len < 5 || spec->len > 7) || spec->items[1]->kind != CE_ATOM_SYMBOL ||
            spec->items[2]->kind != CE_ATOM_SYMBOL || spec->items[3]->kind != CE_ATOM_SYMBOL ||
            (!symbol(spec->items[4],"read") && !symbol(spec->items[4],"write")))
            return ce_own_malformed(o,spec,"view requires a type, data field, length field and read/write mode");
        CeType *type = NULL;
        for (size_t j = 0; j < o->sema->nentities; ++j) {
            CeEntity *e = o->sema->entities[j];
            if (e->kind == CE_ENTITY_TYPEDEF && same(e->name,spec->items[1]->text)) type = e->type;
        }
        if (!type && imported(o,i)) continue;
        if (!type || type->kind != CE_T_STRUCT || !type->tag || !type->tag->record ||
            type->tag->record->nmembers != 2 || type->tag->record->flexible || ce_own_view(o,type) || ce_own_record_spec(o,type) || ce_own_capability(o,type))
            return ce_own_malformed(o,spec,"view requires a distinct, complete two-field structure typedef");
        View *v = &o->views[o->nviews]; *v = (View){.type=type,.write=symbol(spec->items[4],"write"),.stride=1};
        const CeAtom *element = spec->len >= 6 && spec->items[5]->kind == CE_ATOM_SYMBOL ? spec->items[5] : NULL;
        size_t owned_index = element ? 6 : 5;
        if (spec->len > owned_index + 1) return ce_own_malformed(o,spec,"view has too many clauses");
        if (spec->len > owned_index) {
            const CeAtom *owned = spec->items[owned_index];
            if (!v->write || !head(owned,"owns") || owned->len != 2 || owned->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,spec,"owning view requires write mode and an allocation family");
            v->family = ce_own_family(o,owned->items[1]->text);
        }
        for (size_t j = 0; j < 2; ++j) {
            CeMember *m = &type->tag->record->members[j];
            if (m->bitfield || m->anonymous) return ce_own_malformed(o,spec,"view fields must be ordinary named fields");
            if (m->type->qualifiers & (CE_Q_VOLATILE | CE_Q_ATOMIC))
                return ce_own_malformed(o,spec,"volatile and atomic view metadata require a native resource contract");
            if (same(m->name,spec->items[2]->text)) v->data = m;
            if (same(m->name,spec->items[3]->text)) v->length = m;
        }
        if (!v->data || !v->length || v->data == v->length || !pointer(v->data->type) ||
            v->write == read_only(v->data->type) || !ce_type_integer(v->length->type) ||
            ce_kind_signed(o->sema->abi,ce_type_integer_kind(v->length->type)) ||
            ce_type_size(o->sema,v->length->type) != o->sema->abi->size[o->sema->abi->size_type])
            return ce_own_malformed(o,spec,"view needs a scalar pointer of the declared mode and an unsigned size field");
        CeType *pointee = v->data->type->base;
        if (element) {
            if (symbol(element,"usize")) v->stride = o->sema->abi->size[o->sema->abi->size_type];
            else if (symbol(element,"bool") || symbol(element,"u8")) v->stride = 1;
            else if (symbol(element,"u16")) v->stride = 2;
            else if (symbol(element,"u32")) v->stride = 4;
            else if (symbol(element,"u64")) v->stride = 8;
            else return ce_own_malformed(o,element,"view element must be bool, u8, u16, u32, u64 or usize");
            if (!ce_type_integer(pointee) || pointee->kind == CE_T_ENUM ||
                ce_kind_signed(o->sema->abi,ce_type_integer_kind(pointee)) ||
                (symbol(element,"bool") != (pointee->kind == CE_T_BOOL)) ||
                (symbol(element,"usize") && pointee->kind != o->sema->abi->size_type))
                return ce_own_malformed(o,element,"view element disagrees with its C pointer type");
        }
        if (ce_type_size(o->sema,pointee) != v->stride)
            return ce_own_malformed(o,spec,"view element width disagrees with its C pointer type");
        ++o->nviews;
    }
    o->records = ce_alloc(o->arena,o->declaration->len*sizeof(*o->records));
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (!head(spec,"record")) continue;
        if (spec->len < 2 || spec->items[1]->kind != CE_ATOM_SYMBOL)
            return ce_own_malformed(o,spec,"record requires a structure typedef and field contracts");
        CeType *type = NULL;
        for (size_t j = 0; j < o->sema->nentities; ++j) {
            CeEntity *e = o->sema->entities[j];
            if (e->kind == CE_ENTITY_TYPEDEF && e->scope == CE_SCOPE_FILE && same(e->name,spec->items[1]->text)) type = e->type;
        }
        /* A unit that sees the type only as an incomplete structure cannot
           reach its fields, so the field contracts have nothing to govern. */
        if (imported(o,i) && (!type || (type->kind == CE_T_STRUCT && type->tag &&
                                        (!type->tag->record || !type->tag->record->complete)))) continue;
        if (!type || type->kind != CE_T_STRUCT || !type->tag || !type->tag->record ||
            !type->tag->record->complete || type->tag->record->flexible || ce_own_record_spec(o,type) || ce_own_view(o,type) || ce_own_capability(o,type))
            return ce_own_malformed(o,spec,"record requires a distinct complete structure typedef");
        RecordSpec *r = &o->records[o->nrecords++];
        *r = (RecordSpec){.type=type,.len=spec->len-2,
            .fields=ce_alloc(o->arena,(spec->len-2+type->tag->record->nmembers)*sizeof(FieldSpec))};
        for (size_t j = 0; j < r->len; ++j) {
            const CeAtom *part = spec->items[j+2];
            if (!head(part,"field") || (part->len != 3 && part->len != 4) || part->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_own_malformed(o,part,"expected (field NAME (borrow MODE | owns FAMILY | static) [(count FIELD)])");
            FieldSpec *f = &r->fields[j]; *f = (FieldSpec){.name=part->items[1]->text};
            for (size_t k = 0; k < type->tag->record->nmembers; ++k) {
                CeMember *m = &type->tag->record->members[k];
                if (same(m->name,f->name)) { f->type = m->type; f->member_offset = m->offset; }
            }
            if (!pointer(f->type)) return ce_own_malformed(o,part,"field contract must name a pointer member");
            for (size_t k = 0; k < j; ++k) if (same(f->name,r->fields[k].name))
                return ce_own_malformed(o,part,"duplicate reference field contract");
            const CeAtom *mode = part->items[2];
            if (head(mode,"callback") && (mode->len == 2 || (mode->len == 3 && symbol(mode->items[2],"nullable")))) {
                f->callback = mode->items[1]->kind == CE_ATOM_SYMBOL ? ce_own_callback_named(o,mode->items[1]->text) : NULL;
                if (!f->callback || !ce_type_compatible(o->sema,f->type,f->callback->type))
                    return ce_own_malformed(o,mode,"callback field has no matching callable contract");
                f->is_static = true; f->nullable = mode->len == 3;
            } else if (head(mode,"static") && (mode->len == 1 || (mode->len == 2 && symbol(mode->items[1],"nullable")))) {
                if (!read_only(f->type)) return ce_own_malformed(o,mode,"static field must point to const storage");
                f->is_static = true; f->nullable = mode->len == 2;
            } else if (head(mode,"borrow") && (mode->len == 2 || (mode->len == 3 && symbol(mode->items[2],"nullable"))) &&
                (symbol(mode->items[1],"read") || symbol(mode->items[1],"write"))) {
                f->write = symbol(mode->items[1],"write"); f->nullable = mode->len == 3;
                if (f->write && read_only(f->type)) return ce_own_malformed(o,mode,"exclusive field cannot point to const storage");
            } else if (head(mode,"opaque") && (mode->len == 1 ||
                (mode->len == 2 && symbol(mode->items[1],"nullable")))) {
                CeType *target = f->type->base;
                if (!(ce_type_void(target) || (ce_type_record(target) && ce_own_reference_record(target,0) &&
                    !ce_own_record_spec(o,target))))
                    return ce_own_malformed(o,mode,"opaque field requires void context or a native record with private references");
                f->opaque = true; f->nullable = mode->len == 2;
            } else if (head(mode,"cstring") && (mode->len == 1 ||
                (mode->len == 2 && symbol(mode->items[1],"nullable")))) {
                CeType *target = f->type->base;
                if (!read_only(f->type) || !ce_type_integer(target) || ce_type_size(o->sema,target) != 1)
                    return ce_own_malformed(o,mode,"cstring field requires a pointer to const one-byte characters");
                f->counted = true; f->nullable = mode->len == 2;
            } else if (head(mode,"owns") && (mode->len == 2 || (mode->len == 3 && symbol(mode->items[2],"nullable"))) &&
                mode->items[1]->kind == CE_ATOM_SYMBOL) {
                f->family = ce_own_family(o,mode->items[1]->text); f->write = true; f->nullable = mode->len == 3;
            } else return ce_own_malformed(o,mode,"unknown field lifetime or permission contract");
            Capability *opaque = ce_own_capability(o,f->type->base);
            if (opaque && f->family && opaque->family != f->family)
                return ce_own_malformed(o,mode,"owning capability field has the wrong authority family");
            if (part->len == 4 && head(part->items[3],"pointee")) {
                const CeAtom *target = part->items[3];
                if (target->len != 1 || f->is_static || f->opaque || f->family || f->nullable ||
                    !ce_own_record_spec(o,f->type->base))
                    return ce_own_malformed(o,target,"pointee requires one borrowed pointer to a declared reference record");
                f->pointee = true;
            } else if (part->len == 4) {   /* (count FIELD): a counted buffer */
                const CeAtom *count = part->items[3];
                size_t scale = 1;
                bool rows = head(count,"count") && count->len == 3 && symbol(count->items[2],"retained");
                if (!head(count,"count") || (count->len != 2 && count->len != 3) ||
                    count->items[1]->kind != CE_ATOM_SYMBOL ||
                    (count->len == 3 && !rows && (!ce_own_natural(count->items[2],&scale) || !scale)))
                    return ce_own_malformed(o,count,"a buffer field names its extent as (count FIELD [positive-scale])");
                if (f->is_static || f->opaque || ce_own_view(o,f->type))
                    return ce_own_malformed(o,count,"a counted buffer is a borrowed or owning pointer field");
                if (rows && !f->family)
                    return ce_own_malformed(o,count,"a retained record array requires an owning field");
                if (!rows && !ce_own_plain_elements(o,f->type->base))
                    return ce_own_malformed(o,count,"counted buffer elements must be plain data without references");
                const CeMember *counter = NULL;
                for (size_t k = 0; k < type->tag->record->nmembers; ++k)
                    if (same(type->tag->record->members[k].name,count->items[1]->text))
                        counter = &type->tag->record->members[k];
                if (!counter || counter->bitfield || !ce_type_integer(counter->type) || pointer(counter->type))
                    return ce_own_malformed(o,count,"a buffer's count must be an integer member of the same record");
                f->counted = true; f->count = count->items[1]->text; f->count_scale = scale;
                f->retained_rows = rows;
                f->count_offset = counter->offset;
                f->count_width = ce_type_size(o->sema,counter->type);
            }
        }
        for (size_t k = 0; k < type->tag->record->nmembers; ++k) {
            CeMember *m = &type->tag->record->members[k];
            if (pointer(m->type) && !ce_own_field_spec(o,type,m->name))
                return ce_own_malformed(o,spec,"every pointer field requires a lifetime contract");
            View *v = ce_own_view(o,m->type);
            if (v) {
                if (v->family) return ce_own_malformed(o,spec,"owning nested views need an allocation-result contract");
                r->fields[r->len++] = (FieldSpec){.name=m->name,.type=m->type,.write=v->write};
            }
        }
    }
    for (size_t i = 0; i < o->nrecords; ++i) {
        RecordSpec *record = &o->records[i];
        for (size_t k = 0; k < record->len; ++k) if (record->fields[k].retained_rows) {
            CeType *row = record->fields[k].type->base;
            if (!ce_own_reference_record(row,0) || !shared_elements(o,row,0))
                return ce_own_malformed(o,o->declaration,"retained array elements require declared records with only shared borrowed fields");
            o->related = true;
        }
    }
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        CeEntity *e = o->sema->entities[i]; if (e->kind != CE_ENTITY_FUNCTION) continue;
        Function *f = &o->functions[o->nfunctions++];
        function_init(o,f,e);
        if (f->contradicted) {
            o->function = f;
            return ce_own_fail(o,f->contradicted,"two declarations state its ownership differently");
        }
    }
    bool all = false, unit_only = false;
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (head(spec,"check-all") && spec->len == 1) {
            if (all || unit_only) return ce_own_malformed(o,spec,"duplicate check-all or check-unit");
            all = true;
        } else if (head(spec,"check-unit") && spec->len == 1) {
            if (all || unit_only) return ce_own_malformed(o,spec,"duplicate check-all or check-unit");
            unit_only = true;
        }
    }
    const CeTree *items = tree->children[0];
    for (size_t i = 0; i < items->len; ++i) if (kind(o,items->children[i]) == CE_K_ExternalFunction) {
        const CeTree *def = items->children[i]->children[0];
        while (kind(o,def) == CE_K_GNUFunctionExtension) def = def->children[0];
        CeEntity *e = entity(o,ce_declarator_name(o->sema,def->children[1]));
        Function *f = e ? ce_own_function_named(o,e->name) : NULL;
        if (!f) return ce_own_fail(o,def,"function definition has no bound signature");
        f->body = def->children[3];
        f->checked = unit_only ? function_in_unit(o,def,f->body) : true;
        ce_own_collect_parameters(o,def->children[1],f);
        if (f->checked && f->nparameters != f->entity->type->nparameters)
            return ce_own_fail(o,def,"checked functions require named prototype parameters");
    }
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        if (head(spec,"view") || head(spec,"record") || head(spec,"capability") || head(spec,"callback") ||
            head(spec,"parameter") || head(spec,"result") || head(spec,"header")) continue;
        if ((head(spec,"check-all") || head(spec,"check-unit")) && spec->len == 1) continue;
        if (head(spec,"abi-fingerprint")) {
            if (o->expected_abi.len || spec->len != 2 || spec->items[1]->kind != CE_ATOM_TEXT || spec->items[1]->text.len != 64)
                return ce_own_malformed(o,spec,"abi-fingerprint requires one SHA-256 hexadecimal string");
            o->expected_abi = spec->items[1]->text;
            for (size_t k = 0; k < 64; ++k) if (!strchr("0123456789abcdef",o->expected_abi.data[k]) || !o->expected_abi.data[k])
                return ce_own_malformed(o,spec,"abi-fingerprint requires lowercase SHA-256 hexadecimal");
            continue;
        }
        if (head(spec,"global") && spec->len == 3 && spec->items[1]->kind == CE_ATOM_SYMBOL && spec->items[2]->kind == CE_ATOM_SYMBOL) {
            CeEntity *global = NULL; Function *owner = ce_own_function_named(o,spec->items[2]->text);
            for (size_t j = 0; j < o->sema->nentities; ++j) {
                CeEntity *e = o->sema->entities[j];
                if (e->kind == CE_ENTITY_OBJECT && e->scope == CE_SCOPE_FILE && same(e->name,spec->items[1]->text)) global = e;
            }
            if (!global || global->linkage != CE_LINKAGE_INTERNAL || !owner || !owner->body)
                return ce_own_malformed(o,spec,"global ownership requires a private object and a checked owner function");
            if (pointer(global->type) || ce_own_reference_record(global->type,0))
                return ce_own_malformed(o,spec,"reference-bearing globals require field lifetime contracts");
            if (o->global_owners[global->id-1].len) return ce_own_malformed(o,spec,"global object has more than one declared owner");
            o->global_owners[global->id-1] = owner->name;
            continue;
        }
        if (head(spec,"static")) {
            if (!static_object(o,spec,imported(o,i))) return false;
            continue;
        }
        /* (allocator FAMILY ALLOC RELEASE (obligation ...)): ALLOC is one
           allocation interface or a list of them sharing the release. One
           parameter is a byte extent (malloc); two are a count of elements
           and their size (calloc).  (resize NAME), before the obligation,
           names the family's reallocation interface (realloc). */
        if (head(spec,"allocator") && (spec->len == 5 ||
             (spec->len == 6 && head(spec->items[4],"resize") && spec->items[4]->len == 2 &&
              spec->items[4]->items[1]->kind == CE_ATOM_SYMBOL)) &&
            spec->items[1]->kind == CE_ATOM_SYMBOL &&
            (spec->items[2]->kind == CE_ATOM_SYMBOL ||
             (spec->items[2]->kind == CE_ATOM_LIST && spec->items[2]->len)) &&
            spec->items[3]->kind == CE_ATOM_SYMBOL &&
            head(spec->items[spec->len-1],"obligation") && spec->items[spec->len-1]->len == 2 &&
            spec->items[spec->len-1]->items[1]->kind == CE_ATOM_TEXT && spec->items[spec->len-1]->items[1]->text.len) {
            const CeAtom *obligation = spec->items[spec->len-1];
            const CeAtom *allocs = spec->items[2];
            size_t nallocs = allocs->kind == CE_ATOM_LIST ? allocs->len : 1;
            Function *free = ce_own_function_named(o,spec->items[3]->text);
            bool absent = !free;
            for (size_t a = 0; a < nallocs; ++a) {
                const CeAtom *name = allocs->kind == CE_ATOM_LIST ? allocs->items[a] : allocs;
                if (name->kind != CE_ATOM_SYMBOL || !ce_own_function_named(o,name->text)) absent = true;
            }
            if (imported(o,i) && absent) continue;
            if (absent || free->spec || free->body || free->entity->type->nparameters != 1 ||
                !pointer(free->entity->type->parameters[0]))
                return ce_own_malformed(o,spec,"allocator requires distinct, declared allocation and release interfaces");
            unsigned brand = ce_own_family(o,spec->items[1]->text);
            if (ce_own_capability_family(o,brand)) return ce_own_malformed(o,spec,"capability families require typed issuer contracts, not memory allocators");
            for (size_t a = 0; a < nallocs; ++a) {
                const CeAtom *name = allocs->kind == CE_ATOM_LIST ? allocs->items[a] : allocs;
                Function *alloc = ce_own_function_named(o,name->text);
                size_t arity = alloc->entity->type->nparameters;
                if (alloc == free || alloc->spec || alloc->body || (arity != 1 && arity != 2) ||
                    !pointer(alloc->entity->type->base))
                    return ce_own_malformed(o,spec,"allocator requires distinct, declared allocation and release interfaces");
                alloc->spec = spec; alloc->foreign = true;
                alloc->obligation = obligation->items[1]->text;
                alloc->result_family = brand;
                alloc->allocation_count = arity == 1 ? 0 : -2; alloc->result_nullable = true;
            }
            free->spec = spec; free->foreign = true;
            free->obligation = obligation->items[1]->text;
            free->release_family = brand;
            if (spec->len == 6) {
                /* realloc(old, bytes): it releases the old storage (free's
                   parameter, null admitted) and returns fresh storage of the
                   family (an allocation's result, null on failure).  On a
                   whole buffer held for writing, the buffer is suspended until
                   the result is stored back (the plan's replace). */
                Function *resize = ce_own_function_named(o,spec->items[4]->items[1]->text);
                if (!resize) { if (imported(o,i)) continue;
                    return ce_own_malformed(o,spec,"resize names an undeclared reallocation interface"); }
                if (resize == free || resize->spec || resize->body || resize->entity->type->nparameters != 2 ||
                    !pointer(resize->entity->type->parameters[0]) || !pointer(resize->entity->type->base))
                    return ce_own_malformed(o,spec,"resize requires a declared interface of an old pointer and a byte extent");
                resize->spec = spec; resize->foreign = true;
                resize->obligation = obligation->items[1]->text;
                resize->release_family = brand; resize->result_family = brand; resize->reallocate_family = brand;
                resize->allocation_count = 1; resize->result_nullable = true;
            }
            continue;
        }
        /* (unchecked (NAME...) CONTRACT... (obligation "...")) names a group
           of definitions sharing one contract and obligation. */
        if (head(spec,"unchecked") && spec->len >= 2 && spec->items[1]->kind == CE_ATOM_LIST) {
            const CeAtom *names = spec->items[1];
            if (!names->len) return ce_own_malformed(o,spec,"unchecked group names no function");
            for (size_t j = 0; j < names->len; ++j) {
                if (names->items[j]->kind != CE_ATOM_SYMBOL)
                    return ce_own_malformed(o,names->items[j],"unchecked group expects function names");
                Function *f = ce_own_function_named(o,names->items[j]->text);
                /* From an interface, a unit that only declares the name
                   calls it under the same contract and obligation. */
                if (!f || (!f->body && !imported(o,i))) continue;
                if (f->spec && one_contract(f->spec,spec)) continue;
                if (f->spec) return ce_own_malformed(o,spec,"duplicate function ownership contract");
                f->foreign = true; f->unchecked = f->body != NULL; f->checked = false; f->imported = imported(o,i);
                if (!signature(o,f,spec)) return false;
            }
            continue;
        }
        if ((!head(spec,"function") && !head(spec,"foreign") && !head(spec,"unchecked")) || spec->len < 2 ||
            spec->items[1]->kind != CE_ATOM_SYMBOL)
            return ce_own_malformed(o,spec,"expected check-all, function, foreign or unchecked declaration");
        Function *f = ce_own_function_named(o,spec->items[1]->text);
        /* An interface speaks for every unit that reads its header; a name
           this unit does not declare is not this unit's concern. */
        if (!f && imported(o,i)) continue;
        /* An unchecked name absent from this preprocessing configuration
           excludes nothing; a misspelt name leaves its body checked. */
        if (head(spec,"unchecked") && (!f || (!f->body && !imported(o,i)))) continue;
        if (!f) return ce_own_malformed(o,spec,"function contract has no C declaration");
        if (f->spec && one_contract(f->spec,spec)) continue;
        if (f->spec) return ce_own_malformed(o,spec,"duplicate function ownership contract");
        f->imported = imported(o,i);
        if (imported(o,i) && !f->body && !head(spec,"foreign")) {
            /* The definition is in another unit, held to this same text.
               Here the function is called under the contract. */
            bool stated = false;
            for (size_t k = 2; k < spec->len; ++k) stated |= head(spec->items[k],"obligation");
            for (size_t k = 0; !stated && k < o->ninterfaces; ++k) if (atom_within(o->interfaces[k].root,spec)) {
                char text[320];
                int n = snprintf(text,sizeof(text),"Its definition meets the contract stated in %s.",o->interfaces[k].name);
                f->obligation = ce_text(o->arena,(const unsigned char *)text,(size_t)n);
            }
            f->foreign = true;
            if (!signature(o,f,spec)) return false;
            continue;
        }
        /* An unchecked definition keeps its body out of the check. Its callers
           are checked against its declared contract, as for a foreign call. */
        f->unchecked = head(spec,"unchecked");
        f->foreign = head(spec,"foreign") || f->unchecked;
        if (f->unchecked) f->checked = false;
        else if (!f->foreign) f->checked = true;
        if (!signature(o,f,spec)) return false;
    }
    if (!all && !unit_only) return ce_own_malformed(o,o->declaration,"ownership currently requires check-all or check-unit; no unmarked body is silently trusted");
    if (!trusted_headers(o)) return false;
    for (size_t i = 0; i < o->ncallbacks; ++i) {
        Callback *callback = &o->callbacks[i];
        if (!head(callback->spec->items[2],"field")) continue;
        char *name = ce_alloc(o->arena,callback->name.len+11);
        memcpy(name,"@callback/",10); memcpy(name+10,callback->name.data,callback->name.len);
        name[callback->name.len+10] = 0;
        CeEntity *entity = ce_alloc(o->arena,sizeof(*entity));
        *entity = (CeEntity){.kind=CE_ENTITY_FUNCTION,.scope=CE_SCOPE_FILE,.linkage=CE_LINKAGE_EXTERNAL,
                            .name={(unsigned char *)name,callback->name.len+10},.type=callback->type->base};
        Function *prototype = &o->functions[o->nfunctions++]; function_init(o,prototype,entity);
        prototype->foreign = true; prototype->interface_callable = true;
        prototype->obligation = ce_cstr(o->arena,"The entry-supplied callback satisfies its callable interface; borrowed arguments escape only through declared postconditions.");
        CeAtom *spec = ce_atom_new(o->arena,CE_ATOM_LIST,(CeText){0},callback->spec->len-1);
        spec->len = callback->spec->len-1; spec->offset = callback->spec->offset;
        spec->items[0] = ce_atom_new(o->arena,CE_ATOM_SYMBOL,ce_cstr(o->arena,"foreign"),0);
        spec->items[1] = ce_atom_new(o->arena,CE_ATOM_SYMBOL,entity->name,0);
        for (size_t j = 3; j < callback->spec->len; ++j) spec->items[j-1] = callback->spec->items[j];
        if (!signature(o,prototype,spec)) return false;
        callback->prototype = prototype;
    }
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        CeType *result = f->entity->type->base;
        if (ce_own_contains_capability(o,result,0)) return ce_own_fail(o,f->body,"opaque capability cannot be returned by value");
        Capability *returned = pointer(result) ? ce_own_capability(o,result->base) : NULL;
        if (f->result_family && ce_own_capability_family(o,f->result_family) != returned)
            return ce_own_malformed(o,f->spec,"capability authority can be issued only by its matching typed result");
        if (returned && f->result_family && returned->family != f->result_family)
            return ce_own_malformed(o,f->spec,"capability result has the wrong authority family");
        for (size_t j = 0; j < f->entity->type->nparameters; ++j) {
            CeType *type = f->entity->type->parameters[j];
            if (ce_own_contains_capability(o,type,0)) return ce_own_fail(o,f->body,"opaque capability cannot be passed by value");
            Capability *argument = pointer(type) ? ce_own_capability(o,type->base) : NULL;
            if (argument && f->modes[j] == 2 && f->families[j] != argument->family)
                return ce_own_malformed(o,f->spec,"capability parameter has the wrong authority family");
            CeType *object = f->contexts[j] ? f->contexts[j] : pointer(type) ? type->base : type;
            if (!f->shallow[j] && (ce_own_record_spec(o,object) ||
                (object->kind == CE_T_ARRAY && ce_own_reference_record(object,0))) &&
                !ce_own_record_parts(o,f,j,object,0,!pointer(type) || !read_only(type),-1)) return false;
            if (f->slots[j]) {   /* the grown slot, a record of one counted field */
                FieldPart *parts = ce_alloc(o->arena,(f->nfields+1)*sizeof(*parts));
                if (f->nfields) memcpy(parts,f->fields,f->nfields*sizeof(*parts));
                parts[f->nfields++] = (FieldPart){j,f->slots[j],0,0,true,false,-1};
                f->fields = parts;
            }
            if (f->reallocates[j]) {
                Function *resize = ce_own_reallocation(o,f->reallocates[j]);
                if (!resize) return ce_own_malformed(o,f->spec,"a reallocation parameter needs its family's (resize NAME) interface");
                if (!ce_type_compatible(o->sema,type->base,resize->entity->type))
                    return ce_own_malformed(o,f->spec,"a reallocation parameter has the type of its family's resize interface");
            }
        }
        for (size_t j = 0; j < f->entity->type->nparameters; ++j) if (f->store_paths[j]) {
            int source = f->stores[j]; FieldSpec *field; unsigned long long offset; size_t k = 0;
            if (source < 0 || !ce_own_reference_field_path(o,ce_own_parameter_record_type(f,(size_t)source),
                f->store_paths[j],&field,&offset)) return false;
            if (!ce_own_find_field_part(f,(size_t)source,-1,offset,field,&k))
                return ce_own_fail(o,f->body,"stored pointer origin is absent from the parameter interface");
            f->stores[j] = (int)(f->entity->type->nparameters+k);
        }
        for (size_t j = 0; j < f->nposts; ++j) {
            size_t k = 0;
            if (!ce_own_resolve_field_part(o,f,f->posts[j].parameter,f->posts[j].target_path,true,&k)) return false;
            for (size_t prev = 0; prev < j; ++prev)
                if (f->posts[prev].part == k)
                    return ce_own_malformed(o,f->posts[j].site ? f->posts[j].site : f->spec,
                                     "duplicate field postcondition for the same field");
            if (!f->posts[j].preserve && f->fields[k].through >= 0 &&
                !f->fields[(size_t)f->fields[k].through].writing)
                return ce_own_malformed(o,f->posts[j].site ? f->posts[j].site : f->spec,
                                 "field modification requires a writable pointee path");
            f->posts[j].part = k;
            if (f->posts[j].preserve && f->posts[j].source == -5)
                f->posts[j].source = (int)(f->entity->type->nparameters+k);
            if (f->posts[j].update && f->fields[k].field->counted) {
                f->posts[j].source = (int)(f->entity->type->nparameters+k);
                f->posts[j].preserve = true;
                f->fields[k].writing = true;
            } else if (f->posts[j].source == -3)
                f->fields[k].owning = f->fields[k].writing = true;
            if (!ce_own_resolve_post_origin(o,f,&f->posts[j])) return false;
        }
        for (size_t parameter = 0; parameter < f->entity->type->nparameters; ++parameter)
            if (f->updates_records[parameter]) for (size_t k = 0; k < f->nfields; ++k) {
                FieldPart *part = &f->fields[k];
                if (part->parameter != parameter || part->through >= 0 || !part->field->family) continue;
                bool found = false;
                for (size_t p = 0; p < f->nposts; ++p) found |= f->posts[p].part == k;
                if (found) continue;
                FieldPost *posts = ce_alloc(o->arena,(f->nposts+1)*sizeof(*posts));
                if (f->nposts) memcpy(posts,f->posts,f->nposts*sizeof(*posts));
                bool view = part->field->counted;
                posts[f->nposts++] = (FieldPost){.parameter=part->parameter,.field=part->field,
                    .source=view ? (int)(f->entity->type->nparameters+k) : -3,
                    .part=k,.offset=part->offset,.preserve=view,.update=true};
                f->posts = posts;
                part->writing = true;
                part->owning = !view;
            }
        for (size_t u = 0; u < f->nupdate_pointees; ++u) {
            FieldTake update = f->update_pointees[u];
            for (size_t k = 0; k < f->nfields; ++k) {
                FieldPart *part = &f->fields[k];
                if (!part->field->family || !ce_own_part_below_pointee(f,k,update)) continue;
                bool found = false;
                for (size_t p = 0; p < f->nposts; ++p) found |= f->posts[p].part == k;
                if (found) continue;
                FieldPost *posts = ce_alloc(o->arena,(f->nposts+1)*sizeof(*posts));
                if (f->nposts) memcpy(posts,f->posts,f->nposts*sizeof(*posts));
                bool view = part->field->counted;
                posts[f->nposts++] = (FieldPost){.parameter=part->parameter,.field=part->field,
                    .source=view ? (int)(f->entity->type->nparameters+k) : -3,
                    .part=k,.offset=part->offset,.preserve=view,.update=true};
                f->posts = posts;
                part->writing = true;
                part->owning = !view;
            }
        }
        for (size_t j = 0; j < f->nresults; ++j)
            if (!ce_own_resolve_post_origin(o,f,&f->results[j])) return false;
        if (!ce_own_resolve_retention(o,f)) return false;
        if (f->nresults && !ce_own_complete_record_result(o,f,
            f->pointer_results ? f->entity->type->base->base : f->entity->type->base,0)) return false;
        for (size_t j = 0; f->record_posts && j < f->entity->type->nparameters; ++j) if (f->record_posts[j]) {
            size_t count = 0;
            for (size_t k = 0; k < f->nfields; ++k) if (f->fields[k].parameter == j && f->fields[k].through < 0) {
                ++count; bool found = false;
                for (size_t p = 0; p < f->nposts; ++p) found |= f->posts[p].part == k;
                if (!found) return ce_own_fail(o,f->body,"stores-record must specify every reference field");
            }
            if (!count) return ce_own_fail(o,f->body,"stores-record parameter contains no reference fields");
        }
    }
    if (!ce_own_global_effects(o)) return false;
    for (size_t i = 0; i < o->ncallbacks; ++i) {
        Callback *c = &o->callbacks[i]; const CeAtom *targets = c->spec->items[2];
        if (c->prototype) continue;
        c->len = targets->len-1; c->targets = ce_alloc(o->arena,c->len*sizeof(*c->targets));
        for (size_t j = 0; j < c->len; ++j) {
            Function *f = targets->items[j+1]->kind == CE_ATOM_SYMBOL ? ce_own_function_named(o,targets->items[j+1]->text) : NULL;
            if (!f || (!f->checked && !f->foreign) || f->unchecked ||
                !f->entity->type->prototype || f->entity->type->variadic ||
                !ce_type_compatible(o->sema,c->type->base,f->entity->type))
                return ce_own_malformed(o,c->spec,"callback target requires a checked body or explicit foreign contract with the exact prototype");
            for (size_t k = 0; k < j; ++k) if (c->targets[k] == f)
                return ce_own_malformed(o,c->spec,"duplicate callback target");
            if (f->global_effects) for (size_t k = 0; k < o->sema->nentities; ++k)
                if (f->global_effects[k]) return ce_own_malformed(o,c->spec,"callback effects must use explicit context, not owned globals");
            if (j) {
                /* The same contract, modulo order and explanatory obligations.
                   C-compatible prototypes alone do not establish lifetimes. */
                const CeAtom *specs[] = {f->spec,c->targets[0]->spec};
                for (size_t direction = 0; direction < 2; ++direction) {
                    const CeAtom *a = specs[direction], *b = specs[1-direction];
                    for (size_t k = 2; a && k < a->len; ++k) {
                        if (head(a->items[k],"obligation")) continue;
                        bool found = false;
                        for (size_t l = 2; b && l < b->len; ++l) found |= ce_atom_equal(a->items[k],b->items[l]);
                        if (!found) return ce_own_malformed(o,c->spec,"callback targets disagree on their ownership contracts");
                    }
                }
            }
            c->targets[j] = f;
        }
    }
    bool whole_units = false;
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        for (size_t j = 0; j < f->entity->type->nparameters; ++j)
            whole_units |= f->buffers[j] || f->elements[j] ||
                (ce_own_view(o,f->entity->type->parameters[j]) && (f->checked || f->result_from == (int)j));
        for (size_t j = 0; j < f->nfields; ++j)
            whole_units |= ce_own_view(o,f->fields[j].field->type) != NULL ||
                (f->fields[j].field->counted && !f->fields[j].owning);
        for (size_t j = 0; j < f->nresults; ++j) whole_units |= ce_own_view(o,f->results[j].field->type) != NULL;
    }
    bool post_test=false;
    for (size_t i=0; i<o->nfunctions; ++i)
        post_test |= o->functions[i].checked && has_post_test(o,o->functions[i].body);
    bool interfaces = false, closed_callbacks = false;
    for (size_t i = 0; i < o->ncallbacks; ++i) {
        interfaces |= o->callbacks[i].prototype != NULL;
        closed_callbacks |= o->callbacks[i].prototype == NULL;
    }
    if (o->plan) fprintf(o->plan,"(Ownership \"cesta-ownership/%u\"\n",o->related ? 8u :
        interfaces ? 7u : post_test ? 6u : o->ncallbacks ? 5u : whole_units ? 4u : 3u);
    if (!ce_own_abi_record(o)) return false;
    if (o->plan && closed_callbacks) {
        fputs(" (callbacks",o->plan);
        for (size_t i = 0; i < o->ncallbacks; ++i) {
            Callback *c = &o->callbacks[i];
            if (c->prototype) continue;
            fprintf(o->plan," (%.*s",(int)c->name.len,c->name.data);
            for (size_t j = 0; j < c->len; ++j)
                fprintf(o->plan," %.*s",(int)c->targets[j]->name.len,c->targets[j]->name.data);
            fputc(')',o->plan);
        }
        fputs(")\n",o->plan);
    }
    if (o->plan && interfaces) {
        fputs(" (callback-interfaces",o->plan);
        for (size_t i = 0; i < o->ncallbacks; ++i) {
            Callback *c = &o->callbacks[i];
            if (c->prototype) fprintf(o->plan," (%.*s %.*s)",(int)c->name.len,c->name.data,
                                     (int)c->prototype->name.len,c->prototype->name.data);
        }
        fputs(")\n",o->plan);
    }
    for (size_t i = 0; o->plan && i < o->nfunctions; ++i)
        if (o->functions[i].checked && o->functions[i].body) mark_named(o,o->functions[i].body);
    if (o->plan) for (size_t i = 0; i < o->nfunctions; ++i) if (o->functions[i].foreign) {
        Function *f = &o->functions[i];
        if ((f->implied || f->imported) && !f->named) continue;   /* a header may hold many more than the unit uses */
        if ((f->unchecked || f->implied) && ce_own_reference_type(o,f->entity->type->base) && !f->result_static &&
            f->result_from < 0 && !f->result_family && !f->region) continue;  /* no checked call can use it */
        fprintf(o->plan," (foreign %.*s",(int)f->name.len,f->name.data);
        if (!ce_own_write_signature(o,o->plan,f)) return false;
        fputs(" (obligation ",o->plan);
        CeAtom text = {.kind=CE_ATOM_TEXT,.text=f->obligation}; ce_atom_write(&text,o->plan);
        fputs("))\n",o->plan);
    }
    /* A survey records the first refusal of every function body instead of
       stopping at the first one. It never admits the unit. */
    const char *survey = getenv("CESTA_OWNERSHIP_SURVEY");
    if ((!survey || !*survey) && !ce_own_frame_interfaces(o)) return false;
    size_t checked = 0, refused = 0;
    for (size_t i = 0; i < o->nfunctions; ++i) if (o->functions[i].checked) {
        Function *f = &o->functions[i];
        if (!f->body) return ce_own_malformed(o,f->spec,"checked function has no body");
        if (f->nparameters != f->entity->type->nparameters)
            return ce_own_fail(o,f->body,"checked functions require named prototype parameters");
        if (!ce_own_check_function(o,f)) {
            if (!survey || !*survey) return false;
            FILE *record = fopen(survey,"a");
            if (!record) return ce_error(o->error,o->declaration->offset,"cannot append the ownership survey %s",survey);
            fprintf(record,"%s\t%.*s\t%s\n",o->identity,(int)f->name.len,f->name.data,o->error->message);
            if (fclose(record)) return ce_error(o->error,o->declaration->offset,"cannot write the ownership survey %s",survey);
            o->function = NULL; o->loops = o->loop_scope = o->switches = o->switch_scope = 0;
            o->loop_entry = o->loop_exits = o->loop_latch = o->switch_entry = o->switch_target = NULL; o->loop_step = NULL;
            o->switch_again = o->loop_again = NULL; o->heads = NULL; o->one_body = o->two_bodies = false;
            ++refused;
            continue;
        }
        ++checked;
    }
    if (refused)
        return ce_error(o->error,o->declaration->offset,"ownership survey: %zu of %zu function bodies refused; see %s",
                        refused,refused+checked,survey);
    size_t named = 0;
    for (size_t i = 0; i < o->nfunctions; ++i) named += o->functions[i].unchecked && !o->functions[i].implied;
    if (!checked && !named) return ce_own_malformed(o,o->declaration,"ownership declaration checked no function bodies");
    if (o->plan && interfaces) {
        bool any = false;
        for (size_t i = 0; i < o->ncallbacks; ++i) any |= o->callbacks[i].nimplementations != 0;
        if (any) {
            fputs(" (callback-implementations",o->plan);
            for (size_t i = 0; i < o->ncallbacks; ++i) {
                Callback *c = &o->callbacks[i];
                for (size_t j = 0; j < c->nimplementations; ++j)
                    fprintf(o->plan," (%.*s %.*s)",(int)c->name.len,c->name.data,
                            (int)c->implementations[j]->name.len,c->implementations[j]->name.data);
            }
            fputs(")\n",o->plan);
        }
    }
    /* No code runs for it: where paths meet, a share goes on under one name. */
    for (size_t i = 0; o->plan && o->renames && i < o->ncapabilities; ++i) if (o->capabilities[i].counted) {
        const Capability *c = &o->capabilities[i]; CeText family = o->families[c->family-1];
        fprintf(o->plan," (foreign @share/%.*s (signature (parameters (optional-owned %llu %u)) (variadic none)"
                        " (result owned %u nullable) (fields)) (obligation \"Gives a share, or a value that is no counted"
                        " object, the name under which the paths that meet go on.\"))\n",
                (int)family.len,(const char *)family.data,ce_type_size(o->sema,c->type),c->family,c->family);
    }
    if (o->plan) fputs(")\n",o->plan);
    return true;
}


bool ce_ownership_check(CeArena *arena, const CeAtom *declaration, CeText text,
                        const char *identity, size_t argc, char **arguments,
                        FILE *plan, CeOwnershipResult *result, CeError *error) {
    CeDiagnostic *diag = result ? result->diag : NULL;
    const char *contract_file = result ? result->contract_file : NULL;
    CeText contract_source = result ? result->contract_source : (CeText){0};
    if (result) *result = (CeOwnershipResult){.interface_of=result->interface_of,.want_jit=result->want_jit,
                                              .diag=diag,.contract_file=contract_file,.contract_source=contract_source};
    if (!identity) return ce_error(error,declaration->offset,"ownership requires a source identity and compiler environment");
    CePPResult pp = {0}; CeGrammar grammar = {0}; CeTokens tokens = {0};
    CeDFA dfa = {0}; CeLR lr = {0}; CeForest forest = {.root=-1}; CeSema sema = {0};
    bool sema_ready = false, ok = false, contract = false; CeTree *tree;
    char **args = ce_alloc(arena,(argc+6)*sizeof(*args)); size_t n = 0;
    bool standard = false;
    args[n++] = "--cc"; args[n++] = arguments[0];
    for (size_t i = 1; i < argc; ++i) {
        args[n++] = arguments[i];
        standard |= !strncmp(arguments[i],"-std=",5);
    }
    /* The native ownership profile reads C11; an explicit standard is kept. */
    if (!standard) args[n++] = "-std=c11";
    args[n++] = "-x"; args[n++] = "c"; args[n++] = (char *)identity;
    if (!ce_pp_run_source(ce_builtin_CPPGNUGrammar(),(int)n,args,text,false,&pp,error)) goto done;
    if (!ce_builtin_dialect(&grammar,true,pp.clang,error) || !ce_dfa_prepare(&grammar,&dfa,error) ||
        !ce_lr_prepare(&grammar,grammar.entries[0],&lr,error) || !ce_dfa_lex(&grammar,&dfa,pp.text,&tokens,error) ||
        !ce_lr_parse(&grammar,&lr,&tokens,&forest,error) || !ce_tree_from_forest(&grammar,&forest,&tokens,arena,&tree,error) ||
        !ce_sema_init(&sema,&grammar,pp.text,error)) goto done;
    sema_ready = true; sema.clang = pp.clang;
    sema.abi = ce_abi_predefined((const char *)pp.predefined.data);
    if (!sema.abi) { ce_error(error,declaration->offset,"ownership has no ABI model for the selected compiler target"); goto done; }
    if (!ce_bind(&sema,tree,error) || !ce_elaborate(&sema,tree,error)) goto done;
    Ownership o = {.arena=arena,.persistent=arena,.sema=&sema,.pp=&pp,.declaration=declaration,.identity=identity,.error=error,.diag=diag,
                   .contract_file=contract_file,.contract_source=contract_source,.plan=plan,.recorded=plan != NULL,
                   .unit_items=declaration->len};
    if (!ce_own_read_interfaces(arena,&pp,identity,declaration,&o.interfaces,&o.ninterfaces,&o.declaration,error)) goto done;
    if (result && o.ninterfaces) {
        result->interfaces = ce_alloc(arena,o.ninterfaces*sizeof(*result->interfaces));
        result->ninterfaces = o.ninterfaces;
        for (size_t i = 0; i < o.ninterfaces; ++i) result->interfaces[i] = o.interfaces[i].path;
    }
    ok = check(&o,tree);
    contract = o.contract_error;
    if (ok && result && result->interface_of) {
        char *buffer = NULL; size_t length = 0; FILE *items = open_memstream(&buffer,&length);
        if (!items) ok = ce_error(error,declaration->offset,"ownership: cannot allocate the interface");
        else {
            ce_own_interface_items(&o,result->interface_of,items);
            if (fclose(items)) ok = ce_error(error,declaration->offset,"ownership: cannot finish the interface");
            else result->interface = ce_text(arena,buffer,length);
            free(buffer);
        }
    }
    if (ok && result) {
        char *buffer = NULL; size_t length = 0; FILE *record = open_memstream(&buffer,&length);
        if (!record) ok = ce_error(error,declaration->offset,"ownership: cannot allocate the link record");
        else {
            ok = ce_own_link_record(&o,record);
            if (fclose(record)) ok = ok && ce_error(error,declaration->offset,"ownership: cannot finish the link record");
            if (ok) result->contracts = ce_text(arena,buffer,length);
            free(buffer);
        }
    }
    if (ok && result && result->want_jit) {
        char *buffer = NULL; size_t length = 0; FILE *jit = open_memstream(&buffer,&length);
        if (!jit) ok = ce_error(error,declaration->offset,"ownership: cannot allocate the JIT summary");
        else {
            ok = ce_own_jit_record(&o,tree,jit);
            if (fclose(jit)) ok = ok && ce_error(error,declaration->offset,"ownership: cannot finish the JIT summary");
            if (ok) {
                result->jit_unit = ce_text(arena,buffer,length);
                result->jit_c = ce_text(arena,pp.text.data,pp.text.len);
                if (pp.nmacro_reads) {
                    result->macro_reads = ce_alloc(arena,pp.nmacro_reads * sizeof(*result->macro_reads));
                    result->nmacro_reads = pp.nmacro_reads;
                    for (size_t k = 0; k < pp.nmacro_reads; ++k) {
                        CePPMacroRead r = pp.macro_reads[k];
                        r.name = ce_text(arena,r.name.data,r.name.len);
                        if (r.definition_file) {
                            CeText df = ce_cstr(arena,r.definition_file);
                            r.definition_file = (const char *)df.data;
                        }
                        if (r.first_file) {
                            CeText ff = ce_cstr(arena,r.first_file);
                            r.first_file = (const char *)ff.data;
                        }
                        result->macro_reads[k] = r;
                    }
                }
            }
            free(buffer);
        }
    }
done:
    /* A contract error already names its own item; an analysis error names a
       place in the preprocessed C, reported by its source line. */
    if (!ok && !contract && error->offset != declaration->offset) {
        const CePPOrigin *origin = ce_pp_origin(&pp,error->offset);
        char message[sizeof(error->message)]; memcpy(message,error->message,sizeof(message));
        if (diag && !diag->present) {
            diag->present = true;
            diag->severity = "error";
            diag->kind = "c-analysis-error";
            if (origin) {
                snprintf(diag->file,sizeof diag->file,"%s",origin_file(origin));
                diag->line = origin_line(origin);
            } else if (identity) {
                snprintf(diag->file,sizeof diag->file,"%s",identity);
            }
            snprintf(diag->message,sizeof diag->message,"%s",message);
        }
        if (origin) ce_error(error,declaration->offset,"ownership C analysis at %s:%u: %s",origin_file(origin),origin_line(origin),message);
        else error->offset = declaration->offset;
    } else if (!ok && diag && !diag->present && error->message[0]) {
        diag->present = true;
        diag->severity = "error";
        diag->kind = contract ? "contract-error" : "ownership-error";
        if (identity) snprintf(diag->file,sizeof diag->file,"%s",identity);
        snprintf(diag->message,sizeof diag->message,"%s",error->message);
    }
    if (sema_ready) ce_sema_free(&sema);
    ce_forest_free(&forest); ce_tokens_free(&tokens); ce_lr_free(&lr); ce_dfa_free(&dfa);
    ce_grammar_free(&grammar); ce_pp_result_free(&pp); return ok;
}
