#define _POSIX_C_SOURCE 200809L
#include "ownership_internal.h"

void ce_own_abi_text(FILE *file, CeText text) {
    CeAtom atom = {.kind=CE_ATOM_TEXT,.text=text}; ce_atom_write(&atom,file);
}

static void abi_type(Ownership *o, FILE *file, const CeType *type) {
    char *name = ce_type_text(o->sema,type,0);
    fputs("(type ",file); ce_own_abi_text(file,ce_cstr(o->arena,name ? name : "anonymous"));
    fprintf(file," %llu %u)",ce_type_size(o->sema,type),ce_type_align(o->sema,type));
    free(name);
}

/* A length-delimited input to the single ABI/source fingerprint. */
static bool abi_chunk(CeDigest *digest, CeText text) {
    unsigned char length[8]; uint64_t n = text.len;
    for (unsigned i = 0; i < 8; ++i) length[i] = (unsigned char)(n>>(8*i));
    return ce_digest_update(digest,length,sizeof length) && ce_digest_update(digest,text.data,text.len);
}

/* The preprocessed unit without its layout. The readable rendering and the
   line-mapped rendering of one unit differ only in the whitespace between
   tokens, and a pin taken from either must hold for both. Literals keep
   their bytes; a directive keeps the line end that terminates it. */
static CeText abi_tokens(Ownership *o, CeText text) {
    unsigned char *out = ce_alloc(o->arena,text.len+1); size_t n = 0;
    bool gap = false, start = true, directive = false; unsigned char quote = 0;
    for (size_t i = 0; i < text.len; ++i) {
        unsigned char c = text.data[i];
        if (quote) {
            out[n++] = c;
            if (c == '\\' && i+1 < text.len) out[n++] = text.data[++i];
            else if (c == quote || c == '\n') quote = 0;
            continue;
        }
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v') {
            if (c == '\n') {
                if (directive) { out[n++] = '\n'; directive = false; gap = false; start = true; continue; }
                start = true;
            }
            gap = true; continue;
        }
        if (gap && n && out[n-1] != '\n') out[n++] = ' ';
        gap = false;
        if (start) { directive = c == '#'; start = false; }
        if (c == '"' || c == '\'') quote = c;
        out[n++] = c;
    }
    return (CeText){out,n};
}

bool ce_own_abi_record(Ownership *o) {
    if (!o->plan && !o->expected_abi.len) return true;
    char *layout = NULL; size_t length = 0;
    FILE *file = open_memstream(&layout,&length);
    if (!file) return ce_own_malformed(o,o->declaration,"cannot allocate ABI record");
    fputs("(layout (target ",file); ce_own_abi_text(file,ce_cstr(o->arena,o->sema->abi->name));
    fprintf(file,") (char-signed %u) (scalars",o->sema->abi->char_signed);
    for (unsigned k = CE_T_BOOL; k <= CE_T_BFLOAT16; ++k)
        fprintf(file," (%u %u %u %u)",k,o->sema->abi->size[k],o->sema->abi->align[k],o->sema->abi->precision[k]);
    fputs(") (compiler-layout",file);
    const char *macros[] = {"__BYTE_ORDER__","__SIZEOF_POINTER__","__SIZE_TYPE__",
        "__PTRDIFF_TYPE__","__WCHAR_TYPE__","__BIGGEST_ALIGNMENT__","__CHAR_UNSIGNED__"};
    for (size_t i = 0; i < sizeof macros/sizeof *macros; ++i) {
        char prefix[96]; snprintf(prefix,sizeof prefix,"#define %s ",macros[i]);
        const char *found = strstr((const char *)o->pp->predefined.data,prefix);
        CeText value = {0};
        if (found) {
            found += strlen(prefix); const char *end = strchr(found,'\n');
            value = ce_text(o->arena,found,end ? (size_t)(end-found) : strlen(found));
        }
        fputs(" (macro ",file); ce_own_abi_text(file,ce_cstr(o->arena,macros[i]));
        fputc(' ',file); ce_own_abi_text(file,value); fputc(')',file);
    }
    fputs(")\n",file);
    for (size_t i = 0; i < o->sema->nentities; ++i) {
        CeEntity *e = o->sema->entities[i];
        if ((e->kind != CE_ENTITY_STRUCT && e->kind != CE_ENTITY_UNION) || !e->record || !e->record->complete) continue;
        fputs(" (record ",file);
        CeText name = e->name.len ? e->name : e->naming_alias ? e->naming_alias->name : (CeText){0};
        ce_own_abi_text(file,name); fprintf(file," %zu %llu %u",e->id,e->record->size,e->record->align);
        for (size_t j = 0; j < e->record->nmembers; ++j) {
            CeMember *m = &e->record->members[j];
            fputs(" (field ",file); ce_own_abi_text(file,m->name);
            fprintf(file," %llu %u %u ",m->offset,m->bit_offset,m->bitfield ? m->bit_width : 0);
            abi_type(o,file,m->type); fputc(')',file);
        }
        fputs(")\n",file);
    }
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i]; CeType *type = f->entity->type;
        if (!f->checked && !f->foreign) continue;
        if (f->interface_callable) continue;
        fputs(" (callable ",file); ce_own_abi_text(file,f->name); fputc(' ',file);
        abi_type(o,file,type->base); fprintf(file," (params %u",type->variadic);
        for (size_t j = 0; j < type->nparameters; ++j) { fputc(' ',file); abi_type(o,file,type->parameters[j]); }
        fputs("))\n",file);
    }
    for (size_t i = 0; i < o->nviews; ++i) {
        View *v = &o->views[i]; fputs(" (view ",file); abi_type(o,file,v->type);
        fprintf(file," %llu %llu %llu %u)\n",v->data->offset,v->length->offset,v->stride,v->write);
    }
    fputc(')',file);
    if (fclose(file)) { free(layout); return ce_own_malformed(o,o->declaration,"cannot finish ABI record"); }
    CeDigest digest; ce_digest_init(&digest);
    bool ok = abi_chunk(&digest,ce_cstr(o->arena,"cesta-abi/2")) &&
              abi_chunk(&digest,(CeText){(unsigned char *)layout,length}) && abi_chunk(&digest,abi_tokens(o,o->pp->text));
    for (size_t i = 0; ok && i < o->pp->ndependencies; ++i) {
        const char *path = o->pp->dependencies[i].file;
        if (path[0] == '<' || ce_same_file(path,o->identity)) continue;
        CeText bytes;
        ok = ce_read_file(o->arena,path,&bytes,o->error) && abi_chunk(&digest,bytes);
    }
    for (size_t i = 0; ok && i < o->ninterfaces; ++i) ok = abi_chunk(&digest,o->interfaces[i].text);
    char hex[65]; ce_digest_finish(&digest,hex);
    if (ok && o->expected_abi.len && memcmp(hex,o->expected_abi.data,64))
        ok = ce_own_malformed(o,o->declaration,"ABI fingerprint differs: header, target, layout or native source changed");
    if (ok && o->plan) {
        fprintf(o->plan," (abi \"cesta-abi/2\" (sha256 \"%s\")\n ",hex);
        fwrite(layout,1,length,o->plan); fputs(")\n",o->plan);
    }
    free(layout);
    return ok || (o->error->message[0] ? false : ce_own_malformed(o,o->declaration,"ABI fingerprint input exceeds SHA-256 extent"));
}







/* ---- The unit's link record ----------------------------------------------
   Units checked apart compose when each call one unit checks against a
   contract reaches a definition checked under that same contract. The record
   names the functions the unit defines and those its checked bodies call in
   other units. Each carries its contract in a form that does not depend on
   the unit: the portable signature, the C function type written
   structurally, the shared contract of every callback it passes, and the
   layout of every complete record its types reach. */

typedef struct { const CeEntity **tags; size_t len; bool *seen; } LinkRecords;
typedef struct { Callback **items; size_t len; } LinkCallbacks;

static const char *const link_kinds[CE_T_KINDS] = {
    [CE_T_VOID]="void",[CE_T_BOOL]="bool",[CE_T_CHAR]="char",[CE_T_SCHAR]="schar",[CE_T_UCHAR]="uchar",
    [CE_T_SHORT]="short",[CE_T_USHORT]="ushort",[CE_T_INT]="int",[CE_T_UINT]="uint",[CE_T_LONG]="long",
    [CE_T_ULONG]="ulong",[CE_T_LLONG]="llong",[CE_T_ULLONG]="ullong",[CE_T_INT128]="int128",
    [CE_T_UINT128]="uint128",[CE_T_FLOAT]="float",[CE_T_DOUBLE]="double",[CE_T_LDOUBLE]="ldouble",
    [CE_T_FLOAT32]="float32",[CE_T_FLOAT64]="float64",[CE_T_FLOAT128]="float128",[CE_T_FLOAT32X]="float32x",
    [CE_T_FLOAT64X]="float64x",[CE_T_FLOAT16]="float16",[CE_T_BFLOAT16]="bfloat16"};

static void link_type(Ownership *o, FILE *file, const CeType *t, bool parameter, LinkRecords *records, unsigned depth);

static void link_layout(Ownership *o, FILE *file, const CeEntity *tag, LinkRecords *records, unsigned depth) {
    fprintf(file,"%llu %u",tag->record->size,tag->record->align);
    for (size_t i = 0; i < tag->record->nmembers; ++i) {
        const CeMember *m = &tag->record->members[i];
        fputs(" (field ",file); ce_own_abi_text(file,m->name);
        fprintf(file," %llu %u %u ",m->offset,m->bit_offset,m->bitfield ? m->bit_width : 0);
        link_type(o,file,m->type,false,records,depth+1); fputc(')',file);
    }
}

/* A C type, compared across units as C compares types of one name in
   separate translation units: structures by tag and members, an enumeration
   as its compatible integer type, parameters without their top-level
   qualifiers. A named record is written by name; its layout is listed once. */
static void link_type(Ownership *o, FILE *file, const CeType *t, bool parameter, LinkRecords *records, unsigned depth) {
    if (!t || depth > 64) { fputs("unknown",file); return; }
    static const char *const qualifier_names[] = {"const","volatile","restrict","atomic"};
    static const unsigned qualifier_bits[] = {CE_Q_CONST,CE_Q_VOLATILE,CE_Q_RESTRICT,CE_Q_ATOMIC};
    unsigned qualifiers = parameter ? 0 : t->qualifiers, wrapped = 0;
    for (size_t k = 0; k < 4; ++k) if (qualifiers & qualifier_bits[k]) { fprintf(file,"(%s ",qualifier_names[k]); ++wrapped; }
    if (t->kind == CE_T_POINTER) {
        fputs("(pointer ",file); link_type(o,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_ARRAY) {
        fprintf(file,"(array %lld ",t->length); link_type(o,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_COMPLEX) {
        fputs("(complex ",file); link_type(o,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_FUNCTION) {
        fputs("(function ",file); link_type(o,file,t->base,false,records,depth+1); fputs(" (",file);
        for (size_t i = 0; i < t->nparameters; ++i) {
            if (i) fputc(' ',file);
            link_type(o,file,t->parameters[i],true,records,depth+1);
        }
        fprintf(file,") %s %s)",t->variadic ? "variadic" : "fixed",t->prototype ? "prototype" : "unprototyped");
    } else if (t->kind == CE_T_ENUM) {
        unsigned integer = ce_type_integer_kind(t);
        fputs(integer < CE_T_KINDS && link_kinds[integer] ? link_kinds[integer] : "enum",file);
    } else if (t->kind == CE_T_STRUCT || t->kind == CE_T_UNION) {
        const CeEntity *tag = t->tag;
        bool complete = tag && tag->record && tag->record->complete;
        fprintf(file,"(%s ",t->kind == CE_T_STRUCT ? "struct" : "union");
        if (tag && tag->name.len) {
            ce_own_abi_text(file,tag->name);
            if (complete && tag->id <= o->sema->nentities && !records->seen[tag->id]) {
                records->seen[tag->id] = true; records->tags[records->len++] = tag;
            }
        } else {
            fputs("\"\"",file);
            if (complete) { fputc(' ',file); link_layout(o,file,tag,records,depth+1); }
        }
        fputc(')',file);
    } else fputs(t->kind < CE_T_KINDS && link_kinds[t->kind] ? link_kinds[t->kind] : "unknown",file);
    while (wrapped--) fputc(')',file);
}

static void link_callback_add(LinkCallbacks *list, Callback *callback) {
    if (!callback) return;
    for (size_t i = 0; i < list->len; ++i) if (list->items[i] == callback) return;
    list->items[list->len++] = callback;
}

typedef struct { const CeType **items; size_t len, capacity; } LinkTypes;

static void link_type_add(LinkTypes *list, const CeType *type) {
    if (!type) return;
    for (size_t i = 0; i < list->len; ++i) if (list->items[i] == type) return;
    if (list->len == list->capacity) {
        list->capacity = list->capacity ? 2*list->capacity : 16;
        list->items = ce_resize(list->items,list->capacity,sizeof(*list->items));
    }
    list->items[list->len++] = type;
}

static void link_callbacks_of(Ownership *o, LinkCallbacks *list, const Function *f) {
    if (!o->ncallbacks) return;
    for (size_t i = 0; i < f->entity->type->nparameters; ++i) link_callback_add(list,f->callbacks[i]);
    for (size_t i = 0; i < f->nfields; ++i) link_callback_add(list,f->fields[i].field->callback);
    /* Associated record contracts also travel with returned values and
       pointers. Walk the finite declaration graph, including recursive types. */
    LinkTypes types = {0}; link_type_add(&types,f->entity->type);
    for (size_t i = 0; i < types.len; ++i) {
        const CeType *type = types.items[i];
        if (pointer(type) || type->kind == CE_T_ARRAY) link_type_add(&types,type->base);
        if (type->kind == CE_T_FUNCTION) {
            link_type_add(&types,type->base);
            for (size_t j = 0; j < type->nparameters; ++j) link_type_add(&types,type->parameters[j]);
        }
        RecordSpec *record = ce_own_record_spec(o,type);
        if (record) for (size_t j = 0; j < record->len; ++j) link_callback_add(list,record->fields[j].callback);
        if (ce_type_record(type) && type->tag && type->tag->record)
            for (size_t j = 0; j < type->tag->record->nmembers; ++j)
                link_type_add(&types,type->tag->record->members[j].type);
    }
    free(types.items);
}

static int callback_target_compare(const void *left, const void *right) {
    const Function *a = *(Function *const *)left, *b = *(Function *const *)right;
    size_t count = a->name.len < b->name.len ? a->name.len : b->name.len;
    int compared = memcmp(a->name.data,b->name.data,count);
    return compared ? compared : (a->name.len > b->name.len) - (a->name.len < b->name.len);
}

static bool link_contract(Ownership *o, FILE *file, Function *f) {
    LinkRecords records = {.tags=ce_alloc(o->arena,(o->sema->nentities+1)*sizeof(*records.tags)),
                           .seen=ce_alloc(o->arena,(o->sema->nentities+1)*sizeof(*records.seen))};
    LinkCallbacks callbacks = {.items=ce_alloc(o->arena,(o->ncallbacks+1)*sizeof(*callbacks.items))};
    fputs(" (contract",file);
    if (!ce_own_write_signature_as(o,file,f,true)) return false;
    fputs(" (type ",file); link_type(o,file,f->entity->type,false,&records,0); fputc(')',file);
    /* A callback's targets share one contract; the callee relies on it. */
    link_callbacks_of(o,&callbacks,f);
    fputs(" (callbacks",file);
    for (size_t i = 0; i < callbacks.len; ++i) {
        Callback *c = callbacks.items[i]; Function *target = callback_prototype(c);
        fputs(" (callback ",file); ce_own_abi_text(file,c->name);
        if (c->prototype) fputs(" (open)",file);
        else {
            Function **ordered = ce_alloc(o->arena,c->len*sizeof(*ordered));
            memcpy(ordered,c->targets,c->len*sizeof(*ordered));
            qsort(ordered,c->len,sizeof(*ordered),callback_target_compare);
            fputs(" (targets",file);
            for (size_t j = 0; j < c->len; ++j) {
                const Function *implementation = ordered[j];
                bool internal = implementation->entity->linkage == CE_LINKAGE_INTERNAL;
                fputs(internal ? " (internal " : " (external ",file);
                if (internal) { ce_own_abi_text(file,ce_cstr(o->arena,o->identity)); fputc(' ',file); }
                ce_own_abi_text(file,implementation->name); fputc(')',file);
            }
            fputc(')',file);
        }
        if (!ce_own_write_signature_as(o,file,target,true)) return false;
        fputs(" (type ",file); link_type(o,file,target->entity->type,false,&records,0); fputs("))",file);
        link_callbacks_of(o,&callbacks,target);
    }
    fputs(") (records",file);
    for (size_t i = 0; i < records.len; ++i) {
        const CeEntity *tag = records.tags[i];
        fprintf(file," (%s ",tag->kind == CE_ENTITY_UNION ? "union" : "struct"); ce_own_abi_text(file,tag->name);
        fputc(' ',file); link_layout(o,file,tag,&records,0); fputc(')',file);
    }
    fputs("))",file);
    return true;
}

static void link_at(Ownership *o, FILE *file, const CeTree *site) {
    const CePPOrigin *origin = site ? ce_pp_origin(o->pp,site->offset) : NULL;
    fputs(" (at ",file); ce_own_abi_text(file,ce_cstr(o->arena,origin ? origin_file(origin) : o->identity));
    fprintf(file," %u)",origin ? origin_line(origin) : 0);
}

static void link_obligation(FILE *file, CeText text) {
    fputs(" (obligation ",file); ce_own_abi_text(file,text); fputc(')',file);
}

/* (unit IDENTITY (abi NAME) (char-signed 0|1)
     (define NAME checked|unchecked external|internal (at FILE LINE) [(obligation TEXT)] [CONTRACT])
     (assume NAME (at FILE LINE) (obligation TEXT) CONTRACT))
   A checked or unchecked definition with external linkage carries its
   contract; an unchecked one with internal linkage is listed for the
   program's account of native bodies. An assumption is a function this unit
   only declares and its checked bodies call or name. */
bool ce_own_link_record(Ownership *o, FILE *file) {
    fputs("(unit ",file); ce_own_abi_text(file,ce_cstr(o->arena,o->identity));
    fputs(" (abi ",file); ce_own_abi_text(file,ce_cstr(o->arena,o->sema->abi->name));
    /* Plain char follows the compiler, which -funsigned-char can change. */
    bool unsigned_char = strstr((const char *)o->pp->predefined.data,"#define __CHAR_UNSIGNED__ 1\n") != NULL;
    fprintf(file,") (char-signed %u)\n",unsigned_char ? 0u : 1u);
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        bool external = f->entity->linkage == CE_LINKAGE_EXTERNAL;
        if (f->implied && !f->use) continue;   /* of a whole header, what checked bodies call */
        if (f->body && (f->checked || f->unchecked)) {
            fputs(" (define ",file); fwrite(f->name.data,1,f->name.len,file);
            fprintf(file," %s %s",f->unchecked ? "unchecked" : "checked",external ? "external" : "internal");
            link_at(o,file,f->entity->definition ? f->entity->definition : f->body);
            if (f->unchecked) link_obligation(file,f->obligation);
            if (external && !link_contract(o,file,f)) return false;
            fputs(")\n",file);
        } else if (!f->body && f->foreign && f->use && external) {
            fputs(" (assume ",file); fwrite(f->name.data,1,f->name.len,file);
            link_at(o,file,f->use);
            link_obligation(file,f->obligation);
            if (!link_contract(o,file,f)) return false;
            fputs(")\n",file);
        }
    }
    fputs(")\n",file);
    return true;
}

/* ---- JIT-scope admission summary -----------------------------------------
   Records portable-C11 verification, exact transitive effect classification
   (pure | borrow-write | host-effect), and every external symbol referenced
   by checked code so a JIT host can admit and bind symbols fail-closed. */

static bool jit_forbidden_node(Ownership *o, const CeTree *t) {
    if (!t) return false;
    unsigned k = kind(o,t);
    switch (k) {
    case CE_K_GNUFileAsm: case CE_K_GNUAsmStatement: case CE_K_GNUAsmDeclarator:
    case CE_K_GNUStatementExpression: case CE_K_GNUIndirectGoto: case CE_K_GNULabelAddress:
    case CE_K_GNUConditional: case CE_K_GNUCaseRange: case CE_K_GNUArrayRangeDesignator:
    case CE_K_VariableArrayDeclarator: case CE_K_AbstractVariableArray:
    case CE_K_NestedAbstractVariableArray:
        return ce_own_fail(o,t,"construct is outside Cesta's portable C11 JIT profile"), true;
    default: break;
    }
    for (size_t i = 0; i < t->len; ++i)
        if (jit_forbidden_node(o,t->children[i])) return true;
    return false;
}

typedef struct {
    size_t atomics, thread_locals;
    const CeTree *first_atomic, *first_thread_local;
    CeText *builtins; size_t nbuiltins, builtin_cap;
} JitPortability;

static void jit_note_builtin(Ownership *o, JitPortability *p, CeText name) {
    for (size_t i = 0; i < p->nbuiltins; ++i)
        if (same(p->builtins[i],name)) return;
    if (p->nbuiltins == p->builtin_cap) {
        size_t cap = p->builtin_cap ? p->builtin_cap * 2 : 8;
        CeText *grown = ce_alloc(o->arena,cap * sizeof(*grown));
        if (p->nbuiltins) memcpy(grown,p->builtins,p->nbuiltins * sizeof(*grown));
        p->builtins = grown; p->builtin_cap = cap;
    }
    p->builtins[p->nbuiltins++] = name;
}

static bool jit_from_builtin_predef(Ownership *o, const CeTree *t) {
    const CePPOrigin *origin = t ? ce_pp_origin(o->pp,t->offset) : NULL;
    return origin && origin->file && origin->file[0] == '<';
}

/* Scan the full preprocessed TU (including included headers, excluding compiler
   built-in predefined macros) for C11/GNU constructs unsupported by c2mir
   (_Atomic, _Thread_local/__thread, and GCC/Clang __atomic_* builtins). */
static void jit_scan_tu_portability(Ownership *o, const CeTree *t, JitPortability *p) {
    if (!t) return;
    unsigned k = kind(o,t);
    if (!jit_from_builtin_predef(o,t)) {
        if (k == CE_K_AtomicType || k == CE_K_AtomicQualifier) {
            if (!p->first_atomic) p->first_atomic = t;
            ++p->atomics;
        } else if (k == CE_K_ThreadLocal || k == CE_K_GNUThread) {
            if (!p->first_thread_local) p->first_thread_local = t;
            ++p->thread_locals;
        } else if (k == CE_K_Var) {
            CeEntity *e = entity(o,t->children[0]);
            if (e && e->kind == CE_ENTITY_BUILTIN) {
                if ((e->name.len >= 9 && !memcmp(e->name.data,"__atomic_",9)) ||
                    (e->name.len >= 7 && !memcmp(e->name.data,"__sync_",7))) {
                    if (!p->first_atomic) p->first_atomic = t;
                    ++p->atomics;
                }
            }
        }
    }
    for (size_t i = 0; i < t->len; ++i) jit_scan_tu_portability(o,t->children[i],p);
}

static void jit_scan_body_builtins(Ownership *o, const CeTree *t, JitPortability *p) {
    if (!t) return;
    if (kind(o,t) == CE_K_Var) {
        CeEntity *e = entity(o,t->children[0]);
        if (e && e->kind == CE_ENTITY_BUILTIN) jit_note_builtin(o,p,e->name);
    }
    for (size_t i = 0; i < t->len; ++i) jit_scan_body_builtins(o,t->children[i],p);
}

static size_t jit_count_pp_lines(CeText text) {
    size_t lines = 0;
    size_t i = 0;
    while (i < text.len) {
        size_t start = i;
        while (i < text.len && text.data[i] != '\n') ++i;
        size_t end = i;
        if (i < text.len && text.data[i] == '\n') ++i;
        while (start < end && (text.data[start] == ' ' || text.data[start] == '\t' || text.data[start] == '\r'))
            ++start;
        if (start < end && text.data[start] != '#') ++lines;
    }
    return lines;
}

static void jit_write_site(Ownership *o, FILE *file, const CeTree *site) {
    if (!site) { fputs("\"\"",file); return; }
    const CePPOrigin *origin = ce_pp_origin(o->pp,site->offset);
    if (!origin) { fputs("\"\"",file); return; }
    char buf[512];
    int n = snprintf(buf,sizeof(buf),"%s:%u",origin_file(origin),origin_line(origin));
    if (n < 0) n = 0;
    if ((size_t)n >= sizeof(buf)) n = (int)sizeof(buf) - 1;
    ce_own_abi_text(file,(CeText){(unsigned char *)buf,(size_t)n});
}

static void jit_collect_refs(Ownership *o, const CeTree *t, bool *edges) {
    if (!t) return;
    if (kind(o,t) == CE_K_Var) {
        CeEntity *e = entity(o,t->children[0]);
        if (e && e->kind == CE_ENTITY_FUNCTION) {
            Function *target = ce_own_function_named(o,e->name);
            if (target) edges[(size_t)(target - o->functions)] = true;
        }
    }
    for (size_t i = 0; i < t->len; ++i) jit_collect_refs(o,t->children[i],edges);
}

static bool jit_has_alloc_or_owner(const Function *f) {
    if (f->region || f->result_family || f->release_family || f->reallocate_family ||
        f->ntakes || f->nupdate_pointees) return true;
    size_t np = f->entity->type->nparameters;
    for (size_t p = 0; p < np; ++p)
        if (f->families[p] || f->modes[p] == 2 || f->slots[p] || f->reallocates[p] ||
            f->takes_records[p] || f->updates_records[p]) return true;
    for (size_t k = 0; k < f->nfields; ++k) if (f->fields[k].owning) return true;
    for (size_t k = 0; k < f->nposts; ++k) if (f->posts[k].source == -3) return true;
    for (size_t k = 0; k < f->nresults; ++k) if (f->results[k].source == -3) return true;
    return false;
}

static bool jit_has_callback(const Function *f) {
    size_t np = f->entity->type->nparameters;
    for (size_t p = 0; p < np; ++p) if (f->callbacks[p]) return true;
    for (size_t k = 0; k < f->nfields; ++k) if (f->fields[k].field->callback) return true;
    return false;
}

static bool jit_has_write(Ownership *o, const Function *f) {
    CeType *ft = f->entity->type;
    for (size_t p = 0; p < ft->nparameters; ++p) {
        if (f->stores[p] != -1 || f->initializes[p]) return true;
        if (ce_own_reference_type(o,ft->parameters[p]) && !f->opaques[p] &&
            !ce_own_reference_read_only(o,ft->parameters[p])) return true;
    }
    for (size_t k = 0; k < f->nfields; ++k) if (f->fields[k].writing) return true;
    for (size_t k = 0; k < f->nposts; ++k) if (!f->posts[k].preserve) return true;
    return false;
}

bool ce_own_jit_record(Ownership *o, const CeTree *tree, FILE *file) {
    const CeTree *items = tree && tree->len ? tree->children[0] : NULL;
    for (size_t i = 0; items && i < items->len; ++i)
        if (kind(o,items->children[i]) == CE_K_GNUFileAsm)
            return ce_own_fail(o,items->children[i],"file-scope inline assembly is outside Cesta's JIT profile");
    size_t n = o->nfunctions;
    if (n && n > SIZE_MAX / n) return ce_own_fail(o,NULL,"JIT effect graph is too large");
    bool *edges = ce_alloc(o->arena,(n ? n*n : 1)*sizeof(*edges));
    memset(edges,0,(n ? n*n : 1)*sizeof(*edges));
    JitPortability port = {0};
    jit_scan_tu_portability(o,tree,&port);
    size_t pp_lines = jit_count_pp_lines(o->pp->text);
    size_t header_inlines = 0;
    for (size_t i = 0; i < n; ++i) {
        edges[i*n + i] = true;
        Function *f = &o->functions[i];
        if (f->body) {
            const CePPOrigin *org = ce_pp_origin(o->pp,f->body->offset);
            if (org && org->file && org->file[0] != '<' && !ce_same_file(org->file,o->identity))
                ++header_inlines;
        }
        if (f->checked && f->body) {
            if (jit_forbidden_node(o,f->body)) return false;
            jit_scan_body_builtins(o,f->body,&port);
            jit_collect_refs(o,f->body,edges + i*n);
        }
    }
    for (size_t k = 0; k < n; ++k)
        for (size_t i = 0; i < n; ++i) if (edges[i*n + k])
            for (size_t j = 0; j < n; ++j) edges[i*n + j] |= edges[k*n + j];
    size_t nglobals = 0, nunchecked = 0;
    for (size_t i = 0; i < o->sema->nentities; ++i) nglobals += o->global_owners[i].len != 0;
    for (size_t i = 0; i < n; ++i) nunchecked += o->functions[i].unchecked && (!o->functions[i].implied || o->functions[i].use);
    bool unsigned_char = strstr((const char *)o->pp->predefined.data,"#define __CHAR_UNSIGNED__ 1\n") != NULL;
    fputs("(jit-unit (abi ",file); ce_own_abi_text(file,ce_cstr(o->arena,o->sema->abi->name));
    fprintf(file,") (char-signed %u) (globals %zu) (unchecked %zu) (pp-lines %zu) (header-inlines %zu)"
                 " (atomics %zu ",
            unsigned_char ? 0u : 1u,nglobals,nunchecked,pp_lines,header_inlines,port.atomics);
    jit_write_site(o,file,port.first_atomic);
    fprintf(file,") (thread-locals %zu ",port.thread_locals);
    jit_write_site(o,file,port.first_thread_local);
    fputs(") (builtins",file);
    for (size_t i = 0; i < port.nbuiltins; ++i) {
        fputc(' ',file);
        fwrite(port.builtins[i].data,1,port.builtins[i].len,file);
    }
    fputs(")\n (exports\n",file);
    LinkRecords records = {.tags=ce_alloc(o->arena,(o->sema->nentities+1)*sizeof(*records.tags)),
                           .seen=ce_alloc(o->arena,(o->sema->nentities+1)*sizeof(*records.seen))};
    for (size_t i = 0; i < n; ++i) {
        Function *f = &o->functions[i];
        if (!f->body || !f->checked || f->entity->linkage != CE_LINKAGE_EXTERNAL) continue;
        size_t fglobals = 0, fforeign = 0;
        if (f->global_effects)
            for (size_t k = 0; k < o->sema->nentities; ++k) fglobals += f->global_effects[k] != 0;
        bool has_alloc = false, has_callback = false;
        for (size_t j = 0; j < n; ++j) if (edges[i*n + j]) {
            const Function *g = &o->functions[j];
            if (!g->body && g->foreign && !g->interface_callable) ++fforeign;
            has_alloc |= jit_has_alloc_or_owner(g);
            has_callback |= jit_has_callback(g);
        }
        bool has_write = jit_has_write(o,f);
        const char *effect = (fglobals || fforeign || has_alloc || has_callback) ? "host-effect" :
                             has_write ? "borrow-write" : "pure";
        bool specializable = !strcmp(effect,"pure") && f->entity->type->prototype && !f->entity->type->variadic;
        fputs("  (export ",file); fwrite(f->name.data,1,f->name.len,file);
        fprintf(file," (effect %s) (specializable %u) (variadic %u) (prototype %u) (globals %zu) (foreign-calls %zu) (type ",
                effect,specializable ? 1u : 0u,f->entity->type->variadic ? 1u : 0u,
                f->entity->type->prototype ? 1u : 0u,fglobals,fforeign);
        link_type(o,file,f->entity->type,false,&records,0);
        fputc(')',file);
        if (!ce_own_write_signature_as(o,file,f,true)) return false;
        fputs(")\n",file);
    }
    fputs(" )\n (imports\n",file);
    for (size_t i = 0; i < n; ++i) {
        Function *f = &o->functions[i];
        if (f->body || !f->foreign || f->interface_callable || !f->use ||
            f->entity->linkage != CE_LINKAGE_EXTERNAL) continue;
        fputs("  (import ",file); fwrite(f->name.data,1,f->name.len,file);
        fputs(" (kind foreign)",file);
        link_obligation(file,f->obligation);
        fputs(" (type ",file); link_type(o,file,f->entity->type,false,&records,0);
        fputs("))\n",file);
    }
    fputs(" )\n (checked-effects\n",file);
    for (size_t i = 0; i < n; ++i) {
        Function *f = &o->functions[i];
        if (!f->body || !f->checked) continue;
        size_t fglobals = 0;
        if (f->global_effects)
            for (size_t k = 0; k < o->sema->nentities; ++k) fglobals += f->global_effects[k] != 0;
        bool has_alloc = false, has_callback = false;
        for (size_t j = 0; j < n; ++j) if (edges[i*n + j]) {
            const Function *g = &o->functions[j];
            has_alloc |= jit_has_alloc_or_owner(g);
            has_callback |= jit_has_callback(g);
        }
        bool has_write = jit_has_write(o,f);
        fputs("  (fn ",file); fwrite(f->name.data,1,f->name.len,file);
        fprintf(file," (writes %u) (globals %zu) (allocs %u) (callbacks %u) (foreign-callees",
                has_write ? 1u : 0u,fglobals,has_alloc ? 1u : 0u,has_callback ? 1u : 0u);
        for (size_t j = 0; j < n; ++j) if (edges[i*n + j]) {
            const Function *g = &o->functions[j];
            if (g->body || !g->foreign || g->interface_callable) continue;
            fputs(" (callee ",file); fwrite(g->name.data,1,g->name.len,file);
            fprintf(file," (writes %u) (allocs %u) (callbacks %u))",
                    jit_has_write(o,g) ? 1u : 0u,
                    jit_has_alloc_or_owner(g) ? 1u : 0u,
                    jit_has_callback(g) ? 1u : 0u);
        }
        fputs("))\n",file);
    }
    fputs(" ))\n",file);
    return true;
}

/* ---- An interface written from a unit ------------------------------------
   The contracts the unit gives what a header declares: the type contracts of
   its typedefs, an allocator whose functions it declares, and the contract of
   each function it declares that the unit defines, checked or unchecked, or
   states as foreign. A checked definition with no contract of its own has
   the default one, written (function NAME). A group of unchecked names is
   written name by name. */
static bool declared_in(Ownership *o, const CeEntity *e, const char *header) {
    const CePPOrigin *origin = e && e->declaration ? ce_pp_origin(o->pp,e->declaration->offset) : NULL;
    return origin && origin->file && ce_same_file(origin->file,header);
}


static void interface_item(FILE *file, const CeAtom **written, size_t *count, const CeAtom *item) {
    for (size_t i = 0; i < *count; ++i) if (ce_atom_equal(written[i],item)) return;
    written[(*count)++] = item;
    fputs("  ",file); ce_atom_write(item,file); fputc('\n',file);
}

void ce_own_interface_items(Ownership *o, const char *header, FILE *file) {
    const CeAtom **written = ce_alloc(o->arena,(o->declaration->len+o->nfunctions+1)*sizeof(*written));
    size_t count = 0;
    fputs("(cesta ownership-interface/1\n",file);
    for (size_t i = 1; i < o->declaration->len; ++i) {
        const CeAtom *spec = o->declaration->items[i];
        bool typed = head(spec,"record") || head(spec,"view") || head(spec,"capability") || head(spec,"callback") ||
            head(spec,"parameter") || head(spec,"result");
        bool field_callback = head(spec,"callback") && spec->len >= 3 && head(spec->items[2],"field");
        if (typed && !field_callback && spec->len >= 2 && spec->items[1]->kind == CE_ATOM_SYMBOL &&
            declared_in(o,ce_own_typedef_named(o,spec->items[1]->text),header)) interface_item(file,written,&count,spec);
        if (field_callback) {
            Callback *callback = ce_own_callback_named(o,spec->items[1]->text);
            if (callback && declared_in(o,callback->anchor,header)) interface_item(file,written,&count,spec);
        }
        if (head(spec,"allocator") && (spec->len == 5 || spec->len == 6) && spec->items[2]->kind == CE_ATOM_SYMBOL &&
            spec->items[3]->kind == CE_ATOM_SYMBOL) {
            Function *alloc = ce_own_function_named(o,spec->items[2]->text), *release = ce_own_function_named(o,spec->items[3]->text);
            if ((alloc && declared_in(o,alloc->entity,header)) || (release && declared_in(o,release->entity,header)))
                interface_item(file,written,&count,spec);
        }
    }
    for (size_t i = 0; i < o->nfunctions; ++i) {
        Function *f = &o->functions[i];
        if (f->interface_callable) continue;
        if (!declared_in(o,f->entity,header) || f->implied || (f->entity->linkage == CE_LINKAGE_INTERNAL && !f->unchecked)) continue;
        if (f->spec && head(f->spec,"allocator")) continue;
        CeAtom *item = NULL;
        if (f->spec && head(f->spec,"unchecked") && f->spec->len >= 2 && f->spec->items[1]->kind == CE_ATOM_LIST) {
            item = ce_atom_new(o->arena,CE_ATOM_LIST,(CeText){0},f->spec->len);
            item->len = f->spec->len;
            item->items[0] = f->spec->items[0];
            item->items[1] = ce_atom_new(o->arena,CE_ATOM_SYMBOL,f->name,0);
            for (size_t k = 2; k < f->spec->len; ++k) item->items[k] = f->spec->items[k];
        } else if (f->spec) item = (CeAtom *)f->spec;
        else if (f->body && f->checked) {
            item = ce_atom_new(o->arena,CE_ATOM_LIST,(CeText){0},2); item->len = 2;
            item->items[0] = ce_atom_new(o->arena,CE_ATOM_SYMBOL,ce_cstr(o->arena,"function"),0);
            item->items[1] = ce_atom_new(o->arena,CE_ATOM_SYMBOL,f->name,0);
        }
        if (item) interface_item(file,written,&count,item);
    }
    fputs(")\n",file);
}

/* Reads NAME.ownership beside every header NAME the unit read, and appends
   their contracts to the unit's declaration. An item equal to one already
   present is one contract, not two. */
bool ce_own_read_interfaces(CeArena *arena, const CePPResult *pp, const char *identity, const CeAtom *declaration,
                            Interface **interfaces, size_t *count, const CeAtom **merged, CeError *error) {
    Interface *list = ce_alloc(arena,(pp->ndependencies+1)*sizeof(*list)); size_t n = 0, extra = 0;
    for (size_t i = 0; i < pp->ndependencies; ++i) {
        const char *path = pp->dependencies[i].file;
        if (path[0] == '<' || ce_same_file(path,identity)) continue;
        size_t length = strlen(path); char *beside = ce_alloc(arena,length+11);
        memcpy(beside,path,length); memcpy(beside+length,".ownership",11);
        FILE *probe = fopen(beside,"rb");
        if (!probe) continue;
        fclose(probe);
        bool seen = false;
        for (size_t k = 0; k < n; ++k) seen |= ce_same_file(list[k].path,beside);
        if (seen) continue;
        Interface *in = &list[n]; *in = (Interface){.path=beside};
        const char *slash = strrchr(beside,'/'); in->name = slash ? slash+1 : beside;
        CeAtom *root; CeError local = {{0},0};
        if (!ce_read_file(arena,beside,&in->text,&local))
            return ce_error(error,declaration->offset,"ownership: cannot read interface %s",in->name);
        if (!ce_atom_read(arena,in->text,&root,&local))
            return ce_error(error,declaration->offset,"ownership: %s (%s:%u)",local.message,in->name,ce_own_text_line(in->text,local.offset));
        if (root->kind != CE_ATOM_LIST || root->len < 2 || !symbol(root->items[0],"cesta") ||
            !symbol(root->items[1],"ownership-interface/1"))
            return ce_error(error,declaration->offset,"ownership: expected (cesta ownership-interface/1 CONTRACT...) (%s:1)",in->name);
        for (size_t j = 2; j < root->len; ++j) {
            if (head(root->items[j],"check-all") || head(root->items[j],"abi-fingerprint") || head(root->items[j],"global"))
                return ce_error(error,declaration->offset,
                    "ownership: an interface holds contracts; check-all, abi-fingerprint and global belong to a unit (%s:%u)",
                    in->name,ce_own_text_line(in->text,root->items[j]->offset));
            if (head(root->items[j],"check-unit"))
                return ce_error(error,declaration->offset,
                    "ownership: an interface holds contracts; check-unit belongs to a unit (%s:%u)",
                    in->name,ce_own_text_line(in->text,root->items[j]->offset));
        }
        in->root = root; extra += root->len-2; ++n;
    }
    *interfaces = list; *count = n; *merged = declaration;
    if (!n) return true;
    CeAtom *all = ce_atom_new(arena,CE_ATOM_LIST,(CeText){0},declaration->len+extra);
    all->offset = declaration->offset; all->len = declaration->len;
    for (size_t i = 0; i < declaration->len; ++i) all->items[i] = declaration->items[i];
    for (size_t i = 0; i < n; ++i) for (size_t j = 2; j < list[i].root->len; ++j) {
        bool present = false;
        for (size_t k = 1; k < all->len; ++k) present |= ce_atom_equal(all->items[k],list[i].root->items[j]);
        if (!present) all->items[all->len++] = list[i].root->items[j];
    }
    *merged = all;
    return true;
}
