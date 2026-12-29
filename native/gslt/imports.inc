/* Modules are immutable within a load. Qualifiers refer to their
 * declaring file. Arguments and let bindings retain their origins. */
typedef struct Source {
    struct Source *next;
    const char *path;
    CeTree *root;
    struct Source **imports;
    bool visiting;
} Source;

/* A catalog of texts is closed. Logical paths resolve relatively as
 * they do in files, without probing the file system for missing names. */
typedef struct {
    Source *loaded;
    const CettaGsltSource *sources;
    const char **names;
    size_t count;
} Catalog;

static const char *logical_name(GsltReader *o, const char *file) {
    if (!file || !*file || file[0]=='/') return NULL;
    char *result=ce_format(o->arena,"%s",file);
    size_t used=0;
    for (const char *p=file;*p;) {
        const char *end=p+strcspn(p,"/");
        size_t n=(size_t)(end-p);
        if (n==2 && !strncmp(p,"..",2)) {
            if (!used) return NULL;
            while (used && result[used-1]!='/') --used;
            if (used) --used;
        } else if (n && !(n==1 && *p=='.')) {
            if (used) result[used++]='/';
            memcpy(result+used,p,n);
            used+=n;
        }
        p=*end?end+1:end;
    }
    result[used]=0;
    return used?result:NULL;
}

static bool index_sources(GsltReader *o, Catalog *catalog) {
    catalog->names=ce_alloc(o->arena,catalog->count*sizeof(*catalog->names));
    for (size_t i=0;i<catalog->count;++i) {
        const CettaGsltSource *item=catalog->sources+i;
        const char *name=logical_name(o,item->name);
        if (!name || !item->bytes || memchr(item->bytes,0,item->length))
            return ce_error(o->error,0,"invalid module name or source text");
        for (size_t j=0;j<i;++j) if (same(name,catalog->names[j]))
            return ce_error(o->error,0,"duplicate module name %s",name);
        catalog->names[i]=name;
    }
    return true;
}

static Source *load_source(GsltReader *o, Catalog *catalog, const char *path, size_t depth) {
    if (depth>256) { ce_error(o->error,0,"import depth exceeded"); return NULL; }
    const CettaGsltSource *item=NULL;
    const char *name=NULL;
    if (catalog->sources) {
        name=logical_name(o,path);
        for (size_t i=0;i<catalog->count;++i) if (same(name,catalog->names[i])) {
            item=catalog->sources+i;
            break;
        }
        if (!item) { ce_error(o->error,0,"module %s was not supplied",path); return NULL; }
    } else {
        char *canonical=realpath(path,NULL);
        if (!canonical) { ce_error(o->error,0,"cannot resolve module %s",path); return NULL; }
        name=ce_format(o->arena,"%s",canonical);
        free(canonical);
    }
    for (Source *s=catalog->loaded;s;s=s->next) if (same(s->path,name)) {
        if (!s->visiting) return s;
        ce_error(o->error,0,"cyclic module import");
        return NULL;
    }
    Source *s=ce_alloc(o->arena,sizeof(*s));
    s->path=name;
    CeText text;
    if (item) text=ce_text(o->arena,(const unsigned char *)item->bytes,item->length);
    else if (!ce_read_file(o->arena,s->path,&text,o->error)) return NULL;
    if (!parse(o,text,&s->root)) return NULL;
    if (!tag(o,s->root,"MFile") && !tag(o,s->root,"MFileAttached")) { ce_error(o->error,0,"expected a theory module"); return NULL; }
    s->next=catalog->loaded;
    catalog->loaded=s;
    s->visiting=true;
    CeTree *refs=child(s->root,0);
    s->imports=ce_alloc(o->arena,refs->len*sizeof(*s->imports));
    for (size_t i=0;i<refs->len;++i) {
        CeTree *ref=child(refs,i);
        for (size_t j=0;j<i;++j) if (ce_tree_equal(o->grammar,child(ref,1),child(child(refs,j),1))) {
            ce_error(o->error,ref->offset,"duplicate import qualifier");
            return NULL;
        }
        const char *file=name_of(o,child(ref,0));
        if (!file) return NULL;
        const char *slash=strrchr(s->path,'/');
        if (file[0]!='/' && slash) file=ce_format(o->arena,"%.*s/%s",(int)(slash-s->path),s->path,file);
        if (!(s->imports[i]=load_source(o,catalog,file,depth+1))) return NULL;
    }
    s->visiting=false;
    return s;
}

static const char *path_text(GsltReader *o, CeTree *p) {
    const char *first=name_of(o,child(p,0));
    if (tag(o,p,"MPathOne")) return first;
    return ce_format(o->arena,"%s.%s",first,path_text(o,child(p,1)));
}

/* Attached words are scoped to the selected presentation. Importing
 * another theory's declarations does not grant its issuer. */
static bool strategy_target(GsltReader *o, CeTree *path, const char *selected) {
    CeTree *parts=child(path,0);
    for (size_t i=0;i<parts->len;++i) {
        const char *part=name_of(o,child(child(parts,i),0));
        const char *dot=strchr(selected,'.');
        size_t n=dot ? (size_t)(dot-selected) : strlen(selected);
        if (!part || strlen(part)!=n || strncmp(part,selected,n)) return false;
        if (!dot) return i+1==parts->len;
        selected=dot+1;
    }
    return false;
}

/* Given declares an input position and a single result. The ordinary
 * allocation law matcher still checks the binder, reservation, sorts
 * and every rule that uses the selected relation. */
static bool issuer(GsltReader *o, CeTree *given, CeTree *row) {
    CeTree *items=child(row,1);
    if (items->len!=1 || !tag(o,child(items,0),"WordVisit") ||
        !tag(o,child(child(items,0),0),"PlainVisit"))
        return ce_error(o->error,row->offset,"expected one plain issue relation");
    CeTree *visit=child(child(items,0),0);
    const char *name=name_of(o,child(child(visit,0),0));
    if (!name) return false;
    bool found=false;
    for (size_t i=0;i<given->len;++i) {
        CeTree *head=child(given,i);
        if (!same(name,name_of(o,child(child(head,0),0)))) continue;
        CeTree *ports=tag(o,head,"HeadValue") ? child(head,1) : NULL;
        if (found || !ports || ports->len!=2 || !tag(o,child(ports,0),"LocalRequired") ||
            !tag(o,child(ports,1),"Wildcard"))
            return ce_error(o->error,head->offset,"issue requires one given world and one output");
        found=true;
    }
    if (!found) return ce_error(o->error,row->offset,"missing Given declaration for issue relation %s",name);
    if (o->allocate && !same(o->allocate,name))
        return ce_error(o->error,row->offset,"conflicting allocation relations");
    o->allocate=name;
    return true;
}

static bool read_strategies(GsltReader *o, CeTree *root, const char *selected) {
    if (!tag(o,root,"MFileAttached")) return true;
    CeTree *more=child(root,4);
    for (size_t i=0;i<=more->len;++i) {
        CeTree *b=i ? child(more,i-1) : child(root,3);
        if (!same(name_of(o,child(b,0)),"Strategy") || !same(name_of(o,child(b,2)),"for"))
            return ce_error(o->error,b->offset,"expected Strategy ... for ...");
        if (!tag(o,b,"ValuedWords") && !tag(o,b,"NumberWords")) continue;
        const char *kind=name_of(o,child(b,4));
        if (same(kind,"Value") && tag(o,b,"ValuedWords")) continue;
        if (!same(kind,"Given"))
            return ce_error(o->error,b->offset,"expected Given in question strategy");
        if (!strategy_target(o,child(b,3),selected)) continue;
        CeTree *rows=child(b,b->len-1);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (tag(o,row,"LocalWord") && same(name_of(o,child(child(row,0),0)),"issue") &&
                !issuer(o,child(b,5),row)) return false;
        }
    }
    return true;
}

static CeTree *resolve_theory(GsltReader *o, Source **at, const char *name, size_t depth) {
    if (depth>256) { ce_error(o->error,0,"cyclic or deep theory application"); return NULL; }
    Source *s=*at;
    const char *dot=strchr(name,'.');
    if (dot) {
        CeTree *imports=child(s->root,0);
        for (size_t i=0;i<imports->len;++i) {
            const char *q=name_of(o,child(child(imports,i),1));
            if (q && strlen(q)==(size_t)(dot-name) && !strncmp(name,q,strlen(q))) {
                *at=s->imports[i];
                return resolve_theory(o,at,dot+1,depth+1);
            }
        }
        ce_error(o->error,0,"unknown import qualifier");
        return NULL;
    }
    CeTree *decls=child(s->root,2), *decl=NULL;
    for (size_t i=0;i<decls->len;++i) {
        CeTree *candidate=child(decls,i);
        if (!same(name_of(o,child(candidate,0)),name)) continue;
        if (decl) { ce_error(o->error,candidate->offset,"duplicate theory"); return NULL; }
        decl=candidate;
    }
    if (!decl) { ce_error(o->error,0,"unknown theory value %s",name); return NULL; }
    return decl;
}

/* Family queries are clients of the theories. The ordinary entry
 * follows them, even on a page that declares just one theory. */
static CeTree *ordinary_entry(GsltReader *o, CeTree *root) {
    CeTree *first=child(root,root->len-1), *entry=first;
    while (tag(o,entry,"MFamilyEntry")) {
        if (!ce_is(child(entry,0)->spelling,"Family")) {
            ce_error(o->error,entry->offset,"expected Family");
            return NULL;
        }
        for (CeTree *p=first;p!=entry;p=child(p,3))
            if (ce_equal(child(p,1)->spelling,child(entry,1)->spelling)) {
                ce_error(o->error,entry->offset,"duplicate family");
                return NULL;
            }
        entry=child(entry,3);
    }
    return entry;
}

/* Each application owns fresh declaration blocks. Referencing a let
 * binding shares those blocks, so a diamond includes its base once.
 * Terms and binders inside the blocks remain the original trees. */
typedef struct {
    CeTree *where, **blocks, **origins, **instances;
    size_t count, ninstances;
} ModuleValue;

typedef struct ModuleBinding {
    const char *name;
    ModuleValue *value;
    struct ModuleBinding *next;
} ModuleBinding;

typedef struct {
    Source *source;
    CeTree *owner;
    ModuleBinding *values;
    bool checking;
} ModuleScope;

static bool present(CeTree *const *items, size_t count, const CeTree *item) {
    for (size_t i=0;i<count;++i) if (items[i]==item) return true;
    return false;
}

static ModuleValue *module_value(GsltReader *o, CeTree *origin) {
    ModuleValue *v=ce_alloc(o->arena,sizeof(*v));
    v->where=origin;
    return v;
}

static ModuleValue *block_value(GsltReader *o, CeTree *body) {
    ModuleValue *v=module_value(o,body);
    CeTree *rest=child(body,body->len-1);
    size_t n=0;
    for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        n+=tag(o,b,"BExports")?child(b,0)->len:1;
    }
    v->blocks=ce_alloc(o->arena,n*sizeof(*v->blocks));
    v->origins=ce_alloc(o->arena,n*sizeof(*v->origins));
    for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        bool exports=tag(o,b,"BExports");
        for (size_t j=0;j<(exports?child(b,0)->len:1);++j) {
            CeTree *block=ce_alloc(o->arena,sizeof(*block));
            *block=*b;
            if (exports) {
                CeTree *one=ce_alloc(o->arena,sizeof(*one));
                *one=*child(b,0);
                one->children+=j;
                one->len=1;
                block->children=ce_alloc(o->arena,sizeof(*block->children));
                child(block,0)=one;
            }
            v->origins[v->count]=block;
            v->blocks[v->count++]=block;
        }
    }
    return v;
}

#include "exports.inc"

static void include_blocks(CeTree **to, size_t *n, CeTree *const *from, size_t count) {
    for (size_t i=0;i<count;++i)
        if (!present(to,*n,from[i])) to[(*n)++]=from[i];
}

static ModuleValue *join_values(GsltReader *o, CeTree *expr, ModuleValue *first, ModuleValue *second) {
    ModuleValue *v=module_value(o,expr);
    v->blocks=ce_alloc(o->arena,(first->count+second->count)*sizeof(*v->blocks));
    v->origins=ce_alloc(o->arena,(first->count+second->count)*sizeof(*v->origins));
    ModuleValue *parts[]={first,second};
    for (size_t k=0;k<2;++k) for (size_t i=0;i<parts[k]->count;++i) {
        CeTree *origin=parts[k]->origins[i], *block=parts[k]->blocks[i];
        size_t j=0;
        while (j<v->count && v->origins[j]!=origin) ++j;
        if (j==v->count) {
            v->origins[j]=origin;
            v->blocks[v->count++]=block;
        } else if (!ce_tree_equal(o->grammar,block,v->blocks[j])) {
            ce_error(o->error,expr->offset,"one shared declaration has two readings");
            return NULL;
        }
    }
    v->instances=ce_alloc(o->arena,(first->ninstances+second->ninstances)*sizeof(*v->instances));
    include_blocks(v->instances,&v->ninstances,first->instances,first->ninstances);
    include_blocks(v->instances,&v->ninstances,second->instances,second->ninstances);
    return v;
}

/* For a different origin, use an identity interpretation only when
 * every required declaration is present. Comparing the complete row
 * includes the binder domains, collection laws, guards and endpoints.
 * Extra declarations may change observations in the resulting theory. */
static bool includes_interface(GsltReader *o, const ModuleValue *need, const ModuleValue *have) {
    for (size_t i=0;i<need->count;++i) {
        CeTree *block=need->blocks[i];
        if (!tag(o,block,"BTypes") && !tag(o,block,"BTerms") &&
            !tag(o,block,"BEquations") && !tag(o,block,"BRewrites") &&
            !tag(o,block,"BJudgments") && !tag(o,block,"BInferences") &&
            !tag(o,block,"BExports") && !tag(o,block,"BFormation")) return false;
        CeTree *rows=child(block,0);
        for (size_t j=0;j<rows->len;++j) {
            bool found=false;
            for (size_t k=0;k<have->count && !found;++k) {
                CeTree *other=have->blocks[k];
                if (block->production!=other->production) continue;
                CeTree *entries=child(other,0);
                for (size_t l=0;l<entries->len && !found;++l)
                    found=ce_tree_equal(o->grammar,child(rows,j),child(entries,l));
            }
            if (!found) return false;
        }
    }
    return true;
}

static CeTree *resolve_in(GsltReader *o, ModuleScope scope, Source **at, const char *path, size_t depth) {
    *at=scope.source;
    CeTree *decl=resolve_theory(o,at,path,depth);
    if (decl && scope.owner && *at==scope.source && decl->offset>=scope.owner->offset) {
        ce_error(o->error,decl->offset,"theory %s is outside the declaration scope",path);
        return NULL;
    }
    return decl;
}

static ModuleValue *module_expr(GsltReader *, ModuleScope, CeTree *, size_t);

/* A generic instance supplies each formal with a fresh generic
 * instance of its declared interface. Actual arguments are evaluated
 * at the call site. Parameter types and the body use declaration scope. */
static ModuleValue *instantiate_theory(GsltReader *o, ModuleScope caller, Source *source, CeTree *decl,
                                       CeTree *args, bool generic, size_t depth) {
    if (depth>256) { ce_error(o->error,decl->offset,"cyclic or deep theory application"); return NULL; }
    CeTree *params=tag(o,decl,"MClosed")?NULL:child(decl,1);
    if (!generic && (params?params->len:0)!=(args?args->len:0)) {
        ce_error(o->error,decl->offset,"wrong theory arity"); return NULL;
    }
    ModuleScope inner={source,decl,NULL,caller.checking || generic};
    for (size_t i=0;params && i<params->len;++i) {
        CeTree *param=child(params,i);
        const char *key=name_of(o,child(param,0)), *formal=path_text(o,child(param,1));
        for (ModuleBinding *b=inner.values;b;b=b->next) if (same(b->name,key)) {
            ce_error(o->error,param->offset,"duplicate theory parameter %s",key); return NULL;
        }
        Source *owner=NULL;
        CeTree *required=resolve_in(o,inner,&owner,formal,depth+1);
        if (!required) return NULL;
        ModuleValue *value=generic ? instantiate_theory(o,inner,owner,required,NULL,true,depth+1) :
                                     module_expr(o,caller,child(args,i),depth+1);
        if (!value) return NULL;
        bool inherited=present(value->instances,value->ninstances,required);
        if (!inherited) {
            ModuleValue *need=instantiate_theory(o,inner,owner,required,NULL,true,depth+1);
            if (!need) return NULL;
            if (!includes_interface(o,need,value)) {
                ce_error(o->error,child(args,i)->offset,
                         "different theory argument lacks required declarations for %s",formal);
                return NULL;
            }
        }
        if (!inner.checking) {
            Instance *record=ce_alloc(o->arena,sizeof(*record));
            bool named=tag(o,value->where,"MTheory") || tag(o,value->where,"MClosed");
            const char *argument=named?name_of(o,child(value->where,0)):NULL;
            *record=(Instance){name_of(o,child(decl,0)),key,formal,argument,inherited,o->instances};
            o->instances=record;
        }
        ModuleBinding *b=ce_alloc(o->arena,sizeof(*b));
        *b=(ModuleBinding){key,value,inner.values};
        inner.values=b;
    }
    ModuleValue *base=module_expr(o,inner,child(decl,decl->len-1),depth+1);
    if (!base) return NULL;
    ModuleValue *v=module_value(o,decl);
    v->count=base->count;
    v->blocks=base->blocks;
    v->origins=base->origins;
    v->instances=ce_alloc(o->arena,(1+base->ninstances)*sizeof(*v->instances));
    v->instances[v->ninstances++]=decl;
    include_blocks(v->instances,&v->ninstances,base->instances,base->ninstances);
    return v;
}

static ModuleValue *module_expr(GsltReader *o, ModuleScope scope, CeTree *expr, size_t depth) {
    if (depth>256) { ce_error(o->error,expr->offset,"cyclic or deep theory expression"); return NULL; }
    if (tag(o,expr,"MBlocks")) return apply_exports(o,block_value(o,expr),0);
    bool reference=tag(o,expr,"MRef");
    if (reference || tag(o,expr,"MApply")) {
        const char *name=path_text(o,child(expr,0));
        if (!name) return NULL;
        if (reference) {
            if (same(name,"Empty")) return module_value(o,expr);
            for (ModuleBinding *b=scope.values;b;b=b->next)
                if (same(name,b->name)) return b->value;
        }
        Source *owner=NULL;
        CeTree *decl=resolve_in(o,scope,&owner,name,depth+1);
        CeTree *args=reference?NULL:child(expr,1);
        return decl?instantiate_theory(o,scope,owner,decl,args,false,depth+1):NULL;
    }
    if (tag(o,expr,"MJoin") || tag(o,expr,"MExtend")) {
        ModuleValue *first=module_expr(o,scope,child(expr,0),depth+1);
        if (!first) return NULL;
        bool join=tag(o,expr,"MJoin");
        ModuleValue *second=join?module_expr(o,scope,child(expr,1),depth+1):block_value(o,expr);
        if (!second) return NULL;
        ModuleValue *v=join_values(o,expr,first,second);
        return !v || join?v:apply_exports(o,v,first->count);
    }
    if (tag(o,expr,"MLet")) {
        ModuleValue *value=module_expr(o,scope,child(expr,1),depth+1);
        if (!value) return NULL;
        ModuleBinding local={name_of(o,child(expr,0)),value,scope.values};
        scope.values=&local;
        return module_expr(o,scope,child(expr,2),depth+1);
    }
    ce_error(o->error,expr->offset,"unrecognized theory expression");
    return NULL;
}

static ModuleValue *select_body(GsltReader *o, Source *s, const char *name, CeTree *args) {
    ModuleScope scope={.source=s};
    Source *owner=NULL;
    CeTree *decl=resolve_in(o,scope,&owner,name,0);
    return decl?instantiate_theory(o,scope,owner,decl,args,false,0):NULL;
}
