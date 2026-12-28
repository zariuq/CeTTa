/* Modules are immutable within a load. Qualifiers refer to their declaring
 * file. A parameter can be instantiated by its very own interface applied
 * with no arguments, so no equivalence between distinct theories is assumed. */
typedef struct Source {
    struct Source *next;
    const char *path;
    CeTree *root;
    struct Source **imports;
    bool visiting;
} Source;

static Source *load_source(Oslf *o, Source **catalog, const char *path, size_t depth) {
    if (depth>256) { ce_error(&o->error,0,"import depth exceeded"); return NULL; }
    char *canonical=realpath(path,NULL);
    if (!canonical) { ce_error(&o->error,0,"cannot resolve module %s",path); return NULL; }
    for (Source *s=*catalog;s;s=s->next) if (same(s->path,canonical)) {
        free(canonical);
        if (!s->visiting) return s;
        ce_error(&o->error,0,"cyclic module import");
        return NULL;
    }
    Source *s=ce_alloc(&o->arena,sizeof(*s));
    s->path=ce_format(&o->arena,"%s",canonical);
    free(canonical);
    CeText text;
    if (!ce_read_file(&o->arena,s->path,&text,&o->error) || !parse(o,text,&s->root)) return NULL;
    if (!tag(o,s->root,"MFile")) { ce_error(&o->error,0,"expected an ordinary module"); return NULL; }
    s->next=*catalog;
    *catalog=s;
    s->visiting=true;
    CeTree *refs=child(s->root,0);
    s->imports=ce_alloc(&o->arena,refs->len*sizeof(*s->imports));
    for (size_t i=0;i<refs->len;++i) {
        CeTree *ref=child(refs,i);
        for (size_t j=0;j<i;++j) if (ce_tree_equal(&o->grammar,child(ref,1),child(child(refs,j),1))) {
            ce_error(&o->error,ref->offset,"duplicate import qualifier");
            return NULL;
        }
        const char *file=name_of(o,child(ref,0));
        if (!file) return NULL;
        const char *slash=strrchr(s->path,'/');
        if (file[0]!='/' && slash) file=ce_format(&o->arena,"%.*s/%s",(int)(slash-s->path),s->path,file);
        if (!(s->imports[i]=load_source(o,catalog,file,depth+1))) return NULL;
    }
    s->visiting=false;
    return s;
}

static const char *path_text(Oslf *o, CeTree *p) {
    const char *first=name_of(o,child(p,0));
    if (tag(o,p,"MPathOne")) return first;
    return ce_format(&o->arena,"%s.%s",first,path_text(o,child(p,1)));
}

static bool block_body(Oslf *o, CeTree *b) {
    return tag(o,b,"MBlocks") || (tag(o,b,"MExtend") && tag(o,child(b,0),"MRef") &&
                                    same(name_of(o,child(child(b,0),0)),"Empty"));
}

static CeTree *extend(Oslf *o, CeTree *base, CeTree *more) {
    if (!base) return NULL;
    /* Only the declaration spine is copied. Body terms, scopes, premises
     * and collection patterns are the original grammar trees. */
    CeTree *b=ce_alloc(&o->arena,sizeof(*b)), *list=ce_alloc(&o->arena,sizeof(*list));
    *b=*base;
    b->children=ce_alloc(&o->arena,b->len*sizeof(*b->children));
    memcpy(b->children,base->children,b->len*sizeof(*b->children));
    *list=*child(base,base->len-1);
    CeTree *rest=child(more,more->len-1);
    size_t n=list->len+1+rest->len;
    CeTree **items=ce_alloc(&o->arena,n*sizeof(*items));
    if (list->len) memcpy(items,list->children,list->len*sizeof(*items));
    items[list->len]=child(more,more->len-2);
    if (rest->len) memcpy(items+list->len+1,rest->children,rest->len*sizeof(*items));
    list->children=items; list->len=n;
    child(b,b->len-1)=list;
    return b;
}

static CeTree *resolve_theory(Oslf *o, Source **at, const char *name, size_t depth) {
    if (depth>256) { ce_error(&o->error,0,"cyclic or deep theory application"); return NULL; }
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
        ce_error(&o->error,0,"unknown import qualifier");
        return NULL;
    }
    CeTree *decls=child(s->root,2), *decl=NULL;
    for (size_t i=0;i<decls->len;++i) {
        CeTree *candidate=child(decls,i);
        if (!same(name_of(o,child(candidate,0)),name)) continue;
        if (decl) { ce_error(&o->error,candidate->offset,"duplicate theory"); return NULL; }
        decl=candidate;
    }
    if (!decl) { ce_error(&o->error,0,"unknown theory %s",name); return NULL; }
    return decl;
}

/* A formal interface and an actual argument can use distinct import
 * aliases. Resolve them in the defining and calling files respectively.
 * An exact declaration is sufficient evidence here. No law is inferred
 * from two interfaces having the same name or arity. */
static CeTree *select_body(Oslf *o, Source *s, const char *name, CeTree *args, size_t depth) {
    Source *caller=s;
    CeTree *decl=resolve_theory(o,&s,name,depth);
    if (!decl) return NULL;
    CeTree *params=child(decl,1), *body=child(decl,2);
    if (params->len!=(args?args->len:0)) {
        ce_error(&o->error,decl->offset,"wrong theory arity"); return NULL;
    }
    bool more=tag(o,body,"MExtend");
    CeTree *base=more ? child(body,0) : body;
    if (!params->len) {
        if (block_body(o,body)) return body;
        if (tag(o,base,"MApply")) {
            CeTree *value=select_body(o,s,path_text(o,child(base,0)),child(base,1),depth+1);
            return more ? extend(o,value,body) : value;
        }
    } else if (params->len==1 && tag(o,base,"MRef")) {
        CeTree *param=child(params,0), *arg=child(args,0);
        if (tag(o,arg,"MApply") && !child(arg,1)->len &&
            ce_tree_equal(&o->grammar,child(base,0),child(param,0))) {
            Source *declaration=s, *argument=caller;
            const char *path=path_text(o,child(arg,0));
            CeTree *required=resolve_theory(o,&declaration,path_text(o,child(param,1)),depth+1);
            if (!required) return NULL;
            CeTree *supplied=resolve_theory(o,&argument,path,depth+1);
            if (!supplied) return NULL;
            if (supplied!=required) {
                ce_error(&o->error,arg->offset,"different theory argument needs an interpretation");
                return NULL;
            }
            CeTree *value=select_body(o,caller,path,NULL,depth+1);
            return more ? extend(o,value,body) : value;
        }
    }
    ce_error(&o->error,body->offset,"theory composition needs further elaboration");
    return NULL;
}
