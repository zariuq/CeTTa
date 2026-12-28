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
    if (!tag(o,s->root,"MFile") && !tag(o,s->root,"MFileAttached")) {
        ce_error(&o->error,0,"expected a theory module"); return NULL;
    }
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

/* Attached words are scoped to the selected presentation. Importing
 * another theory's declarations does not grant its issuer. */
static bool strategy_target(Oslf *o, CeTree *path, const char *selected) {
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
static bool issuer(Oslf *o, CeTree *given, CeTree *row) {
    CeTree *items=child(row,1);
    if (items->len!=1 || !tag(o,child(items,0),"WordVisit") ||
        !tag(o,child(child(items,0),0),"PlainVisit"))
        return ce_error(&o->error,row->offset,"expected one plain issue relation");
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
            return ce_error(&o->error,head->offset,"issue requires one given world and one output");
        found=true;
    }
    if (!found) return ce_error(&o->error,row->offset,"missing Given declaration for issue relation %s",name);
    if (o->allocate && !same(o->allocate,name))
        return ce_error(&o->error,row->offset,"conflicting allocation relations");
    o->allocate=name;
    return true;
}

static bool read_strategies(Oslf *o, CeTree *root, const char *selected) {
    if (!tag(o,root,"MFileAttached")) return true;
    CeTree *more=child(root,4);
    for (size_t i=0;i<=more->len;++i) {
        CeTree *b=i ? child(more,i-1) : child(root,3);
        if (!same(name_of(o,child(b,0)),"Strategy") || !same(name_of(o,child(b,2)),"for"))
            return ce_error(&o->error,b->offset,"expected Strategy ... for ...");
        if (!tag(o,b,"ValuedWords") && !tag(o,b,"NumberWords")) continue;
        const char *kind=name_of(o,child(b,4));
        if (same(kind,"Value") && tag(o,b,"ValuedWords")) continue;
        if (!same(kind,"Given"))
            return ce_error(&o->error,b->offset,"expected Given in question strategy");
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

static bool block_body(Oslf *o, CeTree *b) {
    return tag(o,b,"MBlocks") || (tag(o,b,"MExtend") && tag(o,child(b,0),"MRef") &&
                                    same(path_text(o,child(child(b,0),0)),"Empty"));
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
    CeTree empty={0};
    CeTree *params=tag(o,decl,"MClosed") ? &empty : child(decl,1);
    CeTree *body=child(decl,decl->len-1);
    if (params->len!=(args?args->len:0)) {
        ce_error(&o->error,decl->offset,"wrong theory arity"); return NULL;
    }
    bool more=tag(o,body,"MExtend");
    CeTree *base=more ? child(body,0) : body;
    if (!params->len) {
        if (block_body(o,body)) return body;
        if (tag(o,base,"MApply") || tag(o,base,"MRef")) {
            CeTree *actuals=tag(o,base,"MRef") ? NULL : child(base,1);
            CeTree *value=select_body(o,s,path_text(o,child(base,0)),actuals,depth+1);
            return more ? extend(o,value,body) : value;
        }
    } else if (params->len==1 && tag(o,base,"MRef")) {
        CeTree *param=child(params,0), *arg=child(args,0);
        if ((tag(o,arg,"MRef") || (tag(o,arg,"MApply") && !child(arg,1)->len)) &&
            same(path_text(o,child(base,0)),name_of(o,child(param,0)))) {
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
