/* Applications of source abstractions. A written block and successive
 * binders introduce the same telescope. Arguments live in the outside
 * scope. The body sees the whole telescope, including any result slots
 * left open by a partial application. */
typedef struct {
    CeTree *body, **operands;
    const char **names, **domains;
    size_t count, total;
} Section;

static bool section_shape(Frame *f, CeTree *p, const Slot *rest, Section *s) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    size_t n=0;
    CeTree *body=p;
    while (tag(o,body,"PSubst")) { ++n; body=child(body,0); }
    size_t width=n+(rest?rest->levels:0);
    *s=(Section){.count=n,.total=width,.names=ce_alloc(a,width*sizeof(*s->names)),
                 .domains=ce_alloc(a,width*sizeof(*s->domains)),
                 .operands=ce_alloc(a,n*sizeof(*s->operands))};
    for (size_t i=n;i--;) {
        s->operands[i]=child(p,1);
        p=child(p,0);
    }
    bool implicit=tag(o,body,"PVar");
    for (size_t i=0;!implicit && i<width;) {
        size_t k=1;
        CeTree *names=NULL;
        bool one=tag(o,body,"PBinder");
        if (tag(o,body,"PMulti")) {
            names=child(body,0);
            k=names->len;
        } else if (tag(o,body,"PMultiAnon")) {
            if (!binder_index(child(body,0),&k)) k=0;
        } else if (!one && !tag(o,body,"PBinderAnon"))
            return ce_error(o->error,body->offset,"missing abstraction in application of %s",f->rule);
        if (!k || k>width-i)
            return ce_error(o->error,body->offset,"binder block does not match the application in %s",f->rule);
        for (size_t j=0;j<k;++j) {
            CeTree *name=names?child(names,j):one?child(body,0):NULL;
            if (name && !(s->names[i]=name_of(o,name))) return false;
            ++i;
        }
        body=child(body,body->len-1);
    }
    s->body=body;
    if (rest) for (size_t i=n;i<width;++i) s->domains[i]=rest->domains[i-n];
    return true;
}

/* A bound occurrence in an ordinary field can supply the domain even
 * when the actual is an undeclared parameter. A nested binder of the
 * same name hides the occurrence. The typing pass checks every field. */
static const char *occurrence_domain(Frame *f, CeTree *p, const char *name, const char *sort) {
    GsltReader *o=f->o;
    if (tag(o,p,"PVar")) return same(name,name_of(o,child(p,0)))?sort:NULL;
    if (tag(o,p,"PBinder") || tag(o,p,"PBinderAnon") || tag(o,p,"PMulti") || tag(o,p,"PMultiAnon")) {
        if (tag(o,p,"PBinder") && same(name,name_of(o,child(p,0)))) return NULL;
        if (tag(o,p,"PMulti")) {
            CeTree *xs=child(p,0);
            for (size_t i=0;i<xs->len;++i) if (ce_is(child(xs,i)->spelling,name)) return NULL;
        }
        return occurrence_domain(f,child(p,p->len-1),name,sort);
    }
    GsltOperands op;
    if (!cetta_gslt_operands(o,f->theory,f->block,p,sort,&op) || !op.arguments ||
        (!op.collection && op.head->arity!=op.arguments->len)) return NULL;
    for (size_t i=0;i<op.arguments->len;++i) {
        const Slot *port=op.head->args+(op.collection?0:i);
        /* A telescope can depend on its fields while a particular
         * field has a closed domain. Never guess its earlier indices. */
        if (op.head->telescope && (!port->type || port->type->form!=INDEX_HEAD ||
            port->type->count)) continue;
        const char *type=op.head->wrapped?op.head->wrapped->sort:port->sort;
        const char *d=occurrence_domain(f,child(child(op.arguments,i),0),name,type);
        if (d) return d;
    }
    return NULL;
}

static RuleBinder *section_port(Frame *f, Section *s, size_t i) {
    if (!tag(f->o,s->body,"PVar")) return NULL;
    const char *name=name_of(f->o,child(s->body,0));
    Var *v=lookup(f,name);
    Site *site=site_of(f,name);
    RuleBinder *b=v && v->bound?v->capture:site?site->scope:NULL;
    return s->names[i]?scope_name(b,s->names[i]):scope_at(b,s->total-i-1);
}

static const char *section_domain(Frame *f, Section *s, size_t i, const char **values) {
    GsltReader *o=f->o;
    RuleBinder *port=section_port(f,s,i);
    if (port) {
        if (!values && strchr(port->sort,'^')) return NULL;
        return gslt_open_indices(o->arena,f->theory,port->sort,values,i,0);
    }
    if (s->names[i]) {
        const char *type=occurrence_domain(f,s->body,s->names[i],NULL);
        if (type) return type;
    }
    CeTree *arg=s->operands[i];
    if (tag(o,arg,"PVar")) {
        const char *name=name_of(o,child(arg,0));
        RuleBinder *b=scope_name(f->scope,name);
        Var *v=lookup(f,name);
        Constructor *c=constructor(f->theory,name);
        Site *site=site_of(f,name);
        return b?b->sort:v?v->sort:c?c->sort:site?site->sort:NULL;
    }
    GsltOperands op;
    if (cetta_gslt_operands(o,f->theory,f->block,arg,NULL,&op) && !op.head->telescope)
        return op.head->sort;
    return NULL;
}

static void section_scope(Frame *f, Section *s, Constructor *owner, bool named) {
    for (size_t i=0;i<s->total;++i) {
        bool supplied=i<s->count;
        f->scope=local_binder(f,s->domains[i],supplied && !named?NULL:s->names[i],supplied?NULL:owner);
        f->scope->hint=s->names[i];
        f->scope->supplied=supplied && !named;
    }
}

static bool section_application(Frame *f, CeTree *p, const char *expected, Constructor *owner,
                                const Slot *rest, bool bind, Term *out) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Section s;
    if (!section_shape(f,p,rest,&s)) return false;
    CeTree *head=p;
    while (tag(o,head,"PSubst")) head=child(head,0);
    bool implicit=tag(o,head,"PVar");
    if (implicit && !section_port(f,&s,0))
        return ce_error(o->error,p->offset,"a body application needs a captured argument in %s",f->rule);
    const char **values=ce_alloc(a,s.count*sizeof(*values));
    for (size_t i=0;i<s.count;++i) {
        RuleBinder *port=section_port(f,&s,i);
        const char *domain=section_domain(f,&s,i,values);
        Term value;
        if ((port && !domain) || !pattern(f,s.operands[i],domain,false,&value)) return false;
        if (!domain && value.variable && value.variable->pending_sort)
            return ce_error(o->error,p->offset,"the argument of a substitution needs a sort in %s",f->rule);
        values[i]=value.text;
        s.domains[i]=port?port->sort:gslt_open_indices(a,f->theory,value.sort,NULL,0,i);
        if (!s.domains[i]) return false;
    }
    RuleBinder *outside=f->scope;
    f->scoped=true;
    bool retain=f->support!=NULL;
    section_scope(f,&s,owner,retain);
    Term result;
    if (!pattern(f,s.body,f->theory->indexed?NULL:expected,bind,&result)) return false;
    const char *text=result.text;
    for (size_t i=s.total;i--;) {
        text=ce_format(a,"(%s. %s)",f->scope->token,text);
        if (!retain && i<s.count) text=ce_format(a,"(@apply %s %s)",text,values[i]);
        f->scope=f->scope->outer;
    }
    if (retain) for (size_t i=0;i<s.count;++i)
        text=ce_format(a,"(@apply %s %s)",text,values[i]);
    const char *sort=gslt_open_indices(a,f->theory,result.sort,values,s.count,0);
    if (f->scope!=outside || !sort || (expected && !same(expected,sort)))
        return ce_error(o->error,p->offset,"wrong result sort after opening a section in %s",f->rule);
    *out=(Term){.sort=sort,.text=text};
    return true;
}
