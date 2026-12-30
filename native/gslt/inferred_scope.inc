/* In an inference, a bare parameter can stand for an open body.
 * The conclusion and each output constrain its dependencies. A premise
 * must open the names its inputs require. Recording just the depth of a
 * variable would lose permutations between equally sorted slots. */
typedef struct InferenceUse {
    Implicit *value;
    SortName *scope;
    bool output;
    struct InferenceUse *next;
} InferenceUse;

typedef struct InferencePlace {
    CeTree *premise;
    InferenceUse *uses;
    SortName *outside, *added;
    bool ready;
    struct InferencePlace *next;
} InferencePlace;

static size_t binding_count(SortName *names) {
    size_t n=0;
    for (;names && names->bound;names=names->outer) ++n;
    return n;
}

static SortName *take_scope(CeArena *a, SortName *x, size_t count, SortName *outer) {
    SortName *head=NULL, **tail=&head;
    while (count--) {
        *tail=ce_alloc(a,sizeof(**tail));
        **tail=*x;
        x=x->outer;
        tail=&(*tail)->outer;
    }
    *tail=outer;
    return head;
}

static void premise_place(Frame *f, CeTree *at, SortName *names) {
    if (!f->inference) return;
    InferencePlace **end=&f->places;
    while (*end) end=&(*end)->next;
    InferencePlace *q=ce_alloc(f->o->arena,sizeof(*q));
    q->outside=take_scope(f->o->arena,names,binding_count(names),NULL);
    q->premise=at;
    f->asking=*end=q;
    f->answer_slot=false;
}

static bool higher_place(Implicit *x, SortName *site) {
    bool higher=x->known && binding_count(site)<binding_count(x->capture);
    if (!x->known || higher) {
        x->known=true;
        x->capture=site;
    }
    return higher;
}

static void note_place(Frame *f, Implicit *x, SortName *scope) {
    CeArena *a=f->o->arena;
    SortName *site=take_scope(a,scope,binding_count(scope),NULL);
    if (!f->asking) {
        higher_place(x,site);
        x->given=true;
        return;
    }
    InferenceUse **end=&f->asking->uses;
    while (*end) end=&(*end)->next;
    *end=ce_alloc(a,sizeof(**end));
    **end=(InferenceUse){.value=x,.scope=site,.output=f->answer_slot};
}

static InferencePlace *next_place(InferencePlace *questions) {
    InferencePlace *first=NULL;
    for (InferencePlace *q=questions;q;q=q->next) {
        if (q->ready) continue;
        if (!first) first=q;
        bool ready=true;
        for (InferenceUse *p=q->uses;ready && p;p=p->next) if (!p->output && !p->value->known) ready=false;
        if (ready) return q;
    }
    return first;
}

/* Place the newly opened names between the object binders of the
 * argument and the names already supplied by an enclosing premise. */
static bool open_inputs(Frame *f, InferencePlace *q) {
    q->added=NULL;
    for (InferenceUse *p=q->uses;p;p=p->next) if (!p->output) {
        Implicit *x=p->value;
        if (!x->known) higher_place(x,NULL);
        size_t have=binding_count(p->scope)+binding_count(q->added);
        if (!x->mentions && have>=binding_count(x->capture)) continue;
        SortName *extra=NULL, **end=&extra;
        for (SortName *d=x->capture;d;d=d->outer) {
            if (!d->name) return false;
            if (in_scope(p->scope,d->name) || in_scope(q->added,d->name)) continue;
            if (in_scope(extra,d->name)) return false;
            *end=take_scope(f->o->arena,d,1,NULL);
            end=&(*end)->outer;
        }
        *end=q->added;
        q->added=extra;
    }
    return true;
}

static bool scope_inference(Frame *f) {
    if (!f->implicit) return true;
    for (Implicit *x=f->implicit;x;x=x->next) {
        IndexType *binder=sort_of(f->locals,x->name);
        if (!binder) continue;
        if (x->given || !same_type(x->type,binder))
            return ce_error(f->o->error,x->at->offset,"free and bound uses of %s in the conclusion",x->name);
        SortName *slot=ce_alloc(f->o->arena,sizeof(*slot));
        *slot=(SortName){x->name,binder,NULL,true};
        x->capture=slot;
        x->known=x->given=x->installed=x->mentions=true;
    }
    for (Implicit *x=f->implicit;x;x=x->next) x->fixed=x->capture;
    /* Finding a shallower output can invalidate the surroundings of an
     * earlier premise. Restart with that improved place as a constraint.
     * Each restart strictly decreases a known dependency depth. */
    for (;;) {
        for (InferencePlace *q=f->places;q;q=q->next) q->ready=false;
        for (Implicit *x=f->implicit;x;x=x->next) {
            x->known=x->given;
            x->capture=x->fixed;
        }
        bool again=false;
        for (InferencePlace *q;(q=next_place(f->places));) {
            if (!open_inputs(f,q)) return false;
            q->ready=true;
            size_t outer=binding_count(q->outside);
            SortName *within=take_scope(f->o->arena,q->added,binding_count(q->added),q->outside);
            for (InferenceUse *p=q->uses;p;p=p->next) if (p->output) {
                size_t depth=binding_count(p->scope);
                if (depth<outer) return false;
                SortName *site=take_scope(f->o->arena,p->scope,depth-outer,within);
                if (higher_place(p->value,site)) {
                    p->value->fixed=site;
                    p->value->given=true;
                    again=true;
                    break;
                }
            }
            if (again) break;
        }
        if (!again) break;
    }
    for (Implicit *x=f->implicit;x;x=x->next) {
        if (!x->capture || x->mentions) continue;
        if (index_arrow(x->type))
            return ce_error(f->o->error,x->at->offset,"ambiguous function below a binder in %s",f->rule);
        for (SortName *slot=x->capture;slot;slot=slot->outer)
            x->type=sort_arrow(f->o->arena,walk_sort(slot->type),x->type);
    }
    return true;
}

/* Infer applications in the outside-to-inside order of the function
 * type. Preserve matching labels across permutations. A spelling change
 * can use the corresponding position when no label conflicts. */
static bool open_parameter(Frame *f, CeTree *at, Var *v, const char *expected, Term *out) {
    Implicit *x=v->inferred;
    GsltReader *o=f->o;
    size_t n=binding_count(x->capture), depth=f->scope?f->scope->depth:0;
    if (depth<n || !v->formal || v->formal->levels!=n || (expected && !same(expected,v->sort)))
        return ce_error(o->error,at->offset,"missing scope for %s",v->name);
    RuleBinder **ports=ce_alloc(o->arena,n*sizeof(*ports));
    size_t i=n;
    bool permuted=false;
    for (SortName *d=x->capture;d;d=d->outer) {
        RuleBinder *b=ports[--i]=scope_name(f->scope,d->name);
        if (b && b->depth!=i+1) permuted=true;
    }
    const char *text=ce_format(o->arena,"(@apply $%s",v->token);
    for (i=0;i<n;++i) {
        if (!ports[i] && !permuted && !shadowed(f->scope))
            ports[i]=scope_at(f->scope,depth-i-1);
        if (!ports[i] || !same(ports[i]->sort,v->formal->domains[i])) return false;
        for (size_t j=0;j<i;++j) if (ports[i]==ports[j]) return false;
        text=ce_format(o->arena,"%s %s",text,ports[i]->token);
    }
    *out=(Term){.text=ce_format(o->arena,"%s)",text),.sort=v->sort};
    return true;
}

/* Return the prefix of fresh openings. These binders are real ports in
 * the premise and must never be named by the surrounding inference. */
static const char *open_question(Frame *f, CeTree *p, const char **end) {
    InferencePlace *q=f->places;
    while (q && q->premise!=p) q=q->next;
    const char *prefix="";
    *end="";
    if (!q || !q->added) return prefix;
    CeArena *a=f->o->arena;
    size_t count=binding_count(q->added);
    SortName **order=ce_alloc(a,count*sizeof(*order));
    size_t i=count;
    for (SortName *x=q->added;x;x=x->outer) order[--i]=x;
    for (i=0;i<count;++i) {
        SortName *d=order[i];
        IndexType *domain=walk_sort(d->type);
        if (!d->name || !resolved_sort(domain) || lookup(f,d->name) || scope_name(f->scope,d->name))
            return NULL;
        const char *sort=index_sort(a,f->theory,domain,NULL,NULL);
        RuleBinder *b=local_binder(f,sort,d->name,NULL);
        b->token=ce_format(a,"$%s",d->name);
        f->scope=b;
        prefix=ce_format(a,"%s(fresh (%s %s) ",prefix,b->token,wire_sort(a,f->theory,sort));
        *end=ce_format(a,")%s",*end);
    }
    return prefix;
}
