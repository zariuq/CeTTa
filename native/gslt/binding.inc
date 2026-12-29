/* Identifiers in the object scope and rule parameters have different
 * meanings. A local occurrence resolves to a bound variable. A schematic
 * occurrence applies its capture to the corresponding local variables. */
static RuleBinder *scope_at(RuleBinder *scope, size_t index) {
    while (scope && index) { scope=scope->outer; --index; }
    return scope;
}

static RuleBinder *scope_name(RuleBinder *scope, const char *hint) {
    if (hint) for (RuleBinder *b=scope;b;b=b->outer) if (same(b->hint,hint)) return b;
    return NULL;
}

static bool shadowed(RuleBinder *scope) {
    for (RuleBinder *b=scope;b;b=b->outer) if (scope_name(b->outer,b->hint)) return true;
    return false;
}

static bool anonymous_position(RuleBinder *scope) {
    for (RuleBinder *b=scope;b;b=b->outer) if (!b->hint) return true;
    return false;
}

static Member *member_named(Frame *f, const char *name) {
    for (Member *m=f->members;m;m=m->outer) if (same(m->name,name)) return m;
    return NULL;
}

static const char *local_token(Frame *f, const char *hint) {
    CeArena *arena=f->o->arena;
    size_t depth=f->scope?f->scope->depth:0;
    for (Member *m=f->members;m;m=m->outer) ++depth;
    for (Support *s=f->support;s;s=s->next) if (s->place) ++depth;
    const char *token=hint?hint:ce_format(arena,"x%zu",depth);
    for (;;) {
        RuleBinder *b=f->scope;
        while (b && !same(b->token,token)) b=b->outer;
        Member *m=f->members;
        while (m && !same(m->token,token)) m=m->outer;
        Support *s=f->support;
        while (s && !(s->place && same(s->place->token,token))) s=s->next;
        if (!b && !m && !s) return token;
        token=ce_format(arena,"%s_",token);
    }
}

static RuleBinder *local_binder(Frame *f, const char *sort, const char *hint, Constructor *owner) {
    CeArena *arena=f->o->arena;
    size_t depth=f->scope?f->scope->depth:0;
    const char *token=local_token(f,hint);
    RuleBinder *b=ce_alloc(arena,sizeof(*b));
    *b=(RuleBinder){.sort=sort,.hint=hint,.token=token,.owner=owner,.depth=depth+1,.outer=f->scope};
    return b;
}

static bool bound_term(Frame *f, CeTree *at, RuleBinder *binder, const char *expected, Term *out) {
    if (!binder || (expected && !same(expected,binder->sort)))
        return ce_error(f->o->error,at->offset,"unbound or ill-sorted local in %s",f->rule);
    *out=(Term){.text=binder->token,.sort=binder->sort};
    return true;
}

/* The common scope supplies a dependency at the same depth from the
 * root, weakening past any new slots. Explicitly shared names can instead
 * select a permutation. A substitution consumes one dependency. */
static bool application(Frame *f, CeTree *at, Var *v, const char *expected,
                        RuleBinder *eliminate, const char *actual, Term *out) {
    GsltReader *o=f->o;
    CeArena *arena=o->arena;
    if (!v || !v->bound || (expected && !same(v->sort,expected)))
        return ce_error(o->error,at->offset,"unbound or mistyped capture in %s",f->rule);
    RuleBinder *spine=v->capture;
    size_t count=spine?spine->depth:0;
    size_t depth=f->scope?f->scope->depth:0;
    size_t extra=0;
    for (RuleBinder *b=spine;b;b=b->outer)
        if (b!=eliminate && !scope_name(f->scope,b->hint) && tested_binder(f,b->hint)) ++extra;
    if (count>depth+extra+(eliminate!=NULL))
        return ce_error(o->error,at->offset,"a scoped variable escapes its binder in %s",f->rule);
    RuleBinder *dummy=eliminate?local_binder(f,eliminate->sort,extra?eliminate->hint:NULL,NULL):NULL;
    RuleBinder **ports=ce_alloc(arena,count*sizeof(*ports));
    bool aligned=true;
    bool constrained=false;
    for (Exclusion *x=f->exclusions;x;x=x->next)
        if (same(x->variable,v->name)) constrained=true;
    size_t i=0;
    for (RuleBinder *dep=spine;dep;dep=dep->outer,++i) {
        if (dep==eliminate) { ports[i]=dummy; continue; }
        /* Repeating a name still designates the nearest binder. Distinct
         * positions under shadowing can be written as explicit indices. */
        ports[i]=scope_name(f->scope,dep->hint);
        if (!ports[i] && extra) {
            Support *s=tested_binder(f,dep->hint);
            if (s) {
                ports[i]=s->place;
                continue;
            }
        }
        size_t slot=dep->depth-(eliminate && dep->depth>eliminate->depth);
        if (ports[i] && ports[i]->depth!=slot) aligned=false;
    }
    /* A member's own answers are chosen inside the test. Only the
     * extra binders of its result pattern are arguments to the answer. */
    size_t shared=v->local?v->local->surrounding:0;
    if (shared>count || (v->local && (v->local!=f->members || eliminate)))
        return ce_error(o->error,at->offset,"a local value escaped its member test in %s",f->rule);
    const char *text=ce_format(arena,"$%s",v->token?v->token:v->name);
    if (count>shared) text=ce_format(arena,"(@apply %s",text);
    i=0;
    for (RuleBinder *dep=spine;dep;dep=dep->outer,++i) {
        if (!ports[i] && constrained) {
            /* After exclusion, a missing name can stand only at an
             * anonymous position in the remaining argument list. */
            ports[i]=scope_at(f->scope,i-(eliminate && dep->depth<eliminate->depth));
            if (!ports[i] || ports[i]->hint)
                return ce_error(o->error,at->offset,"a binder argument disagrees with a local freshness condition in %s",f->rule);
        } else if (!ports[i]) {
            if (aligned && !anonymous_position(spine) && !anonymous_position(f->scope) &&
                (shadowed(spine) || shadowed(f->scope)))
                return ce_error(o->error,at->offset,"ambiguous binder alignment for %s",v->name);
            size_t slot=dep->depth-(eliminate && dep->depth>eliminate->depth);
            RuleBinder *b=depth>=slot?scope_at(f->scope,depth-slot):NULL;
            if (!aligned && (!b || b->hint)) return ce_error(o->error,at->offset,
                "ambiguous binder alignment for %s",v->name);
            ports[i]=b;
        }
        if (!ports[i] || !same(ports[i]->sort,dep->sort))
            return ce_error(o->error,at->offset,"binder domain mismatch for %s",v->name);
        for (size_t j=0;j<i;++j) if (ports[j]==ports[i])
            return ce_error(o->error,at->offset,"repeated binder dependency for %s",v->name);
        if (i<count-shared) text=ce_format(arena,"%s %s",text,ports[i]->token);
        else if (ports[i]->depth!=count-i)
            return ce_error(o->error,at->offset,"a value per member needs the surrounding binders in order");
    }
    if (count>shared) text=ce_format(arena,"%s)",text);
    if (dummy) text=ce_format(arena,"(@apply (%s. %s) %s)",dummy->token,text,actual);
    *out=(Term){.sort=v->sort,.text=text,.variable=v};
    if (!spine && (!f->equation || o->declared) && !f->inference) {
        if (!v->port) v->port=++f->ports;
        out->view=ce_alloc(arena,sizeof(*out->view));
        *out->view=(RuleView){.port=v->port};
    }
    return true;
}

/* A declared x in x # p is an ordinary freshness test. A local x
 * around the schematic p removes that dependency at every occurrence.
 * The syntax of the rule still contains the original object binder. */
static bool under_binder(GsltReader *o, CeTree *at, const char *name) {
    if (tag(o,at,"PBinder") && ce_is(child(at,0)->spelling,name)) return true;
    if (tag(o,at,"PMulti")) {
        CeTree *names=child(at,0);
        for (size_t j=0;j<names->len;++j) if (ce_is(child(names,j)->spelling,name)) return true;
    }
    for (size_t i=0;i<at->len;++i) if (under_binder(o,child(at,i),name)) return true;
    return false;
}

static void exclude_site(Frame *f, CeTree *token) {
    const char *name=name_of(f->o,token);
    if (!name || scope_name(f->scope,name)) return;
    Exclusion *x=ce_alloc(f->o->arena,sizeof(*x));
    *x=(Exclusion){.binder=name_of(f->o,child(f->excluding,0)),.variable=name,
        .premise=f->excluding,.inside=f->scope?f->scope->depth:0,.next=f->exclusions};
    f->exclusions=x;
}

static bool exclusion_premise(Frame *f, CeTree *p) {
    for (Exclusion *x=f->exclusions;x;x=x->next) if (x->premise==p) return true;
    return false;
}

static RuleBinder *dependencies(Frame *f, const char *name, RuleBinder *b) {
    if (!b || !f->exclusions) return b;
    RuleBinder *outer=dependencies(f,name,b->outer);
    bool excluded=false;
    for (Exclusion *x=f->exclusions;x;x=x->next)
        if (b->depth>x->inside && same(x->variable,name) && same(x->binder,b->hint)) {
            x->seen=true;
            excluded=true;
        }
    if (excluded) return outer;
    if (outer==b->outer) return b;
    RuleBinder *slot=ce_alloc(f->o->arena,sizeof(*slot));
    *slot=*b;
    slot->outer=outer;
    slot->depth=outer?outer->depth+1:1;
    return slot;
}

static bool member_value(Frame *, CeTree *, Var *);
static Site *site_of(Frame *f, const char *name) {
    for (Site *s=f->sites;s;s=s->next) if (same(s->name,name)) return s;
    return NULL;
}

static bool tested_name(Frame *f, const char *name) {
    for (size_t i=0;f->conditions && i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i);
        if (exclusion_premise(f,pr)) continue;
        while (tag(f->o,pr,"PrForAll")) {
            if (ce_is(child(pr,1)->spelling,name)) break;
            pr=child(pr,2);
        }
        if (tag(f->o,pr,"PrFresh") && ce_is(child(pr,0)->spelling,name)) return true;
    }
    return false;
}

static bool variable(Frame *f, CeTree *n, const char *sort, bool bind, Term *out) {
    GsltReader *o=f->o;
    const char *name=name_of(o,n);
    if (!name) return false;
    Var *v=lookup(f,name);
    if (v && v->equal) v=v->equal;
    if (v && v->formal && v->formal->levels)
        return ce_error(o->error,n->offset,"missing arguments to %s in %s",name,f->rule);
    Support *fresh=tested_value(f,v);
    if (fresh) return bound_term(f,n,fresh->place,sort,out);
    bool offer=f->result && (!v || !v->bound);
    /* A free endpoint can acquire its sort in a constructor, a typed
     * premise, or the declaration of a relation. An isolated occurrence
     * has no such constraint. Defer that choice until the rule is read. */
    bool pending=false;
    if (!v && !sort && !f->inference && f->row && f->theory->nsorts &&
        ((!f->guard && (bind || f->result || f->equation)) || (f->request && f->guard && f->guard->verb))) {
        Site *site=site_of(f,name);
        if (site && site->sort) sort=site->sort;
        else {
            sort=f->theory->sorts[0];
            pending=true;
        }
    }
    if (offer && ((v && v->collection) || (sort && !known_sort(f->theory,sort))))
        return ce_error(o->error,n->offset,"a collection remainder requires a capture in %s",f->rule);
    bool side=f->equation && o->declared && !f->guard;
    if (!v && (bind || offer || f->request || side) && sort) {
        v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=sort,.pending_sort=pending,.next=f->vars};
        f->vars=v;
    }
    if (v && v->pending_sort && sort && !pending) {
        if (!known_sort(f->theory,sort))
            return ce_error(o->error,n->offset,"expected a declared endpoint sort");
        v->sort=sort;
        v->pending_sort=false;
    }
    if (!v || (!v->bound && !bind && !offer && !f->request && !side) || (sort && !same(v->sort,sort)))
        return ce_error(o->error,n->offset,"%s has an unbound or inconsistently sorted variable %s",f->rule,name);
    if (v->one_sided && f->guard) require_shared(f,v);
    RuleBinder *scope=f->scope;
    f->scope=dependencies(f,name,scope);
    if (!v->bound) {
        v->bound=true;
        Site *site=site_of(f,name);
        RuleBinder *local=v->declared?scope_name(f->scope,name):NULL;
        v->capture=site?site->scope:f->scope;
        if ((local && local->reopened) || tested_name(f,name) ||
            (f->request && !site && !f->members)) v->capture=NULL;
        v->offered=offer;
        if (f->members && !member_value(f,n,v)) return false;
    }
    ++v->uses;
    if (!bind) v->used=true;
    bool ok=application(f,n,v,sort,NULL,NULL,out);
    f->scope=scope;
    return ok;
}

static bool binder_index(CeTree *token, size_t *value) {
    size_t n=0;
    for (size_t i=0;i<token->spelling.len;++i) {
        unsigned digit=token->spelling.data[i]-'0';
        if (digit>9 || n>(SIZE_MAX-digit)/10) return false;
        n=n*10+digit;
    }
    *value=n;
    return token->spelling.len!=0;
}
