/* The shallowest use determines the dependencies of a body. Record
 * the actual typed slots, since two equally sorted binders can move
 * independently. The final pass checks every use against those slots. */
static void record_site(Frame *f, const char *name, bool request, const char *sort) {
    if (!name || member_named(f,name)) return;
    RuleBinder *local=scope_name(f->scope,name);
    Var *v=lookup(f,name);
    if (local && !(local->reopened && v && v->declared)) return;
    Constructor *c=constructor(f->theory,name);
    if (!v && c && !c->arity) return;
    RuleBinder *scope=dependencies(f,name,f->scope);
    if (local || tested_name(f,name)) scope=NULL;
    Site *earlier=site_of(f,name);
    if (!earlier) {
        /* A demand, by itself, does not open a rule variable. */
        if (request && !f->asks) return;
        Site *s=ce_alloc(f->o->arena,sizeof(*s));
        *s=(Site){.name=name,.scope=scope,.next=f->sites,.sort=sort,
                  .asked=request || f->relation_reply};
        f->sites=s;
        f->sites_changed=true;
    } else if (earlier->scope && (!scope || scope->depth<earlier->scope->depth ||
               (scope->depth==earlier->scope->depth && supplied_scope(earlier->scope) && !supplied_scope(scope))) &&
               (!request || scope || (v && v->declared) || earlier->asked)) {
        earlier->scope=scope;
        f->sites_changed=true;
    }
    if (earlier && !earlier->sort) earlier->sort=sort;
}

/* Preserve the entire type of an undeclared variable occupying an
 * arrow port. Its function arguments are distinct from the binders in
 * scope when the condition is checked. */
static bool demand_function(Frame *f, CeTree *arg, Slot slot) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(arg,0));
    if (!name) return false;
    record_site(f,name,true,slot.sort);
    Site *s=site_of(f,name);
    if (!s || !s->asked || lookup(f,name)) return true;
    if (s->formal)
        return same_slot(*s->formal,slot) ||
               ce_error(o->error,arg->offset,"incompatible function ports for %s",name);
    Slot *formal=ce_alloc(o->arena,sizeof(*formal));
    *formal=slot;
    s->formal=formal;
    return true;
}

typedef enum { RESPONSE, REQUEST, SUPPORT, EXCLUSION } Occurrence;
static bool support_slot(Frame *, CeTree *, const char *, Collection, const char *);

/* Support of an open body is tested at fresh names for dependencies
 * missing at this occurrence. The actual argument to a substitution
 * discharges its own dependency, never an equally sorted neighbour. */
static bool support_dependencies(Frame *f, CeTree *at, Var *v, RuleBinder *filled) {
    if (!v || !v->capture || v->capture->depth<=(f->scope?f->scope->depth:0)+(filled!=NULL)) return true;
    for (RuleBinder *b=v->capture;b;b=b->outer) {
        if (b==filled || scope_name(f->scope,b->hint)) continue;
        /* An anonymous slot is identified by its capture. Never merge
         * two such slots just because their domains agree. */
        if (b->hint && scope_name(b->outer,b->hint))
            return ce_error(f->o->error,at->offset,"support needs distinct named binders in %s",f->rule);
        Support *earlier=tested_binder(f,b);
        if (earlier) {
            if (!same(earlier->dependency->sort,b->sort))
                return ce_error(f->o->error,at->offset,"incompatible support binders in %s",f->rule);
            continue;
        }
        Support **tail=&f->support;
        while (*tail) tail=&(*tail)->next;
        *tail=ce_alloc(f->o->arena,sizeof(**tail));
        **tail=(Support){.dependency=b};
    }
    return true;
}

static bool locate_pattern(Frame *, CeTree *, const char *, Occurrence);

static bool locate_section(Frame *f, CeTree *p, const char *expected, Occurrence use,
                           Constructor *owner, const Slot *rest) {
    Section s;
    if (!section_shape(f,p,rest,&s)) return false;
    bool typed=true;
    for (size_t i=0;i<s.count;++i) {
        s.domains[i]=section_domain(f,&s,i,NULL);
        if (!s.domains[i]) typed=false;
        if (!locate_pattern(f,s.operands[i],s.domains[i],use)) return false;
    }
    if (!typed) return true;
    RuleBinder *outside=f->scope;
    section_scope(f,&s,owner,false);
    bool ok=locate_pattern(f,s.body,expected,use);
    f->scope=outside;
    return ok;
}

static bool locate_pattern(Frame *f, CeTree *p, const char *expected, Occurrence use) {
    GsltReader *o=f->o;
    if (tag(o,p,"PVar")) {
        if (use==SUPPORT) return support_slot(f,child(p,0),expected,COLLECTION_NONE,NULL);
        if (use==EXCLUSION) exclude_site(f,child(p,0));
        else record_site(f,name_of(o,child(p,0)),use==REQUEST,expected);
        return true;
    }
    if (tag(o,p,"PSubst") && !tag(o,child(p,0),"PVar"))
        return locate_section(f,p,expected,use,NULL,NULL);
    if (tag(o,p,"PSubst") || tag(o,p,"PInstantiate")) {
        /* The body is applied to an argument, rather than moved out
         * of its scope. The argument still has its own occurrence. */
        bool written=tag(o,p,"PInstantiate");
        const char *domain=NULL;
        if (use==SUPPORT) {
            CeTree *body=child(p,written?2:0);
            const char *hint=NULL;
            if (!written && tag(o,body,"PBinder")) {
                hint=name_of(o,child(body,0));
                body=child(body,1);
            }
            size_t i=0;
            Var *v=tag(o,body,"PVar")?lookup(f,name_of(o,child(body,0))):NULL;
            if (v && (!written || binder_index(child(p,1),&i))) {
                RuleBinder *slot=hint?scope_name(v->capture,hint):scope_at(v->capture,i);
                if (slot) {
                    if (!support_dependencies(f,p,v,slot)) return false;
                    domain=slot->sort;
                }
            }
        }
        return locate_pattern(f,child(p,written?0:1),domain,use);
    }
    if (tag(o,p,"PApplyFormal")) {
        CeTree *args=child(p,1);
        if (use==SUPPORT && !support_slot(f,child(p,0),expected,COLLECTION_NONE,NULL)) return false;
        Var *v=lookup(f,name_of(o,child(p,0)));
        for (size_t i=0;i<args->len;++i)
            if (!locate_pattern(f,child(child(args,i),0),v && v->formal && i<v->formal->levels?
                                v->formal->domains[i]:NULL,use)) return false;
        return true;
    }
    GsltOperands op;
    if (!cetta_gslt_operands(o,f->theory,f->block,p,expected,&op)) return true;
    Constructor *head=op.head;
    if (op.rest && use==EXCLUSION) exclude_site(f,op.rest);
    else if (op.rest && use!=SUPPORT) record_site(f,name_of(o,op.rest),use==REQUEST,NULL);
    if (op.rest && use==SUPPORT &&
        !support_slot(f,op.rest,structural_sort(o->arena,f->theory,head->kind,head->element),head->kind,head->element))
        return false;
    if (!op.arguments) return true;
    CeTree *xs=op.arguments;
    size_t hidden=prefix_count(head->telescope);
    if (!op.collection && xs->len+hidden!=head->arity) return true;
    const char **actual=head->telescope?ce_alloc(o->arena,(xs->len+hidden)*sizeof(*actual)):NULL;
    if (hidden) {
        const char **values=sort_actuals(f,p);
        if (!values) return false;
        memcpy(actual,values,hidden*sizeof(*actual));
    }
    for (size_t i=hidden;i<xs->len+hidden;++i) {
        Slot slot=head->args[op.collection?0:i];
        CeTree *arg=child(child(xs,i-hidden),0);
        if (actual) {
            slot=gslt_instance_slot(o->arena,f->theory,slot,actual,NULL);
            collection_instance(o,f->theory,slot.type,actual);
            if (tag(o,arg,"PVar")) {
                const char *name=name_of(o,child(arg,0));
                if (!name) return false;
                RuleBinder *b=scope_name(f->scope,name);
                actual[i]=b?ce_format(o->arena,"^%zu",f->scope->depth-b->depth):
                    constructor(f->theory,name)?ce_format(o->arena,"(%s)",quote(o->arena,name)):
                                                ce_format(o->arena,"$%s",name);
            }
        }
        RuleBinder *scope=f->scope;
        if (slot.levels && tag(o,arg,"PSubst")) {
            if (!locate_section(f,arg,slot.sort,use,head,&slot)) return false;
            continue;
        }
        if (slot.levels && !open_field(f,&arg,head,slot)) return false;
        const char *type=head->wrapped?head->wrapped->sort:
            head->kind && !op.collection?head->sort:slot.sort;
        if (!locate_pattern(f,arg,type,use)) return false;
        f->scope=scope;
    }
    return true;
}

/* An exclusion applies to the exposed variables of a structured
 * subject, including its remainders. A binder introduced by the test
 * itself shields the corresponding outer position. */
static bool uses_name(GsltReader *, CeTree *, const char *);

/* Whether the laws make two terms equal, or whether they are apart. */
static bool comparison(GsltReader *o, CeTree *p) {
    return tag(o,p,"PrEquation") || tag(o,p,"PrApart");
}

static bool local_exclusions(Frame *f) {
    GsltReader *o=f->o;
    for (size_t i=0;f->conditions && i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i);
        if (!tag(o,pr,"PrFresh")) continue;
        const char *name=name_of(o,child(pr,0));
        if (!name) return false;
        if (lookup(f,name) || !under_binder(o,f->row->declaration,name)) continue;
        f->excluding=pr;
        if (!locate_pattern(f,child(pr,1),NULL,EXCLUSION)) return false;
        f->excluding=NULL;
    }
    return true;
}

/* A member test reopens the scope of its collection. A step at a
 * captured body similarly obtains its ambient variables from the
 * body's binding site. Explicit scopes use de Bruijn order. */
static bool locate_condition(Frame *f, CeTree *pr, bool requests) {
    GsltReader *o=f->o;
    while (tag(o,pr,"PrForAll")) {
        const char *xs=name_of(o,child(pr,0));
        Site *s=site_of(f,xs);
        if (requests && f->scope) record_site(f,xs,true,NULL);
        if (!f->scope && s) f->scope=s->scope;
        Member *m=ce_alloc(o->arena,sizeof(*m));
        const char *name=name_of(o,child(pr,1));
        *m=(Member){.name=name,.token=name,.outer=f->members};
        f->members=m;
        pr=child(pr,2);
    }
    if (f->asks && tag(o,pr,"PrFresh")) {
        /* This name stands outside of all binders. The term behind a #
         * gives no place, but a name in it is a variable and has a sort. */
        const char *name=name_of(o,child(pr,0));
        Frame behind=*f;
        behind.sites=NULL;
        behind.scope=NULL;
        for (size_t i=0;i<f->conditions->len;++i) {
            CeTree *other=child(f->conditions,i);
            while (tag(o,other,"PrForAll")) other=child(other,2);
            if (tag(o,other,"PrFresh") && uses_name(o,child(other,1),name) &&
                !locate_pattern(&behind,child(other,1),NULL,RESPONSE)) return false;
        }
        Site *site=site_of(&behind,name);
        f->scope=NULL;
        if (lookup(f,name) || site_of(f,name) || (site && !under_binder(o,f->row->declaration,name)))
            record_site(f,name,false,site?site->sort:NULL);
        return true;
    }
    if (requests && comparison(o,pr)) {
        Slot slot={0};
        if (!clause_slot(f,child(pr,0),&slot)) return false;
        for (size_t i=1;i<3;++i) {
            CeTree *arg=child(pr,i);
            RuleBinder *outer=f->scope;
            if (slot.levels && tag(o,arg,"PVar")) {
                if (!demand_function(f,arg,slot)) return false;
                continue;
            }
            if (slot.levels && !open_field(f,&arg,NULL,slot)) return false;
            if (!locate_pattern(f,arg,slot.sort,REQUEST)) return false;
            f->scope=outer;
        }
        return true;
    }
    if (tag(o,pr,"PrQuery") || tag(o,pr,"PrNamedQuery") || tag(o,pr,"PrAbsent")) {
        bool absent=tag(o,pr,"PrAbsent");
        Judgment *j=judgment(f->theory,name_of(o,child(pr,absent?1:0)));
        CeTree *args=child(pr,pr->len-1);
        if (j && args->len!=(absent?j->inputs:j->arity)) return true;
        /* A reply belongs to the scope of its port. A later use under
         * a constructor only weakens that reply. The same holds for
         * arguments supplied by external tables and the diagonal. */
        for (size_t i=0;i<args->len;++i) {
            CeTree *arg=child(child(args,i),0);
            bool output=!absent && (j?i>=j->inputs:tag(o,arg,"PVar"));
            if (output==requests) continue;
            /* A judgment matches a tuple. A variable in the body of
             * an output can also occur in a shallower input position. */
            f->relation_reply=output && j;
            RuleBinder *outer=f->scope;
            if (absent && j && j->ports[i].levels && tag(o,arg,"PVar")) {
                if (!demand_function(f,arg,j->ports[i])) return false;
                continue;
            }
            if (j && j->ports[i].levels && !open_field(f,&arg,NULL,j->ports[i])) return false;
            if (!locate_pattern(f,arg,j?j->ports[i].sort:NULL,requests?REQUEST:RESPONSE)) return false;
            f->scope=outer;
        }
        return true;
    }
    f->asks=false;
    bool scoped=tag(o,pr,"PrScopedStep") || tag(o,pr,"PrScopedPath") || tag(o,pr,"PrScopedPathBetween");
    if (!scoped && !tag(o,pr,"PrStep") && !tag(o,pr,"PrPath")) return true;
    CeTree *source=child(pr,pr->len-2), *answer=child(pr,pr->len-1);
    if (scoped) {
        CeTree *types=child(pr,0);
        for (size_t i=types->len;i--;) {
            CeTree *type=child(types,i);
            const char *domain=clause_sort(f,type);
            if (!domain) return true;
            f->scope=local_binder(f,domain,NULL,NULL);
            f->scope->reopened=true;
        }
    } else if (!f->scope && tag(o,source,"PVar")) {
        const char *name=name_of(o,child(source,0));
        Site *s=site_of(f,name);
        if (!member_named(f,name)) {
            if (!s && !constructor(f->theory,name)) return true;
            if (s) f->scope=s->scope;
        }
    }
    const char *type=scoped?clause_sort(f,child(pr,requests?1:pr->len-3)):NULL;
    return locate_pattern(f,requests?source:answer,type,requests?REQUEST:RESPONSE);
}

/* Short clause headers give the exact type of a parameter. A plain
 * type there excludes every named dependency of its shallowest site.
 * The long telescope syntax declares the sort of a body instead. */
static bool close_parameters(Frame *f) {
    if (!clause_row(f->o,f->row->declaration)) return true;
    for (Var *v=f->vars;v;v=v->next) if (v->declared && !v->formal) {
        Site *s=site_of(f,v->name);
        if (!s || !s->scope || s->asked) continue;
        for (RuleBinder *b=s->scope;b;b=b->outer) {
            if (!b->hint) return ce_error(f->o->error,f->row->declaration->offset,
                "declared parameter %s needs a named binder in %s",v->name,f->rule);
            if (lookup(f,b->hint)) return ce_error(f->o->error,f->row->declaration->offset,
                "name %s is both declared and bound in %s",b->hint,f->rule);
        }
        s->scope=NULL;
        f->sites_changed=true;
    }
    return true;
}

/* A reply can shorten a known dependency as well as introduce one.
 * Revisit earlier consumers until there are no new or shorter sites. */
static bool propagate_sites(Frame *f, bool requests) {
    do {
        f->sites_changed=false;
        for (size_t i=0;i<f->conditions->len;++i) {
            Frame local=*f;
            if (!locate_condition(&local,child(f->conditions,i),requests)) return false;
            f->sites=local.sites;
            f->sites_changed=local.sites_changed;
        }
    } while (f->sites_changed);
    return true;
}

static bool locate_captures(Frame *f, CeTree *target) {
    if (!locate_pattern(f,f->row->source,NULL,RESPONSE) || !locate_pattern(f,target,NULL,RESPONSE)) return false;
    if (!f->conditions) return close_parameters(f);
    if (!propagate_sites(f,false)) return false;
    /* A name that only judgments and tests ask about has its place there. */
    f->asks=true;
    if (!propagate_sites(f,true)) return false;
    f->asks=false;
    if (!propagate_sites(f,false)) return false;
    /* Open initial demands before seeding cycles. In a chain
     * a -> Lam(b), b -> c, the producer of b puts it below a binder
     * even if the second premise precedes the first. */
    for (size_t i=0;i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i);
        if (!(tag(f->o,pr,"PrStep") || tag(f->o,pr,"PrPath")) || !tag(f->o,child(pr,0),"PVar")) continue;
        const char *x=name_of(f->o,child(child(pr,0),0));
        if (site_of(f,x)) continue;
        bool supplied=false;
        for (size_t j=0;j<f->conditions->len && !supplied;++j) {
            CeTree *q=child(f->conditions,j);
            if (tag(f->o,q,"PrStep") || tag(f->o,q,"PrPath") ||
                tag(f->o,q,"PrScopedStep") || tag(f->o,q,"PrScopedPath") || tag(f->o,q,"PrScopedPathBetween"))
                supplied=uses_name(f->o,child(q,q->len-1),x);
        }
        if (!supplied) record_site(f,x,false,NULL);
    }
    if (f->sites_changed && !propagate_sites(f,false)) return false;
    /* If a cycle has no generating location at all, its unresolved
     * sources are independent root variables. */
    for (size_t i=0;i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i);
        if ((tag(f->o,pr,"PrStep") || tag(f->o,pr,"PrPath")) && tag(f->o,child(pr,0),"PVar")) {
            const char *x=name_of(f->o,child(child(pr,0),0));
            if (!site_of(f,x)) record_site(f,x,false,NULL);
        }
    }
    /* A demand can shorten the source of a step, and then its result. */
    if (!propagate_sites(f,true) || !close_parameters(f) || !propagate_sites(f,false)) return false;
    for (Exclusion **at=&f->exclusions;*at;) {
        Exclusion *x=*at;
        /* Resolving an exclusion here leaves a free variable with
         * the same spelling in a sibling field independent. */
        if (!x->seen) *at=x->next;
        else if (!x->lexical)
            return ce_error(f->o->error,x->premise->offset,"freshness names only a substituted binder in %s",f->rule);
        else if (uses_name(f->o,child(x->premise,1),x->binder))
            return ce_error(f->o->error,x->premise->offset,"freshness subject contains excluded name %s in %s",
                            x->binder,f->rule);
        else at=&(*at)->next;
    }
    return true;
}
