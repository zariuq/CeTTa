/* At a root there need not be a field to determine the sort of a
 * binder. Freeze the finite support of the declaration first. Learning
 * a new function sort while reading this rule must not enlarge it. */
static const char *endpoint_function(Frame *f, Slot slot) {
    Theory *t=f->theory;
    const char *name=function_domain(f->o,t,slot);
    for (FunctionSort *p=t->functions;p;p=p->next) if (same(name,p->name)) {
        if (!p->alias) {
            const char *alias=family_sort(t,slot.sort);
            const FunctionSort *inner=function_sort(t,slot.sort);
            if (inner && !inner->alias && inner->slot.variadic)
                alias=ce_format(f->o->arena,"FromBlock%sTo%s",
                    family_sort(t,inner->slot.domains[0]),family_sort(t,inner->slot.sort));
            for (size_t j=slot.levels;j--;)
                alias=ce_format(f->o->arena,"From%s%sTo%s",!j && slot.variadic?"Block":"",
                                family_sort(t,slot.domains[j]),alias);
            while (carrier_name_used(t,alias)) alias=ce_format(f->o->arena,"Function%s",alias);
            p->alias=alias;
        }
        break;
    }
    return name;
}

static void domain_candidate(CarrierReadings *plan, const char *name) {
    for (size_t i=0;i<plan->ndomains;++i) if (same(name,plan->domains[i])) return;
    plan->domains[plan->ndomains++]=name;
}

static void domain_slot(Frame *f, Slot s) {
    for (size_t j=0;j<s.levels;++j) {
        Slot tail=s;
        tail.levels-=j;
        tail.domains+=j;
        if (tail.names) tail.names+=j;
        if (j) tail.wire=NULL;
        domain_candidate(f->readings,endpoint_function(f,tail));
    }
}

static bool domain_support(Frame *f) {
    Theory *t=f->theory;
    CarrierReadings *plan=f->readings;
    if (plan->domains) return plan->ndomains!=0;
    if (t->indexed) return false;
    size_t n=t->nsorts+t->ncarriers+t->nterms;
    for (Var *v=f->vars;v;v=v->next) if (v->formal) n+=v->formal->levels;
    for (size_t i=0;i<t->nterms;++i)
        for (size_t j=0;j<t->terms[i].arity;++j) n+=t->terms[i].args[j].levels;
    plan->domains=ce_alloc(f->o->arena,n*sizeof(*plan->domains));
    for (size_t i=0;i<t->nsorts;++i) domain_candidate(plan,t->sorts[i]);
    for (Var *v=f->vars;v;v=v->next) if (v->formal) domain_slot(f,*v->formal);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->element) structural_collection(f->o,t,c->kind,c->element,true);
        for (size_t j=0;j<c->arity;++j) domain_slot(f,c->args[j]);
    }
    name_carriers(f->o,t);
    for (Constructor *c=t->carriers;c;c=c->next_carrier) domain_candidate(plan,c->sort);
    return plan->ndomains!=0;
}

/* Share domain holes across the two ends before enumerating their
 * possible sorts. For instance, equality of the two projections forces
 * both arguments to have the same type. This is a constraint on the
 * formations, not a reason to discard a failed rule after elaboration. */
static void constrain_abstract_ends(Frame *f, CeTree *left, CeTree *right) {
    GsltReader *o=f->o;
    if (f->theory->indexed || !f->equation ||
        (!tag(o,left,"PBinder") && !tag(o,left,"PBinderAnon")) ||
        (!tag(o,right,"PBinder") && !tag(o,right,"PBinderAnon"))) return;
    Frame test=*f;
    IndexType *x=pattern_type(&test,NULL,left), *y=pattern_type(&test,NULL,right);
    if (x && y && same_type(x,y)) f->source_arrow=x;
}

static const char *pick_domain(Frame *f, CeTree *p) {
    if (!f->readings || !domain_support(f)) return NULL;
    IndexType *type=f->source_arrow;
    CeTree *pos=f->row?f->row->source:NULL;
    while (type && index_arrow(type) && pos && pos!=p && pos->len) {
        type=walk_sort(type->args[1]);
        pos=child(pos,pos->len-1);
    }
    IndexType *hole=pos==p && type && index_arrow(type)?walk_sort(type->args[0]):NULL;
    if (hole && hole->form==INDEX_HEAD && !hole->count) return hole->name;
    CarrierChoice *choice=select_reading(f->o,f->readings,f->readings->ndomains);
    if (!choice) return NULL;
    const char *name=f->readings->domains[choice->index];
    if (hole && hole->form==INDEX_META)
        hole->args[0]=index_type(f->o->arena,INDEX_HEAD,name,0);
    return name;
}

/* A result family below a fixed binder can mention the local. Open
 * the same checked index expression at its printed names for Transform
 * and retain the indices in the observer. A block binds a variable
 * number of locals, so none may escape into its result family. */
static bool indexed_abstraction(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Theory *t=f->theory;
    CeTree *body=p;
    size_t fixed=0, width=0;
    while (tag(o,body,"PBinder") || tag(o,body,"PBinderAnon")) {
        ++fixed;
        body=child(body,body->len-1);
    }
    if (tag(o,body,"PMulti") || tag(o,body,"PMultiAnon")) {
        if (!block_width(o,body,&width) || !width || width>SIZE_MAX-fixed) return false;
        body=child(body,body->len-1);
    }
    const FunctionSort *field=expected?function_sort(t,expected):NULL;
    if (expected && !field) return false;
    const char **domains=ce_alloc(a,(fixed+1)*sizeof(*domains));
    const char **names=ce_alloc(a,(fixed+1)*sizeof(*names));
    const char **locals=ce_alloc(a,(fixed+1)*sizeof(*locals));
    CeTree *node=p;
    f->scoped=true;
    for (size_t i=0;i<fixed;++i) {
        names[i]=tag(o,node,"PBinder")?name_of(o,child(node,0)):NULL;
        node=child(node,node->len-1);
        domains[i]=field && i<field->slot.levels?field->slot.domains[i]:
                   names[i]?occurrence_domain(f,node,names[i],NULL):NULL;
        if (!domains[i]) return ce_error(o->error,p->offset,"missing indexed binder domain in %s",f->rule);
        f->scope=local_binder(f,domains[i],names[i],NULL);
        locals[i]=f->scope->token;
    }
    if (width) {
        bool named=tag(o,node,"PMulti");
        if (field && field->slot.variadic && !fixed) domains[fixed]=field->slot.domains[0];
        for (size_t i=0;named && i<width;++i) {
            const char *name=name_of(o,child(child(node,0),i));
            const char *sort=occurrence_domain(f,body,name,NULL);
            if (!sort) continue;
            if (domains[fixed] && !same(domains[fixed],sort))
                return ce_error(o->error,node->offset,"inconsistent block domains in %s",f->rule);
            domains[fixed]=sort;
        }
        if (!domains[fixed] && !t->indexed) domains[fixed]=pick_domain(f,node);
        if (!domains[fixed]) return ce_error(o->error,node->offset,"missing block domain in %s",f->rule);
        for (size_t i=0;i<width;++i)
            f->scope=local_binder(f,domains[fixed],named?name_of(o,child(child(node,0),i)):NULL,NULL);
    }
    Term result;
    if (!pattern(f,body,NULL,bind,&result) || !result.sort || (result.variable && result.variable->pending_sort)) return false;
    const char *sort=result.sort, *text=result.text;
    if (width) {
        const char **blocked=ce_alloc(a,width*sizeof(*blocked));
        sort=gslt_open_indices(a,t,sort,blocked,width,0);
        if (!sort) return ce_error(o->error,body->offset,"a block member escapes into the result of %s",f->rule);
        for (size_t i=0;i<width;++i) {
            text=ce_format(a,"(%s. %s)",f->scope->token,text);
            f->scope=f->scope->outer;
        }
        text=ce_format(a,"(@bind %zu %s)",width,text);
    }
    const char *result_type=wire_sort(a,t,sort);
    const char *wire=gslt_open_indices(a,t,result_type,locals,fixed,0);
    if (!wire) return false;
    if (width) {
        wire=ce_format(a,"(Arrow (Multi %s) %s)",wire_sort(a,t,domains[fixed]),wire);
        Slot block={.sort=sort,.levels=1,.domains=domains+fixed,.variadic=true,.wire=wire};
        sort=fixed?function_domain(o,t,block):endpoint_function(f,block);
    }
    /* A term binder always consumes a position. Only a dependent
     * product also consumes one in the printed type. Keep both
     * readings so a label can match an alpha-normalized proof. */
    const char **indices=ce_alloc(a,fixed*sizeof(*indices));
    size_t bound=0;
    if (fixed) {
        for (size_t i=fixed;i--;) {
            const char *name=locals[i], *domain=wire_sort(a,t,domains[i]);
            locals[i]=NULL;
            bool depends=!gslt_open_indices(a,t,result_type,locals,fixed,0);
            locals[i]=name;
            if (depends) indices[i]=ce_format(a,"^%zu",bound++);
            wire=depends?ce_format(a,"(Pi %s (%s. %s))",domain,name,wire):
                         ce_format(a,"(Arrow %s %s)",domain,wire);
            text=ce_format(a,"(%s. %s)",name,text);
            f->scope=f->scope->outer;
        }
        sort=endpoint_function(f,(Slot){.sort=sort,.levels=fixed,.domains=domains,.wire=wire});
    }
    const char *normal=gslt_open_indices(a,t,result_type,indices,fixed,0);
    if (!normal) return false;
    if (width) normal=ce_format(a,"(Arrow (Multi %s) %s)",wire_sort(a,t,domains[fixed]),normal);
    for (size_t i=fixed;i--;) {
        const char *domain=wire_sort(a,t,domains[i]);
        normal=indices[i]?ce_format(a,"(Pi %s (lam %s))",domain,normal):
                          ce_format(a,"(Arrow %s %s)",domain,normal);
    }
    for (FunctionSort *fn=t->functions;fn;fn=fn->next) if (same(sort,fn->name)) {
        CeAtom *type=NULL;
        if (!ce_atom_read(a,ce_cstr(a,normal),&type,o->error)) return false;
        if (fn->normalized && !ce_atom_equal(type,fn->normalized))
            return ce_error(o->error,p->offset,"incompatible indexed function sorts in %s",f->rule);
        fn->normalized=type;
        break;
    }
    *out=(Term){.sort=sort,.text=text};
    return !expected || same(expected,sort);
}

static bool abstraction_endpoint(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    CeTree *body=child(p,p->len-1);
    const char *hint=tag(o,p,"PBinder")?name_of(o,child(p,0)):NULL;
    const FunctionSort *field=expected?function_sort(t,expected):NULL;
    if (expected && !field) return false;
    const char *domain=field?field->slot.domains[0]:hint?occurrence_domain(f,body,hint,NULL):NULL;
    if (!domain) domain=pick_domain(f,p);
    if (!domain)
        return ce_error(o->error,p->offset,"no domain supplied for an abstraction in %s",f->rule);
    const char *result=field?slot_type(o->arena,field->slot,1,NULL):NULL;
    RuleBinder *outer=f->scope;
    f->scope=local_binder(f,domain,hint,NULL);
    f->scoped=true;
    Term b;
    if (!pattern(f,body,result,bind,&b) || !b.sort || (b.variable && b.variable->pending_sort)) return false;
    const char **domains=ce_alloc(o->arena,sizeof(*domains));
    domains[0]=domain;
    const char *sort=endpoint_function(f,(Slot){.levels=1,.domains=domains,.sort=b.sort});
    *out=(Term){.sort=sort,.text=ce_format(o->arena,"(%s. %s)",f->scope->token,b.text)};
    f->scope=outer;
    return !expected || same(expected,sort);
}
