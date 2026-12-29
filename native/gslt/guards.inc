/* A premise is checked in its own object scope. Its member variables
 * are lexical names for the current elements, separate from the object
 * binders and from the rule variables shared between different tests. */
static bool uses_name(GsltReader *o, CeTree *p, const char *name) {
    if (tag(o,p,"PrForAll")) {
        if (ce_is(child(p,0)->spelling,name)) return true;
        return !ce_is(child(p,1)->spelling,name) && uses_name(o,child(p,2),name);
    }
    if (tag(o,p,"PBinder") && ce_is(child(p,0)->spelling,name)) return false;
    if (tag(o,p,"PMulti")) {
        CeTree *names=child(p,0);
        for (size_t j=0;j<names->len;++j) if (ce_is(child(names,j)->spelling,name)) return false;
    }
    if ((tag(o,p,"PVar") || tag(o,p,"PApplyFormal") || tag(o,p,"PrFresh")) &&
        same(name_of(o,child(p,0)),name)) return true;
    CollectionPattern cp=collection_pattern(o,p);
    if (cp.rest && ce_is(cp.rest->spelling,name)) return true;
    for (size_t i=0;i<p->len;++i) if (uses_name(o,child(p,i),name)) return true;
    return false;
}

static bool shared_value(Frame *f, const char *name) {
    CeTree *row=f->row->declaration;
    if (uses_name(f->o,child(row,row->len-1),name)) return true;
    for (size_t i=0;i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i);
        if (pr!=f->guard->source && !exclusion_premise(f,pr) && uses_name(f->o,pr,name)) return true;
    }
    return false;
}

static void offer_before(Frame *f, Var *v) {
    Offer **tail=&f->guard->offers;
    while (*tail) tail=&(*tail)->next;
    *tail=ce_alloc(f->o->arena,sizeof(**tail));
    **tail=(Offer){v,NULL};
    f->theory->needs_domains=true;
    v->bound=true;
}

/* A successful producing call supplies a value. A test, including an
 * empty universal test, cannot supply a missing argument of a law. */
static void require_shared(Frame *f, Var *v) {
    CeTree *pr=f->guard->source;
    if (tag(f->o,pr,"PrFresh") || tag(f->o,pr,"PrForAll")) offer_before(f,v);
    v->one_sided=false;
}

static const char *member_token(Frame *f, Member *m, size_t index, size_t slot) {
    const char *number=index?ce_format(f->o->arena,"%zu",index):"";
    return ce_format(f->o->arena,"!%s%s_%zu",number,m->token,slot);
}

static const char *private_token(Frame *f) {
    Member *m=f->members;
    return member_token(f,m,f->guard->test,m->variables++);
}

/* A value used outside the member test must already exist when the
 * test begins. In particular an empty input cannot provide that value. */
static bool member_value(Frame *f, CeTree *at, Var *v) {
    GsltReader *o=f->o;
    Member *m=f->members;
    if (shared_value(f,v->name)) {
        if (v->formal || v->collection)
            return ce_error(o->error,at->offset,"a shared value needs an enclosing capture in %s",f->rule);
        offer_before(f,v);
    } else {
        if (m->scope) {
            if (!f->scope || f->scope->depth<m->surrounding ||
                scope_at(f->scope,f->scope->depth-m->surrounding)!=m->scope)
                return ce_error(o->error,at->offset,"a member value cannot omit a surrounding binder in %s",f->rule);
            v->capture=f->scope;
        }
        v->local=m;
        v->token=private_token(f);
    }
    return true;
}

/* Scoped premises number binders from the inside. In the program, the
 * telescope and the nested abstractions both run from outside to inside.
 * A premise about a captured body reopens its own dependencies. */
static bool open_scope(Frame *f, CeTree *sorts, RuleBinder *capture) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    size_t n=sorts?sorts->len:capture?capture->depth:0;
    if (!n) return true;
    const char *types="", *abstractions="";
    Guard *g=f->guard;
    for (size_t i=n;i--;) {
        const char *sort, *hint=NULL;
        if (sorts) {
            CeTree *type=child(sorts,i);
            if (!(sort=clause_sort(f,type)))
                return ce_error(o->error,type->offset,"expected a declared premise binder sort in %s",f->rule);
        } else {
            RuleBinder *slot=scope_at(capture,i);
            sort=slot->sort;
            hint=slot->hint;
        }
        f->scope=local_binder(f,sort,NULL,NULL);
        f->scope->hint=hint;
        f->scope->reopened=true;
        types=ce_format(a,"%s %s",types,wire_sort(a,f->theory,sort));
        abstractions=ce_format(a,"%s(%s. ",abstractions,f->scope->token);
        g->close=ce_format(a,")%s",g->close);
    }
    g->open=ce_format(a,"%s(scope (sorts%s) %s",g->open,types,abstractions);
    g->close=ce_format(a,")%s",g->close);
    return true;
}

static bool open_member(Frame *f, CeTree *pr) {
    GsltReader *o=f->o;
    Guard *g=f->guard;
    const char *collection=name_of(o,child(pr,0)), *name=name_of(o,child(pr,1));
    Member *parent=member_named(f,collection);
    const char *type=NULL, *item=NULL, *items=NULL;
    if (parent) {
        const Constructor *c=sort_carrier(f->theory,parent->sort);
        if (!c) return ce_error(o->error,pr->offset,"expected a collection-valued member in %s",f->rule);
        type=c->sort;
        item=c->element;
        items=parent->token;
    } else {
        Var *v=lookup(f,collection);
        if (!name || !v || !v->collection)
            return ce_error(o->error,pr->offset,"quantification needs a captured finite collection in %s",f->rule);
        if (!v->bound) offer_before(f,v);
        if (!f->scope && !open_scope(f,NULL,v->capture)) return false;
        Term value;
        if (!variable(f,child(pr,0),v->sort,false,&value)) return false;
        type=v->sort;
        item=v->element;
        items=value.text;
    }
    Member *m=ce_alloc(o->arena,sizeof(*m));
    *m=(Member){.name=name,.sort=item,.token=local_token(f,name),.outer=f->members,.scope=f->scope,
                .surrounding=f->scope?f->scope->depth:0};
    f->members=m;
    g->open=ce_format(o->arena,"%s(each %s %s (%s. ",g->open,type,items,m->token);
    g->close=ce_format(o->arena,"))%s",g->close);
    return true;
}

static const char *guard_type(Frame *f, CeTree *type) {
    GsltReader *o=f->o;
    const char *name=clause_sort(f,type);
    if (name) return name;
    ce_error(o->error,type->offset,"unknown premise sort in %s",f->rule);
    return NULL;
}

static bool transition_guard(Frame *f, CeTree *pr) {
    GsltReader *o=f->o;
    Guard *g=f->guard;
    CeTree *left=child(pr,pr->len-2), *right=child(pr,pr->len-1);
    bool scoped=pr->len>2;
    g->verb=tag(o,pr,"PrStep") || tag(o,pr,"PrScopedStep")?"step":"path";
    f->row->step_premise=true;
    const char *input=NULL,*output=NULL;
    if (scoped) {
        if (!open_scope(f,child(pr,0),NULL)) return false;
        input=guard_type(f,child(pr,1));
        output=guard_type(f,child(pr,pr->len-3));
        if (!input || !output) return false;
    } else if (!f->scope && tag(o,left,"PVar")) {
        const char *name=name_of(o,child(left,0));
        Var *v=lookup(f,name);
        Site *site=site_of(f,name);
        RuleBinder *capture=v && v->bound?v->capture:site?site->scope:NULL;
        if (!member_named(f,name) && !open_scope(f,NULL,capture)) return false;
    }
    f->request=true;
    if (!pattern(f,left,input,false,&g->left)) return false;
    f->request=false;
    const char *word=tag(o,right,"PVar")?name_of(o,child(right,0)):NULL;
    Constructor *constant=word?constructor(f->theory,word):NULL;
    bool infer=!output && word && !lookup(f,word) && !scope_name(f->scope,word) &&
               !member_named(f,word) && (!constant || constant->arity);
    if (!pattern(f,right,infer?g->left.sort:output,true,&g->right)) return false;
    if (g->view && !scoped && !f->scope) {
        g->view->transition=g->verb;
        g->view->left=g->left.view;
        g->view->right=g->right.view;
    }
    if (infer && f->theory->nsorts>1) {
        Var *v=lookup(f,word);
        if (!v) return ce_error(o->error,right->offset,"expected a bound answer in %s",f->rule);
        v->pending_sort=true;
        g->right.variable=v;
    }
    return true;
}

/* A value used to construct the result or to answer another premise
 * must be shared with the test. A name exclusive to freshness subjects
 * can instead be chosen apart from all the finitely many tested names. */
static bool supplied_value(Frame *f, const char *name) {
    GsltReader *o=f->o;
    CeTree *row=f->row->declaration;
    if (uses_name(o,child(row,row->len-1),name)) return true;
    for (size_t i=0;i<f->conditions->len;++i) {
        CeTree *pr=child(f->conditions,i), *body=pr;
        if (exclusion_premise(f,pr) || !uses_name(o,pr,name)) continue;
        while (tag(o,body,"PrForAll")) body=child(body,2);
        if (!tag(o,body,"PrFresh") || ce_is(child(body,0)->spelling,name)) return true;
    }
    return false;
}

static bool support_slot(Frame *f, CeTree *at, const char *sort, Collection kind, const char *element) {
    GsltReader *o=f->o;
    const char *name=name_of(o,at);
    if (!name) return false;
    if (scope_name(f->scope,name) || member_named(f,name)) return true;
    Var *v=lookup(f,name);
    if (!v) {
        Constructor *literal=constructor(f->theory,name);
        if (literal && !literal->arity) return true;
        if (!unambiguous_variable(f,at,name)) return false;
        bool pending=false;
        if (!sort) {
            CeTree *row=f->row->declaration, *result=child(row,row->len-1);
            if (tag(o,result,"PVar") && ce_is(child(result,0)->spelling,name)) {
                sort=f->row->from;
                CeTree *source=f->row->source;
                pending=tag(o,source,"PVar") && undecided(lookup(f,name_of(o,child(source,0))));
            }
        }
        if (!sort) return ce_error(o->error,at->offset,"expected a sort for %s in %s",name,f->rule);
        v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=sort,.collection=kind,.element=element,.next=f->vars,
                 .pending_sort=pending};
        f->vars=v;
    }
    if (v->bound) return support_dependencies(f,at,v,NULL);
    if ((sort && !same(sort,v->sort)) || (kind && kind!=v->collection))
        return ce_error(o->error,at->offset,"inconsistent sort in support test for %s",name);
    if (tested_value(f,v)) return true;
    if (supplied_value(f,name)) {
        if (v->formal || v->collection)
            return ce_error(o->error,at->offset,"expected a captured argument to %s",name);
        Site *site=site_of(f,name);
        v->capture=site?site->scope:f->scope;
        offer_before(f,v);
        return true;
    }
    Support **tail=&f->support;
    while (*tail && (*tail)->value) tail=&(*tail)->next;
    Support *s=ce_alloc(o->arena,sizeof(*s));
    *s=(Support){.value=v,.next=*tail};
    *tail=s;
    return true;
}

/* Delaying these witnesses keeps an empty universal test vacuous.
 * The scopes of nested quantifiers are reused without any new names
 * belonging to the support test itself. */
static bool support_scope(Frame *f, CeTree *subject, const char *inside) {
    if (!locate_pattern(f,subject,NULL,SUPPORT)) return false;
    CeArena *a=f->o->arena;
    RuleBinder *types=NULL, **tail=&types;
    size_t depth=0;
    for (Support *s=f->support;s;s=s->next) {
        Var *v=s->value;
        if (!v || !v->collection) {
            RuleBinder *b=ce_alloc(a,sizeof(*b));
            *b=(RuleBinder){.sort=v?v->sort:s->dependency->sort};
            *tail=b;
            tail=&b->outer;
            ++depth;
            s->place=b;
        }
        if (!v || v->support_only) continue;
        bool own=f->members && !shared_value(f,v->name);
        const char *type=variable_domain(f,v);
        const char *token=own?member_token(f,f->members,f->tests++,0):v->name;
        f->witnesses=ce_format(a,"%s %s(inhabited %s $%s)%s",f->witnesses?f->witnesses:"",
            own?f->guard->open:"",type,token,own?f->guard->close:"");
        v->support_only=true;
    }
    if (inside) {
        f->guard->open=ce_format(a,"%s%s ",f->guard->open,inside);
        f->guard->close=ce_format(a,")%s",f->guard->close);
    }
    if (!types) return true;
    /* These fresh names are private to the support test. Reserve their
     * tokens but keep them out of source-level binder indices. */
    types->depth=depth;
    Frame opened=*f;
    opened.support=NULL;
    if (!open_scope(&opened,NULL,types)) return false;
    RuleBinder *b=opened.scope;
    for (Support *s=f->support;s;s=s->next) if (s->place) {
        s->place=b;
        b=b->outer;
    }
    return true;
}

static bool freshness_guard(Frame *f, CeTree *pr) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(pr,0)), *point=NULL;
    Var *v=lookup(f,name);
    Member *m=member_named(f,name);
    RuleBinder *binder=scope_name(f->scope,name);
    const char *inside=NULL;
    /* A term occurrence can fix the sort of a name before its first
     * freshness test. A name exclusive to tests is a literal, however
     * many times those tests mention it. */
    Site *site=name?site_of(f,name):NULL;
    if (site && !v && !m && !binder && f->theory->nsorts) {
        const char *sort=site->sort;
        CeTree *row=f->row->declaration, *right=child(row,row->len-1);
        if (!sort && tag(o,right,"PVar") && ce_is(child(right,0)->spelling,name) && !related(f,&(Var){.name=name}))
            sort=f->row->from;
        v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=sort?sort:f->theory->sorts[0],.pending_sort=!sort,.next=f->vars};
        f->vars=v;
    }
    if (m) point=m->token;
    else if (v && !v->bound && !v->formal && !v->collection) {
        if (f->members && !shared_value(f,name)) {
            v->bound=true;
            v->local=f->members;
            v->token=private_token(f);
            point=ce_format(o->arena,"$%s",v->token);
            const char *type=wire_sort(o->arena,f->theory,v->sort);
            inside=ce_format(o->arena,"(when (inhabited %s %s)",type,point);
            for (RuleBinder *b=f->scope;b;b=b->outer)
                inside=ce_format(o->arena,"%s (fresh %s %s %s)",inside,type,b->token,point);
        } else {
            offer_before(f,v);
            point=ce_format(o->arena,"$%s",v->name);
        }
    }
    else if (v) {
        Term value;
        if (!variable(f,child(pr,0),NULL,false,&value)) return false;
        point=value.text;
    } else if (binder) point=binder->token;
    else if (name && !site) {
        const char *atom=o->declared?name:gslt_public_atom(o->arena,name);
        point=ce_format(o->arena,"(literal-name %s)",quote(o->arena,atom));
    }
    if (!point) return ce_error(o->error,pr->offset,"expected a visible name in %s",f->rule);
    Term subject;
    if (!support_scope(f,child(pr,1),inside)) return false;
    if (!pattern(f,child(pr,1),NULL,false,&subject)) return false;
    f->support=NULL;
    f->guard->verb="fresh";
    f->guard->left=subject;
    f->guard->text=point;
    return true;
}

static bool relation_guard(Frame *f, CeTree *pr) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Theory *t=f->theory;
    Rule *r=f->row;
    const char *pred=name_of(o,child(pr,0)), *types="", *values="";
    if (!pred) return false;
    if (!strncmp(pred,"not:",4))
        return ce_error(o->error,pr->offset,"use an absence premise for a negative test");
    Judgment *j=judgment(t,pred);
    if (j) return judgment_guard(f,pr,j,&f->guard->text);
    CeTree *args=child(pr,1);
    if (same(o->allocate,pred) && (f->members || !reserve_request(f,args))) return false;
    if (!o->declared && same(pred,"eq")) {
        if (f->members) return ce_error(o->error,pr->offset,"expected a root equality output");
        return equality_output(f,args);
    }
    bool provided=definition_site(o,t,r,pred,args);
    External *external=relation_named(t,pred);
    if (external && external->arity!=args->len)
        return ce_error(o->error,pr->offset,"ambiguous relation signature for %s",pred);
    const char **sorts=ce_alloc(a,args->len*sizeof(*sorts));
    RuleView **arguments=ce_alloc(a,args->len*sizeof(*arguments));
    for (size_t k=0;k<args->len;++k) {
        Term arg;
        CeTree *argument=child(child(args,k),0);
        /* An ordinary relation is queried with a pattern in each
         * position. It can supply a body below a constructor or binder.
         * A directed provider fixes which positions must be inputs. */
        bool output=tag(o,argument,"PVar") || (provided?k==2:!same(o->allocate,pred));
        const char *expected=external?external->sorts[k]:NULL;
        if (!expected && tag(o,argument,"PVar")) {
            Site *s=site_of(f,name_of(o,child(argument,0)));
            if (s) expected=s->sort;
        }
        f->request=!provided && !same(o->allocate,pred);
        if (!pattern(f,argument,expected,output,&arg)) return false;
        f->request=false;
        if (arg.variable && arg.variable->pending_sort)
            return ce_error(o->error,pr->offset,"declare the sort of the external relation argument");
        sorts[k]=arg.sort;
        arguments[k]=arg.view;
        types=ce_format(a,"%s %s",types,wire_sort(a,t,arg.sort));
        values=ce_format(a,"%s %s",values,arg.text);
    }
    if (external && !same(types,external->types))
        return ce_error(o->error,pr->offset,"ambiguous relation signature for %s",pred);
    if (!external) {
        external=ce_alloc(a,sizeof(*external));
        *external=(External){.name=pred,.types=types,.sorts=sorts,.arity=args->len,.declared=true,
                             .next=t->relations};
        t->relations=external;
    }
    QueryView *query=ce_alloc(a,sizeof(*query));
    *query=(QueryView){external,arguments,r->queries};
    if (f->guard->view)
        *f->guard->view=(PremiseView){.relation=pred,.arguments=arguments,.arity=args->len};
    r->queries=query;
    f->guard->text=ce_format(a,"(relation %s (sorts%s)%s)",quote(a,pred),types,values);
    return true;
}

/* A producer can supply a value shared by all members even if the
 * declaration lists its test first. Preserve the order of ready calls. */
static bool supplies_test(Frame *f, CeTree *test, CeTree *root, CeTree *producer) {
    GsltReader *o=f->o;
    if (tag(o,producer,"PVar") || tag(o,producer,"PApplyFormal")) {
        const char *name=name_of(o,child(producer,0));
        Var *v=lookup(f,name);
        if (name && !(v && v->bound && !v->one_sided) &&
            uses_name(o,test,name) && uses_name(o,root,name)) return true;
    }
    CollectionPattern cp=collection_pattern(o,producer);
    if (cp.rest) {
        const char *name=name_of(o,cp.rest);
        Var *v=lookup(f,name);
        if (name && !(v && v->bound && !v->one_sided) &&
            uses_name(o,test,name) && uses_name(o,root,name)) return true;
    }
    for (size_t i=0;i<producer->len;++i)
        if (supplies_test(f,test,root,child(producer,i))) return true;
    return false;
}

static bool must_wait(Frame *f, CeTree *test, const bool *done) {
    GsltReader *o=f->o;
    CeTree *read=test;
    if (tag(o,test,"PrStep") || tag(o,test,"PrPath") || tag(o,test,"PrScopedStep") ||
        tag(o,test,"PrScopedPath") || tag(o,test,"PrScopedPathBetween"))
        read=child(test,test->len-2);
    else if (!tag(o,test,"PrForAll") && !tag(o,test,"PrFresh")) return false;
    for (size_t i=0;i<f->conditions->len;++i) if (!done[i]) {
        CeTree *producer=child(f->conditions,i);
        if (producer!=test && !tag(o,producer,"PrForAll") && !tag(o,producer,"PrFresh") &&
            supplies_test(f,read,producer,producer)) return true;
    }
    return false;
}

static bool compile_guards(Frame *f, Guard *guards, size_t *count) {
    GsltReader *o=f->o;
    if (!f->conditions) return true;
    if (o->declared && f->equation)
        f->row->premises=ce_alloc(o->arena,f->conditions->len*sizeof(PremiseView));
    size_t tests=0;
    bool *done=ce_alloc(o->arena,f->conditions->len*sizeof(*done));
    for (size_t i=0;i<f->conditions->len;++i)
        if (tag(o,child(f->conditions,i),"PrForAll")) ++f->tests;
    for (size_t n=0;n<f->conditions->len;++n) {
        size_t i=0;
        while (i<f->conditions->len && (done[i] || must_wait(f,child(f->conditions,i),done))) ++i;
        if (i==f->conditions->len) {
            /* A cycle between requests starts with the first open
             * producer. A test alone never introduces an answer. */
            for (i=0;i<f->conditions->len;++i) if (!done[i]) {
                CeTree *p=child(f->conditions,i);
                if (!tag(o,p,"PrForAll") && !tag(o,p,"PrFresh")) break;
            }
            if (i==f->conditions->len)
                return ce_error(o->error,f->conditions->offset,"unresolved dependencies between premises of %s",f->rule);
        }
        done[i]=true;
        CeTree *pr=child(f->conditions,i);
        if (exclusion_premise(f,pr)) continue;
        Guard *g=&guards[*count];
        *g=(Guard){.source=pr,.open="",.close="",.test=tests};
        if (f->row->premises) {
            PremiseView *view=&f->row->premises[f->row->npremises++];
            if (!tag(o,pr,"PrForAll")) g->view=view;
        }
        f->guard=g;
        if (tag(o,pr,"PrForAll")) ++tests;
        while (tag(o,pr,"PrForAll")) {
            if (!open_member(f,pr)) return false;
            pr=child(pr,2);
        }
        if (tag(o,pr,"PrStep") || tag(o,pr,"PrPath") || tag(o,pr,"PrScopedStep") ||
            tag(o,pr,"PrScopedPath") || tag(o,pr,"PrScopedPathBetween")) {
            if (!transition_guard(f,pr)) return false;
        } else if (tag(o,pr,"PrFresh")) {
            if (!freshness_guard(f,pr)) return false;
        } else if (tag(o,pr,"PrAbsent")) {
            Judgment *j=absence_guard(o,f->theory,pr);
            if (!j || !judgment_guard(f,pr,j,&g->text)) return false;
        } else if (tag(o,pr,"PrQuery") || tag(o,pr,"PrNamedQuery")) {
            if (!relation_guard(f,pr)) return false;
        } else return ce_error(o->error,pr->offset,"no premise reading for %s",label(o,pr));
        if (g->text || g->verb) ++*count;
        f->scope=NULL;
        f->members=NULL;
        f->guard=NULL;
    }
    return true;
}
