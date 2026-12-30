/* Laws use the ordinary formula language. A quantified term stands for a
 * closed member of its guest sort. Its scope is lexical even underneath a
 * guest abstraction or another quantifier with the same spelling. */
static Formula *guarded_body(Graph *g, Formula *owner, CeAtom *guard, CeAtom *body, bool all) {
    if (!guard) return formula(g,body,owner,owner->negative);
    Formula *join=former(g,all?"or":"and",owner,2);
    join->scope=g->parameters;
    join->negative=owner->negative;
    Formula *test=join;
    if (all) {
        test=join->args[0]=former(g,"not",join,1);
        test->scope=g->parameters;
        test->negative=owner->negative;
    }
    test->args[0]=formula(g,guard,test,owner->negative!=all);
    join->args[1]=formula(g,body,join,owner->negative);
    return test->args[0] && join->args[1] ? join : NULL;
}

static Formula *law_formula(Graph *g, Formula *f, CeAtom **v, size_t n) {
    Theory *t=&g->o->guest;
    const char *op=f->op;
    if (same(op,"rel")) {
        if (!n || !(f->name=atom_text(v[0]))) return NULL;
        External *r=relation_named(t,f->name);
        if (!r) {
            CeAtom app={.kind=CE_ATOM_LIST,.items=v,.len=n};
            return judgment_test(g,f,&app);
        }
        if (!r || r->arity!=n-1) return NULL;
        f->targets=ce_alloc(&g->arena,r->arity*sizeof(*f->targets));
        for (size_t i=0;i<r->arity;++i) {
            Node *arg=read_term(g,v[i+1],r->sorts[i],NULL,NULL,false);
            if (!arg || arg->open) return NULL;
            f->targets[i]=arg;
        }
        return f;
    }
    if (same(op,"equal") || same(op,"at")) {
        if (n!=2) return NULL;
        f->targets=ce_alloc(&g->arena,2*sizeof(*f->targets));
        Node *value=f->targets[0]=read_term(g,v[0],NULL,NULL,NULL,false);
        if (!value || value->open) return NULL;
        if (same(op,"equal")) {
            Node *other=f->targets[1]=read_term(g,v[1],value->sort,NULL,NULL,false);
            return other && !other->open ? f : NULL;
        }
        f->n=1;
        f->args=ce_alloc(&g->arena,sizeof(*f->args));
        f->args[0]=formula(g,v[1],f,f->negative);
        return f->args[0]?f:NULL;
    }
    bool implication=same(op,"implies");
    if (implication || same(op,"inhabited")) {
        if (n!=(implication?3u:2u) || !(f->name=query_sort(g,v[0],&f->index,&f->layers))) return NULL;
        f->op=implication?"everyOf":"someOf";
        f->n=1;
        f->args=ce_alloc(&g->arena,sizeof(*f->args));
        f->args[0]=guarded_body(g,f,implication?v[1]:NULL,v[n-1],implication);
        return f->args[0]?f:NULL;
    }
    if (same(op,"countOf") || same(op,"atLeast")) {
        if (n!=4 || !natural(atom_text(*v),&f->count)) return NULL;
        f->op="countOf";
        ++v; --n;
    } else f->count=1;
    if (n!=3 || v[0]->kind!=CE_ATOM_SYMBOL) return NULL;
    const char *name=atom_text(v[0]);
    bool where=form(v[1],"where",2);
    const char *sort=query_sort(g,where?v[1]->items[1]:v[1],&f->index,&f->layers);
    if (!name || !*name || !sort) return NULL;
    f->name=sort;
    f->quantifier=ce_alloc(&g->arena,sizeof(*f->quantifier));
    *f->quantifier=(Quantifier){.name=name,.sort=sort,.outer=g->parameters};
    g->parameters=f->quantifier;
    f->n=1;
    f->args=ce_alloc(&g->arena,sizeof(*f->args));
    f->args[0]=guarded_body(g,f,where?v[1]->items[2]:NULL,v[2],same(op,"forall"));
    g->parameters=f->scope;
    return f->args[0]?f:NULL;
}

/* A subjectless law can use connectives, but every branch that inspects
 * a state must supply that state. An empty sort has no dummy inhabitant. */
static bool sentence(const Formula *f) {
    const char *op=f->op;
    if (same(op,"value")) {
        for (size_t i=0;i<f->n;++i) if (!sentence(f->args[i])) return false;
        return true;
    }
    if (f->quantifier || same(op,"everyOf") || same(op,"someOf") || same(op,"at") ||
        same(op,"equal") || same(op,"rel") || same(op,"top") || same(op,"bot")) return true;
    if (same(op,"not")) return sentence(f->args[0]);
    return (same(op,"and") || same(op,"or")) && sentence(f->args[0]) && sentence(f->args[1]);
}

static Formula *question(Graph *g, CeAtom *raw, Node **root) {
    if (raw->len && same(atom_text(raw->items[0]),"law")) {
        raw=authored_law(g,raw);
        if (!raw) return NULL;
    }
    if (raw->len && same(atom_text(raw->items[0]),"models")) {
        raw=model_question(g,raw);
        if (!raw) return NULL;
    }
    if (form(raw,"holds",2)) {
        const char *expected=NULL;
        CeAtom *body=raw->items[2];
        const char *head=atom_text(body->len?body->items[0]:body);
        Formula *q=head && strchr(head,':') ? predicate(g,body,&expected) : formula(g,body,NULL,false);
        *root=query_subject(g,raw->items[1],expected);
        return *root && !(*root)->open ? q : NULL;
    }
    Formula *q=formula(g,raw,NULL,false);
    if (!q || !sentence(q)) return NULL;
    *root=sentence_root(g);
    return q;
}

/* Count classes of eligible values. For a universal law, count violating
 * values instead. A witness survives an open domain. A negative count
 * needs coverage and an upper bound even when a guard is undecided. */
static Truth quantified(Graph *g, Formula *f, Env *env, size_t depth, size_t stack) {
    Quantifier *b=f->quantifier;
    bool all=same(f->op,"forall");
    if (!f->count) return YES;
    const char *sort=queried_sort(g,f);
    if (!sort) return suspended(g,LIMIT_DOMAIN);
    DomainScan scan=domain_scan(g,sort);
    size_t sure=0, possible=0;
    for (Node *n;(n=next_member(g,&scan));) {
        if (n->normal && n->normal!=n) continue;
        if (!g->remaining) return suspended(g,LIMIT_WORK);
        if (f->count>1 && class_representative(g,n)!=n) continue;
        Node *outer=b->value;
        b->value=n;
        Truth result=evaluate(g,f->args[0],n,env,depth,stack+1);
        b->value=outer;
        if (all) result=negate(result);
        if (result==YES) {
            if (f->count==1 || class_covered(g,n)) ++sure;
            else g->limits|=LIMIT_EQUATION;
        }
        possible+=result!=NO;
        if (sure>=f->count) return truth(!all);
    }
    if (!scan.covered) {
        Truth covered=tree_basis(g,f,sort,env,depth,stack);
        if (covered!=OPEN) return covered;
        return waiting_for(g,(ObligationSite){.why=LIMIT_DOMAIN,.op=f->op,.sort=sort,
                                             .bound=all?0:f->count,.found=sure});
    }
    return possible<f->count ? truth(all) : OPEN;
}

static Truth relation_test(Graph *g, Formula *f) {
    External *r=relation_named(&g->o->guest,f->name);
    if (!r) return suspended(g,LIMIT_RELATION);
    const char *values="";
    Node **args=ce_alloc(&g->arena,r->arity*sizeof(*args));
    for (size_t i=0;i<r->arity;++i) {
        args[i]=instance(g,f->targets[i]);
        if (!args[i]) return suspended(g,LIMIT_DOMAIN);
        values=ce_format(&g->arena,"%s %s",values,args[i]->text);
    }
    External *base=r->negative?r->negative:r;
    Truth in=r->supplied?related(g,base,args,values):OPEN;
    if (in!=OPEN) return r->negative?negate(in):in;
    if (r->supplied && base->closed) return suspended(g,LIMIT_EQUATION);
    return waiting_for(g,(ObligationSite){.why=LIMIT_RELATION,.op=f->op,.relation=base->name,
                                         .arguments=ce_format(&g->arena,"(%s)",*values?values+1:values)});
}
