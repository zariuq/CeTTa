/* Predicate terms use the declarations emitted by --ntt-module.
 * Their native binder stack contains both object and predicate entries.
 * Object variables denote positions under abstractions, while predicate
 * variables refer to the enclosing least or greatest fixed point. */
typedef struct PredicateBinding {
    Formula *owner;
    bool object;
    const struct PredicateBinding *outer;
} PredicateBinding;

static Formula *bound_owner(Node *variable, const PredicateBinding *scope, bool object) {
    if (!variable->bound) return NULL;
    for (size_t i=0;i<variable->index && scope;++i) scope=scope->outer;
    return scope && scope->object==object ? scope->owner : NULL;
}

static Formula *former(Graph *g, const char *op, Formula *parent, size_t count) {
    Formula *f=ce_alloc(&g->arena,sizeof(*f));
    *f=(Formula){.op=op,.parent=parent,.n=count,.args=ce_alloc(&g->arena,count*sizeof(Formula *))};
    return f;
}

static const char *carrier_sort(Graph *g, const char *sort);

static Formula *lower_predicate(Graph *g, Node *term, const PredicateBinding *scope, Formula *parent) {
    if (term->bound) {
        Formula *f=former(g,"var",parent,0);
        f->binder=bound_owner(term,scope,false);
        return f->binder?f:NULL;
    }
    if (!term->head) return NULL;
    const char *word=term->head->name, *colon=strchr(word,':');
    if (!colon) return NULL;
    const char *op=(char *)ce_text(&g->arena,(const unsigned char *)word,colon-word).data;
    const char *name=colon+1;
    Formula *f=former(g,op,parent,term->n);
    if (same(op,"holds") || same(op,"notHolds")) {
        if (term->n!=1 || !term->parts[0]->lambda) return NULL;
        Node *claim=term->parts[0]->parts[0];
        if (!claim->head || strncmp(claim->head->name,"judges:",7)) return NULL;
        f->judgment=judgment(&g->o->guest,claim->head->name+7);
        if (!f->judgment || claim->n!=f->judgment->arity || claim->open>1) return NULL;
        f->focus=ce_alloc(&g->arena,sizeof(*f->focus));
        f->focus->sort=carrier_sort(g,term->sort);
        f->claim=claim;
        f->n=0;
        return f->focus->sort?f:NULL;
    }
    if (same(op,"mu") || same(op,"nu")) {
        if (term->n!=1 || !term->parts[0]->lambda) return NULL;
        PredicateBinding next={f,false,scope};
        f->args[0]=lower_predicate(g,term->parts[0]->parts[0],&next,f);
        return f->args[0]?f:NULL;
    }
    if (same(op,"bound") || same(op,"notBound")) {
        if (term->n!=1) return NULL;
        f->object=bound_owner(term->parts[0],scope,true);
        f->n=0;
        return f->object?f:NULL;
    }
    if (modal(op)) {
        /* Keep the typed label intact. Both a listed edge and a forward
         * witness for a predecessor must match this same pair of sorts. */
        const char *text=ce_format(&g->arena,"(rule %s)",quote(&g->arena,name));
        if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,text),&f->label,&g->o->error)) return NULL;
        f->backward=same(op,"before") || same(op,"alwaysBefore");
        f->universal=same(op,"box") || same(op,"alwaysBefore");
        f->count=1;
    } else if (same(op,"built") || same(op,"everyBuilt") ||
               same(op,"inRelation") || same(op,"notInRelation")) {
        f->name=name;
    } else if (same(op,"empty") || same(op,"nonEmpty") || same(op,"single") ||
               same(op,"everySingle") || same(op,"split") || same(op,"everySplit")) {
        Constructor *carrier=constructor(&g->o->guest,name);
        if (!carrier) for (Constructor *c=g->o->guest.carriers;c;c=c->next_carrier)
            if (c->in_field && same(c->alias,name)) { carrier=c; break; }
        if (!carrier) return NULL;
        if (carrier->wrapped) carrier=carrier->wrapped;
        f->name=collection_word(carrier->kind);
        if (!f->name) return NULL;
    } else if (!same(op,"top") && !same(op,"bot") && !same(op,"and") && !same(op,"or")) return NULL;
    for (size_t i=0;i<term->n;++i) {
        Node *arg=term->parts[i];
        Formula *owner=f, **dest=&f->args[i];
        const PredicateBinding *local=scope;
        while (arg->lambda) {
            Formula *body=former(g,same(op,"everyBuilt")?"everyBody":"body",owner,1);
            PredicateBinding *next=ce_alloc(&g->arena,sizeof(*next));
            *next=(PredicateBinding){body,true,local};
            *dest=body;
            local=next;
            owner=body;
            dest=&body->args[0];
            arg=arg->parts[0];
        }
        *dest=lower_predicate(g,arg,local,owner);
        if (!*dest) return NULL;
    }
    return f;
}

static const char *carrier_sort(Graph *g, const char *sort) {
    if (strncmp(sort,"Pred",4)) return NULL;
    Theory *guest=&g->o->guest;
    if (known_sort(guest,sort+4)) return sort+4;
    for (Constructor *c=guest->carriers;c;c=c->next_carrier)
        if (same(sort+4,c->alias)) return c->sort;
    return NULL;
}

static Formula *predicate(Graph *g, CeAtom *source, const char **expected) {
    Oslf language={0};
    if (!oslf_predicate_signature(g->o,&language.guest)) return NULL;
    Graph reader={.o=&language,.work=g->work,.canonical=g->work};
    Node *tree=read_term(&reader,source,NULL,NULL,NULL,false);
    Formula *q=NULL;
    if (tree && !tree->open && tree->head && !reader.incomplete && !reader.failed) {
        *expected=carrier_sort(g,tree->sort);
        if (*expected) {
            g->predicate_sort=tree->sort;
            g->named_binders=reader.named_binders;
            q=lower_predicate(g,tree,NULL,NULL);
        }
    }
    /* A judgment keeps the typed argument trees for instantiation at
     * each state. Their interning table stays separate from the guest. */
    g->predicate_terms=reader.arena;
    return q;
}
