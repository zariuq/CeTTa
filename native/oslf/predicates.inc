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
    *f=(Formula){.op=op,.parent=parent,.scope=g->parameters,.n=count,.args=ce_alloc(&g->arena,count*sizeof(Formula *))};
    return f;
}

static const char *carrier_sort(Graph *g, const char *sort);

/* Interpret the argument prefix emitted for an indexed domain. A
 * variable naming a type stays in the lexical environment, so each
 * concrete assignment gets its own fibre during search and replay. */
static const char *typed_domain(Graph *g, Formula *f, const char *sort, Node **args, size_t count) {
    Theory *t=&g->o->guest;
    if (!sort) return NULL;
    if (same(sort,t->all_objects)) {
        Slot code={.sort=domain_kind(t)};
        if (count!=1 || !code.sort) return NULL;
        f->index=claim_value(g,args[0],code,NULL,f);
    } else {
        Constructor *head=constructor(t,sort);
        if (!gslt_sort_head(head) || !head->arity) return count?NULL:sort;
        if (count!=head->arity) return NULL;
        const char **values=ce_alloc(&g->arena,count*sizeof(*values));
        Node **parts=ce_alloc(&g->arena,count*sizeof(*parts));
        for (size_t i=0;i<count;++i) {
            Slot slot=gslt_instance_slot(&g->arena,t,head->args[i],values,NULL);
            parts[i]=claim_value(g,args[i],slot,NULL,f);
            if (!parts[i] || parts[i]->open) return NULL;
            values[i]=index_argument(g,parts[i]);
        }
        f->index=application(g,head,parts,count);
    }
    return f->index && !f->index->open?fibre_sort(g,f->index):NULL;
}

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
    if (same(op,"is") || same(op,"isNot")) {
        if (term->n!=1) return NULL;
        for (const PredicateBinding *p=scope;p;p=p->outer) ++f->inner_binders;
        f->args=NULL;
        f->targets=ce_alloc(&g->arena,sizeof(*f->targets));
        Slot slot={.sort=carrier_sort(g,term->sort)};
        if (!slot.sort) return NULL;
        f->targets[0]=claim_value(g,term->parts[0],slot,NULL,f);
        return f->targets[0]?f:NULL;
    }
    if (same(op,"typed") || same(op,"untyped")) {
        for (const PredicateBinding *p=scope;p;p=p->outer) ++f->inner_binders;
        f->n=0;
        f->name=typed_domain(g,f,carrier_sort(g,term->sort),term->parts,term->n);
        return f->name?f:NULL;
    }
    if (same(op,"holds") || same(op,"notHolds")) {
        if (term->n!=1 || !term->parts[0]->lambda) return NULL;
        Node *claim=term->parts[0]->parts[0];
        if (!claim->head || strncmp(claim->head->name,"judges:",7)) return NULL;
        f->judgment=judgment(&g->o->guest,claim->head->name+7);
        if (!f->judgment || claim->n!=f->judgment->arity || (claim->open>1 && !f->scope)) return NULL;
        f->inner_binders=1;
        for (const PredicateBinding *p=scope;p;p=p->outer) ++f->inner_binders;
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
    } else if (same(op,"built") || same(op,"everyBuilt") || same(op,"as") ||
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
            if (arg->group) {
                body->group=true;
                body->count=arg->index;
            } else {
                PredicateBinding *next=ce_alloc(&g->arena,sizeof(*next));
                *next=(PredicateBinding){body,true,local};
                local=next;
            }
            *dest=body;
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
    if (known_sort(guest,sort+4) || same(guest->all_objects,sort+4)) return sort+4;
    for (const FunctionSort *p=guest->functions;p;p=p->next)
        if (same(sort+4,p->alias)) return p->name;
    for (Constructor *c=guest->carriers;c;c=c->next_carrier)
        if (same(sort+4,c->alias)) return c->sort;
    return NULL;
}

static Node *query_subject(Graph *g, CeAtom *src, const char *expected) {
    Theory *t=&g->o->guest;
    if (!expected || !t->all_objects || sort_carrier(t,expected) || arrow_slot(g,expected,NULL))
        return read_term(g,src,expected,NULL,NULL,false);
    Node *root=read_term(g,src,NULL,NULL,NULL,false);
    if (!root || (root->lambda && !arrow_slot(g,root->sort,NULL))) return NULL;
    return same(expected,t->all_objects) || same(expected,family_sort(t,root->sort))?root:NULL;
}

#include "sentences.inc"

static Formula *predicate(Graph *g, CeAtom *source, const char **expected) {
    Oslf language={0};
    if (!oslf_predicate_signature(g->o,&language.guest)) return NULL;
    Graph reader={.o=&language,.work=g->work,.canonical=g->work};
    /* A quoted head is still a predicate constructor even if the guest
     * also imports a carrier of string values. Its arguments are read
     * using their own declared ports. */
    CeAtom application={.kind=CE_ATOM_LIST,.items=&source,.len=1};
    Node *tree=read_term(&reader,source->kind==CE_ATOM_TEXT?&application:source,NULL,NULL,NULL,false);
    Formula *q=NULL;
    if (tree && !tree->open && tree->head && !reader.incomplete && !reader.failed) {
        if (!expected && same(tree->sort,"Sentence")) {
            g->predicate_sort=tree->sort;
            q=lower_sentence(g,tree,NULL);
        } else if (expected && (*expected=carrier_sort(g,tree->sort))) {
            g->predicate_sort=tree->sort;
            q=lower_predicate(g,tree,NULL,NULL);
        }
    }
    /* A judgment keeps the typed argument trees for instantiation at
     * each state. Their interning table stays separate from the guest. */
    g->predicate_terms=reader.arena;
    return q;
}
