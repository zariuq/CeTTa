/* Propose closed predecessor instances from typed input patterns.
 * These are search candidates. Only an observed forward derivation into
 * the goal with the requested label can settle a question this way.
 * Failure of any candidate gives no evidence of absence. */
typedef struct {
    Graph *g;
    Node *goal;
    Node **ports;
    const char *local;
} Proposal;

static Node *parameter(Proposal *p, const char *sort, size_t depth, Scope *outer) {
    Graph *g=p->g;
    Theory *t=&g->o->guest;
    if (!g->remaining || !sort) return NULL;
    --g->remaining;
    if (same(sort,p->local))
        return intern(g,(Node){.text=ce_format(&g->arena,"^%zu",depth),.bound=true,.index=depth,
                                .open=depth+1,.sort=sort});
    if (same(sort,p->goal->sort)) return p->goal;
    if (same(scalar_kind(t,sort),"String")) {
        const char *literal=t->nliterals?t->literals[0]:"a";
        if (typed_strings(t)) return intern(g,(Node){.text=quote(&g->arena,literal),.sort=sort});
        while (constructor(t,literal)) literal=ce_format(&g->arena,"%sa",literal);
        return intern(g,(Node){.text=ce_format(&g->arena,"(%s)",quote(&g->arena,literal)),
                               .sort=sort,.literal=literal});
    }
    for (Scope *s=outer;s;s=s->outer) if (same(s->sort,sort)) return NULL;
    Scope seen={.sort=sort,.outer=outer};
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->wrapped && same(sort,c->wrapped->sort)) return application(g,c->wrapped,NULL,0);
        if (same(sort,c->sort) && (!c->arity || c->element)) return application(g,c,NULL,0);
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (!same(sort,c->sort) || c==t->restriction || c==t->replicate || c==t->action ||
            c->wrapped || c->boundary || c->transparent) continue;
        Node **args=ce_alloc(&g->arena,c->arity*sizeof(*args));
        size_t j=0;
        for (;j<c->arity;++j) {
            if (c->args[j].levels) break;
            args[j]=parameter(p,c->args[j].sort,depth,&seen);
            if (!args[j]) break;
        }
        if (j==c->arity) return application(g,c,args,j);
    }
    /* A public parameter of a binding domain is an admissible input.
     * Its spelling is disjoint from all private allocation handles. */
    return binding_sort(t,sort)?free_name(g,sort,gslt_public_atom(&g->arena,"witness")):NULL;
}

static void suggest(Proposal *p, const RuleView *output, Node *n) {
    if (!p->g->remaining || !output || n->open || n->lambda) return;
    --p->g->remaining;
    if (output->port) { p->ports[output->port]=n; return; }
    if (!n->head || n->head!=output->head || n->n!=output->arity) return;
    for (size_t i=0;i<n->n;++i) suggest(p,output->parts[i],n->parts[i]);
}

static Node *instantiate(Proposal *p, const RuleView *view, const char *sort, size_t depth) {
    Graph *g=p->g;
    if (!g->remaining || depth>1024) return NULL;
    --g->remaining;
    if (!view || view->port) {
        Node *actual=view?p->ports[view->port]:NULL;
        if (actual && same(actual->sort,sort)) return actual;
        return parameter(p,sort,depth,NULL);
    }
    Constructor *c=view->head;
    if (!same(c->sort,sort) || c==g->o->guest.replicate) return NULL;
    Node **args=ce_alloc(&g->arena,view->arity*sizeof(*args));
    for (size_t i=0;i<view->arity;++i) {
        Slot slot=c->args[c->element?0:i];
        const char *carrier=c->wrapped?c->wrapped->sort:slot.sort;
        Node *v=instantiate(p,view->parts[i],carrier,depth+slot.levels);
        if (!v) return NULL;
        for (size_t d=slot.levels;d;--d) v=abstraction(g,slot_type(&g->arena,slot,d-1,NULL),v);
        args[i]=v;
    }
    return application(g,c,args,view->arity);
}

typedef struct {
    Node *goal;
    CeAtom *label;
    Constructor *frame;
    size_t slot;
} Destination;

static bool try_at_sort(Proposal *p, const Rule *r, Destination dest, const char *sort) {
    Graph *g=p->g;
    Node *x=instantiate(p,rule_input_at(r,sort),sort,0);
    if (!x || g->incomplete) return false;
    if (p->local) {
        if (!same(x->sort,dest.frame->sort)) return false;
        const char *type=ce_format(&g->arena,"(%s -> %s)",p->local,dest.frame->sort);
        x=unary(g,dest.frame,abstraction(g,type,x));
    } else if (dest.frame) {
        if (!same(x->sort,p->goal->sort)) return false;
        Node **args=ce_alloc(&g->arena,dest.goal->n*sizeof(*args));
        memcpy(args,dest.goal->parts,dest.goal->n*sizeof(*args));
        args[dest.slot]=x;
        x=application(g,dest.frame,args,dest.goal->n);
    }
    return !x->open && !g->incomplete && forwards_to(g,x,dest.goal,dest.label)==YES;
}

static bool try_instance(Proposal *p, const Rule *r, Destination dest) {
    if (r->from && !r->structural) return try_at_sort(p,r,dest,r->from);
    for (size_t i=0;i<r->nforms && p->g->remaining && !p->g->failed;++i) {
        RuleSorts pair=r->forms[i];
        if (same(pair.to,p->goal->sort) && try_at_sort(p,r,dest,pair.from)) return true;
    }
    return false;
}

/* A table or indexed definition can suggest arguments missing from
 * a contractum. The normal forward program checks the whole conjunction
 * of premises and performs all scoped substitutions. */
static bool guided(Proposal *p, const Rule *r, Destination dest, const QueryView *q, size_t depth) {
    Graph *g=p->g;
    Theory *t=&g->o->guest;
    if (!g->remaining || depth>1024 || g->failed || g->incomplete) return false;
    if (!q) return try_instance(p,r,dest);
    size_t n=t->ports+1;
    if (n>g->remaining) return false;
    g->remaining-=n;
    Node **saved=ce_alloc(&g->arena,n*sizeof(*saved));
    memcpy(saved,p->ports,n*sizeof(*saved));
    const External *table=q->table;
    if (table->supplied) {
        for (const Tuple *row=table->first;row && g->remaining && !g->incomplete && !g->failed;row=row->next) {
            --g->remaining;
            memcpy(p->ports,saved,n*sizeof(*saved));
            CeAtom *values;
            const char *text=ce_format(&g->arena,"(row%s)",row->values);
            if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,text),&values,&g->o->error) ||
                values->len!=table->arity+1) return false;
            for (size_t j=0;j<table->arity;++j) {
                Node *value=read_term(g,values->items[j+1],table->sorts[j],NULL,NULL,true);
                if (value) suggest(p,q->arguments[j],value);
            }
            if (guided(p,r,dest,q->next,depth+1)) return true;
        }
    } else if (g->body_program && same(table->name,t->bodies.relation) && table->arity==3) {
        BodyProvider b=t->bodies;
        Node *index=application(g,b.zero,NULL,0);
        for (size_t i=0;i<g->ndefs && g->remaining && !g->incomplete && !g->failed;++i) {
            --g->remaining;
            memcpy(p->ports,saved,n*sizeof(*saved));
            suggest(p,q->arguments[0],index);
            Node *args=application(g,b.nil,NULL,0);
            for (size_t j=0;j<g->defs[i].arity;++j) {
                Node *formal=parameter(p,b.cons->args[0].sort,0,NULL);
                if (!formal) return false;
                args=binary(g,b.cons,formal,args);
            }
            suggest(p,q->arguments[1],args);
            if (guided(p,r,dest,q->next,depth+1)) return true;
            index=unary(g,b.successor,index);
        }
    }
    memcpy(p->ports,saved,n*sizeof(*saved));
    return false;
}

static bool instance_predecessor(Graph *g, Node *goal, CeAtom *label) {
    Theory *t=&g->o->guest;
    Rule *wanted=label_rule(t,label);
    if (goal->open || goal->lambda || !g->remaining) return false;
    Constructor *frame=wanted && wanted->context?wanted->owner:NULL;
    Node *target=goal;
    const char *local=NULL;
    if (frame) {
        if (frame->each && (frame->unit || frame->flatten)) frame=NULL;
        else if (frame==t->restriction && has_laws(t,RESTRICT_ZERO|EXTRUDE))
            local=frame->args[0].domains[0];
        else if (frame==goal->head && !frame->element && !frame->args[wanted->slot].levels)
            target=goal->parts[wanted->slot];
        else return false;
    }
    Proposal p={g,target,ce_alloc(&g->arena,(t->ports+1)*sizeof(*p.ports)),local};
    for (size_t i=0;i<t->nrules && g->remaining && !g->failed && !g->incomplete;++i) {
        Rule *r=t->rules+i;
        if (wanted && !wanted->context && r!=wanted) continue;
        if (!r->input || r->equation || r->context || !rule_returns(t,r,target->sort)) continue;
        memset(p.ports,0,(t->ports+1)*sizeof(*p.ports));
        suggest(&p,rule_output_at(r,target->sort),target);
        Destination dest={goal,label,frame,wanted?wanted->slot:0};
        if (try_instance(&p,r,dest) || (r->queries && guided(&p,r,dest,r->queries,0))) return true;
    }
    return false;
}
