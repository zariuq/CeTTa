/* A constructor can disappear in a representative. Try a presentation
 * supplied by its equations, then project it again before using it.
 * One presentation settles a positive existential or a failed universal.
 * Without coverage, failure to find one leaves the question open. */
typedef struct Presented {
    Node *state, *term;
    struct Presented *next;
} Presented;

static Truth arguments(Graph *g, Formula *f, Node *term, Env *env, size_t depth, size_t stack) {
    bool all=same(f->op,"everyBuilt");
    Truth v=truth(!all);
    for (size_t i=0;i<term->n;++i) {
        Truth arg=evaluate(g,f->args[i],term->parts[i],env,depth,stack+1);
        v=all?either(v,arg):both(v,arg);
        if (v==truth(all)) break;
    }
    return v;
}

static bool shows(Graph *g, Formula *f, Node *state, Constructor *c, Node *x, Node *y,
                  Env *env, size_t depth, size_t stack) {
    if (c->arity!=(y?2:1)) return false;
    Node **parts=ce_alloc(&g->arena,c->arity*sizeof(*parts));
    parts[0]=x;
    if (c->arity==2) parts[1]=y;
    Node *term=raw_application(g,c,parts,c->arity);
    if (application(g,c,parts,c->arity)!=state || g->incomplete ||
        arguments(g,f,term,env,depth,stack)!=truth(same(f->op,"built"))) return false;
    Presented *e=ce_alloc(&g->arena,sizeof(*e));
    *e=(Presented){state,term,g->presentations};
    g->presentations=e;
    return true;
}

static Truth structural_form(Graph *g, Formula *f, Node *n, Constructor *c,
                             Env *env, size_t depth, size_t stack) {
    Theory *t=&g->o->guest;
    Truth witness=truth(same(f->op,"built"));
    if (!same(c->sort,n->sort)) return negate(witness);
    if (n->head==c && arguments(g,f,n,env,depth,stack)==witness) return witness;
    bool zero=n->head && same(n->head->name,t->bag->unit);
    if (c==t->restriction && has_laws(t,RESTRICT_ZERO) && (zero || has_laws(t,EXTRUDE))) {
        Slot slot=c->args[0];
        const char *type=slot_type(&g->arena,slot,0,NULL);
        Node *body=abstraction(g,type,shift(g,n,0,true));
        if (shows(g,f,n,c,body,NULL,env,depth,stack)) return witness;
    }
    if (c==t->replicate && ((zero && has_laws(t,REPEAT_ZERO)) ||
                            (n->head==c && has_laws(t,REPEAT_TWICE))) &&
        shows(g,f,n,c,n,NULL,env,depth,stack)) return witness;
    if (c==t->action) {
        if (t->identity && shows(g,f,n,c,application(g,t->identity,NULL,0),n,env,depth,stack))
            return witness;
        for (size_t i=0;n->head && i<t->nterms;++i) {
            Constructor *command=t->terms+i;
            if (command->prefix==n->head &&
                shows(g,f,n,c,unary(g,command,n->parts[0]),n->parts[1],env,depth,stack))
                return witness;
        }
    }
    if (c->boundary) {
        /* Normalizing a boundary only moves restrictions in front of it.
         * Move them back when the boundary's key is independent. */
        size_t count=0;
        Node *root=n;
        while (t->restriction && root->head==t->restriction) {
            root=root->parts[0]->parts[0];
            ++count;
        }
        if (root->head!=c) return negate(witness);
        if (count) {
            Node *key=root->parts[0], *inside=root->parts[1];
            for (size_t i=0;i<count;++i) {
                if (uses_index(key,0)) return suspended(g,LIMIT_FORM);
                key=shift(g,key,0,false);
                inside=restrict_name(g,n->parts[0]->sort,inside);
            }
            if (shows(g,f,n,c,key,inside,env,depth,stack)) return witness;
        }
    }
    return suspended(g,LIMIT_FORM);
}

static void presentation_evidence(Graph *g, FILE *out) {
    if (!g->presentations) return;
    fputs(",\"presentations\":[",out);
    for (Presented *p=g->presentations;p;p=p->next) {
        if (p!=g->presentations) fputc(',',out);
        fputs("{\"term\":",out); oslf_json(out,p->state->text);
        fputs(",\"representative\":",out); oslf_json(out,p->term->text);
        fputc('}',out);
    }
    fputc(']',out);
}

/* Spatial formulas observe presentations modulo the declared equations.
 * A raw bag and a process with a parallel unit have different singleton
 * relations. In the latter every p, including 0 and p | q, equals {p}. */
typedef struct Split {
    Node *whole, *left, *right;
    const char *op, *kind, *method;
    size_t tested, cutoff;
    struct Split *next;
} Split;

typedef struct {
    Constructor *op;
    Node **parts;
    size_t count;
} Parts;

static Parts collection_view(Theory *t, Node *n, Collection kind) {
    if (n->head && n->head->element && n->head->kind==kind)
        return (Parts){n->head,n->parts,n->n};
    Constructor *op=collection_at(t,kind,n->sort);
    if (!op || !same(op->sort,n->sort)) return (Parts){0};
    if (n->head && same(n->head->name,op->unit)) return (Parts){op,NULL,0};
    return op->flatten ? (Parts){op,NULL,1} : (Parts){0};
}

static Node *component(Parts parts, Node *whole, size_t i) {
    return parts.parts ? parts.parts[i] : whole;
}

static size_t representative(size_t *parent, size_t i) {
    while (parent[i]!=i) { parent[i]=parent[parent[i]]; i=parent[i]; }
    return i;
}

/* Restricting a name connects precisely the factors that use it. By
 * extrusion, factors outside that component may be placed on either
 * side of the binder. Exchange lets us do this for a whole block.
 * Forget unused indices separately in each resulting component. */
static bool factor(Graph *g, Node *whole, Parts *parts) {
    Theory *t=&g->o->guest;
    if (!parts->op || parts->op!=t->bag || !parts->op->unit ||
        !has_laws(t,EXTRUDE) || whole->head!=t->restriction)
        return true;
    if (!has_laws(t,RESTRICT_ZERO)) return false;
    size_t names=0;
    Node *body=whole;
    while (body->head==t->restriction) {
        ++names;
        body=body->parts[0]->parts[0];
    }
    if (names>1 && !has_laws(t,EXCHANGE)) return false;
    if (body->head!=parts->op) return true;
    size_t n=body->n;
    if (!n || names>g->remaining/n) return false;
    g->remaining-=names*n;
    size_t *parent=ce_alloc(&g->arena,n*sizeof(*parent));
    for (size_t j=0;j<n;++j) parent[j]=j;
    for (size_t i=0;i<names;++i) {
        size_t first=n;
        for (size_t j=0;j<n;++j) if (uses_index(body->parts[j],i)) {
            if (first==n) first=j;
            else parent[representative(parent,j)]=representative(parent,first);
        }
    }
    size_t *sizes=ce_alloc(&g->arena,n*sizeof(*sizes));
    for (size_t j=0;j<n;++j) ++sizes[representative(parent,j)];
    Node ***members=ce_alloc(&g->arena,n*sizeof(*members));
    for (size_t j=0;j<n;++j) if (sizes[j]) {
        if (sizes[j]==n) return true;
        members[j]=ce_alloc(&g->arena,sizes[j]*sizeof(Node *));
        sizes[j]=0;
    }
    for (size_t j=0;j<n;++j) {
        size_t k=representative(parent,j);
        members[k][sizes[k]++]=body->parts[j];
    }
    parts->parts=ce_alloc(&g->arena,n*sizeof(*parts->parts));
    parts->count=0;
    for (size_t j=0;j<n;++j) if (sizes[j]) {
        Node *piece=raw_application(g,parts->op,members[j],sizes[j]);
        for (size_t i=0;i<names;++i)
            piece=restrict_name(g,whole->parts[0]->sort,piece);
        parts->parts[parts->count++]=piece;
    }
    qsort(parts->parts,parts->count,sizeof(*parts->parts),order);
    return !g->incomplete;
}

/* When one side is prescribed, cancellativity leaves at most one
 * complement. This avoids enumerating the powerset for membership and
 * for nested queries that pick several distinct occurrences. */
static Node *prescribed(Graph *g, Constructor *c, Formula *f, bool want) {
    while (plain(f,"not")) { f=f->args[0]; want=!want; }
    if (plain(f,want?"is":"isNot")) return f->targets[0];
    if (!same(f->name,collection_word(c->kind))) return NULL;
    if (plain(f,want?"empty":"nonEmpty")) return application(g,c,NULL,0);
    if (plain(f,want?"single":"everySingle")) {
        Formula *body=f->args[0];
        while (plain(body,"not")) { body=body->args[0]; want=!want; }
        if (plain(body,want?"is":"isNot")) {
            Node *x=body->targets[0];
            if (same(x->sort,c->element)) return unary(g,c,x);
        }
    }
    return NULL;
}

static Node *complement(Graph *g, Node *whole, Parts all, Node *part, Parts sub) {
    if (sub.op!=all.op || sub.count>all.count) return NULL;
    Node **rest=ce_alloc(&g->arena,all.count*sizeof(*rest));
    size_t used=0, matched=0;
    for (size_t i=0;i<all.count;++i) {
        Node *x=component(all,whole,i);
        if (matched<sub.count && x==component(sub,part,matched)) ++matched;
        else rest[used++]=x;
    }
    return matched==sub.count ? application(g,all.op,rest,used) : NULL;
}

static Truth on_partition(Graph *g, Formula *f, Node *a, Node *b,
                          Env *env, size_t depth, size_t stack, Split *entry) {
    bool all=same(f->op,"everySplit");
    ++entry->tested;
    Truth left=evaluate(g,f->args[0],a,env,depth,stack+1);
    if (left==truth(all)) return left;
    Truth right=evaluate(g,f->args[1],b,env,depth,stack+1);
    Truth v=all?either(left,right):both(left,right);
    if (v==truth(!all)) {
        entry->left=a;
        entry->right=b;
    }
    return v;
}

typedef struct {
    Node *element;
    size_t total, digit, last;
    bool shared;
    unsigned covers[3];
} Multiplicity;

/* For the purely spatial fragment, truth stabilizes as the multiplicity
 * of one guarded atom grows. An equality test stabilizes beyond the size
 * of its target. Boolean tests take the larger threshold. A split takes
 * their sum: beyond it at least one side can absorb another occurrence.
 * A modal or recursive test may still find witnesses at finite counts. */
static size_t cutoff(Theory *t, Formula *f, bool *exact) {
    if (plain(f,"top") || plain(f,"bot") || plain(f,"empty") || plain(f,"nonEmpty") ||
        plain(f,"typed") || plain(f,"untyped")) return 1;
    if (plain(f,"is") || plain(f,"isNot")) {
        Node *p=f->targets[0];
        while (t->restriction && p->head==t->restriction) p=p->parts[0]->parts[0];
        return p->head==t->bag ? 1+p->n : 2;
    }
    if (plain(f,"not") || plain(f,"single") || plain(f,"everySingle"))
        return cutoff(t,f->args[0],exact);
    if (plain(f,"and") || plain(f,"or") || plain(f,"split") || plain(f,"everySplit")) {
        size_t a=cutoff(t,f->args[0],exact), b=cutoff(t,f->args[1],exact);
        return (plain(f,"and") || plain(f,"or")) ? (a>b?a:b) : a+b;
    }
    *exact=false;
    return t->demand+1;
}

static size_t contribution(Multiplicity m, bool left, Node **item) {
    *item=m.element;
    if (!m.shared) return left?m.digit:m.total-m.digit;
    if (m.covers[0]) return (m.covers[m.digit] & (left?1u:2u))!=0;
    /* A contracted generator can be on the left, right, or both. An
     * unfolded one may also supply any finite count to the other side. */
    if (m.digit<3) return m.digit==2 || m.digit==(size_t)left;
    if ((m.digit%2==1)==left) {
        *item=m.element->parts[0];
        return (m.digit-1)/2;
    }
    return 1;
}

/* One digit per distinct component. Each linear occurrence goes to
 * exactly one side. There is no machine-word limit on the bag size. */
static Truth split_collection(Graph *g, Formula *f, Node *n, Parts parts, Env *env,
                       size_t depth, size_t stack) {
    Theory *t=&g->o->guest;
    bool all=same(f->op,"everySplit");
    if (!parts.op) return truth(all);
    if (!factor(g,n,&parts) || g->incomplete) return suspended(g,LIMIT_SPLITS);
    Split *record=ce_alloc(&g->arena,sizeof(*record));
    *record=(Split){.whole=n,.op=f->op,.kind=f->name,.method="partitions",.next=g->splits};
    g->splits=record;
    if (parts.op->kind==VECTOR) {
        record->method="cuts";
        size_t start=0, stop=parts.count;
        for (size_t side=0;side<2;++side) {
            Node *fixed=prescribed(g,parts.op,f->args[side],!all);
            if (!fixed) continue;
            Parts view=collection_view(t,fixed,VECTOR);
            if (view.op!=parts.op || view.count>parts.count) return truth(all);
            start=stop=side?parts.count-view.count:view.count;
            break;
        }
        Node **items=parts.parts;
        if (!items) {
            items=ce_alloc(&g->arena,sizeof(*items));
            *items=n;
        }
        Truth answer=truth(all);
        for (size_t cut=start;cut<=stop;++cut) {
            if (g->remaining<=parts.count) { record->method="budget"; return suspended(g,LIMIT_WORK); }
            g->remaining-=parts.count+1;
            Node *x=application(g,parts.op,items,cut);
            Node *y=application(g,parts.op,items+cut,parts.count-cut);
            Truth part=on_partition(g,f,x,y,env,depth,stack,record);
            answer=all?both(answer,part):either(answer,part);
            if (answer==truth(!all)) break;
        }
        return answer;
    }
    size_t len=0;
    bool exact=true, cancel=parts.op->kind!=SET;
    Node *fixed_set[2]={NULL,NULL};
    Parts fixed_parts[2]={{0},{0}};
    size_t cursor[2]={0,0};
    if (parts.op->kind==SET) {
        record->method="coverings";
        for (size_t side=0;side<2;++side) {
            fixed_set[side]=prescribed(g,parts.op,f->args[side],!all);
            if (!fixed_set[side]) continue;
            fixed_parts[side]=collection_view(t,fixed_set[side],SET);
            if (fixed_parts[side].op!=parts.op) return truth(all);
        }
    }
    Multiplicity *counts=ce_alloc(&g->arena,parts.count*sizeof(*counts));
    for (size_t i=0;i<parts.count;++i) {
        Node *x=component(parts,n,i);
        if (!len || counts[len-1].element!=x) counts[len++].element=x;
        Multiplicity *m=&counts[len-1];
        m->last=++m->total;
        if (parts.op->kind==SET) {
            /* A set member may occur on the left, right, or both. */
            unsigned required=0, excluded=0;
            for (size_t side=0;side<2;++side) if (fixed_set[side]) {
                Parts xs=fixed_parts[side];
                if (cursor[side]<xs.count && component(xs,fixed_set[side],cursor[side])==x) {
                    required|=1u<<side;
                    ++cursor[side];
                } else excluded|=1u<<side;
            }
            size_t choices=0;
            for (unsigned mask=1;mask<=3;++mask)
                if ((mask&required)==required && !(mask&excluded)) m->covers[choices++]=mask;
            if (!choices) return truth(all);
            m->shared=true;
            m->last=choices-1;
            continue;
        }
        if (parts.op!=t->bag || !t->replicate || x->head!=t->replicate || !has_laws(t,CONTRACT)) continue;
        m->shared=true;
        m->last=2;
        cancel=false;
        if (has_laws(t,UNFOLD)) {
            size_t l=cutoff(t,f->args[0],&exact), r=cutoff(t,f->args[1],&exact);
            record->cutoff=l>r?l:r;
            record->method=exact?"replication-cutoff":"replication-prefix";
            m->last+=2*record->cutoff;
        }
    }
    for (size_t side=0;side<2;++side)
        if (cursor[side]!=fixed_parts[side].count) return truth(all);
    for (size_t side=0;cancel && side<2;++side) {
        Node *fixed=prescribed(g,parts.op,f->args[side],!all);
        if (!fixed) continue;
        record->method="complement";
        Parts sub=collection_view(t,fixed,parts.op->kind);
        if (!factor(g,fixed,&sub)) return suspended(g,LIMIT_SPLITS);
        Node *rest=complement(g,n,parts,fixed,sub);
        if (!rest) return truth(all);
        return on_partition(g,f,side?rest:fixed,side?fixed:rest,env,depth,stack,record);
    }
    Truth v=truth(all);
    for (;;) {
        size_t cost=1;
        for (size_t i=0;i<len;++i) {
            Multiplicity m=counts[i];
            cost+=m.shared ? (m.digit<3 ? 2 : 1+(m.digit-1)/2) : m.total;
        }
        if (g->remaining<cost) {
            record->method="budget";
            return suspended(g,LIMIT_WORK);
        }
        g->remaining-=cost;
        Node *pieces[2];
        for (size_t k=0;k<2;++k) {
            Node **items=ce_alloc(&g->arena,cost*sizeof(*items));
            size_t size=0;
            for (size_t i=0;i<len;++i) {
                Node *x;
                size_t count=contribution(counts[i],k==0,&x);
                for (size_t j=0;j<count;++j) items[size++]=x;
            }
            pieces[k]=application(g,parts.op,items,size);
        }
        Truth part=on_partition(g,f,pieces[0],pieces[1],env,depth,stack,record);
        v=all?both(v,part):either(v,part);
        if (v==truth(!all)) return v;
        size_t j=0;
        while (j<len && counts[j].digit==counts[j].last) counts[j++].digit=0;
        if (j==len) return exact ? v : suspended(g,LIMIT_REPEAT);
        ++counts[j].digit;
    }
}

static Truth spatial_at(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Parts parts=collection_view(&g->o->guest,n,collection_kind(f->name,true));
    if (same(f->op,"split") || same(f->op,"everySplit"))
        return split_collection(g,f,n,parts,env,depth,stack);
    if (same(f->op,"empty") || same(f->op,"nonEmpty"))
        return truth((parts.op && !parts.count)==same(f->op,"empty"));
    if (same(f->op,"single") || same(f->op,"everySingle")) {
        if (!parts.op || (!parts.op->flatten && parts.count!=1 &&
                          !(parts.op->unit && !parts.count && same(parts.op->sort,parts.op->element))))
            return truth(same(f->op,"everySingle"));
        Node *member=parts.op->flatten || !parts.count ? n : parts.parts[0];
        return evaluate(g,f->args[0],member,env,depth,stack+1);
    }
    fail(g,"no meaning for this formula");
    return OPEN;
}

static Truth spatial(Graph *g, Formula *f, Node *n, Env *env, size_t depth, size_t stack) {
    Truth answer=spatial_at(g,f,n,env,depth,stack);
    if (!g->o->guest.explicit_equations) return answer;
    bool all=same(f->op,"everySplit") || same(f->op,"everySingle") || same(f->op,"nonEmpty");
    if (answer==truth(!all)) return answer;
    Conversion *set=conversions(g,n);
    for (Edge *e=set?set->members.edges:NULL;e && !g->failed;e=e->next) {
        if (e->target==n) continue;
        Truth other=spatial_at(g,f,e->target,env,depth,stack);
        answer=all?both(answer,other):either(answer,other);
        if (answer==truth(!all)) return answer;
    }
    return class_covered(g,n)?answer:suspended(g,LIMIT_EQUATION);
}

static void split_evidence(Graph *g, FILE *out) {
    if (!g->splits) return;
    fputs(",\"splits\":[",out);
    for (Split *s=g->splits;s;s=s->next) {
        if (s!=g->splits) fputc(',',out);
        fputs("{\"term\":",out); oslf_json(out,s->whole->text);
        fprintf(out,",\"operator\":\"%s\",\"kind\":\"%s\",\"method\":\"%s\",\"tested\":%zu",
                s->op,s->kind,s->method,s->tested);
        if (s->cutoff) fprintf(out,",\"cutoff\":%zu",s->cutoff);
        if (s->left) {
            fputs(",\"left\":",out); oslf_json(out,s->left->text);
            fputs(",\"right\":",out); oslf_json(out,s->right->text);
        }
        fputc('}',out);
    }
    fputc(']',out);
}
