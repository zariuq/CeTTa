/* At the outermost fixed point
 *   μ X. (P ∨ ◇X)     is reachability of P
 *   ν X. (P ∧ □X)     fails at a reachable violation of P.
 * P may contain other fixed points, but it must be independent of X.
 * A breadth-first visit gives each state the greatest remaining depth.
 * Proof alternatives remain in the listings, including duplicate targets. */
typedef struct Demand {
    struct Discovery *source;
    struct Demand *next;
} Demand;

typedef struct Discovery {
    Node *node;
    struct Discovery *prior, *next;
    Edge *via;
    size_t index, distance;
    struct Discovery *queued;
    Demand *parents;
    size_t children, pending, rank, seen;
    Truth stop;
    bool covered, won;
} Discovery;

static bool mentions_fix(Formula *p, const Formula *fix) {
    if (p->binder) return p->binder==fix;
    if (p->args) for (size_t i=0;i<p->n;++i)
        if (mentions_fix(p->args[i],fix)) return true;
    return false;
}

static Formula *reach_test(Formula *fix, bool nu) {
    Formula *body=fix->args[0];
    if (!plain(body,nu?"and":"or")) return NULL;
    for (size_t i=0;i<2;++i) {
        Formula *advance=body->args[i], *test=body->args[1-i];
        if (plain(advance,nu?"box":"dia") && advance->args[0]->binder==fix &&
            !mentions_fix(test,fix)) return test;
    }
    return NULL;
}

static Discovery *discover(Graph *g, Node *n, Discovery *prior, Edge *via, size_t index) {
    Discovery *d=ce_alloc(&g->arena,sizeof(*d));
    *d=(Discovery){.node=n,.prior=prior,.via=via,.index=index,.distance=prior?prior->distance+1:0};
    n->discovery=d;
    return d;
}

static Truth reachable_test(Graph *g, Node *n, Formula *test, bool nu, size_t depth) {
    Discovery *first=discover(g,n,NULL,NULL,0), *tail=first;
    size_t unknown=SIZE_MAX;
    for (Discovery *d=first;d && !g->failed;d=d->next) {
        if (!g->remaining) return suspended(g,LIMIT_WORK);
        Node *s=d->node;
        size_t k=d->distance;
        Truth result=evaluate(g,test,s,NULL,depth-k,1);
        if (result==truth(!nu)) {
            g->path=d;
            g->counterexample=nu;
            g->shortest=k<=unknown;
            return result;
        }
        if (result==OPEN && k<unknown) unknown=k;
        if (k==depth) {
            if (g->o->guest.simple_effects && s->head && !s->head->redex) {
                g->terminal=s->head->name;
                continue;
            }
            if (k<unknown) unknown=k;
            g->limits|=LIMIT_ROUNDS;
            continue;
        }
        if (!g->remaining) return suspended(g,LIMIT_WORK);
        --g->remaining;
        Listing *l=steps(g,s,false);
        if (!l->complete) {
            if (k+1<unknown) unknown=k+1;
            g->limits|=l->enumerated?LIMIT_STRUCTURE:LIMIT_LISTING;
        }
        size_t index=0;
        for (Edge *e=l->edges;e;e=e->next,++index) {
            if (e->target->discovery) continue;
            tail->next=discover(g,e->target,d,e,index);
            tail=tail->next;
        }
    }
    return unknown==SIZE_MAX ? truth(nu) : OPEN;
}

static void path_evidence(Graph *g, FILE *out) {
    Discovery *d=g->path;
    if (!d) return;
    size_t n=d->distance;
    Discovery **hops=ce_alloc(&g->arena,n*sizeof(*hops));
    while (d->prior) {
        hops[d->distance-1]=d;
        d=d->prior;
    }
    fprintf(out,",\"path\":{\"kind\":\"%s\",\"length\":%zu,\"shortest\":%s,\"start\":",
            g->counterexample?"counterexample":"witness",n,g->shortest?"true":"false");
    oslf_json(out,d->node->text);
    if (g->loop) fprintf(out,",\"loop_to\":%zu",g->loop-1);
    fputs(",\"steps\":[",out);
    for (size_t i=0;i<n;++i) {
        Discovery *hop=hops[i];
        if (i) fputc(',',out);
        fprintf(out,"{\"edge\":%zu,\"rule\":",hop->index);
        oslf_json(out,hop->via->trace.rule);
        fputs(",\"to\":",out);
        oslf_json(out,hop->node->text);
        fputc('}',out);
    }
    fputs("]}",out);
}
