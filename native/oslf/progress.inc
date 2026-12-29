/* Least fixed points for universal progress, and their greatest-fixed-
 * point duals. For example, every maximal path must reach P in
 *     mu X. P or (dia top and box X).
 * Without dia top the property also holds at an unmatched dead end.
 * The test is independent of X, so a positional graph suffices. */
static bool advances(Formula *f, Formula *part, bool nu) {
    return plain(part,nu?"dia":"box") && part->args[0]->binder==f;
}

static bool progress_step(Formula *f, Formula *part, bool nu, bool *require_move) {
    if (advances(f,part,nu)) { *require_move=false; return true; }
    if (!plain(part,nu?"or":"and")) return false;
    for (size_t i=0;i<2;++i) {
        Formula *guard=part->args[1-i];
        if (advances(f,part->args[i],nu) && plain(guard,nu?"box":"dia") &&
            plain(guard->args[0],nu?"bot":"top")) {
            *require_move=true;
            return true;
        }
    }
    return false;
}

static bool progress_test(Formula *f, bool nu, Formula **test, bool *require_move) {
    Formula *body=f->args[0];
    *test=NULL;
    if (progress_step(f,body,nu,require_move)) return true;
    if (!plain(body,nu?"and":"or")) return false;
    for (size_t i=0;i<2;++i) {
        Formula *candidate=body->args[1-i];
        if (progress_step(f,body->args[i],nu,require_move) && !mentions_fix(candidate,f)) {
            *test=candidate;
            return true;
        }
    }
    return false;
}

/* Propagate a lower bound first. Complete, nonempty successor lists
 * suffice as soon as every child has succeeded. For the upper bound
 * allow open tests and unknown moves to succeed. A known bad cycle still
 * refutes the claim, even with other unknown or successful exits. */
static bool propagate(Discovery *first, bool require_move, bool upper) {
    Discovery *queue=NULL, **tail=&queue;
    for (Discovery *d=first;d;d=d->next) {
        d->rank=0;
        d->queued=NULL;
        d->pending=d->children;
        if ((!upper && !d->covered) || (d->covered && require_move && !d->children))
            ++d->pending;
        d->won=d->stop==YES || (upper && d->stop==OPEN) || !d->pending;
        if (d->won) {
            *tail=d;
            tail=&d->queued;
        }
    }
    for (Discovery *d=queue;d;d=d->queued) for (Demand *p=d->parents;p;p=p->next) {
        Discovery *a=p->source;
        if (a->won) continue;
        if (a->rank<=d->rank) a->rank=d->rank+1;
        if (!--a->pending) {
            a->won=true;
            *tail=a;
            tail=&a->queued;
        }
    }
    return first->won;
}

/* An upper-bound failure has either a terminal counterexample or a
 * successor outside the upper bound. Follow such edges until a term
 * repeats. The last edge of a loop points to the earlier occurrence. */
static void failing_path(Graph *g, Discovery *first, bool nu) {
    g->counterexample=!nu;
    g->shortest=false;
    Discovery *path=first;
    while (true) {
        Discovery *d=path->node->discovery;
        if (d->seen) { g->loop=d->seen; break; }
        d->seen=path->distance+1;
        if (!d->children) break;
        size_t index=0;
        Edge *e=d->node->forward.edges;
        while (e && e->target->discovery->won) { ++index; e=e->next; }
        if (!e) { fail(g,"missing progress counterexample"); return; }
        Discovery *hop=ce_alloc(&g->arena,sizeof(*hop));
        *hop=(Discovery){.node=e->target,.prior=path,.via=e,.index=index,.distance=path->distance+1};
        path=hop;
    }
    g->path=path;
}

static Truth progress(Graph *g, Node *root, Formula *test, bool nu, bool require_move, size_t depth) {
    Discovery *first=discover(g,root,NULL,NULL,0), *tail=first;
    for (Discovery *d=first;d && !g->failed;d=d->next) {
        Node *s=d->node;
        if (test) {
            d->stop=evaluate(g,test,s,NULL,depth-d->distance,1);
            if (nu) d->stop=negate(d->stop);
            if (d->stop==YES) continue;
        }
        if (d->distance==depth) {
            if (g->o->guest.simple_effects && s->head && !s->head->redex) {
                d->covered=true;
                g->terminal=s->head->name;
            } else g->limits|=LIMIT_ROUNDS;
            continue;
        }
        if (!g->remaining) return suspended(g,LIMIT_WORK);
        --g->remaining;
        Listing *l=steps(g,s,false);
        d->covered=l->complete;
        if (!l->complete) g->limits|=l->enumerated?LIMIT_STRUCTURE:LIMIT_LISTING;
        for (Edge *e=l->edges;e;e=e->next) {
            if (!g->remaining) return suspended(g,LIMIT_WORK);
            --g->remaining;
            if (!e->target->discovery) {
                tail->next=discover(g,e->target,d,e,d->children);
                tail=tail->next;
            }
            Discovery *child=e->target->discovery;
            Demand *p=ce_alloc(&g->arena,sizeof(*p));
            *p=(Demand){d,child->parents};
            child->parents=p;
            ++d->children;
        }
    }
    if (g->failed) return OPEN;
    if (propagate(first,require_move,false)) {
        g->ranked=first;
        g->require_move=require_move;
        return truth(!nu);
    }
    if (propagate(first,require_move,true)) return OPEN;
    failing_path(g,first,nu);
    return truth(nu);
}

static void rank_evidence(Graph *g, FILE *out) {
    if (!g->ranked) return;
    fprintf(out,",\"progress\":{\"require_move\":%s,\"bound\":%zu,\"ranks\":[",
            g->require_move?"true":"false",g->ranked->rank);
    for (Discovery *d=g->ranked;d;d=d->next) {
        if (d!=g->ranked) fputc(',',out);
        fputs("{\"term\":",out);
        oslf_json(out,d->node->text);
        fprintf(out,",\"rank\":%zu}",d->rank);
    }
    fputs("]}",out);
}
