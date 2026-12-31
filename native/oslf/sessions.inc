static CettaOslfVerdict verdict_of(Truth result) {
    return result==YES?CETTA_OSLF_ESTABLISHED:result==NO?CETTA_OSLF_REFUTED:CETTA_OSLF_SUSPENDED;
}

/* A dead branch and an empty quantifier still have to be well formed.
 * The current subject is known up to the nearest change of state.
 * A later firing can change sorts, so plugging also checks the actual
 * subject at execution. No arbitrary inhabitant of a sort is needed. */
static const char *context_input(const Formula *f, const Node *root) {
    for (const Formula *p=f->parent;p;p=p->parent) {
        if (p->quantifier || same(p->op,"everyOf") || same(p->op,"someOf"))
            return p->index && p->index->parameter?NULL:p->name;
        if (same(p->op,"at")) return p->targets[0]->parameter?NULL:p->targets[0]->sort;
        if (!same(p->op,"not") && !same(p->op,"and") && !same(p->op,"or") &&
            !same(p->op,"mu") && !same(p->op,"nu") && !same(p->op,"value")) return NULL;
    }
    return root->sort;
}

static bool check_contexts(Graph *g, Node *root) {
    for (Formula *f=g->contexts;f;f=f->next_context) {
        /* Checking syntax must not add free names to a queried domain
         * or use any of the search's structural normalization allowance. */
        Graph check={.o=g->o,.parameters=f->scope,.canonical=g->work,.work=g->work};
        Quantifier parameter={.outer=f->scope};
        Node slot={.parameter=&parameter,.sort=context_input(f,root)};
        Hole hole={f->hole,&slot,0};
        bool ok=*f->hole && read_term(&check,f->context,NULL,NULL,&hole,false) &&
                hole.uses==1 && !check.failed;
        ce_arena_free(&check.arena);
        if (!ok) return fail(g,"a context must have one hole at the subject sort");
    }
    return true;
}

static Formula *read_query(Graph *g, const char *query, const char *subject, Node **root) {
    Oslf *o=g->o;
    CeAtom *src=NULL,*raw;
    bool ok=compile_definitions(g) && (!*subject || ce_atom_read(&g->arena,ce_cstr(&g->arena,subject),&src,&o->error)) &&
            ce_atom_read(&g->arena,ce_cstr(&g->arena,query),&raw,&o->error);
    const char *expected=NULL;
    const char *head=ok ? atom_text(raw->len?raw->items[0]:raw) : NULL;
    bool sorted=head && strchr(head,':');
    Formula *q=sorted ? predicate(g,raw,src?&expected:NULL) : NULL;
    if (sorted && !q) ok=fail(g,"ill-sorted generated predicate or unbound variable");
    if (ok && !src && sorted) *root=sentence_root(g);
    else if (ok && !src) q=question(g,raw,root);
    else if (ok) {
        *root=query_subject(g,src,expected);
        if (!*root || (*root)->open) ok=fail(g,"subject is not a closed term of this signature");
        else if (o->guest.control && !same((*root)->sort,o->guest.control->state)) {
            const char *name=NULL;
            for (size_t i=0;i<o->guest.control->count;++i) {
                ControlPort *p=o->guest.control->ports+i;
                if (same((*root)->sort,p->sort)) name=p->run;
            }
            ok=fail(g,name?ce_format(&g->arena,"a selected strategy needs a running state, use (%s TERM)",name):
                           "a selected strategy needs a control state");
        }
        if (ok && !sorted) q=formula(g,raw,NULL,false);
    }
    if (ok && !q) ok=fail(g,"malformed formula, unknown name, ill-typed term or non-positive recursion");
    if (ok && g->contexts) ok=check_contexts(g,*root);
    return ok?q:NULL;
}

static void graph_free(Graph *g) {
    tcalc_session_close(g->session);
    tcalc_session_close(g->checking);
    ce_arena_free(&g->predicate_terms);
    ce_arena_free(&g->arena);
}

static void result_fields(Graph *g, const char *query, const char *subject, Node *root,
                          size_t rounds, Truth result, Invariant proof, FILE *out) {
    Oslf *o=g->o;
    oslf_print_reading(o,out);
    if (g->predicate_sort) { fputs(",\"predicate_sort\":",out); oslf_json(out,g->predicate_sort); }
    fputs(",\"input\":{\"formula\":",out); oslf_json(out,query);
    fputs(",\"subject\":",out); oslf_json(out,subject);
    fputc('}',out);
    fputs(",\"sort\":",out); oslf_json(out,root->sort);
    if (g->incomplete && result==OPEN) fputs(",\"reason\":\"incomplete structural coverage\"",out);
    fprintf(out,",\"rounds\":%zu,\"answer\":\"%s\",\"visits\":%zu",rounds,
            cetta_oslf_verdict(verdict_of(result)),g->visits);
    oslf_print_assumptions(o,out);
    if (result==OPEN) limits(g,out);
    else { path_evidence(g,out); rank_evidence(g,out); }
    print_invariant(out,&o->guest,proof);
    evidence(g,out);
}

static bool check_fields(Graph *g, OslfEvidence *s, const char *query, const char *term, Node *root,
                         size_t depth, Truth v, Invariant proof) {
    char *text=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&text,&bytes);
    if (!out) return fail(g,"cannot open proof display");
    proof_tables(g->proof,out);
    result_fields(g,query,term,root,depth,v,proof,out);
    bool ok=!fclose(out) && display_json(s,text,bytes) && evidence_end(s);
    free(text);
    return ok || fail(g,"the displayed query, answer or observations differ from the checked proof");
}

static CettaOslfVerdict check_record(Graph *g, OslfEvidence *s, const char *query, const char *term,
                                     size_t cap, const size_t *rounds) {
    if (g->o->guest.operations_only) {
        fail(g,"an operation interface needs an interpretation before replay");
        return CETTA_OSLF_ERROR;
    }
    Proof *p=g->proof;
    Replay *r=p->reading;
    const char *header=ce_format(&g->arena,"{\"theory\":%s",quote(&g->arena,g->o->guest.name));
    if (!literal_json(s,header) || !read_proof(s,p,&g->work)) {
        fail(g,"expected a settled answer with a well-formed proof graph");
        return CETTA_OSLF_ERROR;
    }
    if (g->work>cap) { fail(g,"proof requests more work than permitted"); return CETTA_OSLF_ERROR; }
    size_t depth=p->rows[p->nrows-1].depth;
    if (rounds && depth!=*rounds) {
        fail(g,"proof has a different round count");
        return CETTA_OSLF_ERROR;
    }
    g->selected=r->selected;
    if ((g->o->guest.njudgments || g->selected) && !read_receipts(g,*s)) {
        fail(g,"malformed judgment or step evidence");
        return CETTA_OSLF_ERROR;
    }
    g->canonical=g->work;
    Node *root=NULL;
    Formula *f=read_query(g,query,term,&root);
    if (!f) return CETTA_OSLF_ERROR;
    g->remaining=g->work;
    Premises top;
    if (!enter_claim(g,f,root,depth,&top)) return CETTA_OSLF_ERROR;
    Truth v=verify_rule(g,f,root,NULL,depth,0);
    if (g->failed) return CETTA_OSLF_ERROR;
    Invariant proof={0};
    if (r->height) {
        if (v!=OPEN || !g->remaining) {
            fail(g,"unexpected inductive bound");
            return CETTA_OSLF_ERROR;
        }
        v=verify_induction(g,root,f,&proof);
    }
    v=leave_claim(g,top,v);
    if (g->selected && (v!=YES || r->height || r->walk.n || r->ranks.n)) {
        fail(g,"selected steps must establish the question directly");
        return CETTA_OSLF_ERROR;
    }
    if (v==OPEN || g->failed) {
        fail(g,"proof does not settle the query");
        return CETTA_OSLF_ERROR;
    }
    for (size_t i=0;i<p->nrows;++i) if (!p->rows[i].used) {
        fail(g,"unreachable proof row");
        return CETTA_OSLF_ERROR;
    }
    if ((!r->used_walk && r->walk.n) || (!r->used_ranks && r->ranks.n)) {
        fail(g,"unused path or ranking");
        return CETTA_OSLF_ERROR;
    }
    if (p->next_basis!=p->bases.n) {
        fail(g,"unused constructor basis");
        return CETTA_OSLF_ERROR;
    }
    if (g->submitted) {
        fail(g,"unused judgment evidence");
        return CETTA_OSLF_ERROR;
    }
    if (!check_fields(g,s,query,term,root,depth,v,proof)) return CETTA_OSLF_ERROR;
    return verdict_of(v);
}

CettaOslfVerdict oslf_replay(Oslf *o, const char *query, const char *term,
                              const char *data, size_t bytes, size_t work, const size_t *rounds) {
    Replay reader={0};
    Proof certificate={.reading=&reader};
    Graph graph={.o=o,.proof=&certificate,.replay_work=work};
    OslfEvidence source={data,data+bytes};
    CettaOslfVerdict answer=check_record(&graph,&source,query,term,work,rounds);
    proof_free(&certificate);
    free(reader.ranks.v);
    free(reader.walk.v);
    graph_free(&graph);
    return answer;
}

static CettaOslfVerdict round_answer(Oslf *o, const char *query, const char *subject,
                                      size_t rounds, size_t work, Advance *advance, FILE *out) {
    Proof certificate={0};
    Graph graph={.o=o,.work=work,.canonical=work,.proof=out?&certificate:NULL,.advance=advance};
    Graph *g=&graph;
    if (advance && advance->propose) {
        g->selected=true;
        g->offers=advance->old->offers;
    }
    Node *root=NULL;
    Formula *q=read_query(g,query,subject,&root);
    CettaOslfVerdict verdict=CETTA_OSLF_ERROR;
    if (q) {
        g->remaining=work;
        Truth result=o->guest.operations_only?
            waiting_for(g,(ObligationSite){.why=LIMIT_INTERFACE,.op=q->op,.sort=root->sort}):
            evaluate(g,q,root,NULL,rounds,0);
        Invariant proof={0};
        if (result==OPEN && !o->guest.operations_only && !g->selected && !g->failed && !g->incomplete && g->remaining)
            result=induction(g,root,q,&proof);
        bool usable=!g->selected || (result==YES && advance->current.selected_sources &&
            !g->path && !g->ranked && advance->reuse.reused<=advance->old->count+advance->old->selected_sources);
        if (!g->failed && usable) {
            verdict=verdict_of(result);
            if (out) {
                fputs("{\"theory\":",out); oslf_json(out,o->guest.name);
                if (result!=OPEN) print_proof(g,out,proof.pattern.height,result);
                result_fields(g,query,subject,root,rounds,result,proof,out);
            }
        }
    }
    proof_free(&certificate);
    graph_free(g);
    return verdict;
}

CettaOslfSearch *cetta_oslf_search(const char *query, const char *term) {
    if (!query || !term) return NULL;
    CettaOslfSearch *s=calloc(1,sizeof(*s));
    if (s) {
        s->query=strdup(query);
        s->term=strdup(term);
        if (!s->query || !s->term) { cetta_oslf_search_close(s); return NULL; }
    }
    return s;
}

void cetta_oslf_search_close(CettaOslfSearch *search) {
    if (!search) return;
    ce_arena_free(&search->saved.arena);
    free(search->query);
    free(search->term);
    free(search);
}

static Advance begin_round(CettaOslfSearch *s, Oslf *o, size_t work) {
    Advance a={.old=&s->saved,.same_work=work==s->work};
    if (o->definitions.data)
        a.current.definitions=(char *)ce_text(&a.current.arena,o->definitions.data,o->definitions.len).data;
    if (s->work && (s->saved.definitions || a.current.definitions))
        a.reuse.definitions_changed=!same(s->saved.definitions,a.current.definitions);
    return a;
}

/* No graph or authority over a provider survives from a previous call.
 * Reproject retained Transform outputs under the current declarations.
 * This also keeps stale diagnostics from branches no longer visited out
 * of the delivered proof. A failed advance leaves the last cache intact. */
CettaOslfVerdict oslf_advance(CettaOslfSearch *s, Oslf *o, size_t rounds, size_t work,
                               CettaOslfReuse *reuse, FILE *out) {
    if (rounds<s->rounds || work<s->work) {
        ce_error(&o->error,0,"round and work limits must be nondecreasing");
        return CETTA_OSLF_ERROR;
    }
    Advance a=begin_round(s,o,work);
    /* A previous successful diamond supplies a candidate under a
     * changed program. The trial publishes only a complete positive
     * argument. Ordinary search recovers from a stale or insufficient
     * witness with no partial graph or negative premise left over. */
    a.propose=s->saved.offers && !o->guest.explicit_equations &&
        (s->saved.selected_sources || a.reuse.definitions_changed ||
         (s->saved.program[0] && !same(s->saved.program[0],o->guest.program)) ||
         (s->saved.program[1] && !same(s->saved.program[1],o->guest.reverse)));
    CeError before=o->error;
    CettaOslfVerdict status=round_answer(o,s->query,s->term,rounds,work,&a,out);
    if (a.propose && status!=CETTA_OSLF_ESTABLISHED) {
        CettaOslfReuse attempt=a.reuse;
        ce_arena_free(&a.current.arena);
        o->error=before;
        a=begin_round(s,o,work);
        a.reuse.witness_declined=true;
        a.reuse.attempted_steps=attempt.attempted_steps;
        a.reuse.rechecked_steps=attempt.rechecked_steps;
        status=round_answer(o,s->query,s->term,rounds,work,&a,out);
    }
    if (status!=CETTA_OSLF_ERROR && out && (fflush(out) || ferror(out))) {
        ce_error(&o->error,0,"cannot publish round");
        status=CETTA_OSLF_ERROR;
    }
    if (status==CETTA_OSLF_ERROR) {
        ce_arena_free(&a.current.arena);
        return status;
    }
    if (status!=CETTA_OSLF_ESTABLISHED) a.current.offers=NULL;
    a.reuse.dropped=s->saved.count+s->saved.selected_sources-a.reuse.reused;
    ce_arena_free(&s->saved.arena);
    s->saved=a.current;
    s->rounds=rounds;
    s->work=work;
    if (reuse) *reuse=a.reuse;
    return status;
}

CettaOslfVerdict oslf_ask(Oslf *o, const char *query, const char *subject,
                           const size_t *rounds, size_t count, size_t work, FILE *out) {
    if (count==1) return round_answer(o,query,subject,*rounds,work,NULL,out);
    CettaOslfSearch *s=cetta_oslf_search(query,subject);
    if (!s) {
        ce_error(&o->error,0,"cannot allocate search");
        return CETTA_OSLF_ERROR;
    }
    CettaOslfVerdict result=CETTA_OSLF_ERROR;
    for (size_t i=0;i<count;++i) {
        result=oslf_advance(s,o,rounds[i],work,NULL,out);
        if (result==CETTA_OSLF_ERROR) break;
    }
    cetta_oslf_search_close(s);
    return result;
}
