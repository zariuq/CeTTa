/* A row is a local judgment. Its premises are references to earlier rows,
 * even for a recursive formula. The binder and its active calls supply the
 * interpretation of a repeated position during replay. Sharing a row never
 * authorizes substituting one lexical environment for another. */
typedef struct {
    size_t *v;
    size_t n, cap;
} ProofNumbers;

typedef struct {
    size_t formula, term, depth;
    Truth answer;
    size_t start, count;
    size_t link;
    bool used;
} ProofRow;

typedef struct Proof {
    Formula **formulas;
    Node **terms;
    size_t nformulas, nterms, fcap, tcap;
    ProofRow *rows;
    size_t nrows, rcap;
    size_t *buckets, slots;
    ProofNumbers stack, children;
    ProofNumbers bases;
    size_t next_basis;
    struct Replay *reading;
} Proof;

static void proof_free(Proof *p) {
    for (size_t i=0;i<p->nformulas;++i) p->formulas[i]->proof_id=0;
    for (size_t i=0;i<p->nterms;++i) p->terms[i]->proof_id=0;
    free(p->formulas);
    free(p->terms);
    free(p->rows);
    free(p->buckets);
    free(p->stack.v);
    free(p->children.v);
    free(p->bases.v);
}

static void proof_append(ProofNumbers *v, size_t x) {
    if (v->n==v->cap) {
        v->cap=v->cap?2*v->cap:8;
        v->v=ce_resize(v->v,v->cap,sizeof(*v->v));
    }
    v->v[v->n++]=x;
}

/* Index each distinct formula occurrence and typed term on its first
 * visit. In a check these are the actual subgoal's syntax and subject.
 * No expression is ever parsed from an untrusted proof. */
static void proof_label(Proof *p, Formula *f, Node *n) {
    if (!f->proof_id) {
        if (p->nformulas==p->fcap) {
            p->fcap=p->fcap?2*p->fcap:8;
            p->formulas=ce_resize(p->formulas,p->fcap,sizeof(*p->formulas));
        }
        p->formulas[p->nformulas++]=f;
        f->proof_id=p->nformulas;
    }
    if (!n->proof_id) {
        if (p->nterms==p->tcap) {
            p->tcap=p->tcap?2*p->tcap:8;
            p->terms=ce_resize(p->terms,p->tcap,sizeof(*p->terms));
        }
        p->terms[p->nterms++]=n;
        n->proof_id=p->nterms;
    }
}

static size_t proof_hash(const ProofRow *r, const ProofNumbers *edges) {
    size_t h=((r->formula*31+r->term)*31+r->depth)*31+r->answer;
    for (size_t i=0;i<r->count;++i) h=h*31+edges->v[r->start+i];
    return h;
}

static void proof_add(Proof *p, ProofRow row) {
    if (p->nrows==p->rcap) {
        p->rcap=p->rcap?2*p->rcap:8;
        p->rows=ce_resize(p->rows,p->rcap,sizeof(*p->rows));
    }
    p->rows[p->nrows++]=row;
}

/* Descendants leave their indices on a stack. On return a single
 * reference replaces them. Only new rows retain a copy of the edges. */
static void proof_record(Proof *p, Formula *f, Node *n, size_t depth, Truth result, size_t start) {
    if (p->nrows==p->slots) {
        p->slots=p->slots?2*p->slots:16;
        p->buckets=ce_resize(p->buckets,p->slots,sizeof(*p->buckets));
        memset(p->buckets,0,p->slots*sizeof(*p->buckets));
        for (size_t j=0;j<p->nrows;++j) {
            ProofRow *r=p->rows+j;
            size_t k=proof_hash(r,&p->children)%p->slots;
            r->link=p->buckets[k];
            p->buckets[k]=j+1;
        }
    }
    ProofRow row={.formula=f->proof_id,.term=n->proof_id,.depth=depth,.answer=result,
                  .start=start,.count=p->stack.n-start};
    size_t k=proof_hash(&row,&p->stack)%p->slots;
    size_t index=p->buckets[k];
    while (index) {
        ProofRow *r=p->rows+index-1;
        if (r->formula==row.formula && r->term==row.term && r->depth==depth &&
            r->answer==result && r->count==row.count &&
            (!r->count || !memcmp(p->children.v+r->start,p->stack.v+start,r->count*sizeof(size_t))))
            break;
        index=r->link;
    }
    if (!index) {
        row.start=p->children.n;
        for (size_t j=start;j<p->stack.n;++j) proof_append(&p->children,p->stack.v[j]);
        row.link=p->buckets[k];
        proof_add(p,row);
        p->buckets[k]=index=p->nrows;
    }
    p->stack.n=start;
    proof_append(&p->stack,index-1);
}

static void proof_tables(const Proof *p, FILE *out) {
    fputs(",\"operators\":[",out);
    for (size_t i=0;i<p->nformulas;++i) {
        if (i) fputc(',',out);
        oslf_json(out,p->formulas[i]->op);
    }
    fputs("],\"terms\":[",out);
    for (size_t i=0;i<p->nterms;++i) {
        if (i) fputc(',',out);
        fputc('[',out);
        oslf_json(out,p->terms[i]->sort);
        fputc(',',out);
        oslf_json(out,p->terms[i]->text);
        fputc(']',out);
    }
    fputs("]}",out);
}

/* Numerical rows direct logical replay. Closed judgment derivations
 * accompany them in the observation table. All names, displayed terms
 * and coverage claims must match the checker's deductions. */
static void print_proof(Graph *g, FILE *out, size_t height, Truth conclusion) {
    Proof *p=g->proof;
    fprintf(out,",\"proof\":{\"format\":\"oslf-proof/1\",\"work\":%zu,\"height\":%zu,\"walk\":[",
            g->work,height);
    if (g->path) {
        size_t length=g->path->distance;
        size_t *path=ce_alloc(&g->arena,length*sizeof(*path));
        for (Discovery *d=g->path;d->prior;d=d->prior) path[d->distance-1]=d->index;
        for (size_t i=0;i<length;++i) fprintf(out,"%s%zu",i?",":"",path[i]);
    }
    fputs("],\"ranks\":[",out);
    for (Discovery *d=g->ranked;d;d=d->next)
        fprintf(out,"%s%zu",d==g->ranked?"":",",d->rank);
    if (p->bases.n) {
        fputs("],\"bases\":[",out);
        for (size_t j=0;j<p->bases.n;++j) fprintf(out,"%s%zu",j?",":"",p->bases.v[j]);
    }
    if (g->selected) fputs("],\"selected\":true,\"nodes\":[",out);
    else fputs("],\"nodes\":[",out);
    for (size_t i=0;i<p->nrows;++i) {
        ProofRow *r=p->rows+i;
        /* An inductive bound may have discharged the outermost obligation
         * after checking its finite premises left it open. */
        Truth answer=i+1==p->nrows?conclusion:r->answer;
        fprintf(out,"%s[%zu,%zu,%zu,%u",i?",":"",r->formula,r->term,r->depth,(unsigned)answer);
        for (size_t j=0;j<r->count;++j) fprintf(out,",%zu",p->children.v[r->start+j]);
        fputc(']',out);
    }
    fputc(']',out);
    proof_tables(p,out);
}
