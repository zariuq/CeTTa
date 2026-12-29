/* Only raw Transform results cross rounds. A new interpretation must
 * recheck the question, apply its own equations, determine coverage,
 * and construct fresh evidence. In particular a verdict or a negative
 * observation is never reused on the strength of a theory name. */
typedef struct Observation {
    const char *request, *report;
    const char *candidate; /* borrowed until the advancing call checks it */
    size_t hash;
    bool complete, inverse, judgment;
    struct Observation *next;
} Observation;

/* Retain positive uses separately from listings. They have a typed
 * source and a derivation, with no assertion about other successors. */
typedef struct OfferedStep {
    const char *sort, *source, *edge;
    bool inverse;
    const struct OfferedStep *next;
} OfferedStep;

typedef struct {
    CeArena arena;
    const char *program[2];
    size_t length[2];
    const char *definitions;
    Observation **table;
    size_t capacity, count;
    const OfferedStep *offers;
    size_t selected_sources;
} Observations;

struct CettaOslfSearch {
    char *query, *term;
    size_t rounds, work;
    Observations saved;
};

typedef struct Advance {
    const Observations *old;
    Observations current;
    bool same_work, propose;
    CettaOslfReuse reuse;
} Advance;

static void save_step(Graph *g, Node *source, bool back, Edge *edge) {
    Listing *listing=back?&source->backward:&source->forward;
    if (!g->advance || !edge || edge->retained || source->open || g->o->guest.explicit_equations ||
        (!listing->complete && !g->selected)) return;
    Observations *keep=&g->advance->current;
    CeArena *a=&keep->arena;
    OfferedStep *step=ce_alloc(a,sizeof(*step));
    *step=(OfferedStep){(char *)ce_cstr(a,source->sort).data,(char *)ce_cstr(a,source->text).data,
                        (char *)ce_cstr(a,edge->proof).data,back,keep->offers};
    keep->offers=step;
    edge->retained=true;
}

static bool remember_program(Graph *g, bool back) {
    Advance *a=g->advance;
    const Observations *old=a->old;
    Observations *next=&a->current;
    bool *changed=back?&a->reuse.inverse_changed:&a->reuse.forward_changed;
    if (!next->program[back]) {
        const char *program=back?g->o->guest.reverse:g->o->guest.program;
        if (!program) return false;
        CeText saved=ce_cstr(&next->arena,program);
        next->program[back]=(char *)saved.data;
        next->length[back]=saved.len;
        *changed=old->program[back] && !same(program,old->program[back]);
    }
    return true;
}

static Observation *remember(Graph *g, bool back, bool judgment, const char *request) {
    Advance *a=g->advance;
    if (!a || !remember_program(g,back)) return NULL;
    const Observations *old=a->old;
    Observations *next=&a->current;
    bool *changed=back?&a->reuse.inverse_changed:&a->reuse.forward_changed;
    /* Store the shared declarations once. The request keeps every
     * per-step input, including a dynamic provider and literal names. */
    if (!judgment) {
        size_t length=next->length[back];
        if (strncmp(request,next->program[back],length)) return NULL;
        request+=length;
    }
    size_t hash=back+2*judgment;
    for (const unsigned char *p=(const unsigned char *)request;*p;++p) hash=hash*31+*p;
    const Observation *found=NULL;
    if (old->capacity && (!*changed || judgment)) {
        for (const Observation *r=old->table[hash%old->capacity];r;r=r->next)
            if (r->hash==hash && r->inverse==back && r->judgment==judgment &&
                (a->same_work || r->complete) && same(r->request,request)) {
                found=r;
                break;
            }
    }
    if (next->count==next->capacity) {
        size_t capacity=next->capacity?next->capacity*2:16;
        Observation **table=ce_alloc(&next->arena,capacity*sizeof(*table));
        for (size_t j=0;j<next->capacity;++j) {
            for (Observation *r=next->table[j], *rest;r;r=rest) {
                rest=r->next;
                size_t k=r->hash%capacity;
                r->next=table[k];
                table[k]=r;
            }
        }
        next->capacity=capacity;
        next->table=table;
    }
    size_t k=hash%next->capacity;
    for (Observation *r=next->table[k];r;r=r->next)
        if (r->hash==hash && r->inverse==back && r->judgment==judgment && same(r->request,request)) return r;
    Observation *r=ce_alloc(&next->arena,sizeof(*r));
    *r=(Observation){.hash=hash,.inverse=back,.judgment=judgment,
        .request=(char *)ce_cstr(&next->arena,request).data,.next=next->table[k]};
    next->table[k]=r;
    ++next->count;
    if (found && !*changed) {
        r->report=(char *)ce_cstr(&next->arena,found->report).data;
        r->complete=found->complete;
        ++a->reuse.reused;
    } else {
        /* A complete positive judgment may still have the same proof.
         * Neither a refusal nor an incomplete search has that property.
         * A changed step program always needs fresh coverage. */
        if (judgment && found && found->complete) r->candidate=found->report;
        ++a->reuse.computed;
    }
    return r;
}

static void remember_result(Graph *g, Observation *r, const char *report, bool complete) {
    if (!r || r->report || g->failed) return;
    r->report=(char *)ce_cstr(&g->advance->current.arena,report).data;
    r->complete=complete;
}
