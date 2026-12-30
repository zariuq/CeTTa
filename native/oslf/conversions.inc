/* A class is a set of representatives with typed paths from one of them.
 * The Transform proof cursor checks the directions, guards and scopes of
 * every path. A partial set can witness equality or a constructor. Only
 * a complete set can be used as a canonical key or exclude a reading. */
typedef struct Conversion {
    Listing members;
    Node *least;
    struct Conversion *next;
} Conversion;

static Conversion *conversions(Graph *g, Node *value) {
    if (value->conversion) return value->conversion;
    Theory *t=&g->o->guest;
    if (!t->explicit_equations || value->open || (value->lambda && !arrow_slot(g,value->sort,NULL)) ||
        !g->remaining || g->failed)
        return NULL;
    --g->remaining;
    CeArena *a=&g->arena;
    Conversion *set=ce_alloc(a,sizeof(*set));
    *set=(Conversion){.members={.equality_source=value},.least=value,.next=g->conversions};
    g->conversions=value->conversion=set;
    Listing *members=&set->members;
    const char *extra="";
    for (Node *n=g->nodes;n;n=n->next)
        if (n->literal && !supplied_literal(t,n->literal))
            extra=ce_format(a,"%s(result-sort %s %s)\n",extra,quote(a,n->literal),quote(a,n->sort));
    members->parameters=extra;
    members->program=g->body_program || *extra?
        ce_format(a,"%s%s%s",t->program,g->body_program?g->body_program:"",extra):t->program;
    read_at(g,members,value,false);
    bool reflexive=false;
    for (Edge *e=members->edges;e;e=e->next) {
        if (e->target==value) reflexive=true;
        if (strcmp(e->target->text,set->least->text)<0) set->least=e->target;
    }
    if (members->complete && !reflexive) fail(g,"a covered conversion class must contain its source");
    if (members->complete) for (Edge *e=members->edges;e;e=e->next) e->target->conversion=set;
    return set;
}

static Node *class_representative(Graph *g, Node *value) {
    Conversion *set=conversions(g,value);
    return set && set->members.complete ? set->least : value;
}

static bool class_covered(Graph *g, Node *value) {
    if (!g->o->guest.explicit_equations) return true;
    Conversion *set=conversions(g,value);
    return set && set->members.complete;
}

/* Transpose the rewrite, keeping both surrounding conversions in the
 * original theory. Always try the actual subject, even if a partial
 * class did not return its reflexive proof. A negative answer needs
 * all spellings and the complete inverse at each of them. */
static void inverse_class(Graph *g, Node *n, Listing *out) {
    Conversion *set=conversions(g,n);
    out->asked=true;
    out->complete=out->enumerated=set && set->members.complete;
    Edge **tail=&out->edges;
    InverseSource **sources=&out->sources;
    size_t count=0;
    Edge *more=set?set->members.edges:NULL;
    if (!out->complete) waiting_for(g,(ObligationSite){.why=LIMIT_EQUATION,.op="before",
                                                       .sort=n->sort,.term=n->text});
    for (Node *subject=n;subject && !g->failed;) {
        if (!g->remaining) {
            out->complete=out->enumerated=false;
            suspended(g,LIMIT_WORK);
            break;
        }
        --g->remaining;
        Listing part={.program=out->program};
        read_at(g,&part,subject,true);
        if (g->failed) return;
        out->complete&=part.complete;
        out->enumerated&=part.enumerated;
        InverseSource *entry=ce_alloc(&g->arena,sizeof(*entry));
        *entry=(InverseSource){.node=subject,.status=part.status};
        *sources=entry;
        sources=&entry->next;
        ++count;
        *tail=part.edges;
        while (*tail) { ++entry->count; tail=&(*tail)->next; }
        while (more && more->target==n) more=more->next;
        subject=more?more->target:NULL;
        if (more) more=more->next;
    }
    out->status=ce_format(&g->arena,"(inverse %s (sources %zu))",out->complete?"complete":"unfinished",count);
}

/* A row witnesses the relation when each column is a spelling of the
 * corresponding argument. Test the supplied rows directly. Enumerating
 * the product of the spelling classes can take exponential space even
 * on an empty table. An unknown column only matters in a possible row. */
static Truth related(Graph *g, const External *base, Node **args, const char *values) {
    if (!g->remaining) return suspended(g,LIMIT_WORK);
    --g->remaining;
    for (const Tuple *row=base->first;row;row=row->next)
        if (same(row->values,values)) return YES;
    Truth found=base->closed?NO:OPEN;
    if (!g->o->guest.explicit_equations) return found;
    for (const Tuple *row=base->first;row && !g->failed;row=row->next) {
        Truth match=YES;
        for (size_t i=0;i<base->arity && match!=NO;++i) {
            if (same(args[i]->text,row->columns[i])) continue;
            Conversion *set=conversions(g,args[i]);
            Truth column=set && set->members.complete?NO:OPEN;
            for (Edge *e=set?set->members.edges:NULL;e;e=e->next)
                if (same(e->target->text,row->columns[i])) { column=YES; break; }
            match=both(match,column);
        }
        if (match==YES) return YES;
        found=either(found,match);
    }
    return found;
}

static Truth term_equality(Graph *g, Node *left, Node *right) {
    if (!left || !right) return suspended(g,LIMIT_DOMAIN);
    if (left==right) return YES;
    if (!g->o->guest.explicit_equations || !same(left->sort,right->sort)) return NO;
    Conversion *a=conversions(g,left);
    if (a) {
        if (a==right->conversion) return YES;
        for (Edge *e=a->members.edges;e;e=e->next) if (e->target==right) return YES;
        if (a->members.complete) return NO;
    }
    Conversion *b=conversions(g,right);
    if (b) {
        if (b==left->conversion) return YES;
        for (Edge *e=b->members.edges;e;e=e->next) if (e->target==left) return YES;
        if (b->members.complete) return NO;
    }
    return waiting_for(g,(ObligationSite){.why=LIMIT_EQUATION,.op="equal",.sort=left->sort,
                                         .term=left->text,.arguments=right->text});
}

static void conversion_evidence(Graph *g, FILE *out) {
    if (!g->conversions) return;
    fputs(",\"conversions\":[",out);
    for (Conversion *set=g->conversions;set;set=set->next) {
        Listing *l=&set->members;
        if (set!=g->conversions) fputc(',',out);
        fputs("{\"sort\":",out); oslf_json(out,l->equality_source->sort);
        fputs(",\"term\":",out); oslf_json(out,l->equality_source->text);
        fputs(",\"status\":",out); oslf_json(out,l->status);
        if (l->complete) { fputs(",\"representative\":",out); oslf_json(out,set->least->text); }
        if (*l->parameters) { fputs(",\"parameters\":",out); oslf_json(out,l->parameters); }
        fputs(",\"claims\":[",out);
        for (Edge *e=l->edges;e;e=e->next) {
            if (e!=l->edges) fputc(',',out);
            oslf_json(out,e->proof);
        }
        fputs("]}",out);
    }
    fputc(']',out);
}
