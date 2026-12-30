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
    members->program=ce_format(a,"%s%s%s",t->program,g->body_program?g->body_program:"",extra);
    const char *query=ce_format(a,"%s(representatives %s %s)\n",members->program,
        wire_sort(a,t,value->sort),value->text);
    read_listing(g,members,query,false);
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

/* A table names written terms. States are related if one spelling of
 * each of them is in a line. The complement is taken of this answer. */
static Truth related(Graph *g, External *base, Node **args, size_t at, const char *values) {
    if (at==base->arity) {
        if (!g->remaining) return OPEN;
        --g->remaining;
        for (Tuple *row=base->first;row;row=row->next) if (same(row->values,values)) return YES;
        return base->closed?NO:OPEN;
    }
    Truth found=related(g,base,args,at+1,ce_format(&g->arena,"%s %s",values,args[at]->text));
    Conversion *set=found==YES?NULL:conversions(g,args[at]);
    for (Edge *e=set?set->members.edges:NULL;e && found!=YES;e=e->next) if (e->target!=args[at])
        found=either(found,related(g,base,args,at+1,ce_format(&g->arena,"%s %s",values,e->target->text)));
    return found==NO && !class_covered(g,args[at])?OPEN:found;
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
