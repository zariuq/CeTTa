/* A predicate fixes all but one or more like-typed ports of a
 * judgment. Question marks denote the current object. The theorem
 * prover and its scoped hypotheses belong to Transform. */
typedef struct Answer {
    const char *goal, *report;
    Truth truth;
    struct Answer *next;
} Answer;

static Formula *judgment_test(Graph *g, Formula *f, CeAtom *app) {
    Judgment *j=app->len?judgment(&g->o->guest,atom_text(app->items[0])):NULL;
    if (!j || app->len!=j->arity+1) return NULL;
    f->judgment=j;
    f->targets=ce_alloc(&g->arena,j->arity*sizeof(*f->targets));
    for (size_t i=0;i<j->arity;++i) {
        CeAtom *x=app->items[i+1];
        Slot *port=j->ports+i;
        if (x->kind==CE_ATOM_SYMBOL && same(atom_text(x),"?")) {
            if (f->focus && !same_slot(*f->focus,*port)) return NULL;
            f->focus=port;
            continue;
        }
        Node *n=port->levels?read_abstraction(g,x,*port,NULL,NULL,false):
                              read_term(g,x,port->sort,NULL,NULL,false);
        if (!n || n->open) return NULL;
        f->targets[i]=n;
    }
    return f->focus?f:NULL;
}

static Truth question_result(Graph *g, const char *name, const char *report) {
    const char *end=report+strlen(report);
    while (end!=report && end[-1]=='\n') --end;
    const char *last=end;
    while (last!=report && last[-1]!='\n') --last;
    CeAtom *status;
    if (!ce_atom_read(&g->arena,ce_text(&g->arena,(const unsigned char *)last,(size_t)(end-last)),
                      &status,&g->o->error) ||
        !form(status,"queried",2) || !same(atom_text(status->items[1]),name)) {
        fail(g,"missing Transform judgment status");
        return OPEN;
    }
    const char *value=atom_text(status->items[2]);
    if (same(value,"answered")) return YES;
    if (same(value,"refused")) return NO;
    return OPEN;
}

/* Interpret the sorted judgment arguments at a closed subject. Local
 * binders keep their indices. The outermost binder denotes the subject,
 * so a use below d further binders has index d. Rebuild applications
 * with the guest's equations only after supplying this value. */
static Node *claim_value(Graph *g, Node *value, Slot slot, Node *subject, size_t depth) {
    Theory *t=&g->o->guest;
    if (slot.levels) {
        for (size_t i=0;i<slot.levels;++i) {
            if (!value->lambda) return NULL;
            value=value->parts[0];
        }
        Slot body=slot;
        body.levels=0;
        Node *n=claim_value(g,value,body,subject,depth+slot.levels);
        for (size_t i=slot.levels;n && i;--i)
            n=abstraction(g,slot_type(&g->arena,slot,i-1,NULL),n);
        return n;
    }
    if (value->bound) {
        if (value->index==depth) return same(slot.sort,subject->sort)?subject:NULL;
        if (value->index>depth) return NULL;
        return intern(g,(Node){.text=value->text,.sort=slot.sort,.bound=true,
                               .index=value->index,.open=value->index+1});
    }
    if (value->atom)
        return binding_sort(t,slot.sort)?free_name(g,slot.sort,value->atom):NULL;
    if (!value->head) {
        if (!same(slot.sort,t->integer_sort) && !same(slot.sort,t->string_sort)) return NULL;
        const char *text=value->literal?quote(&g->arena,value->literal):value->text;
        return intern(g,(Node){.text=text,.sort=slot.sort});
    }
    Constructor *c=NULL;
    const char *name=value->head->name;
    if (!strncmp(name,"value:",6)) c=constructor(t,name+6);
    else if (!strncmp(name,"values:",7)) c=collection_at(t,value->head->kind,slot.sort);
    if (!c || !same(c->sort,slot.sort) || (!c->element && c->arity!=value->n)) return NULL;
    Node **parts=ce_alloc(&g->arena,value->n*sizeof(*parts));
    for (size_t i=0;i<value->n;++i) {
        Slot p=c->args[c->element?0:i];
        if (c->wrapped) p.sort=c->wrapped->sort;
        parts[i]=claim_value(g,value->parts[i],p,subject,depth);
        if (!parts[i]) return NULL;
    }
    Node *n=application(g,c,parts,value->n);
    return c==t->quotation && n->head==c && n->open?NULL:n;
}

/* Each query graph has its own session. Observations in the same graph
 * share a signature, a work bound and the same closed declarations.
 * Neither a suspended search nor a malformed request proves negation. */
static Truth asks_judgment(Graph *g, Formula *f, Node *subject) {
    if (!same(subject->sort,slot_type(&g->arena,*f->focus,0,NULL))) return NO;
    if (subject->open && (!f->claim || f->claim->open)) return suspended(g,LIMIT_JUDGMENT);
    Judgment *j=f->judgment;
    const char *goal=ce_format(&g->arena,"(%s",j->name);
    for (size_t i=0;i<j->arity;++i) {
        Node *arg=f->claim?claim_value(g,f->claim->parts[i],j->ports[i],subject,0):
                              f->targets[i]?f->targets[i]:subject;
        if (!arg || arg->open) {
            fail(g,"a judgment argument is not a closed value of its port");
            return OPEN;
        }
        goal=ce_format(&g->arena,"%s %s",goal,arg->text);
    }
    goal=ce_format(&g->arena,"%s)",goal);
    for (Answer *a=g->answers;a;a=a->next) if (same(a->goal,goal))
        return a->truth==OPEN?suspended(g,LIMIT_JUDGMENT):a->truth;
    char *data=NULL, *errors=NULL;
    size_t bytes=0, len=0;
    FILE *out=open_memstream(&data,&bytes), *err=open_memstream(&errors,&len);
    int status=1;
    if (out && err) {
        if (!g->session) {
            const char *program=g->o->guest.program;
            const char *profile=ce_format(&g->arena,"budget=%zu",g->work);
            g->session=tcalc_session_open(program,strlen(program),profile,out,err,&status);
        }
        if (g->session) {
            const char *command=ce_format(&g->arena,"(query %s)",goal);
            status=tcalc_session_command(g->session,command,strlen(command),out,err);
        }
    }
    if (out && fclose(out)) status=1;
    if (err && fclose(err)) status=1;
    Truth result=OPEN;
    if (status || !data) fail(g,errors && len?errors:"judgment request failed");
    else {
        result=question_result(g,j->name,data);
        Answer *a=ce_alloc(&g->arena,sizeof(*a));
        *a=(Answer){goal,ce_format(&g->arena,"%s",data),result,g->answers};
        g->answers=a;
    }
    free(data);
    free(errors);
    return result==OPEN?suspended(g,LIMIT_JUDGMENT):result;
}

static void judgment_evidence(Graph *g, FILE *out) {
    if (!g->answers) return;
    fputs(",\"judgment_observations\":[",out);
    for (Answer *a=g->answers;a;a=a->next) {
        if (a!=g->answers) fputc(',',out);
        fputs("{\"goal\":",out); oslf_json(out,a->goal);
        fputs(",\"report\":",out); oslf_json(out,a->report);
        fputc('}',out);
    }
    fputs("]",out);
}
