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
    const char **values=j->telescope?ce_alloc(&g->arena,j->arity*sizeof(*values)):NULL;
    for (size_t i=0;i<j->arity;++i) {
        CeAtom *x=app->items[i+1];
        Slot *port=j->ports+i;
        if (x->kind==CE_ATOM_SYMBOL && same(atom_text(x),"?")) {
            if (f->focus && !values && !same_slot(*f->focus,*port)) return NULL;
            f->focus=port;
            if (values) values[i]="$subject";
            continue;
        }
        Slot slot=gslt_instance_slot(&g->arena,&g->o->guest,*port,values,NULL);
        /* A later argument may refer to this question's subject. Read
         * its intrinsic type first and check the dependency at that value. */
        const char *expected=values && strstr(slot.sort,"$subject")?NULL:slot.sort;
        Node *n=slot.levels?read_abstraction(g,x,slot,NULL,NULL,false):
                              read_term(g,x,expected,NULL,NULL,false);
        if (!n || n->open) return NULL;
        f->targets[i]=n;
        if (values) values[i]=index_argument(g,n);
    }
    /* A sentence supplies every port. Only an object predicate may
     * refer to its subject and must name at least one such occurrence. */
    return (f->focus!=NULL)!=same(f->op,"rel")?f:NULL;
}

static CeAtom *last_status(Graph *g, const char *report, const char **position) {
    const char *end=*position;
    while (end!=report && end[-1]=='\n') --end;
    const char *last=end;
    while (last!=report && last[-1]!='\n') --last;
    *position=last;
    CeAtom *status=NULL;
    return end>last && ce_atom_read(&g->arena,ce_text(&g->arena,last,(size_t)(end-last)),
                                   &status,&g->o->error)?status:NULL;
}

static Truth question_result(Graph *g, const char *name, const char *report) {
    const char *end=report+strlen(report);
    CeAtom *status=last_status(g,report,&end);
    const char *limit=NULL;
    if (status && form(status,"limit",1)) {
        limit=atom_text(status->items[1]);
        status=last_status(g,report,&end);
    }
    if (!status || !form(status,"queried",2) || !same(atom_text(status->items[1]),name)) {
        fail(g,"missing Transform judgment status");
        return OPEN;
    }
    const char *value=atom_text(status->items[2]);
    if (same(value,"answered")) return YES;
    if (same(value,"refused")) return NO;
    if (same(value,"incomplete")) {
        unsigned reason=same(limit,"nesting")?LIMIT_STACK:same(limit,"size")?LIMIT_TERM:
                        same(limit,"number")?LIMIT_NUMBER:same(limit,"memory")?LIMIT_MEMORY:LIMIT_WORK;
        return suspended(g,LIMIT_JUDGMENT|reason);
    }
    if (!same(value,"undecided") && !same(value,"stale"))
        fail(g,"unrecognized Transform judgment status");
    return OPEN;
}

/* A generated family sort accepts all its fibres. The converse is not
 * true. Once a field has an index, every use must keep that index. */
static bool fits_value(Theory *t, const char *port, const char *actual) {
    if (!port || !actual) return false;
    if (same(port,actual) || same(port,t->all_objects)) return true;
    Constructor *head=constructor(t,port);
    return gslt_sort_head(head) && head->arity && same(port,family_sort(t,actual));
}

/* The generated value grammar keeps the family. Recheck the indices
 * of each field in the guest telescope, lifting local domains through
 * any intervening binders. Above the locals are an optional subject
 * and the lexical parameters of the surrounding sentence. */
typedef struct {
    Formula *owner;
    Node *subject;
    Scope *locals;
    size_t depth;
} ClaimScope;

static Node *claim_under(Graph *g, Node *value, Slot slot, ClaimScope env) {
    Theory *t=&g->o->guest;
    slot.sort=object_sort(g,slot.sort);
    if (!slot.levels && value->group) {
        const FunctionSort *fn=function_sort(t,slot.sort);
        if (fn && !fn->alias && fn->slot.variadic) slot=fn->slot;
    }
    if (slot.variadic) {
        if (!value->group) return NULL;
        Slot expanded=expanded_block(g,slot,value->index);
        if (!expanded.sort) return NULL;
        Node *body=claim_under(g,value->parts[0],expanded,env);
        return body?binder_block(g,slot_type(&g->arena,slot,0,NULL),value->index,body):NULL;
    }
    if (slot.levels) {
        for (size_t i=0;i<slot.levels;++i) {
            if (!value->lambda || value->group) return NULL;
            Scope *local=ce_alloc(&g->arena,sizeof(*local));
            *local=(Scope){.sort=object_sort(g,slot.domains[i]),.outer=env.locals};
            env.locals=local;
            ++env.depth;
            value=value->parts[0];
        }
        Slot body=slot;
        body.levels=0;
        Node *n=claim_under(g,value,body,env);
        for (size_t i=slot.levels;n && i;--i)
            n=abstraction(g,slot_type(&g->arena,slot,i-1,NULL),n);
        return n;
    }
    if (value->bound) {
        if (value->index==env.depth && env.subject)
            return fits_value(t,slot.sort,env.subject->sort)?env.subject:NULL;
        if (value->index>=env.depth) {
            size_t i=value->index-env.depth;
            if (i<env.owner->inner_binders) return NULL;
            Quantifier *binding=env.owner->scope;
            for (i-=env.owner->inner_binders;i && binding;--i) binding=binding->outer;
            if (!binding) return NULL;
            if (env.subject)
                return binding->value && fits_value(t,slot.sort,binding->value->sort)?binding->value:NULL;
            if (!fits_value(t,slot.sort,binding->sort)) return NULL;
            Node *port=ce_alloc(&g->arena,sizeof(*port));
            *port=(Node){.sort=binding->sort,.parameter=binding};
            return port;
        }
        Scope *local=env.locals;
        for (size_t i=0;i<value->index;++i) local=local->outer;
        const char *actual=gslt_open_indices(&g->arena,t,local->sort,NULL,0,value->index+1);
        if (!fits_value(t,slot.sort,actual)) return NULL;
        return intern(g,(Node){.text=value->text,.sort=actual,.bound=true,
                               .index=value->index,.open=value->index+1});
    }
    if (value->atom)
        return binding_sort(t,slot.sort)?free_name(g,slot.sort,value->atom):NULL;
    if (!value->head) {
        if (!scalar_kind(t,slot.sort) && !token_at(t,slot.sort)) return NULL;
        if ((!typed_strings(t) && same(slot.sort,t->string_sort)) || token_at(t,slot.sort)) {
            CeAtom *literal;
            if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,value->text),&literal,&g->o->error)) return NULL;
            return read_term(g,literal,slot.sort,NULL,NULL,false);
        }
        const char *text=value->literal?quote(&g->arena,value->literal):value->text;
        return intern(g,(Node){.text=text,.sort=slot.sort});
    }
    Constructor *c=NULL;
    const char *name=value->head->name;
    bool inject=!strncmp(name,"inject:",7);
    if (inject || !strncmp(name,"valueAs:",8)) {
        const char *alias=name+(inject?7:8);
        if (value->n!=1) return NULL;
        if (same(slot.sort,t->all_objects)) slot.sort=concrete_sort(t,alias);
        if (!slot.sort || (!same(alias,family_sort(t,slot.sort)) && !same(alias,named_sort(t,slot.sort))))
            return NULL;
        const FunctionSort *function=function_sort(t,slot.sort);
        if (function && !inject) slot=function->slot;
        return claim_under(g,value->parts[0],slot,env);
    }
    if (!strncmp(name,"value:",6)) c=constructor(t,name+6);
    else if (!strncmp(name,"code:",5)) c=sort_operator(t,name+5);
    else if (!strncmp(name,"values:",7)) c=collection_for(g,value->head->kind,slot.sort);
    if (!c || (!c->telescope && !fits_value(t,slot.sort,c->sort)) || (!c->element && c->arity!=value->n))
        return NULL;
    Node **parts=ce_alloc(&g->arena,value->n*sizeof(*parts));
    const char **values=c->telescope?ce_alloc(&g->arena,value->n*sizeof(*values)):NULL;
    for (size_t i=0;i<value->n;++i) {
        Slot p=gslt_instance_slot(&g->arena,t,c->args[c->element?0:i],values,NULL);
        if (c->wrapped) p.sort=c->wrapped->sort;
        parts[i]=claim_under(g,value->parts[i],p,env);
        if (!parts[i]) return NULL;
        if (values) values[i]=index_argument(g,parts[i]);
    }
    Node *n=application(g,c,parts,value->n);
    if (!fits_value(t,slot.sort,n->sort)) return NULL;
    return c==t->quotation && n->head==c && n->open?NULL:n;
}

static Node *claim_value(Graph *g, Node *value, Slot slot, Node *subject, Formula *owner) {
    return claim_under(g,value,slot,(ClaimScope){.subject=subject,.owner=owner});
}

/* The checker always constructs the expected goal from the caller's
 * question. Only the derivation is supplied by the witness. The answer,
 * labels and parent positions are rendered again from the checked root. */
static bool selected_derivation(const char *report, TcText *term) {
    for (const char *line=report;*line;) {
        size_t length=strcspn(line,"\n");
        if (!strncmp(line,"(derivation ",12)) {
            if (term->bytes) return false;
            *term=(TcText){line,length};
        }
        line+=length+(line[length]=='\n');
    }
    return true;
}

static bool submitted_derivation(Graph *g, const char *goal, TcText *term) {
    Answer *item=g->submitted;
    if (!item || !same(item->goal,goal)) return fail(g,"missing judgment or different judgment goal");
    g->submitted=item->next;
    return selected_derivation(item->report,term) || fail(g,"repeated judgment derivation");
}

static int check_derivation(Graph *g, const char *goal, TcText proof, FILE *out, FILE *err) {
    if (!g->checking) {
        int status=1;
        const char *program=g->o->guest.program;
        const char *profile=ce_format(&g->arena,"budget=%zu",g->replay_work?g->replay_work:g->work);
        g->checking=tcalc_session_open(program,strlen(program),profile,out,err,&status);
        if (!g->checking || status) return 1;
    }
    TcVerdict verdict;
    TcSyntaxError error={0};
    if (!tc_session_prove_report(tcalc_session_judgments(g->checking),
            (TcText){goal,strlen(goal)},proof,&verdict,out,&error)) {
        if (g->replay_work) fail(g,error.message[0]?error.message:"cannot read judgment derivation");
        return 1;
    }
    if (verdict!=TC_CHECKED) {
        if (g->replay_work) fail(g,verdict==TC_INCOMPLETE?
            "judgment checking allowance exhausted":"judgment derivation did not check");
        return 1;
    }
    return 0;
}

/* A change of program makes the old proof a proposal. Replay it in
 * the current signature, rechecking even the implicit absence premises.
 * A failure of this attempt requires a fresh query of the new program. */
static void revalidate(Graph *g, Observation *old, const char *goal) {
    TcText proof={0};
    const char *candidate=old->candidate;
    old->candidate=NULL;
    if (!selected_derivation(candidate,&proof) || !proof.bytes) return;
    char *bytes=NULL, *errors=NULL;
    size_t size=0, len=0;
    FILE *out=open_memstream(&bytes,&size), *err=open_memstream(&errors,&len);
    int status=out && err?check_derivation(g,goal,proof,out,err):1;
    if (out && fclose(out)) status=1;
    if (err && fclose(err)) status=1;
    if (!status && size) {
        remember_result(g,old,bytes,true);
        ++g->advance->reuse.reused;
        --g->advance->reuse.computed;
    } else {
        tcalc_session_close(g->checking);
        g->checking=NULL;
    }
    free(bytes);
    free(errors);
}

/* Each query graph has its own session. Observations in the same graph
 * share a signature, a work bound and the same closed declarations.
 * Neither a suspended search nor a malformed request proves negation. */
static Truth asks_goal(Graph *g, Judgment *j, const char *goal) {
    for (Answer *a=g->answers;a;a=a->next) if (same(a->goal,goal)) {
        if (a->truth!=OPEN) return a->truth;
        question_result(g,j->name,a->report);
        return suspended(g,LIMIT_JUDGMENT);
    }
    Observation *saved=remember(g,false,true,goal);
    if (saved && saved->candidate) revalidate(g,saved,goal);
    if (saved && saved->report) {
        Truth result=question_result(g,j->name,saved->report);
        Answer *a=ce_alloc(&g->arena,sizeof(*a));
        *a=(Answer){goal,saved->report,result,g->answers};
        g->answers=a;
        return result==OPEN?suspended(g,LIMIT_JUDGMENT):result;
    }
    TcText proof={0};
    if (g->replay_work && !submitted_derivation(g,goal,&proof)) return OPEN;
    char *data=NULL, *errors=NULL;
    size_t bytes=0, len=0;
    FILE *out=open_memstream(&data,&bytes), *err=open_memstream(&errors,&len);
    int status=1;
    if (out && err && proof.bytes) status=check_derivation(g,goal,proof,out,err);
    else if (out && err) {
        if (!g->session) {
            const char *program=g->o->guest.program;
            const char *profile=ce_format(&g->arena,"budget=%zu",g->work);
            g->session=tcalc_session_open(program,strlen(program),profile,out,err,&status);
            if (g->session && (g->proof || g->advance) &&
                !tc_session_show_selected(tcalc_session_judgments(g->session),true))
                fail(g,"cannot observe the selected derivation");
        }
        if (g->session) {
            const char *command=ce_format(&g->arena,"(query %s)",goal);
            status=tcalc_session_command(g->session,command,strlen(command),out,err);
        }
    }
    if (out && fclose(out)) status=1;
    if (err && fclose(err)) status=1;
    Truth result=OPEN;
    if (status || !data) {
        if (!g->failed) fail(g,errors && len?errors:"judgment request failed");
    }
    else {
        result=question_result(g,j->name,data);
        if (result==YES && g->replay_work && !proof.bytes) {
            fail(g,"missing judgment derivation");
            result=OPEN;
        }
        remember_result(g,saved,data,result!=OPEN);
        Answer *a=ce_alloc(&g->arena,sizeof(*a));
        *a=(Answer){goal,ce_format(&g->arena,"%s",data),result,g->answers};
        g->answers=a;
    }
    free(data);
    free(errors);
    return result==OPEN?suspended(g,LIMIT_JUDGMENT):result;
}

/* An argument is a class of terms that the declared equations connect.
 * The judgment holds of the classes if it holds of one spelling of each.
 * Without a whole class a failure at the known ones proves nothing. */
static Truth asks_spellings(Graph *g, Judgment *j, Node **args, size_t at, const char *goal) {
    if (g->failed || !g->remaining) return suspended(g,LIMIT_WORK|LIMIT_JUDGMENT);
    if (at==j->arity) {
        --g->remaining;
        return asks_goal(g,j,ce_format(&g->arena,"%s)",goal));
    }
    /* Reflexivity needs no enumeration. A written proof is usable even
     * when conversion search cannot enumerate the whole class. */
    Truth found=asks_spellings(g,j,args,at+1,ce_format(&g->arena,"%s %s",goal,args[at]->text));
    if (found==YES || g->failed) return found;
    Conversion *set=conversions(g,args[at]);
    if (!set || !set->members.complete) found=OPEN;
    for (Edge *e=set?set->members.edges:NULL;e && !g->failed;e=e->next) {
        if (e->target==args[at]) continue;
        if (!g->remaining) return suspended(g,LIMIT_WORK|LIMIT_JUDGMENT);
        Truth truth=asks_spellings(g,j,args,at+1,ce_format(&g->arena,"%s %s",goal,e->target->text));
        if (truth==YES) return YES;
        if (truth==OPEN) found=OPEN;
    }
    return found==OPEN?suspended(g,LIMIT_EQUATION|LIMIT_JUDGMENT):found;
}

static Truth asks_judgment(Graph *g, Formula *f, Node *subject) {
    Judgment *j=f->judgment;
    if (f->focus && !j->telescope &&
        !fits_value(&g->o->guest,slot_type(&g->arena,*f->focus,0,NULL),subject->sort)) return NO;
    if (subject->open && (!f->claim || f->claim->open)) return suspended(g,LIMIT_JUDGMENT);
    const char **values=j->telescope?ce_alloc(&g->arena,j->arity*sizeof(*values)):NULL;
    const char *goal=ce_format(&g->arena,"(%s",j->name);
    Node **args=ce_alloc(&g->arena,j->arity*sizeof(*args));
    for (size_t i=0;i<j->arity;++i) {
        Slot port=gslt_instance_slot(&g->arena,&g->o->guest,j->ports[i],values,NULL);
        Node *arg=f->claim?claim_value(g,f->claim->parts[i],port,subject,f):
                              f->targets[i]?instance(g,f->targets[i]):subject;
        if (!arg && f->claim && g->o->guest.indexed) return NO;
        if (!arg || arg->open) {
            fail(g,"a judgment argument is not a closed value of its port");
            return OPEN;
        }
        if (values) {
            const char *expected=object_sort(g,slot_type(&g->arena,port,0,NULL));
            /* A section can depend on a law variable in its type
             * alone. The closed identity has exactly the same body at
             * every instantiation. Check that body in the new domain. */
            if (!same(arg->sort,expected) && !f->claim && f->targets[i] && f->scope &&
                port.levels && arg->lambda) {
                CeAtom *body=NULL;
                if (!ce_atom_read(&g->arena,ce_cstr(&g->arena,arg->text),&body,&g->o->error)) return NO;
                arg=read_abstraction(g,body,port,NULL,NULL,true);
            }
            if (!arg || !same(arg->sort,expected)) return NO;
            values[i]=arg->text;
        }
        args[i]=arg;
        goal=ce_format(&g->arena,"%s %s",goal,arg->text);
    }
    if (g->o->guest.explicit_equations && !values) return asks_spellings(g,j,args,0,ce_format(&g->arena,"(%s",j->name));
    Truth truth=asks_goal(g,j,ce_format(&g->arena,"%s)",goal));
    /* Another spelling of an index changes the sorts after it. Those
     * goals are not asked, so a failure here is no refutation. */
    if (truth==NO && g->o->guest.explicit_equations) return suspended(g,LIMIT_EQUATION|LIMIT_JUDGMENT);
    return truth;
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
