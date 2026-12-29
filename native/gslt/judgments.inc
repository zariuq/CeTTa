/* The module grammar already distinguishes telescopes, local hypotheses
 * and fresh parameters. Lower them to the shared Transform judgment
 * engine without treating any inference as a term rewrite. */
static bool judgment_row(GsltReader *o, Theory *t, CeTree *row) {
    if (tag(o,row,"JPlain")) row=child(row,0);
    const char *observe=tag(o,row,"JStep")?"~>":tag(o,row,"JPath")?"~>*":tag(o,row,"JEquation")?"=":NULL;
    if (!observe && !tag(o,row,"JInputs") && !tag(o,row,"JOutputs"))
        return ce_error(o->error,row->offset,"unsupported judgment declaration %s",label(o,row));
    const char *name=name_of(o,child(row,0));
    if (!name || judgment(t,name)) return ce_error(o->error,row->offset,"duplicate judgment");
    CeTree *left=child(row,1), *right=row->len==3?child(row,2):NULL;
    Judgment *j=t->judgments+t->njudgments++;
    j->name=name;
    j->inputs=left->len;
    j->arity=left->len+(right?right->len:0);
    CeArena *a=o->arena;
    j->ports=ce_alloc(a,j->arity*sizeof(*j->ports));
    const char *in="", *out="", *types="";
    for (size_t i=0;i<j->arity;++i) {
        CeTree *ty=i<j->inputs?child(left,i):child(right,i-j->inputs);
        if (tag(o,ty,"JSort")) ty=child(ty,0);
        if (!slot_profile(o,t,ty,NULL,j->ports+i)) return false;
        const char **names=i<j->inputs?&in:&out;
        *names=ce_format(a,"%s $p%zu",*names,i);
        types=ce_format(a,"%s %s",types,slot_type(a,j->ports[i],0,t));
    }
    if (observe && (j->inputs!=1 || j->arity!=2 ||
        (same(observe,"=") && !same_slot(j->ports[0],j->ports[1]))))
        return ce_error(o->error,row->offset,"a computed judgment needs two compatible endpoint ports");
    j->observation=observe;
    j->mode=ce_format(a,"(mode %s (in%s) (out%s) (sorts%s)%s)\n",name,in,out,types,
        observe?ce_format(a," (observe %s)",observe):"");
    return true;
}

static const char *inference_variable(Frame *f, CeTree *key, CeTree *type, bool fresh) {
    GsltReader *o=f->o;
    const char *name=name_of(o,key);
    if (!name || (!fresh && lookup(f,name))) {
        ce_error(o->error,key->offset,"duplicate inference parameter in %s",f->rule);
        return NULL;
    }
    Slot *formal=ce_alloc(o->arena,sizeof(*formal));
    if (!slot_profile(o,f->theory,type,NULL,formal)) return NULL;
    /* A fresh variable is local to this premise. Shadowing its source
     * name must leave the outer parameter's wire identity available. */
    const char *token=name;
    for (size_t i=1;;++i) {
        Var *u=f->vars;
        while (u && !same(u->token,token)) u=u->next;
        if (!u) break;
        token=ce_format(o->arena,"%s_%zu",name,i);
    }
    Var *v=ce_alloc(o->arena,sizeof(*v));
    *v=(Var){.name=name,.sort=formal->sort,.formal=formal,.token=token,.bound=true,.next=f->vars};
    f->vars=v;
    return ce_format(o->arena,"($%s %s)",token,slot_type(o->arena,*formal,0,f->theory));
}

/* Binary and ascribed signs are local to the block that declares them.
 * Both notations supply the same ordered arguments as a prefix call. */
typedef struct Sign {
    const char *word;
    Judgment *meaning;
    size_t arity;
    struct Sign *next;
} Sign;

static const char *sign_text(GsltReader *o, CeTree *symbol) {
    if (tag(o,symbol,"JEquivalent")) return "≡";
    if (tag(o,symbol,"JApprox")) return "≈";
    if (tag(o,symbol,"JMember")) return "∈";
    return tag(o,symbol,"JLiteral")?name_of(o,child(symbol,0)):NULL;
}

static Judgment *signed_meaning(Sign *signs, const char *word, size_t arity) {
    for (Sign *s=signs;s;s=s->next) if (s->arity==arity && same(s->word,word)) return s->meaning;
    return NULL;
}

static bool declare_sign(GsltReader *o, Theory *t, CeTree *row, Sign **signs) {
    const char *word=sign_text(o,child(row,1));
    Judgment *j=judgment(t,name_of(o,child(row,0)));
    size_t arity=tag(o,row,"IBinary")?2:3;
    if (!word || !j || j->arity!=arity || signed_meaning(*signs,word,arity))
        return ce_error(o->error,row->offset,"ambiguous or ill-typed judgment notation");
    Sign *s=ce_alloc(o->arena,sizeof(*s));
    *s=(Sign){word,j,arity,*signs};
    *signs=s;
    return true;
}

static const char *premise_name(CeArena *a, const char *name) {
    for (const char *op=(const char *)premise_operators;*op;op+=strlen(op)+1)
        if (same(name,op)) return quote(a,name);
    return name;
}

static const char *inference_call(Frame *f, CeTree *call, Judgment **result, bool negative) {
    GsltReader *o=f->o;
    Judgment *j;
    CeTree *args;
    bool infix=tag(o,call,"JSigned");
    size_t count;
    if (infix) {
        args=child(call,0);
        count=args->len-1;
        j=signed_meaning(f->signs,sign_text(o,child(args,1)),count);
        if (negative && j) {
            for (size_t i=j->inputs;i<count;++i) {
                CeTree *p=child(args,i?i+1:0);
                if (!tag(o,p,"PVar") || !same(name_of(o,child(p,0)),"_")) {
                    ce_error(o->error,p->offset,"expected a place for an absent result");
                    return NULL;
                }
            }
            count=j->inputs;
        }
    } else if (tag(o,call,"JApply")) {
        j=judgment(f->theory,name_of(o,child(call,0)));
        args=child(call,1);
        count=args->len;
    } else {
        ce_error(o->error,call->offset,"expected a judgment call in %s",f->rule);
        return NULL;
    }
    if (!j || (negative?j->inputs:j->arity)!=count) {
        ce_error(o->error,call->offset,"unknown judgment or wrong arity in %s",f->rule);
        return NULL;
    }
    const char *text=ce_format(o->arena,"(%s",result?j->name:premise_name(o->arena,j->name));
    for (size_t i=0;i<count;++i) {
        Term arg;
        CeTree *p=infix?child(args,i?i+1:0):child(child(args,i),0);
        if (!slot_pattern(f,p,NULL,j->ports[i],false,&arg)) return NULL;
        text=ce_format(o->arena,"%s %s",text,arg.text);
    }
    if (result) *result=j;
    return ce_format(o->arena,"%s)",text);
}

static const char *premises(Frame *, CeTree *);

static const char *premise(Frame *f, CeTree *p) {
    GsltReader *o=f->o;
    if (tag(o,p,"JPCall")) return inference_call(f,child(p,0),NULL,false);
    bool step=tag(o,p,"JPStep") || tag(o,p,"JPStepBetween");
    bool path=tag(o,p,"JPPath") || tag(o,p,"JPPathBetween");
    bool apart=tag(o,p,"JPApart");
    if (step || path || apart || tag(o,p,"JPEquation")) {
        Slot left={0}, right={0};
        Term from,to;
        if (!slot_profile(o,f->theory,child(p,0),NULL,&left) ||
            !slot_profile(o,f->theory,child(p,p->len-3),NULL,&right) ||
            !slot_pattern(f,child(p,p->len-2),NULL,left,false,&from) ||
            !slot_pattern(f,child(p,p->len-1),NULL,right,false,&to)) return NULL;
        if (apart) return ce_format(o->arena,"(check (apart %s %s))",from.text,to.text);
        const char *a=slot_type(o->arena,left,0,f->theory), *b=slot_type(o->arena,right,0,f->theory);
        const char *types=same(a,b)?a:ce_format(o->arena,"(sorts %s %s)",a,b);
        return ce_format(o->arena,"(prove %s %s %s %s)",types,from.text,path?"~>*":step?"~>":"=",to.text);
    }
    if (tag(o,p,"JPAbsent") && same(name_of(o,child(p,0)),"not")) {
        const char *call=inference_call(f,child(p,1),NULL,true);
        return call?ce_format(o->arena,"(absent %s)",call):NULL;
    }
    bool both=tag(o,p,"JPFreshWith");
    bool fresh=both || tag(o,p,"JPFresh");
    bool given=both || tag(o,p,"JPWith");
    if ((!fresh && !given) || (fresh && !same(name_of(o,child(p,0)),"fresh")) ||
        (given && !same(name_of(o,child(p,both?3:0)),"with"))) {
        ce_error(o->error,p->offset,"unsupported or malformed premise %s in %s",label(o,p),f->rule);
        return NULL;
    }
    Frame local=*f;
    const char *param=fresh?inference_variable(&local,child(p,1),child(p,2),true):NULL;
    if (fresh && !param) return NULL;
    Judgment *family=NULL;
    const char *hyp=given?inference_call(&local,child(p,both?4:1),&family,false):NULL;
    if (given && !hyp) return NULL;
    if (family && family->observation) {
        ce_error(o->error,p->offset,"a computed judgment cannot be assumed");
        return NULL;
    }
    if (family && !family->assumed) {
        family->assumed=true;
        const char *name=family->name;
        f->theory->families=ce_format(o->arena,"%s(family %s %s)\n",f->theory->families,name,name);
    }
    const char *body=premises(&local,child(p,p->len-1));
    if (!body) return NULL;
    if (both) return ce_format(o->arena,"(fresh %s (with %s%s))",param,hyp,body);
    return ce_format(o->arena,"(%s %s%s)",fresh?"fresh":"with",fresh?param:hyp,body);
}

static const char *premises(Frame *f, CeTree *rows) {
    const char *text="";
    for (size_t i=0;i<rows->len;++i) {
        const char *p=premise(f,child(rows,i));
        if (!p) return NULL;
        text=ce_format(f->o->arena,"%s %s",text,p);
    }
    return text;
}

static bool inference_row(GsltReader *o, Theory *t, CeTree *row, CeTree *head, Sign *signs, size_t block) {
    if (!head && !tag(o,row,"IConditional") && !tag(o,row,"IConclusion"))
        return ce_error(o->error,row->offset,"unsupported inference declaration %s",label(o,row));
    CeTree *params=head?NULL:child(row,1);
    const char *name=head?clause_head(o,head,&params):name_of(o,child(row,0));
    if (!name) return false;
    for (size_t i=0;i<t->ninferences;++i) if (same(name,t->inferences[i].name))
        return ce_error(o->error,row->offset,"duplicate inference %s",name);
    Frame f={.o=o,.theory=t,.rule=name,.inference=true,.signs=signs,.block=block};
    CeTree *ps=head?(tag(o,row,"INamedIf")?child(row,1):NULL):row->len==4?child(row,2):NULL;
    const char *vars="";
    for (size_t i=0;params && i<params->len;++i) {
        CeTree *param=child(params,i);
        const char *v=inference_variable(&f,child(param,0),child(param,1),false);
        if (!v) return false;
        vars=ce_format(o->arena,"%s%s%s",vars,i?" ":" (",v);
    }
    if (*vars) vars=ce_format(o->arena,"%s)",vars);
    const char *needs=ps?premises(&f,ps):"";
    if (!needs) return false;
    Judgment *conclusion;
    const char *result=inference_call(&f,child(row,row->len-1),&conclusion,false);
    if (!result) return false;
    if (conclusion->observation)
        return ce_error(o->error,row->offset,"a computed judgment cannot have an inference");
    const char *token=strpbrk(name," \t\r\n\f\v()\";")?quote(o->arena,name):name;
    const char *line=ce_format(o->arena,"(infer %s%s%s --- %s)\n",token,vars,needs,result);
    t->inferences[t->ninferences++]=(Inference){name,line,conclusion,ps?ps->len:0};
    return true;
}

/* A negative rewrite guard needs exactly the inputs of a declared
 * judgment. Ask the same scoped inference engine for absence, so an
 * unfinished search cannot supply a negative premise. */
static Judgment *absence_guard(GsltReader *o, Theory *t, CeTree *premise) {
    const char *name=name_of(o,child(premise,1));
    Judgment *positive=judgment(t,name);
    if (!same(name_of(o,child(premise,0)),"not") || !positive) {
        ce_error(o->error,premise->offset,"absence needs a declared judgment and its inputs");
        return NULL;
    }
    const char *neg=ce_format(o->arena,"not:%s",name);
    Judgment *j=judgment(t,neg);
    if (j) return j;
    const char *args="", *inputs="", *params="", *sorts="";
    for (size_t i=0;i<positive->inputs;++i) {
        const char *type=slot_type(o->arena,positive->ports[i],0,t);
        inputs=ce_format(o->arena,"%s $p%zu",inputs,i);
        args=ce_format(o->arena,"%s $index%zu",args,i);
        params=ce_format(o->arena,"%s%s($index%zu %s)",params,i?" ":" (",i,type);
        sorts=ce_format(o->arena,"%s %s",sorts,type);
    }
    if (*params) params=ce_format(o->arena,"%s)",params);
    j=&t->judgments[t->njudgments++];
    *j=(Judgment){.name=neg,.ports=positive->ports,.inputs=positive->inputs,.arity=positive->inputs,
        .mode=ce_format(o->arena,"(mode %s (in%s) (out) (sorts%s))\n",neg,inputs,sorts)};
    const char *text=ce_format(o->arena,"(infer %s%s (absent (%s%s)) --- (%s%s))\n",
                               neg,params,premise_name(o->arena,name),args,neg,args);
    t->inferences[t->ninferences++]=(Inference){neg,text,j,1};
    return j;
}

/* A shared input of a member test is offered outside its quantifier.
 * The test itself never exports a binding to the surrounding rule. */
static bool judgment_guard(Frame *f, CeTree *pr, Judgment *j, const char **when) {
    GsltReader *o=f->o;
    CeTree *args=child(pr,pr->len-1);
    if (args->len!=j->arity || same(o->allocate,j->name))
        return ce_error(o->error,pr->offset,"wrong arity or competing providers for %s",j->name);
    const char *types="", *values="";
    for (size_t i=0;i<args->len;++i) {
        Slot port=j->ports[i];
        Term arg;
        f->request=f->members && i<j->inputs && !tag(o,pr,"PrAbsent");
        if (!slot_pattern(f,child(child(args,i),0),NULL,port,i>=j->inputs,&arg)) return false;
        f->request=false;
        types=ce_format(o->arena,"%s %s",types,slot_type(o->arena,port,0,f->theory));
        values=ce_format(o->arena,"%s %s",values,arg.text);
    }
    *when=ce_format(o->arena,"(relation %s (sorts%s)%s)",quote(o->arena,j->name),types,values);
    return true;
}

static bool judgment_signatures(GsltReader *o, Theory *t, const ModuleValue *body) {
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,"BJudgments")) continue;
        CeTree *rows=child(b,0);
        for (size_t k=0;k<rows->len;++k) if (!judgment_row(o,t,child(rows,k))) return false;
    }
    return true;
}

static bool compile_judgments(GsltReader *o, Theory *t, const ModuleValue *body) {
    t->families="";
    /* Generated tests precede the authored modes in the source
     * elaboration. Their positions are observable in derivations. */
    size_t tests=t->ninferences;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,"BInferences")) continue;
        CeTree *rows=child(b,0);
        Sign *signs=NULL;
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (tag(o,row,"IBinary") || tag(o,row,"IAscribed")) {
                if (!declare_sign(o,t,row,&signs)) return false;
                continue;
            }
            CeTree *heads=clause_row(o,row)?child(row,0):NULL;
            for (size_t k=0;k<(heads?heads->len:1);++k)
                if (!inference_row(o,t,row,heads?child(heads,k):NULL,signs,i)) return false;
        }
    }
    /* A declared program always carries its object signature. When an
     * observation has its own vocabulary or relation provider, the caller
     * supplies those declarations while installing the observation. */
    if (!o->declared && !t->njudgments && !t->integer_sort && !t->needs_domains &&
        (t->nequations || t->relations || t->string_sort)) return true;
    const char *carriers="";
    for (size_t i=0;i<t->nsorts;++i) {
        const char *sort=t->sorts[i];
        const char *kind=same(sort,t->string_sort)?"String":same(sort,t->integer_sort)?"Integer":NULL;
        if (kind) carriers=ce_format(o->arena,"%s (%s %s)",carriers,kind,quote(o->arena,sort));
    }
    const char *prologue=ce_format(o->arena,"(object-signature%s)\n",carriers);
    if (*carriers) t->reverse=ce_format(o->arena,"%s%s",t->reverse,prologue);
    size_t bytes=strlen(t->program)+strlen(prologue)+strlen(t->families);
    for (size_t i=0;i<t->njudgments;++i) bytes+=strlen(t->judgments[i].mode);
    for (size_t i=0;i<t->ninferences;++i) bytes+=strlen(t->inferences[i].text);
    char *start=ce_alloc(o->arena,bytes+1), *p=start;
    p=stpcpy(p,t->program);
    p=stpcpy(p,prologue);
    for (size_t i=t->njudgments-tests;i<t->njudgments;++i) p=stpcpy(p,t->judgments[i].mode);
    for (size_t i=0;i<t->njudgments-tests;++i) p=stpcpy(p,t->judgments[i].mode);
    p=stpcpy(p,t->families);
    for (size_t i=0;i<t->ninferences;++i) p=stpcpy(p,t->inferences[i].text);
    t->program=start;
    return true;
}
