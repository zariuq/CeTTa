/* The module grammar already distinguishes telescopes, local hypotheses
 * and fresh parameters. Lower them to the shared Transform judgment
 * engine without treating any inference as a term rewrite. */
static bool judgment_row(GsltReader *o, Theory *t, CeTree *row) {
    if (tag(o,row,"JPlain") || tag(o,row,"JWritten")) row=child(row,0);
    if (tag(o,row,"JTelescope") || tag(o,row,"JTelescopeOutputs")) return index_judgment(o,t,row);
    if (t->universe && strstr(label(o,row),"Poly")) return scheme_judgment(o,t,row);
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
        else if (tag(o,ty,"JHanded")) {
            if (!(j->ports[i].name=name_of(o,child(ty,0)))) return false;
            t->handed=true;
            ty=child(ty,1);
        }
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

static const char *bind_port(Frame *f, CeTree *key, Slot *formal, bool fresh) {
    GsltReader *o=f->o;
    const char *name=name_of(o,key);
    if (!name || (!fresh && lookup(f,name))) {
        ce_error(o->error,key->offset,"duplicate inference parameter in %s",f->rule);
        return NULL;
    }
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

/* Install inferred declarations in first-use order except where an
 * earlier parameter is required by the type of a later one. Never let
 * a local hypothesis, or a reference to itself, escape in a type. */
static bool ready_type(Frame *f, IndexType *type) {
    if (type->form==INDEX_PORT) {
        for (size_t i=0;i<f->sorts.count;++i)
            if (same(f->parameters[i]->name,type->name)) return true;
        return type->name[0]=='$' && lookup(f,type->name+1);
    }
    for (size_t i=0;i<type->count;++i)
        if (!ready_type(f,type->args[i])) return false;
    return true;
}

static const char *infer_ports(Frame *f, const char *vars) {
    CeArena *a=f->o->arena;
    for (;;) {
        Implicit *chosen=NULL;
        bool left=false;
        for (Implicit *x=f->implicit;x;x=x->next) if (!x->installed) {
            left=true;
            if (ready_type(f,x->type)) { chosen=x; break; }
        }
        if (!left) return vars;
        if (!chosen) return NULL;
        for (size_t i=0;i<f->sorts.count;++i)
            if (same(chosen->name,f->parameters[i]->name+1)) return NULL;
        Slot *formal=ce_alloc(a,sizeof(*formal));
        /* Global arguments are already specialized. Pass an empty
         * substitution so bound references in sections become indices,
         * just as in an explicitly written inference telescope. */
        const char **closed=ce_alloc(a,sizeof(*closed));
        *formal=gslt_instance_slot(a,f->theory,(Slot){.type=chosen->type},closed,NULL);
        const char *v=bind_port(f,chosen->at,formal,false);
        if (!v) return NULL;
        if (chosen->capture) f->vars->inferred=chosen;
        chosen->installed=true;
        vars=ce_format(a,"%s%s%s",vars,*vars?" ":" (",v);
    }
}

static const char *inference_variable(Frame *f, CeTree *key, CeTree *type, bool fresh) {
    Slot *formal=ce_alloc(f->o->arena,sizeof(*formal));
    if (!clause_slot(f,type,formal)) return NULL;
    return bind_port(f,key,formal,fresh);
}

static const char *inference_fields(Frame *f, CeTree *params) {
    GsltReader *o=f->o;
    Slot *fields=ce_alloc(o->arena,params->len*sizeof(*fields));
    IndexScope scope={.o=o,.theory=f->theory,.ports=fields,.judgment=true};
    if (!index_fields(&scope,NULL,params) || !index_domains(o,f->theory,fields,params->len)) {
        ce_error(o->error,params->offset,"ill-sorted inference telescope in %s",f->rule);
        return NULL;
    }
    const char *vars="";
    const char **values=ce_alloc(o->arena,params->len*sizeof(*values));
    for (size_t i=0;i<params->len;++i) {
        CeTree *p=child(params,i);
        if (tag(o,p,"OPSimple")) p=child(p,0);
        fields[i]=gslt_instance_slot(o->arena,f->theory,fields[i],values,NULL);
        const char *v=bind_port(f,child(p,0),fields+i,false);
        if (!v) return NULL;
        values[i]=ce_format(o->arena,"$%s",f->vars->token);
        vars=ce_format(o->arena,"%s%s%s",vars,i?" ":" (",v);
    }
    return vars;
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
    if (!word || !j || j->arity!=arity+prefix_count(j->telescope) || signed_meaning(*signs,word,arity))
        return ce_error(o->error,row->offset,"ambiguous or ill-typed judgment notation");
    Sign *s=ce_alloc(o->arena,sizeof(*s));
    *s=(Sign){word,j,arity,*signs};
    *signs=s;
    return true;
}

#include "handed.inc"

/* A sign on a judgment declaration belongs to the theory. A sign on
 * an inference block is local to that block. Both denote the same
 * ordered typed ports as the corresponding prefix call. */
static bool notation_sign(GsltReader *o, Theory *t, CeTree *row) {
    CeTree *words=child(row,1);
    Judgment *j=judgment(t,name_of(o,child(child(row,0),0)));
    if (t->handed && j && !j->telescope) {
        for (size_t i=0;i<j->arity;++i) if (j->ports[i].name) {
            size_t field=0;
            return (optional_ports(o,j,words,false,&field) && field==j->arity) ||
                   ce_error(o->error,row->offset,"optional fields disagree with the judgment ports");
        }
    }
    bool ascribed=words->len==5 && tag(o,child(words,3),"JColon") && tag(o,child(words,4),"JPlace");
    if ((words->len!=3 && !ascribed) || !tag(o,child(words,0),"JPlace") ||
        !tag(o,child(words,1),"JWord") || !tag(o,child(words,2),"JPlace"))
        return ce_error(o->error,row->offset,"a written call requires its notation reader");
    const char *word=sign_text(o,child(child(words,1),0));
    size_t written=ascribed?3:2;
    if (!j || !word || j->arity!=written+prefix_count(j->telescope) || signed_meaning(t->signs,word,written))
        return ce_error(o->error,row->offset,"ambiguous or ill-typed judgment notation");
    Sign *s=ce_alloc(o->arena,sizeof(*s));
    *s=(Sign){word,j,written,t->signs};
    t->signs=s;
    return true;
}

static const char *premise_name(CeArena *a, const char *name) {
    for (const char *op=(const char *)premise_operators;*op;op+=strlen(op)+1)
        if (same(name,op)) return quote(a,name);
    return name;
}

static Judgment *inference_head(Frame *f, CeTree *call) {
    if (!tag(f->o,call,"JSigned")) return judgment(f->theory,name_of(f->o,child(call,0)));
    CeTree *args=child(call,0);
    if (args->len<2) return NULL;
    return signed_meaning(f->signs,sign_text(f->o,child(args,1)),args->len-1);
}

#include "absence.inc"

static const char *inference_call(Frame *f, CeTree *call, Judgment **result, bool negative) {
    GsltReader *o=f->o;
    Judgment *j;
    CeTree *args;
    bool infix=tag(o,call,"JSigned");
    size_t count;
    if (infix) {
        args=child(call,0);
        count=args->len-1;
        j=inference_head(f,call);
        if (negative && j) {
            for (size_t i=j->inputs-prefix_count(j->telescope);i<count;++i) {
                CeTree *p=child(args,i?i+1:0);
                if (!tag(o,p,"PVar") || !same(name_of(o,child(p,0)),"_")) {
                    ce_error(o->error,p->offset,"expected a place for an absent result");
                    return NULL;
                }
            }
            count=j->inputs-prefix_count(j->telescope);
        }
    } else if (tag(o,call,"JApply") || tag(o,call,"PrQuery") || tag(o,call,"PrNamedQuery")) {
        j=inference_head(f,call);
        args=child(call,1);
        count=args->len;
    } else {
        ce_error(o->error,call->offset,"expected a judgment call in %s",f->rule);
        return NULL;
    }
    size_t hidden=j?prefix_count(j->telescope):0;
    const char **actuals=hidden?sort_actuals(f,call):NULL;
    if (!j || (negative?j->inputs:j->arity)!=count+hidden || (hidden && !actuals)) {
        ce_error(o->error,call->offset,"unknown judgment or wrong arity in %s",f->rule);
        return NULL;
    }
    const char *text=ce_format(o->arena,"(%s",result?j->name:premise_name(o->arena,j->name));
    const char **values=j->telescope?ce_alloc(o->arena,(count+hidden)*sizeof(*values)):NULL;
    for (size_t i=0;i<hidden;++i) {
        values[i]=actuals[i];
        text=ce_format(o->arena,"%s %s",text,values[i]);
    }
    for (size_t i=hidden;i<count+hidden;++i) {
        Term arg;
        size_t k=i-hidden;
        CeTree *p=infix?child(args,k?k+1:0):child(child(args,k),0);
        Slot port=gslt_instance_slot(o->arena,f->theory,j->ports[i],values,NULL);
        if (!slot_pattern(f,p,NULL,port,false,&arg)) return NULL;
        if (values) values[i]=arg.text;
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
    if (step || path) f->theory->judgment_steps=true;
    bool apart=tag(o,p,"JPApart");
    if (step || path || apart || tag(o,p,"JPEquation")) {
        Slot left={0}, right={0};
        Term from,to;
        if (!clause_slot(f,child(p,0),&left) ||
            !clause_slot(f,child(p,p->len-3),&right) ||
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
    if (fresh && f->implicit) {
        Var *v=local.vars;
        RuleBinder *opened=local_binder(&local,v->sort,v->name,NULL);
        opened->token=ce_format(o->arena,"$%s",v->token);
        local.scope=opened;
    }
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
        Frame local=*f;
        const char *end=NULL;
        const char *start=open_question(&local,child(rows,i),&end);
        if (!start) return NULL;
        const char *p=premise(&local,child(rows,i));
        if (!p) return NULL;
        text=ce_format(f->o->arena,"%s %s%s%s",text,start,p,end);
    }
    return text;
}

/* A clause without a label is named by its printed inference. This
 * spelling is observable in derivations. Decline a projection when it
 * requires further notation to reconstruct that name. */
static const char *inference_spelling(GsltReader *o, CeTree *p) {
    CeArena *a=o->arena;
    if (tag(o,p,"JPCall")) return inference_spelling(o,child(p,0));
    if (tag(o,p,"JPAbsent")) {
        const char *inner=inference_spelling(o,child(p,1));
        return inner?ce_format(a,"not %s",inner):NULL;
    }
    if (tag(o,p,"JSigned")) {
        CeTree *call=child(p,0);
        const char *first=inference_spelling(o,child(call,0)), *word=sign_text(o,child(call,1));
        const char *second=inference_spelling(o,child(call,2));
        if (!first || !word || !second) return NULL;
        const char *text=ce_format(a,"%s %s %s",first,word,second);
        if (call->len==3) return text;
        const char *last=inference_spelling(o,child(call,3));
        return last?ce_format(a,"%s : %s",text,last):NULL;
    }
    if (tag(o,p,"PVar")) return name_of(o,child(p,0));
    bool plain=tag(o,p,"PApp"), formal=tag(o,p,"PApplyFormal"), call=tag(o,p,"JApply");
    if (!plain && !formal && !call && !tag(o,p,"PConst") && !tag(o,p,"PCall")) return NULL;
    const char *name=name_of(o,child(p,0));
    if (!name) return NULL;
    CeTree *args=p->len>1?child(p,1):NULL;
    if (!call && !formal && (!args || !args->len)) return plain?name:quote(a,name);
    const char *items="";
    for (size_t i=0;i<args->len;++i) {
        const char *item=inference_spelling(o,child(child(args,i),0));
        if (!item) return NULL;
        items=ce_format(a,"%s%s%s",items,i?", ":"",item);
    }
    return formal?ce_format(a,"?%s[%s]",name,items):
                  ce_format(a,"%s(%s)",call?name:quote(a,name),items);
}

static const char *unnamed_inference(GsltReader *o, CeTree *row) {
    if (row->spelling.len) return (const char *)row->spelling.data;
    const char *text=inference_spelling(o,child(row,row->len-1));
    if (!text || row->len==1) return text;
    CeTree *ps=child(row,0);
    const char *conditions="if ";
    for (size_t i=0;i<ps->len;++i) {
        const char *p=inference_spelling(o,child(ps,i));
        if (!p) return NULL;
        conditions=ce_format(o->arena,"%s%s%s",conditions,i?", ":"",p);
    }
    return ce_format(o->arena,"%s then %s",conditions,text);
}

static void add_inference(GsltReader *o, Theory *t, Inference row) {
    if (t->ninferences==t->inference_capacity) {
        size_t n=t->inference_capacity?2*t->inference_capacity:4;
        Inference *items=ce_alloc(o->arena,n*sizeof(*items));
        if (t->ninferences) memcpy(items,t->inferences,t->ninferences*sizeof(*items));
        t->inferences=items;
        t->inference_capacity=n;
    }
    t->inferences[t->ninferences++]=row;
}

static bool inference_row(GsltReader *o, Theory *t, CeTree *row, CeTree *head, Sign *signs, size_t block,
                          size_t earlier, CarrierReadings *plan) {
    CeTree *origin=row;
    bool indexed=tag(o,row,"ITelescopeConditional") || tag(o,row,"ITelescopeConclusion");
    bool poly=tag(o,row,"IConditionalPoly") || tag(o,row,"IConclusionPoly");
    bool bare=tag(o,row,"IBare") || tag(o,row,"IBareIf");
    if (!head && !indexed && !poly && !bare && !tag(o,row,"IConditional") && !tag(o,row,"IConclusion"))
        return ce_error(o->error,row->offset,"unsupported inference declaration %s",label(o,row));
    CeTree *params=head || bare?NULL:child(row,poly?2:1);
    const char *name=bare?unnamed_inference(o,row):head?clause_head(o,head,&params):name_of(o,child(row,0));
    if (!name) return false;
    for (size_t i=0;i<earlier;++i) if (same(name,t->inferences[i].name))
        return ce_error(o->error,row->offset,"duplicate inference %s",name);
    Frame f={.o=o,.theory=t,.rule=name,.inference=true,.signs=signs,.block=block,.readings=plan};
    CeTree *ps=bare?(row->len==2?child(row,0):NULL):head?(tag(o,row,"INamedIf")?child(row,1):NULL):
        row->len==(poly?5u:4u)?child(row,row->len-2):NULL;
    if (!clause_sorts(&f,head?head:row,params)) return false;
    const char *vars=indexed?inference_fields(&f,params):"";
    if (!vars) return false;
    for (size_t i=0;i<f.sorts.count;++i)
        vars=ce_format(o->arena,"%s%s(%s %s)",vars,i?" ":" (",f.parameters[i]->name,quote(o->arena,t->universe));
    for (size_t i=0;!indexed && params && i<params->len;++i) {
        CeTree *param=child(params,i);
        const char *v=inference_variable(&f,child(param,0),child(param,1),false);
        if (!v) return false;
        vars=ce_format(o->arena,"%s%s%s",vars,*vars?" ":" (",v);
    }
    if (!(row=pass_arguments(&f,row,ps))) return false;
    if (ps) ps=child(row,row->len-2);
    if (!solve_actuals(&f,row,params,ps) || !(vars=infer_ports(&f,vars))) return false;
    if (*vars) vars=ce_format(o->arena,"%s)",vars);
    const char *needs=ps?premises(&f,ps):"";
    if (!needs) return false;
    Judgment *conclusion;
    const char *result=inference_call(&f,child(row,row->len-1),&conclusion,false);
    if (!result) return false;
    if (conclusion->observation)
        return ce_error(o->error,row->offset,"a computed judgment cannot have an inference");
    if (!check_inference_questions(&f,ps,child(row,row->len-1),conclusion)) return false;
    const char *token=strpbrk(name," \t\r\n\f\v()\";")?quote(o->arena,name):name;
    const char *line=ce_format(o->arena,"(infer %s%s%s --- %s)\n",token,vars,needs,result);
    add_inference(o,t,(Inference){.name=name,.text=line,.conclusion=conclusion,.premises=ps?ps->len:0,
                                .origin=origin});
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
    if (j) {
        if (same(j->absence_of,name)) return j;
        ce_error(o->error,premise->offset,"a judgment shadows the absence test for %s",name);
        return NULL;
    }
    const char *args="", *inputs="", *params="", *sorts="";
    const char **actuals=positive->telescope?ce_alloc(o->arena,positive->inputs*sizeof(*actuals)):NULL;
    for (size_t i=0;i<positive->inputs;++i) {
        Slot port=gslt_instance_slot(o->arena,t,positive->ports[i],actuals,NULL);
        const char *type=slot_type(o->arena,port,0,t);
        const char *variable=actuals?ce_format(o->arena,"$%s",port.name):ce_format(o->arena,"$index%zu",i);
        if (actuals) actuals[i]=variable;
        inputs=ce_format(o->arena,"%s $p%zu",inputs,i);
        args=ce_format(o->arena,"%s %s",args,variable);
        params=ce_format(o->arena,"%s%s(%s %s)",params,i?" ":" (",variable,type);
        sorts=ce_format(o->arena,"%s %s",sorts,type);
    }
    if (*params) params=ce_format(o->arena,"%s)",params);
    j=&t->judgments[t->njudgments++];
    *j=(Judgment){.name=neg,.ports=positive->ports,.inputs=positive->inputs,.arity=positive->inputs,.absence_of=name,
        .mode=ce_format(o->arena,"(mode %s (in%s) (out) (sorts%s))\n",neg,inputs,sorts)};
    if (positive->telescope && j->arity) {
        index_mode(o->arena,j);
        j->telescope->hidden=positive->telescope->hidden;
        j->telescope->scheme=positive->telescope->scheme;
    }
    const char *text=ce_format(o->arena,"(infer %s%s (absent (%s%s)) --- (%s%s))\n",
                               neg,params,premise_name(o->arena,name),args,neg,args);
    add_inference(o,t,(Inference){.name=neg,.text=text,.conclusion=j,.premises=1});
    return j;
}

/* A shared input of a member test is offered outside its quantifier.
 * The test itself never exports a binding to the surrounding rule. */
static bool judgment_guard(Frame *f, CeTree *pr, Judgment *j, const char **when) {
    GsltReader *o=f->o;
    CeTree *args=child(pr,pr->len-1);
    size_t hidden=prefix_count(j->telescope);
    const char **actuals=hidden?sort_actuals(f,pr):NULL;
    if (hidden) use_sort_arguments(f,pr,true);
    if (args->len+hidden!=j->arity || same(o->allocate,j->name) || (hidden && !actuals))
        return ce_error(o->error,pr->offset,"wrong arity or competing providers for %s",j->name);
    asks(o,f->theory,NULL,j->absence_of?judgment(f->theory,j->absence_of):j,
         pr,f->rule,j->absence_of!=NULL);
    PremiseView *view=f->guard?f->guard->view:NULL;
    if (view && !j->telescope) {
        view->negative=j->absence_of!=NULL;
        view->relation=view->negative?j->absence_of:j->name;
        view->positive=view->negative?judgment(f->theory,j->absence_of):j;
        view->arity=j->arity;
        view->arguments=ce_alloc(o->arena,j->arity*sizeof(*view->arguments));
    }
    const char *types="", *values="";
    const char **inputs=j->telescope?ce_alloc(o->arena,j->arity*sizeof(*inputs)):NULL;
    for (size_t i=0;i<hidden;++i) {
        inputs[i]=actuals[i];
        types=ce_format(o->arena,"%s %s",types,quote(o->arena,f->theory->universe));
        values=ce_format(o->arena,"%s %s",values,inputs[i]);
    }
    for (size_t i=hidden;i<j->arity;++i) {
        Slot port=gslt_instance_slot(o->arena,f->theory,j->ports[i],inputs,NULL);
        Term arg;
        /* A positive relation can supply a variable on either side of
         * its mode. In a negative premise no missing input is supplied. */
        bool positive=!tag(o,pr,"PrAbsent");
        f->request=i<j->inputs && positive;
        if (!slot_pattern(f,child(child(args,i-hidden),0),NULL,port,positive,&arg)) return false;
        if (view && view->arguments) view->arguments[i]=arg.view;
        f->request=false;
        types=ce_format(o->arena,"%s %s",types,slot_type(o->arena,port,0,f->theory));
        values=ce_format(o->arena,"%s %s",values,arg.text);
        if (inputs) inputs[i]=arg.text;
    }
    *when=ce_format(o->arena,"(relation %s (sorts%s)%s)",quote(o->arena,j->name),types,values);
    if (f->guard && f->theory->control && f->theory->control->graph) {
        f->guard->relation=j;
        f->guard->arguments=values;
    }
    return true;
}

static bool judgment_signatures(GsltReader *o, Theory *t, const ModuleValue *body) {
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,"BJudgments")) continue;
        CeTree *rows=child(b,0);
        for (size_t k=0;k<rows->len;++k) {
            CeTree *row=child(rows,k);
            if (!judgment_row(o,t,row) || (tag(o,row,"JWritten") && !notation_sign(o,t,row))) return false;
        }
    }
    return true;
}

/* A reference to the declarations themselves is kept for guarded inverse
 * rules. Their labels and term strings are arbitrary guest data. */
typedef struct { const char *carriers, *declarations; } JudgmentProgram;

static bool compile_judgments(GsltReader *o, Theory *t, const ModuleValue *body, JudgmentProgram *result) {
    t->families="";
    /* Generated tests precede the authored modes in the source
     * elaboration. Their positions are observable in derivations. */
    size_t tests=t->ninferences;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,"BInferences")) continue;
        CeTree *rows=child(b,0);
        Sign *signs=t->signs;
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (tag(o,row,"IBinary") || tag(o,row,"IAscribed")) {
                if (!declare_sign(o,t,row,&signs)) return false;
                continue;
            }
            CeTree *heads=clause_row(o,row)?child(row,0):NULL;
            for (size_t k=0;k<(heads?heads->len:1);++k) {
                CarrierReadings choices={0};
                size_t earlier=t->ninferences;
                do {
                    if (!inference_row(o,t,row,heads?child(heads,k):NULL,signs,i,earlier,&choices) ||
                        choices.cursor) return false;
                } while (next_reading(&choices));
            }
        }
    }
    for (DerivedLaw *law=t->conversions;law;law=law->next)
        add_inference(o,t,law->reading);
    if (!check_question_order(o,t)) return false;
    /* A declared program always carries its object signature. When an
     * observation has its own vocabulary or relation provider, the caller
     * supplies those declarations while installing the observation. */
    if (!o->declared && !t->explicit_equations && !typed_strings(t) && !t->needs_domains &&
        (t->nequations || t->relations || t->string_sort)) return true;
    const char *carriers="";
    for (size_t i=0;i<t->nsorts;++i) {
        const char *sort=t->sorts[i];
        const char *kind=t->scalar[i];
        if (kind) carriers=ce_format(o->arena,"%s (%s %s)",carriers,kind,quote(o->arena,sort));
        const GsltToken *token=token_at(t,sort);
        if (token) carriers=ce_format(o->arena,"%s (Token %s %s)",carriers,quote(o->arena,sort),token->table);
    }
    const char *prologue=ce_format(o->arena,"(object-signature%s)\n",carriers);
    if (*carriers) result->carriers=prologue;
    size_t bytes=strlen(t->program)+strlen(prologue)+strlen(t->families);
    for (size_t i=0;i<t->njudgments;++i) bytes+=strlen(t->judgments[i].mode);
    for (size_t i=0;i<t->ninferences;++i) bytes+=strlen(t->inferences[i].text);
    char *start=ce_alloc(o->arena,bytes+1), *p=start;
    p=stpcpy(p,t->program);
    result->declarations=p;
    p=stpcpy(p,prologue);
    for (size_t i=t->njudgments-tests;i<t->njudgments;++i) p=stpcpy(p,t->judgments[i].mode);
    for (size_t i=0;i<t->njudgments-tests;++i) p=stpcpy(p,t->judgments[i].mode);
    p=stpcpy(p,t->families);
    for (size_t i=0;i<t->ninferences;++i) p=stpcpy(p,t->inferences[i].text);
    t->program=start;
    return true;
}
