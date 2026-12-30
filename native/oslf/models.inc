/* Interpret an ordinary declared algebra in a separately supplied model.
 * A constructor can be represented by a total, single-valued graph.
 * No equation of the source is installed in the target. An object of the
 * source sort denotes a class of the mapped sort, including in arguments. */
typedef struct OperatorMap {
    Constructor *head;
    const char *to;
    bool graph;
    struct OperatorMap *next;
} OperatorMap;

typedef struct ModelLet {
    const char *name, *sort;
    CeAtom *require;
    struct ModelLet *previous;
} ModelLet;

typedef struct {
    CeArena *arena;
    Theory *source, *target;
    CeAtom *sorts, *operators, *judgments;
    OperatorMap *maps;
    size_t names;
    ModelLet *variables;
} Model;

static CeAtom *word(CeArena *a, const char *text) {
    return ce_atom_new(a,CE_ATOM_TEXT,ce_cstr(a,text),0);
}

static CeAtom *pair_call(CeArena *a, const char *op, CeAtom *left, CeAtom *right) {
    CeAtom *p=law_call(a,op,2);
    p->items[1]=left; p->items[2]=right;
    return p;
}

static CeAtom *object_reference(CeArena *a, const char *name) {
    CeAtom *p=law_call(a,"var",1);
    p->items[1]=law_symbol(a,name);
    return p;
}

static const char *object_key(CeArena *a, size_t i) {
    return ce_format(a,"x%zu",i);
}

static CeAtom *bound_law(CeArena *a, const char *op, const char *name, const char *sort, CeAtom *body) {
    CeAtom *p=law_call(a,op,3);
    p->items[1]=law_symbol(a,name);
    p->items[2]=word(a,sort);
    p->items[3]=body;
    return p;
}

static CeAtom *lookup_map(CeAtom *entries, const char *key) {
    for (size_t i=1;entries && i<entries->len;++i)
        if (same(atom_text(entries->items[i]->items[0]),key)) return entries->items[i]->items[1];
    return NULL;
}

static const char *image_sort(Model *m, const char *sort) {
    CeAtom *to=lookup_map(m->sorts,sort);
    return to?atom_text(to):sort;
}

/* Source names must be real and unique. Target names are checked in
 * their corresponding component of the signature. */
static bool maps_valid(Model *m, CeAtom *entries, const char *kind) {
    if (!entries || !entries->len || !same(atom_text(entries->items[0]),kind)) return false;
    bool sorts=same(kind,"sorts"), predicates=same(kind,"judgments");
    for (size_t i=1;i<entries->len;++i) {
        CeAtom *p=entries->items[i];
        if (p->len!=2) return false;
        const char *key=atom_text(p->items[0]);
        if (!key) return false;
        if (predicates) {
            Judgment *j=judgment(m->source,key);
            if ((!j && !relation_named(m->source,key)) || (j && j->absence_of)) return false;
        } else if (sorts?!known_sort(m->source,key):!constructor(m->source,key)) return false;
        for (size_t j=1;j<i;++j) if (same(key,atom_text(entries->items[j]->items[0]))) return false;
        if (!atom_text(p->items[1]) && (sorts || predicates || !form(p->items[1],"graph",1))) return false;
    }
    return true;
}

static const char *predicate_image(Model *m, const char *name) {
    CeAtom *to=lookup_map(m->judgments,name);
    return to?atom_text(to):name;
}

static bool maps_slot(Model *m, Slot source, Slot target) {
    if (source.levels!=target.levels || source.variadic!=target.variadic ||
        !same(image_sort(m,source.sort),target.sort)) return false;
    for (size_t i=0;i<source.levels;++i)
        if (!same(image_sort(m,source.domains[i]),target.domains[i])) return false;
    return true;
}

/* A premise is a predicate on all of its arguments. The source and
 * target can compute it in different modes. Its full signature must
 * agree after interpreting the sorts. */
static bool check_predicate(Model *m, const char *name, Judgment *j, External *r) {
    const char *to=predicate_image(m,name);
    Judgment *image=judgment(m->target,to);
    External *table=relation_named(m->target,to);
    size_t n=j?j->arity:r->arity;
    if ((!image && !table) || (image?image->arity:table->arity)!=n ||
        (j && j->telescope) || (image && (image->absence_of || image->telescope))) return false;
    for (size_t i=0;i<n;++i) {
        Slot from=j?j->ports[i]:(Slot){.sort=r->sorts[i]};
        Slot at=image?image->ports[i]:(Slot){.sort=table->sorts[i]};
        if (!maps_slot(m,from,at)) return false;
    }
    return true;
}

static bool operation_image(Model *m, Constructor *c) {
    Theory *target=m->target;
    CeAtom *to=lookup_map(m->operators,c->name);
    bool graph=form(to,"graph",1);
    const char *name=to?atom_text(graph?to->items[1]:to):c->name;
    if (!name || c->telescope || (graph && (c->element || c->wrapped))) return false;
    Judgment *j=graph?judgment(target,name):NULL;
    External *table=graph && !j?relation_named(target,name):NULL;
    Constructor *image=graph?NULL:constructor(target,name);
    if (image && (image->arity!=c->arity || image->kind!=c->kind || image->telescope ||
                  (c->flatten && !image->flatten) || !!image->wrapped!=!!c->wrapped ||
                  (c->wrapped && c->wrapped->kind!=image->wrapped->kind) ||
                  !same(image->sort,image_sort(m,c->sort)))) return false;
    if (image && c->unit) {
        CeAtom *unit=lookup_map(m->operators,c->unit);
        if (!same(image->unit,unit?atom_text(unit):c->unit)) return false;
    }
    if (!image && !j && !table) return false;
    if (graph && (j?j->arity:table->arity)!=c->arity+1) return false;
    for (size_t k=0;k<c->arity+graph;++k) {
        Slot *field=k<c->arity?c->args+k:NULL;
        Slot *at=image?image->args+k:j?j->ports+k:NULL;
        if (graph && field && field->levels) return false;
        if (!maps_slot(m,field?*field:(Slot){.sort=c->sort},at?*at:(Slot){.sort=table->sorts[k]})) return false;
    }
    OperatorMap *map=ce_alloc(m->arena,sizeof(*map));
    *map=(OperatorMap){c,name,graph,m->maps};
    m->maps=map;
    return true;
}

static OperatorMap *operation(Model *m, Constructor *c) {
    for (OperatorMap *p=m->maps;p;p=p->next) if (p->head==c) return p;
    return NULL;
}

/* A graph is observed through its own typed judgment or the supplied
 * relation table. A missing row on an open table remains undecided. */
static CeAtom *graph_call(Model *m, OperatorMap *op, CeAtom **args, CeAtom *result) {
    CeArena *a=m->arena;
    size_t n=op->head->arity;
    CeAtom *p=law_call(a,"rel",n+2);
    p->items[1]=word(a,op->to);
    for (size_t i=0;i<n;++i) p->items[i+2]=args[i];
    p->items[p->len-1]=result;
    return p;
}

static CeAtom *function_law(Model *m, OperatorMap *op) {
    CeArena *a=m->arena;
    size_t n=op->head->arity;
    CeAtom **args=ce_alloc(a,n*sizeof(*args));
    for (size_t i=0;i<n;++i) args[i]=object_reference(a,object_key(a,i+1));
    const char *out=image_sort(m,op->head->sort);
    CeAtom *test=graph_call(m,op,args,object_reference(a,"out"));
    CeAtom *exists=bound_law(a,"exists","out",out,test);
    CeAtom *two=law_call(a,"countOf",4);
    two->items[1]=law_symbol(a,"2"); two->items[2]=law_symbol(a,"out");
    two->items[3]=word(a,out); two->items[4]=test;
    CeAtom *unique=law_call(a,"not",1);
    unique->items[1]=two;
    CeAtom *law=pair_call(a,"and",exists,unique);
    for (size_t i=n;i;--i)
        law=bound_law(a,"forall",object_key(a,i),image_sort(m,op->head->args[i-1].sort),law);
    return law;
}

/* A bound index is relative to its field. Model variables denote
 * closed values. Substituting one under any number of binders therefore
 * leaves every bound occurrence in its original position. */
static CeAtom *image_term(Model *, RuleView *, size_t);

static CeAtom *field_term(Model *m, RuleView *view, Slot slot, size_t depth) {
    if (slot.variadic) return NULL;
    CeAtom *p=image_term(m,view,depth+slot.levels);
    for (size_t i=0;p && i<slot.levels;++i) {
        CeAtom *body=law_call(m->arena,"lam",1);
        body->items[1]=p;
        p=body;
    }
    return p;
}

static CeAtom *image_term(Model *m, RuleView *view, size_t depth) {
    CeArena *a=m->arena;
    if (!view) return NULL;
    if (view->local) {
        if (view->local>depth) return NULL;
        CeAtom *v=law_call(a,"bvar",1);
        v->items[1]=law_symbol(a,ce_format(a,"%zu",view->local-1));
        return v;
    }
    if (view->port) return object_reference(a,object_key(a,view->port));
    Constructor *head=view->head;
    if (!head || head->telescope || (!head->element && view->arity!=head->arity)) return NULL;
    OperatorMap *map=operation(m,head);
    CeAtom **args=ce_alloc(a,view->arity*sizeof(*args));
    for (size_t i=0;i<view->arity;++i) {
        args[i]=field_term(m,view->parts[i],head->args[head->element?0:i],depth);
        if (!args[i]) return NULL;
    }
    if (!map || !map->graph) {
        CeAtom *term=ce_atom_new(a,CE_ATOM_LIST,(CeText){0},view->arity+1);
        term->items[0]=head->structural?law_symbol(a,collection_word(head->kind)):
                                         word(a,map?map->to:head->name);
        for (size_t i=0;i<view->arity;++i) term->items[i+1]=args[i];
        return term;
    }
    /* A graph result below a binder cannot escape to an outer
     * existential. It would require an interpretation of sections. */
    if (depth) return NULL;
    const char *name=ce_format(a,"result%zu",++m->names);
    CeAtom *result=object_reference(a,name);
    ModelLet *local=ce_alloc(a,sizeof(*local));
    *local=(ModelLet){name,image_sort(m,head->sort),graph_call(m,map,args,result),m->variables};
    m->variables=local;
    return result;
}

static CeAtom *opposite(CeArena *a, CeAtom *proposition) {
    CeAtom *p=law_call(a,"not",1);
    p->items[1]=proposition;
    return p;
}

/* Non-membership denies every output at the supplied input. The
 * quantifier stays inside the negation even for an empty codomain. */
static CeAtom *condition_law(Model *m, PremiseView *view) {
    CeArena *a=m->arena;
    if (view->transition) {
        CeAtom *left=image_term(m,view->left,0), *right=image_term(m,view->right,0);
        if (!left || !right) return NULL;
        bool step=same(view->transition,"step");
        CeAtom *test=law_call(a,step?"is":"reach",1);
        test->items[1]=right;
        if (step) {
            CeAtom *dia=law_call(a,"dia",1);
            dia->items[1]=test;
            test=dia;
        }
        return pair_call(a,"at",left,test);
    }
    if (!view->relation) return NULL;
    Judgment *j=view->positive;
    size_t width=j?j->arity:view->arity;
    if (width<view->arity) return NULL;
    CeAtom *p=law_call(a,"rel",width+1);
    p->items[1]=word(a,predicate_image(m,view->relation));
    for (size_t i=0;i<view->arity;++i) {
        Slot slot=j?j->ports[i]:(Slot){0};
        p->items[i+2]=field_term(m,view->arguments[i],slot,0);
        if (!p->items[i+2]) return NULL;
    }
    CeAtom *claim=p;
    for (size_t i=width;i-->view->arity;) {
        if (!view->negative || !j || j->ports[i].levels) return NULL;
        const char *name=ce_format(a,"answer%zu",i);
        p->items[i+2]=object_reference(a,name);
        claim=bound_law(a,"exists",name,image_sort(m,j->ports[i].sort),claim);
    }
    return view->negative?opposite(a,claim):claim;
}

static CeAtom *equation_law(Model *m, Rule *r) {
    if (r->first_case) {
        CeAtom *all=law_symbol(m->arena,"top");
        for (Rule *p=r->first_case;p;p=p->next_case) {
            CeAtom *law=equation_law(m,p);
            if (!law) return NULL;
            all=pair_call(m->arena,"and",law,all);
        }
        return all;
    }
    if (!r->equation || !r->value_ports) return NULL;
    m->variables=NULL;
    CeArena *a=m->arena;
    CeAtom *lhs=image_term(m,r->input,0), *rhs=image_term(m,r->output,0);
    if (!lhs || !rhs) return NULL;
    CeAtom *law=pair_call(a,"equal",lhs,rhs);
    for (size_t i=r->npremises;i;--i) {
        CeAtom *test=condition_law(m,r->premises+i-1);
        if (!test) return NULL;
        law=pair_call(a,"or",opposite(a,test),law);
    }
    for (ModelLet *p=m->variables;p;p=p->previous)
        law=bound_law(a,"exists",p->name,p->sort,pair_call(a,"and",p->require,law));
    for (size_t k=r->ndomains;k;--k) {
        if (!r->domains[k-1]) return NULL;
        law=bound_law(a,"forall",object_key(a,k),image_sort(m,r->domains[k-1]),law);
    }
    return law;
}

/* Model checks use separate data with concrete operations or graphs.
 * Testing a derivation inside the presented equational theory is the
 * distinct (equal ...) question. */
static CeAtom *model_question(Graph *g, CeAtom *raw) {
    if (raw->len!=2 && raw->len!=4 && raw->len!=5) return NULL;
    Theory source={0}, *target=&g->o->guest;
    GsltReader reader={.arena=&g->arena,.grammar=&g->o->grammar,.error=&g->o->error};
    if (!cetta_gslt_formal(&reader,target,atom_text(raw->items[1]),&source)) return NULL;
    Model m={.arena=&g->arena,.source=&source,.target=target};
    if (raw->len>=4) {
        m.sorts=raw->items[2]; m.operators=raw->items[3];
        if (!maps_valid(&m,m.sorts,"sorts") || !maps_valid(&m,m.operators,"operators")) return NULL;
        if (raw->len==5) {
            m.judgments=raw->items[4];
            if (!maps_valid(&m,m.judgments,"judgments")) return NULL;
        }
    }
    bool derived=false;
    for (size_t i=0;i<source.ninferences;++i) {
        Judgment *j=source.inferences[i].conclusion;
        if (!j || !j->absence_of) derived=true;
    }
    if (target->nassumptions || derived || source.nrules!=source.nequations ||
        source.string_sort || source.integer_sort || source.boolean_sort || source.decimal_sort || source.tokens) {
        fail(g,"models expects an equational signature and independent data");
        return NULL;
    }
    for (size_t i=0;i<source.nsorts;++i)
        if (!known_sort(target,image_sort(&m,source.sorts[i]))) return NULL;
    for (size_t i=0;i<source.njudgments;++i) {
        Judgment *j=source.judgments+i;
        if (!j->absence_of && !check_predicate(&m,j->name,j,NULL)) return NULL;
    }
    for (External *r=source.relations;r;r=r->next)
        if (!check_predicate(&m,r->name,NULL,r)) return NULL;
    for (size_t i=0;i<source.nterms;++i)
        if (!operation_image(&m,source.terms+i)) return NULL;
    CeAtom *result=law_symbol(m.arena,"top");
    for (size_t i=source.nrules;i;--i) {
        CeAtom *law=equation_law(&m,source.rules+i-1);
        if (!law) {
            fail(g,"this equation needs an interpretation of its scoped or guarded ports");
            return NULL;
        }
        result=pair_call(m.arena,"and",law,result);
    }
    for (OperatorMap *p=m.maps;p;p=p->next) if (p->graph)
        result=pair_call(m.arena,"and",function_law(&m,p),result);
    return result;
}

static char *term_text(CeAtom *term) {
    size_t length=0;
    char *text=NULL;
    FILE *out=open_memstream(&text,&length);
    if (!out) return NULL;
    ce_atom_write(term,out);
    if (fclose(out)) { free(text); return NULL; }
    return text;
}

/* A law is accepted at a given presentation only when a second reading
 * of its complete certificate derives it from that presentation. */
static bool establish(CettaGslt *language, Theory *model, Obligation *claim,
                      const char **evidence, CeError *error) {
    CettaGslt local={.grammar=language->grammar,.theory=*model};
    Oslf o={0};
    const size_t rounds=4, work=100000;
    char *data=NULL;
    size_t len=0;
    FILE *out=open_memstream(&data,&len);
    if (!out) return ce_error(error,claim->row->offset,"cannot allocate law evidence");
    CettaOslfVerdict v=oslf_attach(&o,&local)?
        oslf_ask(&o,claim->goal,"",&rounds,1,work,out):CETTA_OSLF_ERROR;
    if (fclose(out)) v=CETTA_OSLF_ERROR;
    if (v==CETTA_OSLF_ESTABLISHED && oslf_replay(&o,claim->goal,"",data,len,work,&rounds)!=v)
        v=CETTA_OSLF_ERROR;
    if (v==CETTA_OSLF_ESTABLISHED) {
        while (len && data[len-1]=='\n') --len;
        *evidence=(const char *)ce_text(&language->arena,(unsigned char *)data,len).data;
    } else ce_error(error,claim->row->offset,"required law %s %s at %s%s%s",claim->law->name,
             cetta_oslf_verdict(v),model->name,o.error.message[0]?": ":"",o.error.message);
    ce_arena_free(&o.arena);
    free(data);
    return v==CETTA_OSLF_ESTABLISHED;
}

bool oslf_check_arguments(CettaGslt *language, CeError *error) {
    Theory *installed=&language->theory;
    for (Instance *i=installed->instances;i;i=i->next)
        for (Obligation *p=i->obligations;p;p=p->next) {
            Model model={.arena=&language->arena};
            CeAtom *law=equation_law(&model,p->law);
            char *text=law?term_text(law):NULL;
            if (!text) return ce_error(error,p->row->offset,"an interpretation of law %s is required",p->law->name);
            p->goal=ce_format(&language->arena,"%s",text);
            free(text);
            if (!establish(language,i->supplied,p,&p->evidence,error)) return false;
            /* Extension can introduce new inputs at a formerly covered
             * sort. The original observation licenses no new universal. */
            if (!establish(language,installed,p,&p->extended,error)) return false;
        }
    return true;
}
