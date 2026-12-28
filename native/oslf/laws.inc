/* Compile one law at a time against the signatures in Structural.module.
 * Its symbols are parameters, with a different instantiation for every
 * row. A symbol shared by several laws must denote the same operation. */
typedef struct { Theory signature, readings; CeTree *rows, *steps; } LawBook;

static bool load_laws(Oslf *o, LawBook *book) {
    CeTree *module;
    if (!parse(o,ce_text(&o->arena,structural_module,sizeof(structural_module)-1),&module)) return false;
    CeTree *declarations=child(module,2);
    for (size_t j=0;j<declarations->len;++j) {
        CeTree *theory=child(declarations,j), *body=child(theory,2);
        bool laws=same(name_of(o,child(theory,0)),"Laws");
        if (!read_signature(o,laws?&book->signature:&book->readings,body)) return false;
        CeTree *rest=child(body,body->len-1);
        for (size_t i=0;i<rest->len;++i) {
            CeTree *b=child(rest,i);
            if (laws && tag(o,b,"BEquations")) book->rows=child(b,0);
            if (!laws && tag(o,b,"BRewrites")) book->steps=child(b,0);
        }
    }
    return (book->rows && book->steps) || ce_error(&o->error,0,"missing structural law schemas");
}

typedef struct Renaming {
    const char *role, *actual;
    struct Renaming *next;
} Renaming;
typedef struct {
    Oslf *o;
    Theory *schema, *guest;
    Renaming *sorts, *heads, *variables;
    unsigned order;
} LawMatch;

static const char *mapped(Renaming *names, const char *role) {
    for (;names;names=names->next) if (same(names->role,role)) return names->actual;
    return NULL;
}

static bool assign(LawMatch *m, Renaming **names, const char *role, const char *actual) {
    if (!role || !actual) return !role && !actual;
    for (Renaming *p=*names;p;p=p->next) {
        if (same(p->role,role)) return same(p->actual,actual);
        if (same(p->actual,actual)) return false;
    }
    Renaming *p=ce_alloc(&m->o->arena,sizeof(*p));
    *p=(Renaming){role,actual,*names};
    *names=p;
    return true;
}

static bool match_symbol(LawMatch *m, const char *role, const char *name) {
    Constructor *a=constructor(m->schema,role), *b=constructor(m->guest,name);
    if (!a || !b || a->arity!=b->arity || !!a->wrapped!=!!b->wrapped ||
        (a->wrapped && a->wrapped->kind!=b->wrapped->kind) || a->kind!=b->kind ||
        !assign(m,&m->heads,role,name) || !assign(m,&m->sorts,a->sort,b->sort)) return false;
    for (size_t i=0;i<a->arity;++i)
        if (!assign(m,&m->sorts,a->args[i].sort,b->args[i].sort) ||
            !assign(m,&m->sorts,a->args[i].domain,b->args[i].domain)) return false;
    return true;
}

static bool call_pattern(Oslf *o, CeTree *p) {
    return tag(o,p,"PCall") || tag(o,p,"PApp") || tag(o,p,"PAppQuoted") || tag(o,p,"PConst");
}

static bool match_pattern(LawMatch *m, CeTree *a, CeTree *b) {
    Oslf *o=m->o;
    CeTree *xs=NULL, *ys=NULL;
    bool reverse=false;
    if (call_pattern(o,a)) {
        if (!call_pattern(o,b) ||
            !match_symbol(m,name_of(o,child(a,0)),name_of(o,child(b,0)))) return false;
        xs=a->len>1 ? child(a,1) : NULL;
        ys=b->len>1 ? child(b,1) : NULL;
    } else if (tag(o,a,"PBinderAnon")) {
        if (!tag(o,b,"PBinder") && !tag(o,b,"PBinderAnon")) return false;
        return match_pattern(m,child(a,0),child(b,b->len-1));
    } else {
        if (a->production!=b->production) return false;
        if (tag(o,a,"PEmpty")) return true;
        if (tag(o,a,"PInstantiate"))
            return ce_tree_equal(&o->grammar,child(a,1),child(b,1)) &&
                match_pattern(m,child(a,0),child(b,0)) && match_pattern(m,child(a,2),child(b,2));
        if (tag(o,a,"PVar") || tag(o,a,"PBinder")) {
            if (!assign(m,&m->variables,name_of(o,child(a,0)),name_of(o,child(b,0)))) return false;
            return a->len==1 || match_pattern(m,child(a,1),child(b,1));
        }
        if (tag(o,a,"PBagRest")) {
            if (!assign(m,&m->variables,name_of(o,child(a,1)),name_of(o,child(b,1)))) return false;
        } else if (!tag(o,a,"PBag")) return false;
        xs=child(a,0); ys=child(b,0);
        if (xs->len==2) { reverse=m->order&1; m->order>>=1; }
    }
    size_t n=xs?xs->len:0;
    if (n!=(ys?ys->len:0)) return false;
    for (size_t i=0;i<n;++i)
        if (!match_pattern(m,child(child(xs,i),0),child(child(ys,reverse?n-1-i:i),0))) return false;
    return true;
}

static bool match_bindings(LawMatch *m, CeTree *xs, CeTree *ys) {
    Oslf *o=m->o;
    if (xs->len!=ys->len) return false;
    for (size_t i=0;i<xs->len;++i) {
        CeTree *x=child(xs,i), *y=NULL;
        const char *name=mapped(m->variables,name_of(o,child(x,0)));
        for (size_t j=0;j<ys->len;++j)
            if (same(name,name_of(o,child(child(ys,j),0)))) y=child(ys,j);
        if (!y) return false;
        CeTree *tp=child(x,1), *tq=child(y,1);
        if (tag(o,tp,"TyColl")) {
            if (!tag(o,tq,"TyColl") || !ce_tree_equal(&o->grammar,child(tp,0),child(tq,0))) return false;
            tp=child(tp,1); tq=child(tq,1);
        }
        if (!tag(o,tp,"TyBase") || !tag(o,tq,"TyBase") ||
            !assign(m,&m->sorts,name_of(o,child(tp,0)),name_of(o,child(tq,0)))) return false;
    }
    return true;
}

static bool bind_operation(Constructor **slot, LawMatch *m, const char *role) {
    const char *name=mapped(m->heads,role);
    if (!name) return true;
    Constructor *op=constructor(m->guest,name);
    if (*slot && *slot!=op) return false;
    *slot=op;
    return true;
}

static bool install_law(LawMatch *m, Rule *r, const char *law) {
    const struct { const char *role; unsigned bit; } kinds[]={
        {"RestrictZero",RESTRICT_ZERO},{"Exchange",EXCHANGE},{"Extrude",EXTRUDE},
        {"CrossBoundary",BOUNDARY},{"ChoiceZero",CHOICE_ZERO},{"Unfold",UNFOLD},
        {"RepeatZero",REPEAT_ZERO},{"RepeatTwice",REPEAT_TWICE},{"Distribute",DISTRIBUTE},
        {"Contract",CONTRACT},{"ActIdentity",ACT_IDENTITY},{"ActCompose",ACT_COMPOSE},{"ActPrefix",ACT_PREFIX}
    };
    Theory *t=m->guest;
    size_t offset=r->declaration->offset;
    unsigned bit=0;
    for (size_t i=0;i<sizeof(kinds)/sizeof(*kinds);++i)
        if (same(law,kinds[i].role)) bit=kinds[i].bit;
    if (!bit) return ce_error(&m->o->error,offset,"uninterpreted law schema");
    Constructor *boundary=NULL, *command=NULL;
    if (!bind_operation(&t->restriction,m,"Restrict") ||
        !bind_operation(&t->replicate,m,"Repeat") ||
        !bind_operation(&t->choice,m,"Choice") ||
        !bind_operation(&t->action,m,"Act") ||
        !bind_operation(&t->identity,m,"Identity") ||
        !bind_operation(&t->compose,m,"Compose") ||
        !bind_operation(&boundary,m,"Boundary") ||
        !bind_operation(&command,m,"Command") ||
        (command && !bind_operation(&command->prefix,m,"Prefix")))
        return ce_error(&m->o->error,offset,"overlapping structural operations in %s",r->name);
    if (boundary) boundary->boundary=true;
    t->laws|=bit;
    r->law=law;
    r->projected=true;
    ++t->nequations;
    r->from=r->to=t->bag->sort;
    return true;
}

static bool match_law(Oslf *o, LawBook *book, Theory *t, Rule *r) {
    CeTree *row=r->declaration;
    for (size_t i=0;i<book->rows->len;++i) {
        CeTree *schema=child(book->rows,i);
        if (child(schema,1)->len!=child(row,1)->len) continue;
        /* These schemas have at most two binary bags. Check both orders
         * in each independently, including reversal of the equation. */
        for (unsigned flip=0;flip<2;++flip) for (unsigned order=0;order<4;++order) {
            LawMatch m={.o=o,.schema=&book->signature,.guest=t,.order=order};
            if (match_symbol(&m,"Zero",t->bag->unit) &&
                match_pattern(&m,child(schema,2),child(row,2+flip)) &&
                match_pattern(&m,child(schema,3),child(row,3-flip)) &&
                match_bindings(&m,child(schema,1),child(row,1)))
                return install_law(&m,r,name_of(o,child(schema,0)));
        }
    }
    return true;
}

/* An external definition table has keys (a unary numeral, a list of
 * actuals) and supplies a wrapped bag of guards. Recover the data
 * constructors from these types and the call site in the premise. */
static Constructor *call_site(Oslf *o, Theory *t, CeTree *p, CeTree *x, CeTree *y) {
    if (tag(o,p,"PBagRest") || tag(o,p,"PBag")) {
        CeTree *items=child(p,0);
        for (size_t i=0;i<items->len;++i) {
            Constructor *c=call_site(o,t,child(child(items,i),0),x,y);
            if (c) return c;
        }
    }
    if (!call_pattern(o,p) || p->len!=2 || child(p,1)->len!=2) return NULL;
    CeTree *args=child(p,1);
    if (!ce_tree_equal(&o->grammar,x,child(child(args,0),0)) ||
        !ce_tree_equal(&o->grammar,y,child(child(args,1),0))) return NULL;
    return constructor(t,name_of(o,child(p,0)));
}

static bool definition_site(Oslf *o, Theory *t, Rule *r, const char *pred, CeTree *args) {
    if (args->len!=3) return false;
    CeTree *x=child(child(args,0),0), *y=child(child(args,1),0), *offer=child(child(args,2),0);
    if (!tag(o,x,"PVar") || !tag(o,y,"PVar") || !call_pattern(o,offer)) return false;
    Constructor *choice=constructor(t,name_of(o,child(offer,0)));
    if (!choice || !choice->wrapped || choice->wrapped->kind!=BAG ||
        (t->choice && t->choice!=choice)) return false;
    Constructor *call=call_site(o,t,r->source,x,y);
    if (!call || call->args[0].domain || call->args[1].domain ||
        !same(call->sort,choice->sort)) return false;
    if (t->bodies.call) return t->bodies.call==call && same(t->bodies.relation,pred);
    BodyProvider p={.call=call,.relation=pred};
    const char *index=call->args[0].sort, *list=call->args[1].sort;
    if (same(index,list) || same(index,call->sort) || same(list,call->sort)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (same(c->sort,index)) {
            if (!c->arity && !p.zero) p.zero=c;
            else if (!p.successor && c->arity==1 && !c->args[0].domain &&
                     !c->element && same(c->args[0].sort,index)) p.successor=c;
            else return false;
        }
        if (same(c->sort,list)) {
            if (!c->arity && !p.nil) p.nil=c;
            else if (!p.cons && c->arity==2 && !c->args[0].domain &&
                     !c->args[1].domain && same(c->args[1].sort,list)) p.cons=c;
            else return false;
        }
    }
    if (!p.zero || !p.successor || !p.nil || !p.cons) return false;
    t->choice=choice;
    t->bodies=p;
    return true;
}

/* Check the full pattern at any inspected position. A bare process bag
 * under an inactive wrapper could match after exposing further copies
 * there. A finite listing on the active region cannot exclude that. */
static bool inspect_shape(Oslf *o, Theory *t, CeTree *p, bool active, bool wrapped) {
    if (tag(o,p,"PVar")) return true;
    if (tag(o,p,"PBinderAnon") || tag(o,p,"PBinder"))
        return tag(o,child(p,p->len-1),"PVar");
    if (tag(o,p,"PBagRest") || tag(o,p,"PBag")) {
        CeTree *members=child(p,0);
        if (!wrapped) {
            if (!active && has_laws(t,UNFOLD)) return false;
            if (t->demand<members->len) t->demand=members->len;
        }
        for (size_t j=0;j<members->len;++j) {
            CeTree *piece=child(child(members,j),0);
            if (!call_pattern(o,piece) || !inspect_shape(o,t,piece,active&&!wrapped,false)) return false;
        }
        return true;
    }
    if (!call_pattern(o,p)) return false;
    Constructor *c=constructor(t,name_of(o,child(p,0)));
    if (!c || c==t->restriction || c==t->replicate || c==t->action || same(c->representative,t->bag->unit))
        return false;
    for (size_t i=0;i<c->arity;++i) {
        CeTree *arg=child(child(child(p,1),i),0);
        if (!inspect_shape(o,t,arg,active && c->reactive[i],c->wrapped!=NULL)) return false;
    }
    return true;
}

static bool structural_coverage(Oslf *o, Theory *t, CeTree *body) {
    if (!t->laws) return true;
    t->structural_steps=true;
    if (has_laws(t,EXTRUDE) && (!t->restriction->reactive[0] || !t->bag->each))
        t->structural_steps=false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        c->guarded=same(c->sort,t->bag->sort) && !c->element && !c->boundary &&
            c!=t->restriction && c!=t->replicate && c!=t->action && !same(c->name,t->bag->unit);
        for (size_t j=0;j<c->arity;++j) if (c->reactive[j]) {
            c->guarded=false;
            if (c==t->replicate || c==t->action || c==t->choice) t->structural_steps=false;
        }
        if (c->boundary && !c->reactive[1]) t->structural_steps=false;
        if (c->boundary && c==t->action)
            return ce_error(&o->error,body->offset,"overlapping boundary and action");
    }
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->equation) {
            if (tag(o,r->source,"PConst") && same(r->from,t->bag->sort)) continue;
            if (!r->law) return ce_error(&o->error,r->declaration->offset,
                "a structural presentation requires an independent reading for equation %s",r->name);
            continue;
        }
        if (r->context) continue;
        if (r->conditional) {
            CeTree *ps=child(r->declaration,r->declaration->len-3);
            for (size_t j=0;j<ps->len;++j) {
                CeTree *pr=child(ps,j);
                if ((!tag(o,pr,"PrQuery") && !tag(o,pr,"PrNamedQuery")) ||
                    !same(t->bodies.relation,name_of(o,child(pr,0)))) t->structural_steps=false;
            }
        }
        if (tag(o,r->source,"PVar") || !inspect_shape(o,t,r->source,true,false))
            t->structural_steps=false;
        if (same(r->from,t->bag->sort) && !t->demand) t->demand=1;
    }
    return true;
}

/* These are explicit choices of interpretation, separate from the
 * equations. In particular A(B x) = x does not select a substitution.
 * A provider is accepted only if every use of its name agrees on the
 * signature, input world, reserved result and binder being opened. */
static bool provider_premise(Oslf *o, CeTree *p) {
    return tag(o,p,"PrQuery") || tag(o,p,"PrNamedQuery");
}

static bool check_reading(Oslf *o, LawBook *book, Theory *t, Rule *r, CeTree *xs, CeTree *ps) {
    bool deliver=same(o->reflect,r->name), issue=false;
    for (size_t i=0;o->allocate && ps && i<ps->len;++i) {
        CeTree *pr=child(ps,i);
        if (provider_premise(o,pr) && same(o->allocate,name_of(o,child(pr,0)))) issue=true;
    }
    if (!deliver && !issue) return true;
    if (!xs || (deliver && ps) || (issue && (ps->len!=1 || same(o->allocate,"eq"))))
        return ce_error(&o->error,r->declaration->offset,"incompatible premises for %s",r->name);
    for (size_t i=0;i<book->steps->len;++i) {
        CeTree *schema=child(book->steps,i);
        const char *role=name_of(o,child(schema,0));
        if (deliver!=same(role,"Deliver") || xs->len!=child(schema,1)->len) continue;
        for (unsigned order=0;order<2;++order) {
            LawMatch m={.o=o,.schema=&book->readings,.guest=t,.order=order};
            if (!match_pattern(&m,child(schema,schema->len-2),r->source) ||
                !match_pattern(&m,child(schema,schema->len-1),child(r->declaration,r->declaration->len-1)) ||
                !match_bindings(&m,child(schema,1),xs)) continue;
            bool among=same(role,"IssueAmong");
            if ((deliver || among) && (!t->bag || !t->bag->unit ||
                !assign(&m,&m.sorts,"Process",t->bag->sort))) continue;
            if (deliver) {
                if (!bind_operation(&t->quotation,&m,"Quote") || !t->quotation || !t->quotation->cancel ||
                    !match_symbol(&m,"Drop",t->quotation->cancel) ||
                    !bind_operation(&t->drop,&m,"Drop"))
                    return ce_error(&o->error,r->declaration->offset,"reflective delivery needs a matching retract");
                t->received="@received";
                while (constructor(t,t->received)) t->received=ce_format(&o->arena,"@%s",t->received);
            } else {
                CeTree *expected=child(child(child(schema,2),0),1), *args=child(child(ps,0),1);
                if (args->len!=2 || !match_pattern(&m,child(child(expected,0),0),child(child(args,0),0)) ||
                    !match_pattern(&m,child(child(expected,1),0),child(child(args,1),0))) continue;
                Allocation *a=&t->allocation;
                if (!bind_operation(&a->run,&m,"Run") || !bind_operation(&a->reserve,&m,"Reserve") ||
                    !bind_operation(&a->fresh,&m,"New"))
                    return ce_error(&o->error,r->declaration->offset,"conflicting allocation sites");
                if (among) a->among=true;
                else a->root=true;
            }
            return true;
        }
    }
    return ce_error(&o->error,r->declaration->offset,"no matching interpretation for %s",r->name);
}

static bool finish_reading(Oslf *o, Theory *t) {
    if (o->reflect && !t->received) return ce_error(&o->error,0,"unknown reflective delivery rule");
    if (!o->allocate) return true;
    Allocation *a=&t->allocation;
    if (!a->run) return ce_error(&o->error,0,"unknown allocation relation");
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        for (size_t j=0;j<c->arity;++j)
            if (same(c->args[j].sort,a->run->sort) ||
                (same(c->args[j].sort,a->reserve->sort) && c!=a->reserve && c!=a->run))
                return ce_error(&o->error,0,"allocation needs a single configuration with its own supply");
        if (same(c->sort,a->reserve->sort) && c!=a->reserve) {
            if (a->start || c->arity) return ce_error(&o->error,0,"allocation needs a free world with one initial value");
            a->start=c;
        }
    }
    if (!a->start || same(t->string_sort,a->reserve->sort) || same(a->reserve->args[1].sort,t->string_sort))
        return ce_error(&o->error,0,"allocation needs a world of atom reservations");
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (r->conditional) {
            CeTree *ps=child(r->declaration,r->declaration->len-3);
            for (size_t j=0;j<ps->len;++j) if (tag(o,child(ps,j),"PrStep"))
                return ce_error(&o->error,r->declaration->offset,
                                "indirect allocation needs a provider for derived configurations");
        }
    }
    return true;
}
