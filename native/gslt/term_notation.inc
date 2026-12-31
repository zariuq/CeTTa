/* Receiver-supplied term notation. A definition is a pattern with
 * formal parameters, not a second rewrite rule. Expand before checking
 * either endpoint. Earlier definitions are available in a later body. */
typedef struct TermDefinition {
    const char *name;
    CeAtom *formals;
    CeTree *body;
    struct TermDefinition *prior;
} TermDefinition;

typedef struct NotationLocal {
    const char *source, *target;
    struct NotationLocal *outer;
} NotationLocal;

typedef struct {
    GsltReader *o;
    Theory *theory;
    TermDefinition *definition;
    CeTree *actuals, *site;
    NotationLocal *locals;
    size_t depth;
} Expansion;

static TermDefinition *notation_lookup(TermDefinition *through, const char *head) {
    for (;through;through=through->prior) if (same(through->name,head)) return through;
    return NULL;
}

static size_t notation_formal(TermDefinition *d, const char *key) {
    for (size_t i=0;i<d->formals->len;++i)
        if (same(atom_text(d->formals->items[i]),key)) return i;
    return SIZE_MAX;
}

static size_t pattern_binders(GsltReader *o, CeTree *p) {
    if (tag(o,p,"PBinder") || tag(o,p,"PBinderAnon")) return 1;
    size_t count=0;
    return block_width(o,p,&count)?count:0;
}

/* Index zero of an argument under its own lambda still names that
 * lambda. Only indices free at the call move across added binders. */
static CeTree *notation_lift(GsltReader *o, CeTree *p, size_t by, size_t cutoff) {
    if (!by) return p;
    if (tag(o,p,"PIndex")) {
        size_t index;
        if (!binder_index(child(p,0),&index) || index>SIZE_MAX-by) {
            ce_error(o->error,p->offset,"index too large in notation argument");
            return NULL;
        }
        if (index<cutoff) return p;
        return changed_child(o,p,p,0,new_spelling(o,child(p,0),ce_format(o->arena,"%zu",index+by)));
    }
    size_t n=pattern_binders(o,p);
    CeTree *r=p;
    for (size_t i=0;i<p->len;++i) {
        size_t below=i+1==p->len?n:0;
        if (tag(o,p,"PInstantiate") && i==2) ++below;
        if (below>SIZE_MAX-cutoff) return NULL;
        r=changed_child(o,p,r,i,notation_lift(o,child(p,i),by,cutoff+below));
        if (!r) return NULL;
    }
    return r;
}

static const char *notation_local(const Expansion *e, const char *name, bool printed) {
    for (NotationLocal *b=e->locals;b;b=b->outer)
        if (same(name,printed?b->target:b->source)) return b->target;
    return NULL;
}

static CeTree *notation_term(Expansion e, CeTree *p);

static CeTree *notation_binder(Expansion e, CeTree *p, size_t n) {
    GsltReader *o=e.o;
    bool single=tag(o,p,"PBinder"), group=tag(o,p,"PMulti");
    CeTree *names=group?child(p,0):NULL, *next=names, *r=p;
    if (n>SIZE_MAX-e.depth) return NULL;
    e.depth+=n;
    for (size_t i=0;(single || group) && i<n;++i) {
        CeTree *id=group?child(names,i):child(p,0);
        const char *key=name_of(o,id), *fresh=key;
        if (!key) return NULL;
        while (e.actuals && (uses_name(o,e.actuals,fresh) || notation_local(&e,fresh,true)))
            fresh=ce_format(o->arena,"%s_",fresh);
        NotationLocal *entry=ce_alloc(o->arena,sizeof(*entry));
        *entry=(NotationLocal){key,fresh,e.locals};
        e.locals=entry;
        if (key!=fresh) {
            CeTree *t=new_spelling(o,id,fresh);
            if (group) next=changed_child(o,names,next,i,t);
            else r=changed_child(o,p,r,0,t);
        }
    }
    if (group) r=changed_child(o,p,r,0,next);
    return changed_child(o,p,r,p->len-1,notation_term(e,child(p,p->len-1)));
}

static CeTree *notation_term(Expansion e, CeTree *p) {
    GsltReader *o=e.o;
    size_t n=pattern_binders(o,p);
    if (n) return notation_binder(e,p,n);
    if (tag(o,p,"PIndex")) {
        size_t index;
        if (binder_index(child(p,0),&index) && index<e.depth) return p;
        ce_error(o->error,p->offset,"index outside the binder in notation %s",e.definition->name);
        return NULL;
    }
    if (tag(o,p,"PVar")) {
        const char *key=name_of(o,child(p,0));
        const char *local=notation_local(&e,key,false);
        if (local) return same(local,key)?p:changed_child(o,p,p,0,new_spelling(o,child(p,0),local));
        size_t i=notation_formal(e.definition,key);
        if (i!=SIZE_MAX)
            return e.actuals?notation_lift(o,child(child(e.actuals,i),0),e.depth,0):p;
        Constructor *c=constructor(e.theory,key);
        if (!c || c->arity) {
            ce_error(o->error,p->offset,"a notation name needs a formal in %s",e.definition->name);
            return NULL;
        }
        /* Preserve the constructor if a call uses a local of that name. */
        CeTree *literal=clause_form(o,p,"PConst",1);
        if (literal) child(literal,0)=clause_token(o,p,gslt_quoted_label(o->arena,key));
        return literal;
    }
    if ((call_pattern(o,p) || tag(o,p,"PInstance")) && !constructor(e.theory,name_of(o,child(p,0)))) {
        ce_error(o->error,p->offset,"a notation head needs a declaration or an earlier notation");
        return NULL;
    }
    if (collection_pattern(o,p).rest) {
        ce_error(o->error,p->offset,"notation cannot splice a collection rest");
        return NULL;
    }
    CeTree *r=p;
    for (size_t i=0;i<p->len;++i) {
        Expansion nested=e;
        if (tag(o,p,"PInstantiate") && i==2) {
            if (nested.depth==SIZE_MAX) return NULL;
            ++nested.depth;
        }
        r=changed_child(o,p,r,i,notation_term(nested,child(p,i)));
        if (!r) return NULL;
    }
    if (!tag(o,p,"PApplyFormal")) return r;
    const char *key=name_of(o,child(p,0));
    size_t i=notation_formal(e.definition,key);
    if (i==SIZE_MAX || notation_local(&e,key,false)) {
        ce_error(o->error,p->offset,"a notation application needs a function formal");
        return NULL;
    }
    if (!e.actuals) return r;
    CeTree *actual=child(child(e.actuals,i),0);
    if (tag(o,actual,"PVar")) return changed_child(o,p,r,0,child(actual,0));
    /* Explicit arguments can also consume the slots of a supplied
     * abstraction. Keep each substitution in the object language. */
    if (pattern_binders(o,actual)) {
        CeTree *args=child(r,1);
        CeTree *term=notation_lift(o,actual,e.depth,0);
        for (size_t j=0;term && j<args->len;++j) {
            CeTree *call=clause_form(o,e.site,"PSubst",2);
            if (!call) return NULL;
            child(call,0)=term;
            child(call,1)=child(child(args,j),0);
            term=call;
        }
        return term;
    }
    ce_error(o->error,e.site->offset,"a notation application needs a function or an abstraction");
    return NULL;
}

static CeTree *notation_uses(GsltReader *o, Theory *t, TermDefinition *through, CeTree *p) {
    if (!through) return p;
    CeTree *r=p;
    for (size_t i=0;i<p->len;++i) {
        CeTree *nested=notation_uses(o,t,through,child(p,i));
        if (!(r=changed_child(o,p,r,i,nested))) return NULL;
    }
    if (!call_pattern(o,p) && !tag(o,p,"PInstance")) return r;
    TermDefinition *d=notation_lookup(through,name_of(o,child(p,0)));
    if (!d) return r;
    CeTree *args=r->len>1?child(r,r->len-1):list_of(o,p,0);
    if (tag(o,p,"PInstance") || args->len!=d->formals->len) {
        ce_error(o->error,p->offset,"a notation call has the wrong number of arguments for %s",d->name);
        return NULL;
    }
    return notation_term((Expansion){.o=o,.theory=t,.definition=d,.actuals=args,.site=p},d->body);
}

static bool term_notation(GsltReader *o, Theory *t, ModuleValue *body) {
    CeText text=ce_cstr(o->arena,t->notation);
    CeAtom *definitions=NULL;
    if (!cetta_gslt_source_text(text,o->error) || !ce_atom_read(o->arena,text,&definitions,o->error))
        return false;
    if (definitions->kind!=CE_ATOM_LIST)
        return ce_error(o->error,0,"expected a list of term notation definitions");
    TermDefinition *through=NULL;
    for (size_t i=0;i<definitions->len;++i) {
        CeAtom *d=definitions->items[i];
        if (!form(d,"definition",3) || d->items[0]->kind!=CE_ATOM_SYMBOL ||
            d->items[1]->kind!=CE_ATOM_TEXT || !atom_text(d->items[1]) || !*atom_text(d->items[1]) ||
            d->items[2]->kind!=CE_ATOM_LIST || d->items[3]->kind!=CE_ATOM_TEXT || !atom_text(d->items[3]))
            return ce_error(o->error,d->offset,"expected a notation definition");
        const char *name=atom_text(d->items[1]);
        if (constructor(t,name) || known_sort(t,name))
            return ce_error(o->error,d->offset,"notation cannot replace a declared head %s",name);
        if (notation_lookup(through,name))
            return ce_error(o->error,d->offset,"repeated notation %s",name);
        CeAtom *params=d->items[2];
        for (size_t j=0;j<params->len;++j) {
            CeAtom *key=params->items[j];
            if (key->kind!=CE_ATOM_TEXT || !atom_text(key) || !*atom_text(key))
                return ce_error(o->error,key->offset,"a notation formal needs a name");
            for (size_t k=0;k<j;++k)
                if (same(atom_text(key),atom_text(params->items[k])))
                    return ce_error(o->error,key->offset,"a notation needs distinct formals");
        }
        CeTree *p=NULL;
        if (!cetta_gslt_fragment(o->grammar,o->arena,d->items[3]->text,"Pattern",&p,o->error)) return false;
        p=notation_uses(o,t,through,p);
        if (!p) return false;
        TermDefinition *entry=ce_alloc(o->arena,sizeof(*entry));
        *entry=(TermDefinition){.name=name,.formals=params,.prior=through};
        entry->body=notation_term((Expansion){.o=o,.theory=t,.definition=entry,.site=p},p);
        if (!entry->body) return false;
        through=entry;
    }
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (tag(o,b,"BRewrites") || tag(o,b,"BEquations") || tag(o,b,"BInferences")) {
            CeTree *expanded=notation_uses(o,t,through,b);
            if (!expanded) return false;
            body->blocks[i]=expanded;
        }
    }
    return true;
}
